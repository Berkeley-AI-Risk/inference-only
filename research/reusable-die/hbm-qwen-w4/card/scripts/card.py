"""Link all four instances on the same clock using the modular Verilator build."""
from pathlib import Path
import argparse,json,re,os
from variants import configure
from build import R,execute
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('build',type=Path)
p.add_argument('--name',default='card')
p.add_argument('--openers',type=int,default=1)
p.add_argument('--stripes',type=int,default=1)
p.add_argument('--threads',type=int,default=1)
p.add_argument('--gate',action='store_true')
p.add_argument('--prefetch',action='store_true')
p.add_argument('--profile',action='store_true')
p.add_argument('--window',action='store_true')
p.add_argument('--lint',action='store_true')
p.add_argument('--source',action='store_true')
a=p.parse_args()
b=a.build.resolve()
src=b/'src'
legacy=json.loads((b/'flavor.json').read_text())['legacy']
work=b/a.name
work.mkdir(exist_ok=True)
files=[src/n for n in ('qwen_aes256_math.sv','qwen_gcm_math.sv','hbm_page_open.sv','hbm_lane_rx_gcm.sv','activation_prefix.sv')]
lib=['lane','rec','att','vec']
files+=[b/tag/f'lib_{tag}.sv' for tag in lib]
for f in sorted((R/'rtl').glob('*.sv'))+sorted((R/'memory').glob('q533_*.sv'))+[R/'transport'/name for name in ('q533_exchange.sv','q533_fabric.sv','q533_admission.sv')]:
    if 'test' in f.name: continue
    if a.stripes>1 and f.name=='q533_exchange.sv':
        f=R/'transport/striped/q533_exchange_striped.sv'
    if a.prefetch and f.name=='q533_history.sv':
        f=R/'prefetch'/f.name
    text=configure(f,a.stripes,a.gate,a.window,legacy)
    for before,after in [('q533_vector','lib_vec'),('hbm_stream_lane','lib_lane'),('w4_record','lib_rec'),('rank_attention','lib_att')]:
        text=re.sub(r'\b'+before+r'\b',after,text)
    if f.name=='q533_die.sv':
        if a.profile:
            text=text.replace('endmodule',(R/'sim/profile.svh').read_text()+'\nendmodule')
        # Non-driving simulation observers. The card top has no debug pins.
        text=text.replace("endmodule", """
    always @(posedge clk) if(live) begin
        if (fault || malformed || invalid_row)
            $display("TRIP rank=%d state=%d layer=%d stage=%d fault=%b",rank_id,state,layer,stage,
                {failed,mem_fault,v_fault,a_fault,p_fault,x_fault,e_fault,malformed,invalid_row});
        if (rank_id==0 && (state==EXCHANGE || state==ATTN || state==PSTART || state==VSTART || state==COMMIT))
            $display("TRACE %0d %0d %0d %0d %0d",$time,pos,layer,stage,state);
    end
endmodule""")
    if f.name=='q533_service.sv':
        # Hierarchy access permits the long-context test to restore the length.
        text=text.replace('logic [12:0] count;', 'logic [12:0] count /*verilator public_flat_rw*/;')
    (work/f.name).write_text(text)
    files.append(work/f.name)
if a.source: raise SystemExit()
flags=['--lint-only'] if a.lint else ['--cc','--exe','--build','-j',os.getenv('JOBS','4')]
extra=[] if a.lint else [R/'sim/card.cpp','-CFLAGS',f'-I{R}/memory -I{R}/sim -DQ_THREADS={a.threads} -O2 -std=c++17',
    '-LDFLAGS',' '.join(str(b/tag/f'liblib_{tag}.a') for tag in lib)]
execute(['verilator',*flags,'--threads',str(a.threads),'--threads-dpi','all','--top-module','q533_card','--Mdir',work/'obj','-Wno-fatal','-O1',
    '-fno-inline','--assert',f'-GOPENERS={a.openers}',*files,*extra],work)
