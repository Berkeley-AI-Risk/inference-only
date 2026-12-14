"""Stage the four-die RTL from the pinned public release and build modular Verilator libraries."""
from pathlib import Path
import os, sys, subprocess, hashlib, argparse, shutil, json
R=Path(__file__).resolve().parents[1]
from variants import vec,patch,pinned,vector_sources
def stage(pub,d,legacy=False):
    pinned(pub)
    q=pub/'research/reusable-die/hbm-qwen-w4'
    src=pub/'research/qwen3-8b-cards/rtl/card-base/rtl'
    p=q/'projection'
    a=q/'rank/paired'
    d.mkdir(parents=True,exist_ok=True)
    for name in ['qwen_aes256_math.sv','qwen_gcm_math.sv','hbm_page_open.sv','hbm_lane_rx_gcm.sv','activation_prefix.sv']:
        shutil.copyfile(p/name,d/name)
    shutil.copyfile(pub/'research/reusable-die/moe-die-ergo-r3/copied/hardened/kv_aes256_pipe.sv',d/'kv_aes256_pipe.sv')
    # Eliminate the alternative fold checker at source. The memory frontend
    # may withhold a request. State advances only on an accepted transfer.
    lane=(p/'hbm_stream_lane.sv').read_text()
    lane=lane[lane.index('module hbm_stream_lane'):]
    lane=lane[:lane.index('    end else begin : fold_check')]+'    end\n'+lane[lane.index('    // ---------------- MAC side'):]
    lane=patch(lane,'if (REAL_GCM) begin : gcm','if (1) begin : gcm')
    lane=lane[:lane.index('parameter int ACC_BITS')]+'parameter int ACC_BITS = 40\n'+lane[lane.index(')(\n    input'):]
    lane=patch(lane,'output logic        req_valid,','input logic req_ready, input logic [10:0] erase_idx,\n    output logic        req_valid,')
    lane=patch(lane,'else if (req_valid)','else if (req_valid && req_ready)')
    lane=patch(lane,'written <= 0; released <= 0;', "written <= 0; released <= 0; ring[erase_idx] <= '0;")
    (d/'hbm_stream_lane.sv').write_text(lane)
    for line in (q/'rank/attention.sha256').read_text().splitlines():
        h,rel=line.split()
        if not rel.startswith('source/'): continue
        f=src/Path(rel).name
        if hashlib.sha256(f.read_bytes()).hexdigest()!=h: raise ValueError(f)
        shutil.copyfile(f,d/f.name)
    shutil.copyfile(q/'rank/qwen_qk_dot128.sv',d/'qwen_qk_dot128.sv')
    for line in (R/'scripts/public.sha256').read_text().splitlines():
        f=pub/line.split()[1]
        if f.parent==a: shutil.copyfile(f,d/f.name)
    for f in ('store','overlap_score_store'):
        p=d/(f+'.sv')
        s=patch(p.read_text(),'input wire clk,','input wire wipe, input wire clk,')
        p.write_text(patch(s,'ram(.clk(clk),','ram(.clk(clk),.wipe(wipe),'))
    p=d/'qwen_softmax.sv'
    s=patch(p.read_text(),'score_store(.clk(clk),','score_store(.wipe(!rst_n),.clk(clk),')
    p.write_text(patch(s,'exp_store(.clk(clk),','exp_store(.wipe(!rst_n),.clk(clk),'))
    p=d/'ram_model.sv'
    s=patch(p.read_text(),'input clk,','input wipe, input clk,')
    s=patch(s,'always @(posedge clk) if(ce_in) begin',"""reg [10:0] sweep;
    always @(posedge clk) if(!wipe) sweep<=0; else sweep<=sweep+1'b1;
    always @(posedge clk) if(wipe) begin mem[sweep]<=0;rd_out<=0;end else if(ce_in) begin""")
    p.write_text(s)
    p=d/'qwen_attention_pair.sv'
    # Move the upstream declaration before first use for strict elaborators.
    s=patch(p.read_text(),'    reg [15:0] probability_produced;\n','')
    s=patch(s,'    wire probability_second=', '    reg [15:0] probability_produced;\n    wire probability_second=')
    s=patch(s,'if(probability_enqueue)\n        probability_buffer', 'if(!rst_n) begin probability_buffer[0]<=0; probability_buffer[1]<=0; end else if(probability_enqueue)\n        probability_buffer')
    s=patch(s,'if(query_write_valid && query_write_ready)begin','if(!rst_n) begin queries[0]<=0;queries[1]<=0;end else if(query_write_valid && query_write_ready)begin')
    s=patch(s,'state<=FLUSH;length<=0;',"results[0]<=0;results[1]<=0;state<=FLUSH;length<=0;")
    p.write_text(s)
    if not legacy:
        from attention import harden
        harden(d)
def execute(cmd,cwd):
    print(' '.join(map(str,cmd)),flush=True)
    subprocess.run(cmd,cwd=cwd,check=True)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('public',type=Path);p.add_argument('out',type=Path)
    p.add_argument('tasks',nargs='+')
    p.add_argument('--legacy',action='store_true')
    p.add_argument('--retime',action='store_true')
    p.add_argument('--dual-qk',action='store_true')
    a=p.parse_args()
    pub,b=a.public.resolve(),a.out.resolve()
    d=b/'src'
    if 'stage' in a.tasks:
        stage(pub,d,a.legacy)
        (b/'flavor.json').write_text(json.dumps(dict(legacy=a.legacy,dual=a.dual_qk,retime=a.retime)))
    if json.loads((b/'flavor.json').read_text()) != dict(legacy=a.legacy,dual=a.dual_qk,retime=a.retime):
        raise ValueError('use one set of options per build directory')
    common=['verilator','--cc','--build','-j',os.getenv('JOBS','3'),'-O1','-Wno-fatal','-CFLAGS','-O2 -std=c++17 -fPIC']
    crypto=[d/'qwen_aes256_math.sv',d/'qwen_gcm_math.sv']
    def lib(tag,top,files,extra=()):
        if tag in a.tasks:
            o=b/tag
            o.mkdir(exist_ok=True)
            execute(common+['--lib-create','lib_'+tag,'--top-module',top,'--Mdir',o,*extra,*files],b)
    lib('lane','hbm_stream_lane',crypto+[d/f for f in ('hbm_page_open.sv','hbm_lane_rx_gcm.sv','hbm_stream_lane.sv')])
    att=[f for f in sorted(d.iterdir()) if f.suffix in ('.v','.sv') and f not in crypto and not f.name.startswith(('hbm_','kv_','activation_'))]
    lib('att','rank_attention',att,['-I'+str(d),'--assert'])
    if 'vec' in a.tasks:
        # A non-driving observer. Only used in this Verilator build.
        files=vector_sources(pub,b/'dual',a.dual_qk,a.retime)
        text=files[-1].read_text()
        monitor="""
    always @(posedge clk) if(done && cmd==RESNORM)
        for(integer r=0;r<64;r++)
            $display("RES %0d %0d %0256h",rank_id,r,residual[r]);
endmodule"""
        if not a.legacy:
            monitor=monitor.replace('endmodule',"""
    always @(posedge clk) if(scaled_out && cmd==HEAD && scaled<4748)
        $display("SCORES %0d %0d %032h",rank_q,scaled,sf);
endmodule""")
        watch=b/'q533_vector_watch.sv'
        watch.write_text(patch(text,'endmodule',monitor))
        lib('vec','q533_vector',files[:-1]+[watch],['-I'+str(vec.source_dir(pub))])
    lib('rec','w4_record',crypto+[d/'kv_aes256_pipe.sv',R/'transport/w4_record.sv'])
if __name__=='__main__':main()
