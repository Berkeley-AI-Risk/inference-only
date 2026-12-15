"""Build both Verilator hosts from the released RTL and simulation fixtures."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
RTL = HERE.parent / 'rtl'
CARD = HERE.parents[1] / 'card/sim'
MANIFEST = '3eb6bd7530327f7e1db0b8ab20c2a4a29b1c31c07a0788a5819df88f3f354d7d'

CRYPTO = ['qwen_aes256_math.sv', 'qwen_gcm_math.sv']
LANE = CRYPTO + ['hbm_page_open.sv', 'hbm_lane_rx_gcm.sv', 'w4_digest.sv', 'hbm_stream_lane.sv']
RECORD = CRYPTO + ['kv_aes256_pipe.sv', 'w4_record.sv']
ATTENTION = """
HardFloat_primitives.v HardFloat_rawFN.v HardFloat_specialize.v
addRecFN.v divSqrtRecFN_small.v fNToRecFN.v iNToRecFN.v isSigNaNRecFN.v
mulRecFN.v overlap_score_store.sv parallel_addRecFN.v qwen_attention_pair.sv
qwen_av128_pair.sv qwen_av_stream16.sv qwen_exp_negative.sv qwen_fp32_add_stage.sv
qwen_fp32_mul_stage.sv qwen_qk_dot128.sv qwen_softmax.sv ram_model.sv
rank_attention.sv recFNToFN.v recFNToIN.v recFNToRecFN.v store.sv
""".split()
VECTOR = """
HardFloat_primitives.v HardFloat_rawFN.v HardFloat_specialize.v
isSigNaNRecFN.v fNToRecFN.v recFNToFN.v recFNToRecFN.v iNToRecFN.v addRecFN.v
mulRecFN.v divSqrtRecFN_small.v qwen_zeroize.sv qwen_fp32_mul_stage.sv
qwen_bf16_elementwise.sv qwen_exact_activation_pipeline.sv qwen_projection_scale.sv
qwen_rotary_pair.sv vocabulary_winner.sv q533_fp.sv q533_norm.sv q533_vector_watch.sv
""".split()
TOP = CRYPTO + """
hbm_page_open.sv hbm_lane_rx_gcm.sv activation_prefix.sv
w4_digest.sv w4_keys.sv w4_agree.sv w4_route_keys.sv w4_peer_hash.sv
w4_history_hash.sv w4_history_guard.sv q533_admission.sv q533_service.sv
q533_fabric.sv q533_hbm.sv q533_exchange_striped.sv q533_embedding.sv
q533_projection.sv q533_history.sv q533_die.sv q533_card.sv
""".split()
LIBRARIES = {
    'lane': ('hbm_stream_lane', LANE),
    'rec': ('w4_record', RECORD),
    'att': ('rank_attention', ATTENTION),
    'vec': ('q533_vector', VECTOR),
}
HOSTS = ('sim', 'restart-sim')


def verify(path, expected):
    if sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f'checksum mismatch for {path}')


def check_sources():
    manifest = RTL / 'sources.sha256'
    verify(manifest, MANIFEST)
    for entry in manifest.read_text().splitlines():
        digest, name = entry.split()
        verify(RTL / name, digest)
    verify(CARD / 'profile.svh', '219df5e58cb05b5ae8102549c67a9719f4f031d736226f91cf6fbb5174035810')
    verify(CARD / 'ports.hpp', '4d9734eecbe3179669a05223ca7a1aa9df83fcbcf80ce1078d1fb16a8dc556d7')


def once(text, before, after):
    if text.count(before) != 1:
        raise ValueError(f'expected one occurrence of {before!r}')
    return text.replace(before, after)


def stage_library(tag, dest, files):
    if tag in ('vec', 'att'):
        for header in ('HardFloat_consts.vi', 'HardFloat_localFuncs.vi', 'HardFloat_specialize.vi'):
            shutil.copyfile(RTL / header, dest / header)
    for name in files:
        source = name
        if name == 'q533_vector_watch.sv':
            source = 'q533_vector.sv'
        if tag == 'att' and name in ('divSqrtRecFN_small.v', 'qwen_fp32_mul_stage.sv'):
            source = 'w4_' + name
        text = (RTL / source).read_text()
        if tag == 'att':
            # The combined RTL namespaces the attention variants to coexist with
            # different vector units. Use local names inside this library only.
            text = re.sub(r'\bw4_(divSqrtRecFNToRaw_small|divSqrtRecFN_small|qwen_fp32_mul_stage)\b',
                          r'\1', text)
        if name == 'hbm_stream_lane.sv':
            # A single DPI library serves all 512 instances. Wrapper inputs
            # are not available at initialization. Load the selected ROM on
            # the first live clock, before any page can complete.
            text = once(text, 'input  logic clk, rst_n,',
                        'input logic [1:0] sim_rank, input logic clk, rst_n,')
            text = once(text, '''        localparam ROOT_FILE=$sformatf("w%0d_%0d.hex", RANK, LANE);
        initial $readmemh(ROOT_FILE, roots);''', '''
        bit loaded;
        always @(posedge clk) if(rst_n && !loaded) begin
            $readmemh($sformatf("w%0d_%0d.hex", sim_rank, page_base[30:24]), roots);
            loaded <= 1;
        end''')
        if name == 'q533_vector_watch.sv':
            text = once(text, 'endmodule', '''
    always @(posedge clk) if(done && cmd==RESNORM)
        for(integer r=0;r<64;r++)
            $display("RES %0d %0d %0256h",rank_id,r,residual[r]);
    always @(posedge clk) if(scaled_out && cmd==HEAD && scaled<4748)
        $display("SCORES %0d %0d %032h",rank_q,scaled,sf);
endmodule''')
        (dest / name).write_text(text)


def stage_host(dest, restart):
    shutil.copyfile(HERE / ('restart.cpp' if restart else 'card.cpp'), dest / 'card.cpp')
    shutil.copyfile(HERE / ('restart_vault.sv' if restart else 'vault.sv'), dest / 'vault.sv')
    shutil.copyfile(HERE / 'q533_hbm.hpp', dest / 'q533_hbm.hpp')
    shutil.copyfile(CARD / 'ports.hpp', dest / 'ports.hpp')
    if not restart:
        for header in ('restore.inc', 'guard_headers.inc'):
            shutil.copyfile(HERE / header, dest / header)
    for name in TOP:
        text = (RTL / name).read_text()
        for tag in ('rec', 'att', 'vec'):
            text = re.sub(r'\b' + LIBRARIES[tag][0] + r'\b', 'lib_' + tag, text)
        if name == 'q533_projection.sv':
            text = once(text, '    wire [127:0] avail',
                        '    wire [31:0] used [0:127];\n    wire [127:0] avail')
            text = once(text, '.occupancy()', '.occupancy(used[i])')
            text = once(text, 'hbm_stream_lane #(.RANK(RANK),.LANE(i)) u(',
                        "lib_lane u(.sim_rank(2'(RANK)),")
        if name == 'q533_die.sv':
            profile = once((CARD / 'profile.svh').read_text(), 'PSTART,LOAD,ROWS:',
                           'CODES,PSTART,LOAD,ROWS:')
            monitors = profile + (HERE / 'observe.svh').read_text() + (HERE / 'watch.svh').read_text()
            text = once(text, 'endmodule', monitors + '''
    always @(posedge clk) if(live) begin
        if (fault || malformed || invalid_row || bad_stream)
            $display("TRIP rank=%d state=%d layer=%d stage=%d fault=%b",rank_id,state,layer,stage,
                {failed,mem_fault,v_fault,a_fault,p_fault,x_fault,e_fault,malformed,invalid_row});
        if (rank_id==0 && (state==EXCHANGE || state==ATTN || state==PSTART || state==VSTART || state==COMMIT))
            $display("TRACE %0d %0d %0d %0d %0d",$time,pos,layer,stage,state);
    end
endmodule''')
        # Simulator-only checkpoint access for the seeded long case.
        if name == 'q533_service.sv':
            text = once(text, ' count;', ' count /*verilator public_flat_rw*/;')
        if name == 'w4_history_guard.sv':
            text = once(text, 'running,bound,failed;', 'running,bound /*verilator public_flat_rw*/,failed;')
            for signal in ('frontier', 'owner', 'mem[0:2303]'):
                text = once(text, f' {signal};', f' {signal} /*verilator public_flat_rw*/;')
        if name == 'q533_card.sv':
            text = once(text, 'endmodule', '''
    always @(posedge clk) if(agreed) $display("AGREED %0d %0d",$time,position);
endmodule''')
        (dest / name).write_text(text)


def stage(b):
    check_sources()
    src = b / 'sim-src'
    for folder in (src, *(b / name for name in HOSTS)):
        folder.mkdir()
    for tag, (_, files) in LIBRARIES.items():
        (src / tag).mkdir()
        stage_library(tag, src / tag, files)
    for name in HOSTS:
        stage_host(b / name, restart=name == 'restart-sim')


def compile_hosts(b, jobs, threads):
    common = ['verilator', '--cc', '--build', '-j', str(jobs), '-O1', '-Wno-fatal']
    wrappers, archives = [], []
    for tag, (top, files) in LIBRARIES.items():
        folder = b / 'sim-src' / tag
        obj = folder / 'obj'
        options = ['--assert'] if tag == 'att' else []
        subprocess.run([*common, '-CFLAGS', '-O2 -std=c++17 -fPIC',
                        '--lib-create', 'lib_' + tag, '--top-module', top,
                        '--Mdir', obj, '-I' + str(folder), *options,
                        *(folder / name for name in files)], cwd=folder, check=True)
        wrappers.append(obj / f'lib_{tag}.sv')
        archives.append(str(obj / f'liblib_{tag}.a'))
    for name in HOSTS:
        folder = b / name
        subprocess.run([*common, '--exe', '--threads', str(threads), '--threads-dpi', 'all',
                        '--top-module', 'q533_card', '--Mdir', folder / 'obj',
                        '-fno-inline', '--assert', *wrappers, folder / 'vault.sv',
                        *(folder / file for file in TOP), folder / 'card.cpp',
                        '-CFLAGS', f'-DQ_THREADS={threads} -O2 -std=c++17',
                        '-LDFLAGS', ' '.join(archives)], cwd=folder, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scratch', type=Path)
    parser.add_argument('--stage-only', action='store_true')
    args = parser.parse_args()
    b = args.scratch.resolve()
    if not b.is_dir() or not args.scratch.is_absolute() or re.search(r'\s', str(b)):
        parser.error('use an existing absolute scratch directory without whitespace')
    jobs, threads = int(os.getenv('JOBS', '3')), int(os.getenv('THREADS', '4'))
    if min(jobs, threads) < 1:
        parser.error('JOBS and THREADS must be positive integers')
    stage(b)
    if not args.stage_only:
        compile_hosts(b, jobs, threads)


if __name__ == '__main__':
    main()
