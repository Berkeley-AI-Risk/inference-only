"""Replay grant accounting and the protected card's command/admission RTL."""
import json
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
import check_release as release
import limits


def run():
    release.pins()
    short = json.loads((ROOT / 'evidence/short.json').read_text())
    release.verify(short, 'short')
    first, second = short['tokens']
    release.require(first['prediction'] == second['input'], 'broken STEP dependency')
    floor = limits.bounds()['ordered']
    clocks = first['clocks'], second['clocks'], floor
    lower = sum(clocks) + floor
    release.require(clocks == (515914, 515790, 493008) and lower == 2017720,
                    'STEP timings or ordered weight constraint changed')
    print(f"Two measured STEP latencies plus two queue floors: {lower:,} clocks", flush=True)

    if sys.byteorder != 'little':
        raise RuntimeError('The released grant fixture requires a little-endian host')
    cflags, libs = [shlex.split(subprocess.check_output(
        ['pkg-config', flag, 'libcrypto'], text=True)) for flag in ('--cflags', '--libs')]
    rtl = ['qwen_aes256_math.sv', 'qwen_gcm_math.sv', 'kv_aes256_pipe.sv',
           'w4_record.sv', 'q533_admission.sv', 'q533_service.sv']
    with tempfile.TemporaryDirectory(prefix='w4-session-') as tmp:
        work = Path(tmp)
        for source in [ROOT / 'rtl' / name for name in rtl] + [
                ROOT / 'inputs/grants.cpp', ROOT / 'inputs/oracle.hpp',
                ROOT.parent / 'card/transport/gcm_reference.hpp', HERE / 'session.cpp']:
            shutil.copyfile(source, work / source.name)

        def execute(*args):
            if args[0] != 'verilator':
                subprocess.run(args, cwd=work, check=True)
                return
            build = subprocess.run(args, cwd=work, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, text=True)
            if build.returncode:
                print(build.stdout, file=sys.stderr)
                build.check_returncode()

        execute('c++', '-std=c++17', *cflags, 'grants.cpp', *libs, '-o', 'grants')
        execute('./grants')
        execute('verilator', '--cc', '--exe', '--build', '-j', '1', '-O1',
                '--top-module', 'q533_service', *rtl, 'session.cpp',
                '-CFLAGS', ' '.join(['-std=c++17', *cflags]), '-LDFLAGS', ' '.join(libs))
        execute('./obj_dir/Vq533_service', *map(str, clocks),
                str(first['input']), str(first['prediction']), str(second['prediction']))


if __name__ == '__main__':
    run()
