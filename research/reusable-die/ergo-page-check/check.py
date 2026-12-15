"""Build the two-lane Ergo experiment and check release of synthetic pages."""
import hashlib
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

import numpy as np

HERE = Path(__file__).resolve().parent
DIE = HERE.parent / 'moe-die-ergo-r3'
sys.path.insert(0, str(HERE))
import page_roots as roots

LANES, PAGES, BEATS, RANK = 2, 8, 68, 3
PAGE = BEATS * 64
LAYOUT = b'Ergo page test v1 / rank 3 / lane-major / 2 lanes / 8 pages / 68x64 bytes / 4 roots per block'


def table(image):
    """One 32-byte root per page index over both lanes."""
    data = np.frombuffer(image, dtype=np.uint8).reshape(LANES * PAGES, PAGE)
    numbers = [(RANK << 29) | (lane << 22) | p for lane in range(LANES) for p in range(PAGES)]
    pages = roots.page_roots(data, numbers).reshape(LANES, PAGES, 8)
    return roots.digest_bytes(roots.slice_roots(pages.transpose(1, 0, 2), RANK, range(PAGES)))


def run():
    # A second synthetic image changes only page 3 of lane 1.
    a = hashlib.shake_256(b'Ergo synthetic weights v1').digest(LANES * PAGES * PAGE)
    start = (PAGES + 3) * PAGE
    b = a[:start] + hashlib.shake_256(b'Ergo replacement page v1').digest(PAGE) + a[start + PAGE:]
    approved, replacement = table(a), table(b)
    if hashlib.sha256(approved).hexdigest() != 'be12e0c9c93fde0ade909c4edba14f395b2b80364ca37bc793a24986b7d2d25b':
        raise ValueError('approved root table changed')
    if hashlib.sha256(replacement).hexdigest() != '6d5faa1dad64a5e358191d8bfb506edbd8f687ff0ef90173a5569fae181539dd':
        raise ValueError('replacement root table changed')
    if [i for i in range(PAGES) if approved[i*32:i*32+32] != replacement[i*32:i*32+32]] != [3]:
        raise ValueError('unexpected slice differences')
    model, layout = hashlib.sha256(a).digest(), hashlib.sha256(LAYOUT).digest()
    print('Synthetic model', model.hex(), 'layout', layout.hex(), flush=True)

    sources = [DIE / 'copied/hardened' / name for name in (
        'qwen_aes256_math.sv', 'qwen_gcm_math.sv', 'qwen_zeroize.sv', 'qwen_sha256_pipeline.sv')]
    sources += [DIE / 'rtl/ergo_page_open.sv', DIE / 'rtl/ergo_lane_mac.sv',
                HERE / 'rtl/ergo_stream_lane_open.sv', HERE / 'rtl/ergo_page_audit.sv',
                HERE / 'page_check_top.sv', HERE / 'driver.cpp']
    cflags, libs = [shlex.split(subprocess.check_output(
        ['pkg-config', flag, 'libcrypto'], text=True)) for flag in ('--cflags', '--libs')]
    with tempfile.TemporaryDirectory(prefix='ergo-page-') as tmp:
        work = Path(tmp)
        for source in sources:
            shutil.copyfile(source, work / source.name)
        build = subprocess.run([
            'verilator', '--cc', '--exe', '--build', '-j', '1', '-O1',
            # For this power-of-two depth every sweep address is in range.
            # The existing BF16 MAC also widens two signed comparisons.
            '--top-module', 'page_check_top', '-Wno-CMPCONST', '-Wno-WIDTHEXPAND',
            "-GMODEL=256'h" + model.hex(), "-GLAYOUT=256'h" + layout.hex(),
            *[p.name for p in sources],
            '-CFLAGS', ' '.join(['-std=c++17', *cflags]), '-LDFLAGS', ' '.join(libs)],
            cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if build.returncode:
            print(build.stdout, file=sys.stderr)
            build.check_returncode()

        for label, image, expected, outcome in [
                ('A / A roots', a, approved, 'accept'),
                ('B / A roots', b, approved, 'reject'),
                ('B / B roots', b, replacement, 'accept')]:
            print(label, flush=True)
            # Independent public fixture keys for A and B. Both B cases seal
            # exactly the same bytes under the same identity and test key.
            key = hashlib.sha256(b'Ergo public test key v1' + image).digest()
            (work / 'fixture.bin').write_bytes(model + layout + key + expected + image)
            subprocess.run(['./obj_dir/Vpage_check_top', outcome], cwd=work, check=True)


if __name__ == '__main__':
    run()
