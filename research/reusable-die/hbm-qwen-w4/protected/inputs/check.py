"""Revalidate the exact simulator inputs without access to the original model."""
import json
from pathlib import Path
import sys

from roots import HERE, RTL, ROM_MANIFEST, files, digest
from seal import HDL


def check(scratch):
    image, rom = scratch / 'image', scratch / 'rom'
    refs = {f'{prefix}{r}.bin' for prefix in ('history', 'commit') for r in range(4)}
    pins = json.loads((HERE / 'pins.json').read_text())
    if set(pins) != {'short.bin', 'long.bin', 'synthetic.bin', 'image/install.json'} | {
            'ref/' + name for name in refs}:
        raise ValueError('incomplete input pins')
    if {p.name for p in (scratch / 'ref').iterdir()} != refs:
        raise ValueError('unexpected checkpoint files')
    for name, pin in pins.items():
        if digest(scratch / name) != pin:
            raise ValueError('changed input ' + name)

    manifest = json.loads((image / 'install.json').read_text())
    if manifest['rtl'] != HDL or manifest['roots'] != ROM_MANIFEST:
        raise ValueError('installation binding')
    files(RTL, 'sources.sha256', HDL)
    banks = files(rom, 'roots.sha256', ROM_MANIFEST)
    expected = {f'w{r}_{i}.hex' for r in range(4) for i in range(128)}
    if banks != expected | {f'e{r}.hex' for r in range(4)}:
        raise ValueError('incomplete banks')
    for name in banks:
        if not (image / name).samefile(rom / name):
            raise ValueError('bank binding ' + name)

    contents = {**manifest['tables'], **manifest['shards']}
    contents['softmax-exp2.hex'] = digest(RTL / 'softmax-exp2.hex')
    if {p.name for p in image.iterdir()} != banks | set(contents) | {'install.json'}:
        raise ValueError('unexpected image files')
    for name, pin in contents.items():
        if digest(image / name) != pin:
            raise ValueError('changed table or shard ' + name)
    print('PASS RTL, sealed image, 516 banks, grants, history and commitments')


if __name__ == '__main__':
    check(Path(sys.argv[1]))
