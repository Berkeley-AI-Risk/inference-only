"""Create and read back the simulator's immutable image, using only public test data."""
from hashlib import sha256
import json
from pathlib import Path
from shutil import copyfile
import sys

from cryptography.hazmat.primitives.ciphers.aead import AESGCM

from roots import HERE, RTL, digest, provision
from seal import HDL, reseal


def test_key(rank):
    return sha256(f'653 simulation only rank {rank}'.encode()).digest()


class Simulation:
    """Write once, then replay the entire sealing pass against the staged bytes."""

    def __init__(self, out, expected=None):
        self.out = out
        self.expected = expected
        self.streams = []
        self.counts = [0] * 4

    def begin(self, *identity):
        if self.expected is not None:
            fields = ('rtl', 'roots', 'model', 'layout')
            if identity != tuple(self.expected[field] for field in fields):
                raise ValueError('installation identity')
        self.slots = [AESGCM(test_key(i)) for i in range(4)]
        mode = 'xb' if self.expected is None else 'rb'
        for i in range(4):
            self.streams.append((self.out / f'rank{i}.bin').open(mode))
        return bytes.fromhex('f10fe894cf104155a008163e7118912a'), range(4)

    def seal(self, rank, iv, raw, aad):
        self.counts[rank] += 1
        return self.slots[rank].encrypt(iv, raw, aad)

    def verify(self, rank, iv, record, aad, raw):
        return self.slots[rank].decrypt(iv, record, aad) == raw

    def write(self, rank, chunk):
        stream = self.streams[rank]
        if self.expected is None:
            stream.write(chunk)
        elif stream.read(len(chunk)) != chunk:
            raise ValueError('simulator bytes')

    def abort(self):
        for stream in self.streams:
            stream.close()

    def finish(self, manifest):
        if self.counts != [537920] * 4:
            raise ValueError('incomplete page set')
        if self.expected is not None:
            if manifest != self.expected or any(f.read(1) for f in self.streams):
                raise ValueError('installation readback')
        self.abort()
        for name, pin in manifest['shards'].items():
            if digest(self.out / name) != pin:
                raise ValueError('readback ' + name)


def install(image, scratch):
    if not scratch.is_absolute() or not scratch.is_dir() or any(scratch.iterdir()):
        raise ValueError('use an empty absolute scratch directory')
    if HERE.parents[4] in scratch.resolve().parents:
        raise ValueError('keep model data outside this checkout')
    rom, out = scratch / 'rom', scratch / 'image'
    provision(image, rom)
    out.mkdir(mode=0o700)
    result = reseal(RTL, image, rom, Simulation(out))
    for name in result['tables']:
        copyfile(image / name, out / name)
    for bank in rom.glob('*.hex'):
        (out / bank.name).symlink_to(Path('..') / 'rom' / bank.name)
    copyfile(RTL / 'softmax-exp2.hex', out / 'softmax-exp2.hex')
    manifest = out / 'install.json'
    manifest.write_text(json.dumps(result, indent=2) + '\n')
    pin = json.loads((HERE / 'pins.json').read_text())['image/install.json']
    if digest(manifest) != pin or result['rtl'] != HDL:
        raise ValueError('installation manifest')
    print('installation manifest', pin, flush=True)
    reseal(RTL, image, rom, Simulation(out, json.loads(manifest.read_text())))
    print('PASS all 2,151,680 pages authenticated and matched on readback')


if __name__ == '__main__':
    install(*map(Path, sys.argv[1:]))
