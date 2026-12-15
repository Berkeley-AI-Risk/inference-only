"""Generate the reference's synthetic history twice, with distinct traffic keys.

Reproduce the pinned baseline ciphertext to check every previous K/V byte.
Construct the checkpoint from the generated rows, never from the response bus.
"""
from contextlib import ExitStack
from hashlib import sha256, sha3_256
import json
from pathlib import Path
import sys
import numpy as np

from roots import CARD, digest

oracle = CARD / 'oracle'
sys.path.insert(0,str(oracle))
import history

session = 0x88660001


class Historical:
    def __init__(self):
        self.size = 0
        self.digest = sha256()

    def tell(self):
        return self.size

    def write(self, data):
        self.digest.update(data)
        self.size += len(data)


def checkpoint(image, scratch):
    seed = np.random.default_rng(533)
    baseline = [Historical() for _ in range(4)]
    old = history.History(bytes.fromhex((image/'keys.hex').read_text().split()[5]), baseline)
    derived = (scratch/'synthetic.bin').read_bytes()
    if len(derived) != 128:
        raise ValueError('fixture keys')
    if digest(oracle / 'sha256.json') != 'b14c3bfb9bae3942eef7f72cd72d86103b3be8935e2e2e728061206e81c69c1d':
        raise ValueError('changed reference history pins')
    pins = json.loads((oracle/'sha256.json').read_text())
    out = scratch/'ref'
    out.mkdir(mode=0o700)
    with ExitStack() as stack:
        def streams(name):
            return [stack.enter_context((out/f'{name}{r}.bin').open('xb')) for r in range(4)]
        frames, commits = streams('history'), streams('commit')
        new = [history.History(derived[32*r:32*r+32], frames) for r in range(4)]
        for layer in range(36):
            for rank in range(4):
                table = [bytes(32) for _ in range(256)]
                for kind in range(2):
                    w = seed.standard_normal((2,4096,128), dtype=np.float32).view(np.uint32)
                    hi, lo = w >> 16, w & 65535
                    rounded = (hi+(lo>32768)+((lo==32768) & ((hi&1)!=0))).astype('<u2')
                    for head, rows in enumerate(rounded):
                        stream = 2*kind+head
                        history.LONG_SESSION = 65537
                        old.write(layer, rank, stream, rows)
                        history.LONG_SESSION = session
                        new[rank].write(layer, rank, stream, rows)
                        for pos, row in enumerate(rows[:-1]):
                            addr = 4*(pos%64)+stream
                            desc = ((0x357<<54) | (session<<22) | (rank<<20) |
                                    (layer<<14) | (pos<<2) | stream)
                            msg = desc.to_bytes(8,'little')+row.tobytes()+table[addr]
                            table[addr] = sha3_256(msg).digest()
                commits[rank].write(b''.join(table))
            print('checkpoint layer', layer, flush=True)
        for rank, f in enumerate(baseline):
            if f.digest.hexdigest() != pins[f'history{rank}.bin']:
                raise ValueError('seeded prefix changed')
    print('PASS all four original ciphertext hashes, records',old.count)


if __name__ == '__main__':
    checkpoint(*map(Path, sys.argv[1:]))
