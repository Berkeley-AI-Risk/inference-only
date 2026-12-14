"""Regenerate selected expected rows from the seed, outside the encryptor."""
import hashlib
import json
from pathlib import Path
import struct
import sys

import numpy as np


def check_files(folder):
    expected = json.loads(Path(__file__).with_name("sha256.json").read_text())
    if expected != json.loads((folder/"sha256.json").read_text()):
        raise ValueError("generated manifest differs from expected")
    for name, sha in expected.items():
        h = hashlib.sha256()
        with (folder/name).open("rb") as f:
            for chunk in iter(lambda: f.read(1 << 20), b""):
                h.update(chunk)
        if h.hexdigest() != sha:
            raise ValueError(f"digest mismatch {name}")


def main():
    folder, keys = map(Path, sys.argv[1:])
    check_files(folder)
    stdout = sys.stdout.buffer
    stdout.write(bytes.fromhex(keys.read_text().splitlines()[5]))
    rng = np.random.default_rng(533)
    for layer in range(36):
        for rank in range(4):
            for kind in range(2):
                z = rng.standard_normal((2,4096,128), dtype=np.float32)
                for head in range(2):
                    for pos in (0, 1, 2301, 4094):
                        # Independent BF16 nearest-even rounding of probe words.
                        w = z[head, pos].view(np.uint32)
                        hi, lo = w >> 16, w & 65535
                        carry = (lo > 32768) | ((lo == 32768) & ((hi & 1) != 0))
                        stdout.write(struct.pack("<IIII", layer, rank, 2*kind+head, pos))
                        stdout.write((hi+carry).astype("<u2").tobytes())


if __name__ == "__main__":
    main()
