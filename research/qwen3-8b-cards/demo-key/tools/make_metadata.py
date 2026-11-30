#!/usr/bin/env python3
"""Derive the padded page-root table and the root-block ROM from the public card image.

The sealing tool needs two inputs besides model.bin and layout.json:
  metadata-padded.bin      132 blocks of 64 KiB: 1,024 page roots of 32 bytes each, then zeros
  root-block-digests.hex   one SHA-256 per block over its header and its 1,024 root slots
Both follow from model.bin alone, with page_root() and the block header of
integrated/treaty/check_model_binding.py (used here unchanged). The expected hashes
are those of the files used by the lab fixture and compiled into the die's root ROM.

usage: make_metadata.py MODEL_BIN OUT_DIR [--jobs J]
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import hashlib
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "integrated/treaty"))
from check_model_binding import BLOCK, PAGE, PAGES, TAG, page_root  # noqa: E402

METADATA_SHA256 = "7d415237a4201bf518faa59860d8780c3cb07b0f71ce94c822f9cbff886a0bae"
ROM_SHA256 = "cd60b9ed6a56c9f61beddcb14c13c362382a7eb6c706724f262280983197635f"
BLOCKS = (PAGES + BLOCK - 1) // BLOCK


def block(job):
    model, index = job
    first = index * BLOCK
    count = min(BLOCK, PAGES - first)
    out = bytearray(PAGE)
    with model.open("rb") as f:
        f.seek(first * PAGE)
        for i in range(count):
            out[32 * i:32 * i + 32] = page_root(first + i, f.read(PAGE))
    header = b"AWIC-ROOTS-v1".ljust(16, b"\0") + TAG + struct.pack(">QII", index, count, BLOCK)
    return bytes(out), hashlib.sha256(header + bytes(out[:BLOCK * 32])).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("model", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--jobs", type=int, default=4)
    a = p.parse_args()
    if a.model.stat().st_size != PAGES * PAGE:
        raise SystemExit("model.bin size")
    a.out.mkdir(parents=True, exist_ok=True)
    with ProcessPoolExecutor(max_workers=a.jobs) as pool:
        results = list(pool.map(block, [(a.model, i) for i in range(BLOCKS)]))
    table = b"".join(r[0] for r in results)
    rom = "".join(r[1] + "\n" for r in results).encode()
    with (a.out / "metadata-padded.bin").open("xb") as f:
        f.write(table)
    with (a.out / "root-block-digests.hex").open("xb") as f:
        f.write(rom)
    got_meta, got_rom = hashlib.sha256(table).hexdigest(), hashlib.sha256(rom).hexdigest()
    print(f"{got_meta}  metadata-padded.bin")
    print(f"{got_rom}  root-block-digests.hex")
    if got_meta != METADATA_SHA256 or got_rom != ROM_SHA256:
        raise SystemExit("derived tables differ from the expected hashes")


if __name__ == "__main__":
    main()
