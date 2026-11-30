"""Recompute the fixed Qwen deployment from the enrolled model bytes and every authenticated page."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import struct

from make_fixtures import MODEL, LAYOUT, PAGE_ROOTS, GROUP

TAG = bytes.fromhex("ba16880c7270f2e98e093701931864d0eeda588ce2be0d7f698d4a2d77d82f3f")
PAGES = 134705
PAGE = 65536
BLOCK = 1024
HERE = Path(__file__).resolve().parent
MODEL_DIR = Path("inputs/card-layout")
METADATA = Path("inputs/card-layout/metadata-padded.bin")


def checked_root_block(metadata, index, expected):
    start = index * BLOCK
    count = min(BLOCK, PAGES - start)
    with metadata.open("rb") as mf:
        mf.seek(index * PAGE)
        roots = mf.read(BLOCK * 32)
    header = b"AWIC-ROOTS-v1".ljust(16, b"\0") + TAG + struct.pack(">QII", index, count, BLOCK)
    if hashlib.sha256(header + roots).digest() != expected:
        raise ValueError(f"Root table block {index}")
    return roots


def page_root(number, raw):
    if len(raw) != PAGE:
        raise ValueError("Short model image")
    leaves = bytearray()
    for leaf in range(16):
        prefix = b"\x00" + TAG + struct.pack("<Q", 16 * number + leaf)
        leaves.extend(hashlib.sha256(prefix + raw[4096*leaf:4096*(leaf+1)]).digest())
    return hashlib.sha256(b"\x01" + TAG + struct.pack("<Q", number) + leaves).digest()


def check_block(job):
    model, metadata, index, expected = job
    start = index * BLOCK
    count = min(BLOCK, PAGES - start)
    roots = checked_root_block(metadata, index, expected)
    with model.open("rb") as f:
        f.seek(start * PAGE)
        for number in range(start, start + count):
            raw = f.read(PAGE)
            offset = 32 * (number-start)
            if page_root(number, raw) != roots[offset:offset+32]:
                raise ValueError(f"Page {number} differs from the verified root block")
    return count


def run(root, exported, jobs):
    model = root / MODEL_DIR / "model.bin"
    layout = root / MODEL_DIR / "layout.json"
    metadata = root / METADATA
    rom = exported / "root-block-digests.hex"
    paths = (model, metadata, layout, rom)
    def stamps():
        return [(info.st_ino, info.st_size, info.st_mtime_ns) for info in (p.stat() for p in paths)]
    before = stamps()
    if model.stat().st_size != PAGES * PAGE:
        raise ValueError("Model length")
    with model.open("rb") as f:
        digest = hashlib.sha256()
        while chunk := f.read(4 << 20):
            digest.update(chunk)
    identity = digest.digest()
    layout_digest = hashlib.sha256(layout.read_bytes()).digest()
    roots = rom.read_bytes()
    roots_digest = hashlib.sha256(roots).digest()
    deployment = hashlib.sha256(b"NDIE-LAB-1/Qwen3-8B-W8/greedy/8x64/ranks:" +
                                bytes(range(8)) + identity + layout_digest + roots_digest).digest()
    if (identity, layout_digest, roots_digest, deployment) != (MODEL, LAYOUT, PAGE_ROOTS, GROUP):
        raise ValueError("Unexpected fixed deployment")
    for filename, symbol, value in (("qwen_field_authority.sv", "MODEL", identity),
                                    ("qwen_field_authority.sv", "DEPLOYMENT", deployment),
                                    ("raw_bank.sv", "MODEL_TAG", TAG)):
        source = (exported / filename).read_text()
        found = re.findall(r"localparam\s+logic\s*\[255:0\]\s*" + symbol +
                           r"\s*=\s*256'h([a-fA-F0-9]{64})\s*;", source)
        if found != [value.hex()]:
            raise ValueError(f"Elaboration input {filename} has a different {symbol}")
    roots = [bytes.fromhex(line) for line in roots.decode().splitlines()]
    if len(roots) != (PAGES+BLOCK-1)//BLOCK or metadata.stat().st_size != len(roots)*PAGE:
        raise ValueError("Metadata geometry")
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        counts = list(pool.map(check_block, [(model, metadata, i, r) for i,r in enumerate(roots)]))
    if sum(counts) != PAGES or before != stamps():
        raise ValueError("Input changed during validation")
    return dict(model_sha256=identity.hex(), deployment_sha256=deployment.hex(),
                layout_sha256=layout_digest.hex(), root_rom_sha256=roots_digest.hex(),
                model_tag=TAG.hex(), image_bytes=model.stat().st_size, page_bytes=PAGE,
                leaves_checked=PAGES*16, pages_checked=sum(counts), root_blocks_checked=len(roots))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("exported", type=Path)
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    print(json.dumps(run(args.root, args.exported, args.jobs), indent=2))
