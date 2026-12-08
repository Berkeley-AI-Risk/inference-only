#!/usr/bin/env python3
"""
Verify bit-for-bit equality between:
  1. The 169 Gowin pROM INIT_RAM tables in Stories260k/Generated/RomData.lean
     (imported directly from pinned stories260k.vg, SHA-256 9a050a27...), and
  2. The logical trained ROM tables in evidence/stories260k-fit14/sources/rom-inputs.lisp
     (260,032 signed 10-bit weights, 1,024 signed 16-bit rotary entries, 4,097 exp entries).
"""

import argparse
import re
import sys
from pathlib import Path

LEAN_ROOT = Path(__file__).resolve().parent.parent
ROM_LEAN = LEAN_ROOT / "Stories260k/Generated/RomData.lean"


def load_lean_roms():
    text = ROM_LEAN.read_text()
    roms = {}
    cur = None
    for line in text.splitlines():
        m = re.match(r"def rom_(\d+)\s*:", line)
        if m:
            cur = int(m.group(1))
            roms[cur] = []
        elif cur is not None:
            hx = re.search(r"0x([0-9a-fA-F]+)", line)
            if hx:
                roms[cur].append(int(hx.group(1), 16))
    assert len(roms) == 169, f"Expected 169 ROMs, got {len(roms)}"
    for i in range(169):
        assert len(roms[i]) == 64, f"ROM {i} has {len(roms[i])} rows"
    return roms


def sxt(val: int, bits: int) -> int:
    sign = 1 << (bits - 1)
    return (val ^ sign) - sign


def decode_lean_words(roms):
    # 1. Rotary (rom_0): 64 rows x 16 words x 16-bit signed
    rotary = []
    for row in roms[0]:
        for k in range(16):
            rotary.append(sxt((row >> (16 * k)) & 0xFFFF, 16))

    # 2. Weights (rom_1..rom_160): 16 banks x 10 bit-planes x 64 rows x 256 words
    weights = []
    for bank in range(16):
        planes = [roms[1 + bank * 10 + b] for b in range(10)]
        for r in range(64):
            row_planes = [planes[b][r] for b in range(10)]
            for k in range(256):
                raw = 0
                for b in range(10):
                    if (row_planes[b] >> k) & 1:
                        raw |= 1 << b
                weights.append(sxt(raw, 10))

    # 3. Exp (rom_161..rom_168): 8 4-bit planes x 64 rows x 64 words + endpoint 121
    exp = []
    planes = [roms[161 + p] for p in range(8)]
    for r in range(64):
        row_planes = [planes[p][r] for p in range(8)]
        for k in range(64):
            raw = 0
            for p in range(8):
                nib = (row_planes[p] >> (4 * k)) & 0xF
                raw |= nib << (4 * p)
            exp.append(raw)
    exp.append(121)
    return weights, rotary, exp


def parse_lisp_trained_rom(rom_lisp: Path):
    text = rom_lisp.read_text()
    start = text.index("(defconst *s14-trained-rom* '(")
    end = text.index("\n))", start) + 3
    body = text[start:end]

    # Extract each (:key . (...)) section in order
    order = ["emb", "an", "wq", "wk", "wv", "wo", "fn", "w1", "w2", "w3", "final", "cos", "sin", "exp"]
    sections = {}
    for idx, key in enumerate(order):
        marker = f"(:{key} ."
        pos = body.index(marker) + len(marker)
        if idx + 1 < len(order):
            nxt = body.index(f"(:{order[idx + 1]} .", pos)
            chunk = body[pos:nxt]
        else:
            chunk = body[pos:]
        nums = [int(x) for x in re.findall(r"-?\d+", chunk)]
        sections[key] = nums
    return sections


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rom-lisp", type=Path, required=True,
                    help="Path to pinned evidence/stories260k-fit14/sources/rom-inputs.lisp")
    args = ap.parse_args()

    roms = load_lean_roms()
    weights, rotary, exp = decode_lean_words(roms)
    sections = parse_lisp_trained_rom(args.rom_lisp)

    layout = ["emb", "an", "wq", "wk", "wv", "wo", "fn", "w1", "w2", "w3", "final"]
    expected_weights = []
    for k in layout:
        expected_weights.extend(sections[k])
    expected_rotary = sections["cos"] + sections["sin"]
    expected_exp = sections["exp"]

    assert len(expected_weights) == 260032, len(expected_weights)
    assert len(expected_rotary) == 1024, len(expected_rotary)
    assert len(expected_exp) == 4097, len(expected_exp)

    # Check exact equality
    assert weights[:260032] == expected_weights, "Weight ROM mismatch!"
    assert rotary == expected_rotary, "Rotary ROM mismatch!"
    assert exp == expected_exp, "Exp ROM mismatch!"

    print("ROM BINDING CHECK PASSED:")
    print(f"  - Weights: {len(expected_weights):,} / {len(expected_weights):,} signed 10-bit words match bit-for-bit")
    print(f"  - Rotary : {len(expected_rotary):,} / {len(expected_rotary):,} signed 16-bit words match bit-for-bit")
    print(f"  - Exp LUT: {len(expected_exp):,} / {len(expected_exp):,} unsigned 32-bit words (+ endpoint 121) match bit-for-bit")
    print(f"  - Weight padding tail (260032..262143): {len(set(weights[260032:]))} distinct values ({set(weights[260032:])})")


if __name__ == "__main__":
    main()
