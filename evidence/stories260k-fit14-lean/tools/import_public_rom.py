#!/usr/bin/env python3
"""
Generate Stories260k/Spec/PublicRom.lean directly from the independently pinned
public trained ROM specification:
  evidence/stories260k-fit14/sources/rom-inputs.lisp (*s14-trained-rom*)

Fail-closed: verifies the exact SHA-256 of rom-inputs.lisp, parses the full
nested S-expression of *s14-trained-rom*, checks exact 3D tensor dimensions
and integer ranges for all 14 tensors, and emits a completely independent
logical ROM definition `publicRomFn : RomFn` (no bit-plane packing from Gowin pROMs).
"""

import argparse
import hashlib
import re
from pathlib import Path

EXPECTED_SHA256 = "a025099f5f72e9c917c0b00e8275ea78a091ae4fa0481f0de31ebe4e74d887e2"

EXPECTED_SHAPES = [
    ("emb",   1, 512, 64,   "w12"),
    ("an",    5, 1,   64,   "w12"),
    ("wq",    5, 64,  64,   "w12"),
    ("wk",    5, 32,  64,   "w12"),
    ("wv",    5, 32,  64,   "w12"),
    ("wo",    5, 64,  64,   "w12"),
    ("fn",    5, 1,   64,   "w12"),
    ("w1",    5, 172, 64,   "w12"),
    ("w2",    5, 64,  172,  "w12"),
    ("w3",    5, 172, 64,   "w12"),
    ("final", 1, 1,   64,   "w12"),
    ("cos",   1, 128, 4,    "s16"),
    ("sin",   1, 128, 4,    "s16"),
    ("exp",   1, 1,   4097, "u32"),
]


def parse_trained_rom(text: str):
    marker = "(defconst *s14-trained-rom* '"
    start = text.index(marker) + len(marker)
    end = text.index("\n))", start) + 2
    body = text[start:end]
    tokens = re.findall(r"\(|\)|:[a-z0-9]+|\.|[-]?\d+", body)
    idx = 0

    def parse():
        nonlocal idx
        tok = tokens[idx]
        idx += 1
        if tok == "(":
            lst = []
            while tokens[idx] != ")":
                if tokens[idx] == ".":
                    idx += 1
                    cdr = parse()
                    assert tokens[idx] == ")", f"Expected ')' after dotted pair, got {tokens[idx]}"
                    idx += 1
                    assert len(lst) == 1, f"Expected singleton car before '.', got {len(lst)}"
                    return (lst[0], cdr)
                lst.append(parse())
            idx += 1
            return lst
        elif tok.startswith(":"):
            return tok
        else:
            return int(tok)

    alist = parse()
    assert idx == len(tokens), f"Trailing tokens: {idx} != {len(tokens)}"
    return alist


def pack_words(words, bits_per_word, words_per_chunk):
    assert len(words) % words_per_chunk == 0, (len(words), words_per_chunk)
    mask = (1 << bits_per_word) - 1
    chunks = []
    for i in range(0, len(words), words_per_chunk):
        acc = 0
        for k in range(words_per_chunk):
            acc |= (words[i + k] & mask) << (bits_per_word * k)
        chunks.append(acc)
    return chunks


def emit_nat_array(name: str, chunks, hex_digits: int) -> str:
    lines = [f"def {name} : Array Nat := #["]
    for i, val in enumerate(chunks):
        comma = "," if i + 1 < len(chunks) else ""
        lines.append(f"  0x{val:0{hex_digits}x}{comma}")
    lines.append("]")
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rom-lisp", type=Path, required=True,
                    help="Path to pinned evidence/stories260k-fit14/sources/rom-inputs.lisp")
    ap.add_argument("--out", type=Path,
                    default=Path(__file__).resolve().parent.parent / "Stories260k/Spec/PublicRom.lean")
    args = ap.parse_args()

    raw = args.rom_lisp.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    assert digest == EXPECTED_SHA256, f"rom-inputs.lisp SHA-256 mismatch: {digest} != {EXPECTED_SHA256}"

    alist = parse_trained_rom(raw.decode("utf-8"))
    assert len(alist) == len(EXPECTED_SHAPES), f"Expected {len(EXPECTED_SHAPES)} tensors, got {len(alist)}"

    sections = []
    exp_endpoint = None
    total_words = 0

    for (raw_key, tensor), (name, exp_l, exp_r, exp_c, kind) in zip(alist, EXPECTED_SHAPES):
        assert raw_key == f":{name}", f"Expected :{name}, got {raw_key}"
        assert len(tensor) == exp_l, f"{name}: layers {len(tensor)} != {exp_l}"
        flat = []
        for layer in tensor:
            assert len(layer) == exp_r, f"{name}: rows {len(layer)} != {exp_r}"
            for row in layer:
                assert len(row) == exp_c, f"{name}: cols {len(row)} != {exp_c}"
                for w in row:
                    if kind == "w12":
                        assert -512 <= w <= 511, f"{name}: weight {w} out of 10-bit signed range"
                    elif kind == "s16":
                        assert -32768 <= w <= 32767, f"{name}: rotary {w} out of 16-bit signed range"
                    elif kind == "u32":
                        assert 0 <= w < (1 << 32), f"{name}: exp {w} out of 32-bit unsigned range"
                    flat.append(w)
        total_words += len(flat)
        lean_name = f"public{name.capitalize()}Data"
        if kind == "w12":
            chunks = pack_words(flat, 12, 32)
            sections.append(emit_nat_array(lean_name, chunks, 96))
        elif kind == "s16":
            chunks = pack_words(flat, 16, 16)
            sections.append(emit_nat_array(lean_name, chunks, 64))
        elif kind == "u32":
            exp_endpoint = flat[4096]
            chunks = pack_words(flat[:4096], 32, 8)
            sections.append(emit_nat_array(lean_name, chunks, 64))

    assert total_words == 265153, f"Expected 265153 total words, got {total_words}"
    assert exp_endpoint == 121, f"Expected exp[4096] == 121, got {exp_endpoint}"

    header = f'''/-
  AUTO-GENERATED by tools/import_public_rom.py directly from the independently pinned
  public trained ROM specification:
    evidence/stories260k-fit14/sources/rom-inputs.lisp (*s14-trained-rom*)
  SHA-256: {EXPECTED_SHA256}

  Contains all 265,153 logical trained parameters across the 14 model tensors
  (:emb, :an, :wq, :wk, :wv, :wo, :fn, :w1, :w2, :w3, :final, :cos, :sin, :exp),
  stored directly in row-major logical tensor order — completely independent of
  Gowin pROM bit-plane packing in Stories260k/Generated/RomData.lean.
-/

import Stories260k.Spec.Program

namespace Stories260k.Spec

def publicRomInputsSha256 : String :=
  "{EXPECTED_SHA256}"

private def unpackSigned12 (arr : Array Nat) (idx : Nat) : Int :=
  let chunk := arr.getD (idx / 32) 0
  let raw := (chunk >>> (12 * (idx % 32))) &&& 0xFFF
  if raw &&& 0x800 != 0 then Int.ofNat raw - 4096 else Int.ofNat raw

private def unpackSigned16 (arr : Array Nat) (idx : Nat) : Int :=
  let chunk := arr.getD (idx / 16) 0
  let raw := (chunk >>> (16 * (idx % 16))) &&& 0xFFFF
  if raw &&& 0x8000 != 0 then Int.ofNat raw - 65536 else Int.ofNat raw

private def unpackUnsigned32 (arr : Array Nat) (idx : Nat) : Int :=
  let chunk := arr.getD (idx / 8) 0
  Int.ofNat ((chunk >>> (32 * (idx % 8))) &&& 0xFFFFFFFF)

def publicExpEndpoint : Int := {exp_endpoint}
'''

    footer = '''
/-- Exact logical bounds for every tensor in `*s14-trained-rom*` (`rom-inputs.lisp`). -/
def ValidRomCoord : RomKind → Nat → Nat → Nat → Prop
  | .emb,   ell, r, c => ell = 0 ∧ r < 512 ∧ c < 64
  | .an,    ell, r, c => ell < 5 ∧ r = 0 ∧ c < 64
  | .wq,    ell, r, c => ell < 5 ∧ r < 64 ∧ c < 64
  | .wk,    ell, r, c => ell < 5 ∧ r < 32 ∧ c < 64
  | .wv,    ell, r, c => ell < 5 ∧ r < 32 ∧ c < 64
  | .wo,    ell, r, c => ell < 5 ∧ r < 64 ∧ c < 64
  | .fn,    ell, r, c => ell < 5 ∧ r = 0 ∧ c < 64
  | .w1,    ell, r, c => ell < 5 ∧ r < 172 ∧ c < 64
  | .w2,    ell, r, c => ell < 5 ∧ r < 64 ∧ c < 172
  | .w3,    ell, r, c => ell < 5 ∧ r < 172 ∧ c < 64
  | .final, ell, r, c => ell = 0 ∧ r = 0 ∧ c < 64
  | .cos,   ell, r, c => ell = 0 ∧ r < 128 ∧ c < 4
  | .sin,   ell, r, c => ell = 0 ∧ r < 128 ∧ c < 4
  | .exp,   ell, r, c => ell = 0 ∧ r = 0 ∧ c ≤ 4096

/-- **Public Trained ROM (`stories260k-fixed-rom` / `*s14-trained-rom*` Counterpart)**:
    Independently pinned directly from `rom-inputs.lisp` (265,153 words across 14
    logical tensors), returning `0` outside tensor bounds (matching ACL2 `(ifix (nth ...))`). -/
def publicRomFn : RomFn := fun kind ell row col =>
  match kind with
  | .emb   => if ell == 0 && row < 512 && col < 64  then unpackSigned12 publicEmbData (row * 64 + col) else 0
  | .an    => if ell < 5  && row == 0  && col < 64  then unpackSigned12 publicAnData (ell * 64 + col) else 0
  | .wq    => if ell < 5  && row < 64  && col < 64  then unpackSigned12 publicWqData ((ell * 64 + row) * 64 + col) else 0
  | .wk    => if ell < 5  && row < 32  && col < 64  then unpackSigned12 publicWkData ((ell * 32 + row) * 64 + col) else 0
  | .wv    => if ell < 5  && row < 32  && col < 64  then unpackSigned12 publicWvData ((ell * 32 + row) * 64 + col) else 0
  | .wo    => if ell < 5  && row < 64  && col < 64  then unpackSigned12 publicWoData ((ell * 64 + row) * 64 + col) else 0
  | .fn    => if ell < 5  && row == 0  && col < 64  then unpackSigned12 publicFnData (ell * 64 + col) else 0
  | .w1    => if ell < 5  && row < 172 && col < 64  then unpackSigned12 publicW1Data ((ell * 172 + row) * 64 + col) else 0
  | .w2    => if ell < 5  && row < 64  && col < 172 then unpackSigned12 publicW2Data ((ell * 64 + row) * 172 + col) else 0
  | .w3    => if ell < 5  && row < 172 && col < 64  then unpackSigned12 publicW3Data ((ell * 172 + row) * 64 + col) else 0
  | .final => if ell == 0 && row == 0  && col < 64  then unpackSigned12 publicFinalData col else 0
  | .cos   => if ell == 0 && row < 128 && col < 4   then unpackSigned16 publicCosData (row * 4 + col) else 0
  | .sin   => if ell == 0 && row < 128 && col < 4   then unpackSigned16 publicSinData (row * 4 + col) else 0
  | .exp   => if ell == 0 && row == 0  && col < 4096 then unpackUnsigned32 publicExpData col
              else if ell == 0 && row == 0 && col == 4096 then publicExpEndpoint
              else 0

end Stories260k.Spec
'''

    out_text = header + "\n\n".join(sections) + "\n" + footer
    args.out.write_text(out_text)
    print(f"Wrote {args.out} ({len(out_text):,} bytes, {total_words:,} words across 14 tensors)")


if __name__ == "__main__":
    main()
