#!/usr/bin/env python3
"""Fixed-point model of the RoPE angle unit and the rotation ( revision 2,  revision 3).

Revision 3 ( revision 3, parent's comments of 2026-12-05 19:25Z and 19:45Z; the design team):
the unit follows the RELEASED code (HF transformers modeling_ergo.py, as read and checked with torch in
analysis/trillion-scale/e2d/attn_released.py, rule "released"), not E2b's rule:
  inv32[j]   the 64 FLOAT32 inverse frequencies torch computes (INV32 below, copied from
             attn_released.py: numpy's float32 power differs from torch's in one of them)
  ang        = float64(pos) * float64(inv32[j])        exact in float64 (20 x 24 bits)
  cos, sin   = float32(np.cos(ang)), float32(np.sin(ang))            FLOAT32, not rounded to BF16
  rotation   y = bf16(float32(n * cos) + float32(r * sin)), r[2k] = -n[2k+1], r[2k+1] = n[2k]:
             float32 products, float32 sum, ONE rounding to BF16 (ties to even)
The die computes the 64 pairs per position with no table of positions:
  1. ang exactly: pos (20 bits) times inv32[j]'s significand; the ROM holds float64(inv32[j]) as a
     53-bit significand and an exponent (the low 29 bits are zero), and the unit keeps revision 2's
     float64 rounding of the product, which never rounds here.
  2. phase = frac(ang / 2pi) in 64 fraction bits: ang's significand times round(2^100 / 2pi)
     (101 bits), shifted, truncated.
  3. Quadrant from the top 2 phase bits; CORDIC in turns (no multiplier) over the remaining
     quarter turn: N iterations on W-fraction-bit x, y (truncating arithmetic shifts), angle
     table T[i] = round(2^64 atan(2^-i) / 2pi), x0 = round(2^W K), K = prod cos(atan 2^-i).
  4. Round the fixed-point value once to float32 (ties to even). pos = 0 gives (1, 0) exactly (phase 0
     is special-cased); a zero is +0.
The model DEFINES the unit (rtl/ergo_rope.sv's ergo_rope_angle computes rope_pairs32 bit for bit;
rtl/ergo_qk_prep.sv's rotation is rotate()). Its distance from the released rule is what the check
below and golden/rope_vectors.py count: a float32 cos or sin differs from numpy's only where the
64-fraction-bit result and numpy's doubly rounded one fall on different sides of a float32 boundary.

For golden/die_model.py:
    c32, s32 = rope_fx.rope_pairs32(pos)        # float32 [64], the unit's ROM-and-CORDIC values
    y = rope_fx.rotate(n, pos)                  # n: BF16-valued float32 [..., 128] (after the q/k norm)
                                                # -> BF16-valued float32, the unit's rotation at pos
rope_pairs (E2b's rule, BF16 tables from float64 frequencies) is kept only as a record of revision 2.

  python3 -B rope_fx.py [--maxpos 2048] [--base B]   check against numpy, positions B .. B + maxpos - 1
  python3 -B rope_fx.py --emit-svh rtl/ergo_rope_consts.svh
"""
import math
import sys
from fractions import Fraction

import numpy as np

THETA, HD = 1_000_000.0, 128
N_IT, W = 62, 64                       # CORDIC iterations, fraction bits of x and y


# The released code's inverse frequencies: float32, as torch 2.10.0 computes
# 1.0 / (theta ** (arange(0, 128, 2, float32) / 128)) (analysis/trillion-scale/e2d/attn_released.py, INV32).
INV32_BITS = (
    0x3f800000, 0x3f4e4bad, 0x3f263de0, 0x3f05f6ef, 0x3ed7e89b, 0x3eadfcff, 0x3e8c3504, 0x3e61f835,
    0x3e361887, 0x3e12bd91, 0x3dec7fd6, 0x3dbe94c6, 0x3d99940d, 0x3d778513, 0x3d47763f, 0x3d20bc1d,
    0x3d0186e3, 0x3cd0c1a8, 0x3ca8398b, 0x3c879008, 0x3c5a7bf2, 0x3c301052, 0x3c0de12d, 0x3be4aa46,
    0x3bb8449c, 0x3b947dae, 0x3b6f520e, 0x3b40dac5, 0x3b1b690d, 0x3afa78f0, 0x3ac9d75c, 0x3aa2a6f7,
    0x3a83126f, 0x3a533f28, 0x3a2a3b44, 0x3a092e02, 0x39dd1725, 0x39b229fb, 0x398f9272, 0x39676492,
    0x393a7753, 0x39164324, 0x38f22ce2, 0x38c327b5, 0x389d43a4, 0x387d75d4, 0x384c3fbe, 0x382497ab,
    0x3804a2b2, 0x37d5c441, 0x37ac431d, 0x378ad0ed, 0x375fba4f, 0x37344a0e, 0x371148e3, 0x36ea2732,
    0x36bcb0c1, 0x36980e02, 0x36751070, 0x36457bab, 0x361f23e4, 0x36003dec, 0x35ceaf79, 0x35a68e4c,
)
INV32 = np.array(INV32_BITS, dtype=np.uint32).view(np.float32)


def inv32_table():
    """The released rule's inverse frequencies as float64 values (each exactly a float32)."""
    return INV32.astype(np.float64)


def inv_table():
    """E2b's float64 inverse frequencies (revision 2's rule; not what the unit uses any more)."""
    return 1.0 / (THETA ** (np.arange(0, HD, 2, dtype=np.float32).astype(np.float64) / HD))


def _pi_fraction(bits):
    """pi to `bits` binary places (Machin's formula on integers)."""
    def arctan_inv(x, one):
        s, t, n, k = 0, one // x, 1, 0
        while t:
            s += t // n if k % 2 == 0 else -(t // n)
            t //= x * x
            n += 2
            k += 1
        return s
    one = 1 << (bits + 16)
    return Fraction(4 * (4 * arctan_inv(5, one) - arctan_inv(239, one)), one)


PI = _pi_fraction(240)
INV2PI = round(Fraction(1 << 100) / (2 * PI))                 # 101-bit constant (< 2^98)


def _atan_turns(i):
    """round(2^64 * atan(2^-i) / 2pi) using the series atan(x) = x - x^3/3 + ... in exact rationals."""
    if i == 0:                                              # atan(1) = pi/4
        return round(PI / 4 * (1 << 64) / (2 * PI))
    x = Fraction(1, 1 << i)
    s, k, term = Fraction(0), 0, x
    while abs(term) > Fraction(1, 1 << 140):
        s += term / (2 * k + 1) * (1 if k % 2 == 0 else -1)
        k += 1
        term *= x * x
    return round(s * (1 << 64) / (2 * PI))


T = [_atan_turns(i) for i in range(N_IT)]


def _cordic_gain_fixed():
    """round(2^W * prod_i 1/sqrt(1 + 4^-i)) via integer square roots at 2^(W+40) precision."""
    P = 200
    acc = 1 << P
    for i in range(N_IT):
        # 1/sqrt(1 + 4^-i) = 2^i / sqrt(4^i + 1)
        num = 1 << i
        den = math.isqrt(((1 << (2 * i)) + 1) << (2 * P))   # sqrt(4^i+1) * 2^P
        acc = acc * num * (1 << P) // den
    return (acc + (1 << (P - W - 1))) >> (P - W)


X0 = _cordic_gain_fixed()


def angle_bits(pos, inv):
    """float64(pos) * inv as (A, e): ang = A * 2^e with A a 53-bit integer (RNE), computed on integers."""
    if pos == 0:
        return 0, 0
    m, e = math.frexp(inv)                                      # inv = m * 2^e, 0.5 <= m < 1
    M = int(m * (1 << 53))
    e -= 53
    p = pos * M
    n = p.bit_length()
    if n > 53:
        sh = n - 53
        q = p >> sh
        rem = p & ((1 << sh) - 1)
        half = 1 << (sh - 1)
        if rem > half or (rem == half and (q & 1)):
            q += 1
        if q >> 53:
            q >>= 1
            sh += 1
        return q, e + sh
    return p, e


def phase(pos, inv):
    """frac(ang / 2pi) * 2^64, truncated."""
    A, e = angle_bits(pos, inv)
    prod = A * INV2PI                                           # ang/2pi = prod * 2^(e - 100)
    sh = e - 100 + 64
    v = prod << sh if sh >= 0 else prod >> (-sh)
    return v & ((1 << 64) - 1)


def cordic(ph):
    """phase (64-bit turns) -> (cos, sin) as integers scaled by 2^W."""
    if ph == 0:
        return 1 << W, 0
    quad = ph >> 62
    z = ph & ((1 << 62) - 1)                                    # [0, 1/4) turn, in 2^-64 units
    x, y = X0, 0
    for i in range(N_IT):
        if z >= 0:
            x, y, z = x - (y >> i), y + (x >> i), z - T[i]
        else:
            x, y, z = x + (y >> i), y - (x >> i), z + T[i]
    return [(x, y), (-y, x), (-x, -y), (y, -x)][quad]


def fix_to_f32(v):
    """Integer v * 2^-W -> nearest float32 (RNE), as float32."""
    if v == 0:
        return np.float32(0.0)
    s = v < 0
    a = -v if s else v
    n = a.bit_length()
    sh = n - 24
    if sh > 0:
        q = a >> sh
        rem = a & ((1 << sh) - 1)
        half = 1 << (sh - 1)
        if rem > half or (rem == half and (q & 1)):
            q += 1
        if q >> 24:
            q >>= 1
            sh += 1
    else:
        q, sh = a << (-sh), sh
    val = math.ldexp(q, sh - W)
    return np.float32(-val if s else val)


def bf16r(x):
    u = np.ascontiguousarray(x, dtype=np.float32).view(np.uint32)
    r = ((u >> 16) & 1) + np.uint32(0x7FFF)
    return ((u + r) & np.uint32(0xFFFF0000)).view(np.float32)


def rope_pairs32(pos):
    """(cos[64], sin[64]) float32 for one position: what ergo_rope_angle writes (released rule)."""
    inv = inv32_table()
    c = np.empty(64, np.float32)
    s = np.empty(64, np.float32)
    for j in range(64):
        x, y = cordic(phase(int(pos), float(inv[j])))
        c[j], s[j] = fix_to_f32(x), fix_to_f32(y)
    return c + np.float32(0.0), s + np.float32(0.0)             # -0 -> +0, as the unit


_PAIRS = {}


def rotate(n, pos):
    """n: BF16-valued float32 [..., 128] (q or k after its norm) -> the unit's rotation at position pos,
    BF16-valued float32: float32 products, float32 sum, one rounding to BF16 (ergo_qk_head, rope = 1)."""
    pos = int(pos)
    if pos not in _PAIRS:
        if len(_PAIRS) > 4096:
            _PAIRS.clear()
        c, s = rope_pairs32(pos)
        _PAIRS[pos] = (np.repeat(c, 2), np.repeat(s, 2))
    c, s = _PAIRS[pos]
    n = np.ascontiguousarray(n, dtype=np.float32)
    r = np.empty_like(n)
    r[..., 0::2] = -n[..., 1::2]
    r[..., 1::2] = n[..., 0::2]
    return bf16r(n * c + r * s)


def released_tables(pos):
    """The released rule with numpy: float32 cos, sin [len(pos), 64] for integer positions."""
    ang = np.asarray(pos, dtype=np.float64)[:, None] * inv32_table()[None, :]
    return np.cos(ang).astype(np.float32), np.sin(ang).astype(np.float32)


def rope_pairs(pos, inv=None):
    """E2b's rule (revision 2): (cos[64], sin[64]) bf16 as float32 for one position."""
    inv = inv_table() if inv is None else inv
    c = np.empty(64, np.float32)
    s = np.empty(64, np.float32)
    for j in range(64):
        x, y = cordic(phase(pos, float(inv[j])))
        c[j], s[j] = fix_to_f32(x), fix_to_f32(y)
    return bf16r(c), bf16r(s)


def main():
    maxpos = int(sys.argv[sys.argv.index("--maxpos") + 1]) if "--maxpos" in sys.argv else 2048
    base = int(sys.argv[sys.argv.index("--base") + 1]) if "--base" in sys.argv else 0
    inv = inv32_table()
    pos = np.arange(base, base + maxpos)
    ref_c, ref_s = released_tables(pos)
    bad = 0
    shown = 0
    for i, p in enumerate(pos):
        for j in range(64):
            A, e = angle_bits(int(p), float(inv[j]))
            assert Fraction(A) * Fraction(2) ** e == Fraction(int(p)) * Fraction(float(inv[j])), (p, j)     # no rounding
        c, s = rope_pairs32(int(p))
        d = np.flatnonzero((c.view(np.uint32) != ref_c[i].view(np.uint32)) | (s.view(np.uint32) != ref_s[i].view(np.uint32)))
        bad += int((c.view(np.uint32) != ref_c[i].view(np.uint32)).sum() + (s.view(np.uint32) != ref_s[i].view(np.uint32)).sum())
        for j in d[: max(0, 20 - shown)]:
            print("  differs: pos", int(p), "j", int(j), float(c[j]), float(ref_c[i, j]), float(s[j]), float(ref_s[i, j]))
            shown += 1
    n = maxpos * 64 * 2
    print(f"RoPE angle unit model vs numpy under the released rule: {n} float32 values (pos {base}..{base + maxpos - 1}, "
          f"64 frequencies, cos and sin); the angle is exact at every one")
    print(f"  float32 values differing: {bad}")
    print("ROPE OK" if bad == 0 else "ROPE DIFFERS")


if __name__ == "__main__" and "--emit-svh" not in sys.argv:
    main()


def emit_svh(path):
    """Constants of the RTL angle unit (rtl/ergo_rope_consts.svh)."""
    inv = inv32_table()
    L = ["// Generated by golden/rope_fx.py --emit-svh ( revision 2,  revision 3: the released code's float32 frequencies). Do not edit.",
         f"localparam int ROPE_NIT = {N_IT};",
         f"localparam int ROPE_W = {W};",
         f"localparam logic [100:0] ROPE_INV2PI = 101'h{INV2PI:026x};",
         f"localparam logic [66:0] ROPE_X0 = 67'h{X0:017x};"]
    ms, es = [], []
    for j in range(64):
        m, e = math.frexp(float(inv[j]))
        M = int(m * (1 << 53))
        assert M >> 52 == 1 and math.ldexp(M, e - 53) == float(inv[j]) and M % (1 << 29) == 0
        ms.append(M)
        es.append(e - 53)
    L.append("localparam logic [52:0] ROPE_M [0:63] = '{" + ", ".join(f"53'h{m:014x}" for m in ms) + "};")
    L.append("localparam int ROPE_E [0:63] = '{" + ", ".join(str(e) for e in es) + "};")
    L.append(f"localparam logic [63:0] ROPE_T [0:{N_IT - 1}] = '{{" + ", ".join(f"64'h{t:016x}" for t in T) + "};")
    open(path, "w").write("\n".join(L) + "\n")


if __name__ == "__main__" and "--emit-svh" in sys.argv:
    emit_svh(sys.argv[sys.argv.index("--emit-svh") + 1])
