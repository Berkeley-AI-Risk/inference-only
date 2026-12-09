#!/usr/bin/env python3
"""Fixed-point golden model of the revision-2 attention unit ( revision 2, the design team).

One die's share of one Ergo layer: 8 query heads sharing 1 K/V head of 128, one decode position
attending to n positions. The arithmetic is the hardened tree's (k3-lka1-z2s-fh), position by position:

  score   qwen_qk_dot128: FP32 products of BF16 q and k, FP32 adjacent-pair tree over the 128
          coordinates, BF16 round, FP32 multiply by 0x3db504f3 (128^-1/2), BF16 round.
  softmax qwen_softmax: BF16 maximum; distance = FP32(max - score); qwen_exp_negative (ROM
          softmax-exp2.hex, 1,024 pieces); exact integer sum of the FP32 exponentials, rounded once
          to FP32; FP32 reciprocal; probability = BF16(FP32(exp x reciprocal)).
  AV      the one change of order: P positions per clock. Each clock's P products FP32(p x v)
          (exact: 8 x 8-bit significands) are summed by an FP32 adjacent-pair tree over the P
          positions, then added to accumulator (clock mod A) in FP32; the A accumulators are
          summed by an adjacent-pair tree and rounded to BF16. (qwen_av_stream16 adds one position
          per step to one FP32 accumulator.) Positions past n are padded with p = +0, v = +0.

All FP32 operations are IEEE round-to-nearest-even with gradual underflow, as HardFloat computes them
and as numpy float32 does. Bit-exactness of the RTL is checked against this model.

Revision 3 ( revision 3, the design team; review L3 of revision 2). Two error rules now equal the RTL's:
  - the exact sum of the exponentials may be exactly 2^164 units of 2^-149 (32,768 exponentials of 1.0): the
    hardened qwen_softmax accepts it and so does ergo_attention. The model used to flag it (S >= 2^164); the
    rule is now S > 2^164, which no fault-free run can reach.
  - a non-finite AV sum is an error, as in the RTL (every FP32 stage flags a NaN or infinite result, and the
    BF16 rounding of the output flags an overflow). A non-finite value propagates to the end of the sum, so
    the rule here is: the FP32 total or its BF16 rounding is not finite.

  python3 -B attn_fx.py --selftest
"""
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROM_FILE = os.path.join(HERE, "..", "copied", "hardened", "softmax-exp2.hex")
SCALE = np.uint32(0x3DB504F3).view(np.float32)
LOG2E = np.uint32(0x3FB8AA3B).view(np.float32)
F = np.float32


def bf16r(x):
    """FP32 -> nearest BF16 (ties to even), as float32. Overflow goes to infinity."""
    u = np.ascontiguousarray(x, dtype=np.float32).view(np.uint32)
    r = ((u >> 16) & 1) + np.uint32(0x7FFF)
    return ((u + r) & np.uint32(0xFFFF0000)).view(np.float32)


def from_bits16(b):
    return (np.asarray(b, dtype=np.uint32) << 16).view(np.float32)


def to_bits16(x):
    return (np.ascontiguousarray(x, dtype=np.float32).view(np.uint32) >> 16).astype(np.uint16)


def pair_tree(x, axis=-1):
    """FP32 adjacent-pair reduction along axis (length a power of two)."""
    x = np.moveaxis(np.asarray(x, dtype=np.float32), axis, -1)
    while x.shape[-1] > 1:
        x = (x[..., 0::2] + x[..., 1::2]).astype(np.float32)
    return x[..., 0]


def scores(q, k):
    """q [Hq, 128], k [n, 128] float32 (BF16 values) -> [Hq, n] BF16 scores and an error flag."""
    prod = (q[:, None, :] * k[None, :, :]).astype(np.float32)
    dot = bf16r(pair_tree(prod))
    s = bf16r((dot * SCALE).astype(np.float32))
    bad = ~np.isfinite(dot) | ~np.isfinite(s)
    return s, bool(bad.any())


_ROM = None


def rom():
    global _ROM
    if _ROM is None:
        words = [int(l, 16) for l in open(ROM_FILE).read().split()]
        _ROM = (np.array([w >> 32 for w in words], np.uint32).view(np.float32),
                np.array([w & 0xFFFFFFFF for w in words], np.uint32).view(np.float32))
    return _ROM


def _rne_shift(m, sh):
    """m >> sh with round to nearest even (sh >= 1), numpy int64 arrays."""
    q = m >> sh
    half = (m >> (sh - 1)) & 1
    rest = (m & ((np.int64(1) << (sh - 1)) - 1)) != 0
    return q + (half & (rest | (q & 1)).astype(np.int64))


def exp_negative(d):
    """qwen_exp_negative on FP32 distances d >= 0 -> (FP32 exp(-d) approximation, error flag)."""
    d = np.asarray(d, dtype=np.float32)
    db = d.view(np.uint32)
    bad = ((db >> 31) == 1) & ((db & 0x7FFFFFFF) != 0) | (((db >> 23) & 0xFF) == 0xFF) & ((db & 0x7FFFFF) != 0)
    clip = ((db >> 31) == 0) & ((db & 0x7FFFFFFF) >= 0x42D00000)
    safe = np.where(bad | clip, np.float32(0), d)
    t = (safe * LOG2E).astype(np.float32).view(np.uint32).astype(np.int64)
    e = (t >> 23) & 0xFF
    m = (t & 0x7FFFFF) | (1 << 23)
    q = np.zeros_like(t)
    hi = (e >= 126) & (e <= 134)
    q = np.where(hi, m << np.clip(e - 126, 0, 8), q)
    lo = (e >= 102) & (e < 126)
    sh = np.clip(126 - e, 1, 24)
    q = np.where(lo, _rne_shift(m, sh), q)
    idx = (q >> 14) & 1023
    r = ((q & 0x3FFF).astype(np.float64) / 16384.0).astype(np.float32)          # exact
    base, slope = rom()
    corr = (base[idx] + (slope[idx] * r).astype(np.float32)).astype(np.float32)
    cb = corr.view(np.uint32).astype(np.int64)
    power = (q >> 24) & 0xFF
    ce = (cb >> 23) & 0xFF
    normal = power < ce
    res_n = (cb & ~(np.int64(0xFF) << 23)) | ((ce - power) << 23)
    shift = power - ce + 1
    cm = (cb & 0x7FFFFF) | (1 << 23)
    res_s = np.where(shift <= 24, _rne_shift(cm, np.clip(shift, 1, 24)), 0)
    res = np.where(normal, res_n, res_s)
    res = np.where(clip, 0, res).astype(np.uint32).view(np.float32)
    err = bad | (~clip & ((cb < 0x3F000000) | (cb > 0x3F800000)))
    return res, bool(err.any())


def exp_integer(x):
    """FP32 >= 0 as an integer multiple of 2^-149 (Python ints)."""
    out = []
    for b in np.asarray(x, dtype=np.float32).view(np.uint32).tolist():
        e, f = (b >> 23) & 0xFF, b & 0x7FFFFF
        out.append(f if e == 0 else ((1 << 23) | f) << (e - 1))
    return out


def round_total(S):
    """qwen_softmax.round_total: an integer S in units of 2^-149 -> FP32 (RNE). 2^149 <= S <= n * 2^149; the
    hardened unit has n <= 32,768 (S < 2^165); revision 3's RTL carries 150 + log2(MAXCTX) bits, up to n = 2^20."""
    exponent = 0
    for i in range(21):
        if (S >> (149 + i)) & 1:
            exponent = i
    window = (S >> (125 + exponent)) & ((1 << 25) - 1)
    sticky = (S & ((1 << (125 + exponent)) - 1)) != 0
    rounded = (window >> 1) + int((window & 1) and (sticky or ((window >> 1) & 1)))
    biased = 127 + exponent + (rounded >> 24)
    frac = ((rounded >> 1) if (rounded >> 24) else rounded) & 0x7FFFFF
    return np.uint32((biased << 23) | frac).view(np.float32)


def bf16_max(s):
    """The hardened running maximum on BF16 values: +0 beats -0, otherwise the numeric maximum."""
    m = s.max(axis=-1)
    pos0 = ((s == 0) & ~np.signbit(s)).any(axis=-1)
    return np.where((m == 0) & pos0, np.float32(0.0), m).astype(np.float32)


def softmax(s):
    """s [Hq, n] BF16 scores -> (probabilities BF16 [Hq, n], exponentials FP32, denominators FP32, error)."""
    m = bf16_max(s)
    d = (m[:, None] + (-s)).astype(np.float32)
    ex, err = exp_negative(d)
    den = np.empty(s.shape[0], np.float32)
    for h in range(s.shape[0]):
        S = sum(exp_integer(ex[h]))
        # The RTL's rule: no exponential of 1.0 in the sum (a lost maximum), or a sum above MAXCTX * 2^149. With
        # n <= MAXCTX the second cannot happen (n exponentials of at most 1.0), so the model states it with n.
        err |= S < (1 << 149) or S > (len(ex[h]) << 149)
        den[h] = round_total(S)
    inv = (np.float32(1.0) / den).astype(np.float32)
    p = bf16r((ex * inv[:, None]).astype(np.float32))
    err |= bool((p > 1).any())
    return p, ex, den, err


def av2(p, v, P, A):
    """p [Hq, n] BF16, v [n, 128] BF16 -> ([Hq, 128] BF16, error); P positions per clock, A accumulators."""
    Hq, n = p.shape
    G = -(-n // P)
    pp = np.zeros((Hq, G * P), np.float32)
    pp[:, :n] = p
    vv = np.zeros((G * P, v.shape[1]), np.float32)
    vv[:n] = v
    prod = (pp[:, :, None] * vv[None, :, :]).astype(np.float32).reshape(Hq, G, P, -1)
    t = pair_tree(prod, axis=2)                                  # [Hq, G, 128]
    acc = np.zeros((A, Hq, v.shape[1]), np.float32)
    for g in range(G):
        acc[g % A] = (acc[g % A] + t[:, g]).astype(np.float32)
    total = pair_tree(acc, axis=0)
    out = bf16r(total)
    return out, bool((~np.isfinite(total)).any() or (~np.isfinite(out)).any())


def av(p, v, P, A):
    return av2(p, v, P, A)[0]


def attention(q, k, v, P=16, A=2):
    """q [Hq,128], k/v [n,128] (BF16 values as float32) -> dict of every intermediate."""
    s, e1 = scores(q, k)
    p, ex, den, e2 = softmax(s)
    with np.errstate(over="ignore", invalid="ignore"):
        o, e3 = av2(p, v, P, A)
    return {"score": s, "exp": ex, "den": den, "prob": p, "out": o, "error": e1 or e2 or e3}


def reference_stream64(q, k, v):
    """stream64.attention's arithmetic for one decode position (numpy float32 order)."""
    s = bf16r(bf16r(q @ k.T) * np.float32(128 ** -0.5))
    s = s - s.max(-1, keepdims=True)
    pr = np.exp(s)
    pr = bf16r(pr / pr.sum(-1, keepdims=True))
    return {"score": s, "prob": pr, "out": bf16r(pr @ v)}


def ulps16(a, b):
    """Distance in BF16 ulps between BF16-valued float32 arrays (sign-magnitude order)."""
    def key(x):
        i = to_bits16(x).astype(np.int64)
        return np.where(i & 0x8000, -(i & 0x7FFF), i)
    return np.abs(key(a) - key(b))


def selftest():
    rng = np.random.default_rng(7)
    for n in (1, 2, 17, 512, 4096):
        q = bf16r(rng.standard_normal((8, 128)).astype(np.float32))
        k = bf16r(rng.standard_normal((n, 128)).astype(np.float32))
        v = bf16r(rng.standard_normal((n, 128)).astype(np.float32))
        g = attention(q, k, v)
        r = reference_stream64(q, k, v)
        u = ulps16(g["out"], r["out"])
        # P = 1, A = 1 is qwen_av_stream16's order; sum of probabilities near 1
        g1 = av(g["prob"], v, 1, 1)
        print(f"n={n}: error={g['error']} out vs stream64: {np.count_nonzero(u)} of {u.size} differ, "
              f"max {u.max()} ulp; P=16 vs P=1 order: {np.count_nonzero(ulps16(g['out'], g1))} differ; "
              f"sum p = {g['prob'].astype(np.float64).sum(1).min():.4f}..{g['prob'].astype(np.float64).sum(1).max():.4f}")
    e, _ = exp_negative(np.array([0, 1, 0.5, 10, 87, 103.9, 104, 200], np.float32))
    print("exp check:", e, np.exp(-np.array([0, 1, 0.5, 10, 87, 103.9, 104, 200])).astype(np.float32))


if __name__ == "__main__":
    import sys
    if "--selftest" in sys.argv:
        selftest()
