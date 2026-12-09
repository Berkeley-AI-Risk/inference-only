#!/usr/bin/env python3
"""router_fx: the definition of the MoE die's router ( revision 3, the design team).

rtl/moe_router.sv must equal this file bit for bit: the 256 sigmoids and scores, the 8 selected
experts in order, and the 8 bf16 weights. golden/die_model.py's `Fx.router` is the same arithmetic
inside the die model; this file is the standalone statement of it and the source of sim/tb_router.cpp's
vectors.

The router is a FIXED-POINT function. It is not exact arithmetic (review D5 of PR 485):

  logit_e  = sum over the 8,192 inputs of the exact bf16 product x_i * W[i, e], each product kept in a
             window whose LSB is 2^(exmax + ewmax - 268 - F), F = 40 (exmax: the token's largest biased
             x exponent; ewmax: the layer's largest gate_kernel exponent). Bits of a product below the
             LSB are dropped toward zero; a product more than 15 bits below it counts as 0. An input or
             weight with exponent field 0 counts as 0.
  lq_e     = floor(logit_e * 2^20), saturated to +-(2^25 - 1)                           (Q.20)
  sig_e    = T[i] + (((T[i+1] - T[i]) * f) >> 10) for |lq| = 1024 i + f, T[i] = round(sigmoid(i/1024) * 2^32)
             (T[32768] past the end); 2^32 - that for lq < 0                             (Q0.32)
  score_e  = sig_e + bias_q32(bias_e): the float32 bias times 2^32 (exact), rounded to the nearest
             integer, TIES TO EVEN (`bias_q32` below is the one definition; sim/build_image.py and
             golden/die_model.py call it). 3 of layer 1's 256 biases are exact ties.
  top 8    = the 8 largest scores, descending; equal scores: the lower index first
  w_j      = floor(sig_j * RSFQ * 2^24 / sum of the 8 sig) * 2^-54, RSFQ = round(2 sqrt 2 * 2^30),
             rounded once to bf16 (nearest even; the remainder of the division is sticky)
  zero     sig_j = 0 (a logit at or below about -22.87): w_j = +0 (bits 0x0000), whatever the sum is.
             In particular when the sum of the 8 selected sig is 0 (all eight are 0) the eight weights
             are +0 and no quotient is used. This is the released code's result, score / (sum + 1e-20)
             * 2 sqrt 2 = 0 in both cases (review of 2026-12-05, M1). The selection is not affected:
             the 8 experts are still the 8 largest scores, lower index first. A selected expert with
             weight +0 is still evaluated by the die; its term in the routed sum is +0.
             For sig_j >= 1 the quotient is at least 2^20, so the bf16 rounding always has its 9 bits.

Against exact arithmetic the score is off by at most about 2.5e-7 (the Q.20 floor: 2^-20 in the logit
times the sigmoid's slope of at most 1/4, plus the window and the table), so two experts whose true
scores are closer than that can come out in the other order. float32 (stream64, the reference trace)
errs by more. `compare` below counts every difference on real data.

  python router_fx.py selftest
  python router_fx.py vectors OUT.bin [--random N --seed S] [--data DATADIR --tokens T0,T1,... | --first A --count N]
  python router_fx.py compare DATADIR TRACE.npy OUT.npz [--first A --count N --procs P]
DATADIR: golden/make_layer1.py's output (xs.npy, w.npy, sel.npy) and golden/router_tables.py's
router/{wr.bin, bias_f32.bin}. Outputs made from real weights stay outside the repo.
"""
import math
import os
import sys

import numpy as np

F = 40
RSFQ = 3037000500
H, NE = 8192, 256
_LUT = None
# sha256 of the table as router_tables.py writes it (32,769 lines of 9 hex digits): the ROM's contents.
# math.exp is the C library's; a library that returns another table stops here instead of defining another router.
LUT_SHA256 = "5eade227b673735ae900912a3e79e163df944c2c4660d9a92c018769b2afef09"


def lut():
    global _LUT
    if _LUT is None:
        import hashlib
        t = [round(2 ** 32 / (1 + math.exp(-i / 1024))) for i in range(32769)]        # golden/router_tables.py lut
        got = hashlib.sha256("".join(f"{v:09x}\n" for v in t).encode()).hexdigest()
        if got != LUT_SHA256:
            raise RuntimeError(f"sigmoid table differs from the pinned one ({got}): this C library's exp is not the ROM's")
        _LUT = t
    return _LUT


def bias_q32(bias_f32):
    """The router bias constants: float32 bias * 2^32, rounded to the nearest integer, ties to even.
    The product is exact in float64 (a float32 times a power of two), so Python's round() (ties to even)
    acts on the exact value. -> list of Python ints (the image stores them as 64-bit two's complement)."""
    b = np.asarray(bias_f32, np.float32)
    if not np.isfinite(b).all():
        raise ValueError("router bias: a non-finite value")
    return [round(float(v) * 4294967296.0) for v in b]


class Layer:
    """A layer's router constants: gate_kernel as bf16 bits [8192, 256], router_bias as float32 [256]."""

    def __init__(self, w_bits, bias_f32):
        w = np.asarray(w_bits).astype(np.int64).reshape(H, NE)
        self.w_bits = np.asarray(w_bits, np.uint16).reshape(H, NE)
        self.ew, self.mw, self.sw = (w >> 7) & 0xFF, 0x80 | (w & 0x7F), w >> 15
        self.ewmax = int(self.ew.max())
        self.bias_f32 = np.asarray(bias_f32, np.float32)
        self.biasq = bias_q32(self.bias_f32)                                        # ties to even
        self.w_f64 = None

    def f64(self):
        if self.w_f64 is None:
            self.w_f64 = (self.w_bits.astype(np.uint32) << 16).view(np.float32).astype(np.float64)
        return self.w_f64


def logits(L, x_bits):
    """-> (lg: 256 Python ints, exmax). logit_e = lg[e] * 2^(exmax + L.ewmax - 268 - F)."""
    x = np.asarray(x_bits).astype(np.int64)
    ex, mx, sx = (x >> 7) & 0xFF, 0x80 | (x & 0x7F), x >> 15
    exmax = int(ex.max())
    p = mx[:, None] * L.mw
    s = ex[:, None] + L.ew - exmax - L.ewmax + F
    mag = np.where(s >= 0, p << np.clip(s, 0, 62), p >> np.clip(-s, 0, 62))
    mag = np.where((ex[:, None] == 0) | (L.ew == 0) | (s < -15), 0, mag)
    sgn = np.where(sx[:, None] ^ L.sw, -mag, mag)
    part = sgn.reshape(128, 64, NE).sum(1)                 # a lane's 64 products of < 2^56: exact in int64
    return [sum(col) for col in part.T.tolist()], exmax    # across lanes: Python ints


def score(lg, exmax, ewmax, biasq):
    """One die's router_score for its experts: -> (sig, score) lists (Q0.32 and Q.32 integers)."""
    T = lut()
    sh = 268 + F - 20 - exmax - ewmax
    sg, sc = [], []
    for v, b in zip(lg, biasq):
        vq = v >> sh if sh >= 0 else v << (-sh)
        lq = 33554431 if vq >= 32 << 20 else -33554431 if vq <= -(32 << 20) else vq
        a = abs(lq)
        i, f = a >> 10, a & 1023
        t0, t1 = (T[32768], T[32768]) if i >= 32768 else (T[i], T[i + 1])
        sp = t0 + (((t1 - t0) * f) >> 10)
        sg.append((1 << 32) - sp if lq < 0 else sp)
        sc.append(sg[-1] + b)
    return sg, sc


def top8(sig, sc):
    """router_top8 on the 256 pairs: -> (idx[8] descending score, w[8] bf16 bits).
    A selected sigmoid of 0 gives the weight +0 (0x0000), also when the sum of the eight is 0 (then all
    eight weights are +0 and nothing is divided): the released code's result in both cases."""
    top = sorted(range(len(sc)), key=lambda e: (-sc[e], e))[:8]
    tot = sum(sig[e] for e in top)
    w = []
    for e in top:
        if sig[e] == 0:                                    # includes tot == 0
            w.append(0)
            continue
        Q, rem = divmod((sig[e] * RSFQ) << 24, tot)
        n = Q.bit_length()
        assert n >= 21                                     # sig >= 1, tot <= 2^35
        tq = Q >> (n - 8) if n >= 8 else Q << (8 - n)
        g = (Q >> (n - 9)) & 1 if n >= 9 else 0
        st = 1 if rem or (n > 9 and Q & ((1 << (n - 9)) - 1)) else 0
        tq += g & (st | (tq & 1))
        e2 = n - 1 - 54
        if tq >> 8:
            tq >>= 1
            e2 += 1
        w.append((((e2 + 127) & 0xFF) << 7) | (tq & 0x7F))
    return top, w


def router(L, x_bits):
    lg, exmax = logits(L, x_bits)
    sg, sc = score(lg, exmax, L.ewmax, L.biasq)
    idx, w = top8(sg, sc)
    return {"lg": lg, "exmax": exmax, "sig": sg, "score": sc, "idx": idx, "w": w}


# ---- references ------------------------------------------------------------------------------
def bf16_of_f64(v):
    """nearest-even bf16 bits of a positive normal float64 (one rounding)."""
    m, e = math.frexp(v)
    q = m * 256                                            # [128, 256)
    t = math.floor(q)
    r = q - t
    if r > 0.5 or (r == 0.5 and t & 1):
        t += 1
    e -= 1
    if t == 256:
        t, e = 128, e + 1
    return ((e + 127) << 7) | (t & 0x7F)


def float64_ref(L, x_bits):
    """The router's formulas in float64 on the exact bf16 inputs (error about 1e-14 in a score)."""
    x = (np.asarray(x_bits, np.uint16).astype(np.uint32) << 16).view(np.float32).astype(np.float64)
    lg = x @ L.f64()
    sg = 1.0 / (1.0 + np.exp(-np.clip(lg, -700, 700)))
    sc = sg + L.bias_f32.astype(np.float64)
    idx = sorted(range(NE), key=lambda e: (-sc[e], e))[:8]
    tot = float(sum(sg[e] for e in idx))
    w = [bf16_of_f64(float(sg[e]) / tot * 2.0 * math.sqrt(2.0)) for e in idx]
    return {"lg": lg, "sig": sg, "score": sc, "idx": idx, "w": w}


def load_layer(datadir):
    w = np.fromfile(os.path.join(datadir, "router", "wr.bin"), np.uint16).reshape(H, NE)
    b = np.fromfile(os.path.join(datadir, "router", "bias_f32.bin"), np.float32)
    return Layer(w, b)


def random_layer(rng):
    w = (rng.standard_normal((H, NE)) * 0.02).astype(np.float32)
    w[rng.integers(0, H, 200), rng.integers(0, NE, 200)] *= np.float32(2.0 ** -20)      # products below the window
    w[rng.integers(0, H, 50), rng.integers(0, NE, 50)] = 0
    b = (rng.standard_normal(NE) * 0.05).astype(np.float32)
    return Layer((w.view(np.uint32) >> 16).astype(np.uint16), b)


def random_x(rng, i):
    x = rng.standard_normal(H).astype(np.float32) * np.float32(10.0 ** rng.uniform(-2, 0.3))   # logits of a few units
    if i % 4 == 1:
        x[rng.integers(0, H, 6)] *= np.float32(4000.0)       # outliers: most products fall low in the window
    if i % 4 == 2:
        x[rng.integers(0, H, 3000)] = 0
    if i % 4 == 3:
        x *= np.float32(12.0)                                # large logits: the table's saturated end
    xb = (x.view(np.uint32) >> 16).astype(np.uint16)
    if i % 8 == 5:
        xb[rng.integers(0, H, 20)] &= 0x807F                 # exponent field 0: counts as zero
    return xb


def write_vectors(path, L, xs):
    tmp = path + ".tmp"
    with open(tmp, "wb") as f:
        f.write(np.array([0x58465452, len(xs), L.ewmax, 0], "<u4").tobytes())           # "RTFX"
        f.write(np.array(L.biasq, "<i8").tobytes())
        f.write(L.w_bits.astype("<u2").tobytes())
        for xb in xs:
            r = router(L, xb)
            f.write(np.asarray(xb, "<u2").tobytes())
            f.write(np.array([r["exmax"], 0], "<u4").tobytes())
            f.write(np.array(r["sig"], "<u8").tobytes())
            f.write(np.array(r["score"], "<i8").tobytes())
            f.write(np.array(r["idx"], "u1").tobytes())
            f.write(np.array(r["w"], "<u2").tobytes())
    os.replace(tmp, path)


# ---- compare with the reference trace --------------------------------------------------------------
_G = {}


def _work(rng_):
    a, b = rng_
    L, xs = _G["L"], _G["xs"]
    out = []
    for t in range(a, b):
        xb = np.array(xs[t])
        r = router(L, xb)
        q = float64_ref(L, xb)
        scale = 2.0 ** -32
        d = max(abs(r["score"][e] * scale - float(q["score"][e])) for e in range(NE))
        s64 = sorted(q["score"], reverse=True)
        out.append((t, r["idx"], r["w"], q["idx"], q["w"], d, s64[7] - s64[8], r["exmax"]))
    return out


def compare(datadir, trace, outp, first, count, procs):
    import multiprocessing as mp
    L = load_layer(datadir)
    xs = np.load(os.path.join(datadir, "xs.npy"), mmap_mode="r")
    N = xs.shape[0]
    count = min(count, N - first)
    tr = np.load(trace, mmap_mode="r")
    wref = np.load(os.path.join(datadir, "w.npy"), mmap_mode="r")
    _G["L"], _G["xs"] = L, xs
    L.f64()
    step = 64
    jobs = [(a, min(a + step, first + count)) for a in range(first, first + count, step)]
    with mp.get_context("fork").Pool(procs) as pool:
        res = [r for chunk in pool.imap(_work, jobs) for r in chunk]
    T = len(res)
    sel = np.array([r[1] for r in res], np.uint8)
    w = np.array([r[2] for r in res], np.uint16)
    sel64 = np.array([r[3] for r in res], np.uint8)
    w64 = np.array([r[4] for r in res], np.uint16)
    dmax = np.array([r[5] for r in res])
    gap = np.array([r[6] for r in res])
    ts = np.array([r[0] for r in res])
    ref, rw = np.array(tr[first:first + count]), np.array(wref[first:first + count])
    np.savez(outp + ".tmp.npz", tokens=ts, sel=sel, w=w, sel64=sel64, w64=w64, dmax=dmax, gap=gap)
    os.replace(outp + ".tmp.npz", outp)

    def cmp(nm, s1, w1, s2, w2):
        set_bad = (np.sort(s1, 1) != np.sort(s2, 1)).any(1)
        ord_bad = (s1 != s2).any(1)
        wd = (w1 != w2) & ~ord_bad[:, None]
        ulp = np.abs(w1.astype(np.int64) - w2.astype(np.int64))[wd]
        print(f"{nm}: tokens {T}; expert sets differ in {int(set_bad.sum())}; order differs in {int(ord_bad.sum())} "
              f"(the sets included); bf16 weights differ: {int(wd.sum())} in {int(wd.any(1).sum())} tokens "
              f"(same-order tokens; largest {int(ulp.max()) if ulp.size else 0} ulp)")
        return set_bad, ord_bad, wd

    print(f"layer constants: ewmax {L.ewmax}; x exponent maximum over these tokens {min(r[7] for r in res)}..{max(r[7] for r in res)}")
    print(f"largest |fixed-point score - float64 score| over {T} x 256: {dmax.max():.3e} (median of the per-token maximum {np.median(dmax):.3e})")
    print(f"smallest float64 gap between the 8th and 9th score: {gap.min():.3e}")
    a = cmp("fixed point vs stream64 (float32 trace)", sel, w, ref, rw)
    b = cmp("fixed point vs float64", sel, w, sel64, w64)
    c = cmp("stream64 (float32 trace) vs float64", ref, rw, sel64, w64)
    for t in np.flatnonzero(a[1]):
        print(f"  token {ts[t]}: {'SET' if a[0][t] else 'order'} fx {sel[t].tolist()} | stream64 {ref[t].tolist()} | float64 {sel64[t].tolist()}"
              f" | float64 sides with {'fx' if (sel[t] == sel64[t]).all() else 'stream64' if (ref[t] == sel64[t]).all() else 'neither'}"
              f" | 8th-9th gap {gap[t]:.3e}")
    wt = np.flatnonzero(a[2].any(1))
    side_fx = int(((w == w64) & a[2] & ~b[1][:, None]).sum())
    side_s64 = int(((rw == w64) & a[2] & ~c[1][:, None]).sum())
    print(f"of the {int(a[2].sum())} weights where fixed point and stream64 differ: float64 agrees with fixed point on {side_fx}, "
          f"with stream64 on {side_s64}, with neither on {int(a[2].sum()) - side_fx - side_s64}")
    for t in wt[:400]:
        j = np.flatnonzero(a[2][t])
        print(f"  token {ts[t]} weights: " + " ".join(f"e{sel[t, k]}:fx {w[t, k]:04x} s64 {rw[t, k]:04x} f64 {w64[t, k]:04x}" for k in j))


def selftest():
    rng = np.random.default_rng(488)
    L = random_layer(rng)
    worst, sets, order, wd = 0.0, 0, 0, 0
    n = 24
    for i in range(n):
        xb = random_x(rng, i)
        r, q = router(L, xb), float64_ref(L, xb)
        lgf = np.array([float(v) for v in r["lg"]]) * 2.0 ** (r["exmax"] + L.ewmax - 268 - F)
        ok = np.abs(q["lg"]) < 31.9
        if ok.any():
            worst = max(worst, float(np.abs(np.array(r["score"]) * 2.0 ** -32 - q["score"])[ok].max()))
        assert np.abs(lgf - q["lg"]).max() <= 8192 * 2.0 ** (r["exmax"] + L.ewmax - 268 - F) + 1e-9 * max(1.0, np.abs(q["lg"]).max())
        sets += sorted(r["idx"]) != sorted(q["idx"])
        order += r["idx"] != q["idx"]
        if r["idx"] == q["idx"]:
            wd += sum(a != b for a, b in zip(r["w"], q["w"]))
    assert worst < 3e-7, worst
    # the zero cases (review M1): one selected sigmoid of 0; all eight 0
    sig = [0] * NE
    sc = list(range(NE))                                   # the 8 largest scores: experts 255..248
    for e in range(249, 256):
        sig[e] = 1 << 31
    idx, w = top8(sig, sc)
    assert idx == list(range(255, 247, -1)) and w[7] == 0 and len(set(w[:7])) == 1 and w[0] == 0x3ECF, (idx, w)
    idx, w = top8([0] * NE, sc)
    assert idx == list(range(255, 247, -1)) and w == [0] * 8
    assert bias_q32(np.array([0.5 * 2.0 ** -32, 1.5 * 2.0 ** -32, -0.5 * 2.0 ** -32, -2.5 * 2.0 ** -32], np.float32)) == [0, 2, 0, -2]
    print("router_fx selftest: zero cases (one selected sigmoid 0 -> weight 0x0000; all eight 0 -> eight 0x0000) and bias ties to even OK")
    print(f"router_fx selftest: {n} random tokens x 256 experts; largest |score - float64 score| {worst:.3e} (bound about 2.5e-7); "
          f"sets differing from float64 {sets}, orders {order}, weights (same-order tokens) {wd}")
    print("ROUTER_FX_SELFTEST_OK")


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["selftest", "vectors", "compare"])
    ap.add_argument("args", nargs="*")
    ap.add_argument("--random", type=int, default=0)
    ap.add_argument("--seed", type=int, default=4885)
    ap.add_argument("--data")
    ap.add_argument("--tokens")
    ap.add_argument("--first", type=int, default=0)
    ap.add_argument("--count", type=int, default=1 << 30)
    ap.add_argument("--procs", type=int, default=4)
    a = ap.parse_args()
    if a.cmd == "selftest":
        selftest()
    elif a.cmd == "vectors":
        rng = np.random.default_rng(a.seed)
        if a.data:
            L = load_layer(a.data)
            xs = np.load(os.path.join(a.data, "xs.npy"), mmap_mode="r")
            toks = [int(t) for t in a.tokens.split(",")] if a.tokens else list(range(a.first, min(a.first + a.count, xs.shape[0])))
            vec = [np.array(xs[t]) for t in toks]
        else:
            L = random_layer(rng)
            vec = []
        vec += [random_x(rng, i) for i in range(a.random)]
        write_vectors(a.args[0], L, vec)
        print(f"wrote {a.args[0]}: {len(vec)} tokens ({a.random} random), ewmax {L.ewmax}")
    else:
        compare(a.args[0], a.args[1], a.args[2], a.first, a.count, a.procs)


if __name__ == "__main__":
    main()
