#!/usr/bin/env python3
"""Bit-exact integer models of the die's elementwise vector units. Importable; pure functions on bit patterns; no file I/O and no weights.

The RTL these model is rtl/moe_elem.sv (sum of squares, merge, 1/sqrt, norm multiply, combine,
residual gate) and rtl/moe_vec.sv (relu^2, row rounding, token quantizer). Each function computes the
unit's defined result; the RTL (source and sv2v output) is tested against these functions by
a unit bench that isn't part of this release. "stream64" is the project's float32 model of Ergo, also not included.

Conventions
  BF16 vectors are numpy uint16 bit patterns, F32 vectors numpy uint32 bit patterns ("bf16", "f32").
  A partial sum of squares is (sum, e): value = sum * 2^(2*e - 316), e the largest biased exponent
  of the values summed (bf16 and f32 exponents have the same bias, so the pair means the same for
  both input formats). sum < 2^78 for one die, < 2^81 merged.
  1/sqrt is (R, er): value = R * 2^er, R < 2^48 (RW = 33 + RX bits, RX = 15), truncated.
  Subnormal inputs count as zero; results below the smallest normal flush to (signed) zero;
  infinities and NaN are not modelled (the exponent field wraps), as in the RTL.

What is exact and what is truncated
  ssq_partial   every square whose bits lie within 64 bits below 2^(2*e - 254 + 2) (the top of the
                largest possible square of this share) is added exactly; lower bits of a small
                square are dropped (floor). bf16: squares are 16 bits, window 48 bits below the
                largest square's LSB. f32: squares are 48 bits, window 16 bits below it. So a
                bf16 value at least 2^-24 times the largest, or an f32 value at least 2^-8 times
                the largest, is squared and added without loss; the loss from all smaller values
                together is below 2^-49 of the largest square.
  ssq_merge     partials are aligned to the largest e (floor) and added.
  rsqrt         R = floor(2^K / floor(sqrt(v))), v the 64-bit-normalized sum plus eps aligned in a
                66-bit window, K = 94: relative error below 2^-45.
  norm_mul      x * R * w is formed exactly (bf16 x: 8 x 48 x 24 bits; f32 x: 24 x 48 x 24 bits)
                and rounded once, to nearest even, to bf16 or f32.
  combine       the eight products on_k * w_k are added exactly inside a window 100 bits below the
                top of the largest (lower bits of a term are dropped) and rounded once to bf16;
                plus sn, rounded once to bf16.
  resgate       bg * (y * R * n) + rg * h exactly inside a 200-bit window, rounded once to f32.
  relu2         exact square of the 8-bit significand, rounded once to bf16.
  row_round     accumulator -> f32 (nearest even) -> bf16 (nearest even), stream64's double rounding.

Run `python elem_fx.py [FUNC_NPZ [NTOK [H_EMB_NPY]]]` for selftest(): the models against stream64's
float32 formulas (rmsnorm, gate, bf16) on random
vectors and, with FUNC_NPZ (a trace of real values, not included), against the
trace's own values on real ones.
"""
import numpy as np

RX = 15
RW = 33 + RX
SSQ_SW = 78                   # one die's sum (bits)
EPS_BITS = 0x2B8CBCCC         # float32(1e-12), the checkpoint's rms_norm_eps (config.json; stream64.EPS)

__all__ = ["RX", "RW", "ssq_partial", "ssq_merge", "rsqrt", "rsqrt_se", "norm_mul", "combine", "resgate", "relu2",
           "row_round", "row_round_f32", "row_round_once", "pack_partial", "unpack_partial", "act_quant_token", "norm",
           "selftest", "f32_bits", "bf16_to_f32"]


# ------------------------------------------------------------------ helpers
def f32_bits(x):
    """float32 array (or scalar) -> uint32 bit patterns."""
    return np.ascontiguousarray(x, np.float32).view(np.uint32)


def bf16_to_f32(b):
    """bf16 bit patterns -> float32 values."""
    return (np.asarray(b).astype(np.uint32) << 16).view(np.float32)


def _eps_bits(eps):
    if isinstance(eps, (float, np.floating)):
        return int(np.float32(eps).view(np.uint32))
    return int(eps)


def _fp_round(s, m, e, st, f32):
    """moe_fp_pkg::fp_round: round (-1)^s * m * 2^e (st: sticky bits below m) to nearest even."""
    F = 23 if f32 else 7
    if m == 0:
        return (s << 31) if f32 else (s << 15)
    n = m.bit_length() - 1
    sh = n - F
    g = 0
    if sh > 0:
        q = m >> sh
        g = (m >> (sh - 1)) & 1
        if m & ((1 << (sh - 1)) - 1):
            st = 1
    else:
        q = m << (-sh)
    q += g & (st | (q & 1))
    ex = e + n
    if q >> (F + 1):
        q >>= 1
        ex += 1
    if ex + 127 <= 0:
        return (s << 31) if f32 else (s << 15)
    if f32:
        return (s << 31) | (((ex + 127) & 0xFF) << 23) | (q & 0x7FFFFF)
    return (s << 15) | (((ex + 127) & 0xFF) << 7) | (q & 0x7F)


def _align_sum(terms, MW, WIN):
    """moe_fp_pkg::align_sum: terms (s, m, e); returns (sign, magnitude, lsb exponent, inexact)."""
    top = None
    for s, m, e in terms:
        if m and (top is None or e + MW > top):
            top = e + MW
    if top is None:
        return 0, 0, 0, 0
    lsb = top - WIN
    acc = 0
    inexact = 0
    for s, m, e in terms:
        if not m:
            continue
        d = e - lsb
        if d >= 0:
            t = m << d
        else:
            t = 0 if -d >= 128 else m >> (-d)
            if -d >= 128 or (m & ((1 << (-d)) - 1)):
                inexact = 1
        acc = acc - t if s else acc + t
    return (1 if acc < 0 else 0), abs(acc), lsb, inexact


def _fields(bits, fmt):
    """-> (sign, biased exponent, significand with the hidden bit, exponent offset) as int64 arrays."""
    if fmt == "bf16":
        b = np.asarray(bits).astype(np.int64)
        return b >> 15, (b >> 7) & 0xFF, 0x80 | (b & 0x7F), 134
    if fmt == "f32":
        b = np.asarray(bits).astype(np.int64)
        return b >> 31, (b >> 23) & 0xFF, 0x800000 | (b & 0x7FFFFF), 150
    raise ValueError(f"format {fmt!r}: 'bf16' or 'f32'")


def _out(vals, fmt):
    return np.array(vals, dtype=np.uint32 if fmt == "f32" else np.uint16)


# ------------------------------------------------------------------ sum of squares
def ssq_partial(bits, fmt):
    """One die's partial of the sum of squares of its share (moe_vmax then moe_ssq).
    bits: the share (any length up to 16,384), fmt 'bf16' or 'f32'. Returns (sum, e).
    The result does not depend on the order or the chunking of the elements: each square is
    truncated on its own against the share's largest exponent e, and the sum is an integer."""
    _, ex, m, _ = _fields(bits, fmt)
    ex, m = ex.ravel(), m.ravel()
    if ex.size > 16384:
        raise ValueError("more than 16,384 values")
    win = 48 if fmt == "bf16" else 16
    nz = ex != 0
    if not nz.any():
        return 0, 0
    emax = int(ex[nz].max())
    sq = (m * m).astype(np.uint64)                     # < 2^48
    total = 0
    for e in np.unique(ex[nz]).tolist():
        sh = 2 * (e - emax) + win
        v = sq[nz & (ex == e)]
        if sh >= 0:
            total += int(v.sum(dtype=np.uint64)) << sh     # at most 16,384 * 2^48 < 2^64
        elif -sh < 64:
            total += int((v >> np.uint64(-sh)).sum(dtype=np.uint64))
    return total, emax


def ssq_merge(partials):
    """moe_ssq_merge: the dies' partials [(sum, e), ...] in rank order -> (sum, e), sum < 2^81."""
    emax = max(e for _, e in partials)
    total = 0
    for s, e in partials:
        total += s >> (2 * (emax - e))
    return total, emax


def pack_partial(sum_, e):
    """The 256-bit die-link word of a partial: bits 77:0 the sum, bits 87:80 e, the rest zero."""
    if not (0 <= sum_ < (1 << SSQ_SW) and 0 <= e < 256):
        raise ValueError("partial out of range")
    return sum_ | (e << 80)


def unpack_partial(word):
    return word & ((1 << SSQ_SW) - 1), (word >> 80) & 0xFF


def rsqrt(sum_, e, n, eps=EPS_BITS):
    """moe_rsqrt: (R, er) with R * 2^er ~ 1/sqrt(sum * 2^(2e - 316) / n + eps), truncated.
    n: the vector's length, a power of two (8,192). eps: f32 bit pattern (or a Python float)."""
    lg = n.bit_length() - 1
    if n != 1 << lg:
        raise ValueError("n must be a power of two")
    return rsqrt_se(sum_, 2 * e - 316 - lg, eps)


def rsqrt_se(S, se, eps=EPS_BITS):
    """moe_rsqrt on its ports: R * 2^er ~ 1/sqrt(S * 2^se + eps), S < 2^81, se a signed 16-bit integer."""
    eps = _eps_bits(eps)
    nb = S.bit_length() - 1                              # -1: zero
    if nb >= 63:
        m = S >> (nb - 63)
    elif nb >= 0:
        m = S << (63 - nb)
    else:
        m = 0
    em = se + nb - 63
    me = 0x800000 | (eps & 0x7FFFFF)
    ee = ((eps >> 23) & 0xFF) - 150
    top = em + 64 if (nb >= 0 and em + 64 > ee + 24) else ee + 24
    lsb = top - 66
    a = b = 0
    if nb >= 0:
        a = (m << (em - lsb)) if em >= lsb else (m >> (lsb - em))
    if (eps >> 23) & 0xFF:
        b = (me << (ee - lsb)) if ee >= lsb else (me >> (lsb - ee))
    v0 = a + b
    e0 = lsb
    if e0 & 1:
        v0 <<= 1
        e0 -= 1
    v = v0 << (2 * RX)
    ev2 = e0 - 2 * RX
    root = _isqrt(v)
    K = 64 + 2 * RX
    R = ((1 << K) // root) & ((1 << RW) - 1) if root else (1 << RW) - 1
    return R, -K - (ev2 >> 1)


def _isqrt(v):
    import math
    return math.isqrt(v)


# ------------------------------------------------------------------ per-element units
def norm_mul(x_bits, x_fmt, R, er, w_bits_f32, out_fmt):
    """moe_norm_mul: x * (R * 2^er) * w, exact product, rounded once to out_fmt ('bf16' or 'f32').
    x_fmt 'bf16' or 'f32' (the residual stream h is f32). w: f32 bit patterns, same length."""
    sx, ex, mx, off = _fields(x_bits, x_fmt)
    sw, ew, mw, _ = _fields(w_bits_f32, "f32")
    f32 = {"bf16": 0, "f32": 1}[out_fmt]
    s = (sx ^ sw).tolist()
    zero = ((ex == 0) | (ew == 0) | (R == 0)).tolist()
    a = (mx * mw).tolist()                               # < 2^48
    e = (ex - off + ew - 150 + er).tolist()
    out = [((si << 31) if f32 else (si << 15)) if zi else _fp_round(si, ai * R, ei, 0, f32)
           for si, zi, ai, ei in zip(s, zero, a, e)]
    return _out(out, out_fmt)


def combine(on_bits, w_bits, sn_bits, return_inexact=False):
    """moe_combine: routed = bf16(sum_k on_k * w_k), y = bf16(routed + sn).
    on_bits [K][n] bf16 (the chosen experts' normalized outputs), w_bits [K] bf16 routing weights,
    sn_bits [n] bf16. Returns (routed_bits, y_bits). The order of the K terms does not matter."""
    on = np.asarray(on_bits)
    K, n = on.shape
    so, eo, mo, _ = _fields(on, "bf16")
    sw, ew, mw, _ = _fields(np.asarray(w_bits).reshape(K, 1), "bf16")
    S = (so ^ sw).T.tolist()
    M = np.where((eo == 0) | (ew == 0), 0, mo * mw).T.tolist()
    E = (eo - 134 + ew - 134).T.tolist()
    ss, es, ms, _ = _fields(sn_bits, "bf16")
    ms = np.where(es == 0, 0, ms)
    ss, es, ms = ss.tolist(), (es - 134).tolist(), ms.tolist()
    routed, y, ix = [], [], []
    for c in range(n):
        rs, rm, re, i1 = _align_sum(list(zip(S[c], M[c], E[c])), 16, 100)
        r = _fp_round(rs, rm, re, 0, 0)
        routed.append(r)
        er_ = (r >> 7) & 0xFF
        t0 = (r >> 15, (0x80 | (r & 0x7F)) if er_ else 0, er_ - 134)
        rs, rm, re, i2 = _align_sum((t0, (ss[c], ms[c], es[c])), 8, 100)
        y.append(_fp_round(rs, rm, re, 0, 0))
        ix.append(i1 | i2)
    if return_inexact:                                   # the RTL's inexact flag: a term lost bits below a window
        return _out(routed, "bf16"), _out(y, "bf16"), np.array(ix, np.uint8)
    return _out(routed, "bf16"), _out(y, "bf16")


def resgate(bg_bits, y_bits, y_fmt, R, er, n_bits, rg_bits, h_bits, return_inexact=False):
    """moe_resgate: h' = bg * (y * R * 2^er * n) + rg * h, rounded once to f32.
    y: the branch (ao, dn or the MoE's y), bf16 (y_fmt 'f32' has no RTL unit and is refused);
    bg, n, rg, h: f32 bit patterns. Returns f32 bit patterns."""
    if y_fmt != "bf16":
        raise NotImplementedError("moe_resgate takes a bf16 branch only (every branch of the step is bf16)")
    sy, ey, my, _ = _fields(y_bits, "bf16")
    sn, en, mn, _ = _fields(n_bits, "f32")
    sb, eb, mb, _ = _fields(bg_bits, "f32")
    sr, er_, mr, _ = _fields(rg_bits, "f32")
    sh, eh, mh, _ = _fields(h_bits, "f32")
    s0 = (sy ^ sn ^ sb).tolist()
    z0 = ((ey == 0) | (en == 0) | (eb == 0) | (R == 0)).tolist()
    a0 = (my * mn).tolist()                              # 32 bits
    b0 = mb.tolist()
    e0 = (ey - 134 + er + en - 150 + eb - 150).tolist()
    s1 = (sr ^ sh).tolist()
    m1 = np.where((er_ == 0) | (eh == 0), 0, mr * mh).tolist()
    e1 = (er_ - 150 + eh - 150).tolist()
    out, ix = [], []
    for i in range(len(s0)):
        m0 = 0 if z0[i] else a0[i] * R * b0[i]
        rs, rm, re, i1 = _align_sum(((s0[i], m0, e0[i]), (s1[i], m1[i], e1[i])), 56 + RW, 200)
        out.append(_fp_round(rs, rm, re, 0, 1))
        ix.append(i1)
    if return_inexact:
        return _out(out, "f32"), np.array(ix, np.uint8)
    return _out(out, "f32")


def norm(x_bits, x_fmt, w_bits_f32, out_fmt, eps=EPS_BITS, dies=8):
    """Convenience: a whole RMSNorm as the eight dies do it (partials of equal shares in rank
    order, merge, 1/sqrt, multiply). Returns (bits, (R, er))."""
    x = np.asarray(x_bits)
    R, er = rsqrt(*ssq_merge([ssq_partial(p, x_fmt) for p in np.split(x, dies)]), x.size, eps)
    return norm_mul(x, x_fmt, R, er, w_bits_f32, out_fmt), (R, er)


# ------------------------------------------------------------------ moe_vec units
def relu2(u_bits):
    """relu2_bf16: bf16(max(u, 0)^2) for bf16 u."""
    u = np.asarray(u_bits).astype(np.int64)
    ex = (u >> 7) & 0xFF
    p = (0x80 | (u & 0x7F)) ** 2                         # [2^14, 2^16)
    hi = p >> 15
    sig = np.where(hi == 1, p, p << 1)
    e = 2 * (ex - 127) + hi
    t = (sig >> 8) + (((sig >> 7) & 1) & (((sig & 0x7F) != 0) | ((sig >> 8) & 1)))
    c = t >> 8
    t = np.where(c == 1, t >> 1, t)
    e = e + c
    y = (((e + 127) & 0xFF) << 7) | (t & 0x7F)
    y = np.where(e + 127 <= 0, 0, y)                     # a square below 2^-126 flushes to +0 (no range error)
    return np.where(((u >> 15) == 0) & (ex != 0), y, 0).astype(np.uint16)


def relu2_overflow(u_bits):
    """relu2_bf16's range_err (overflow only): a positive normal u whose rounded square is at or above 2^128."""
    u = np.asarray(u_bits).astype(np.int64)
    ex = (u >> 7) & 0xFF
    p = (0x80 | (u & 0x7F)) ** 2
    hi = p >> 15
    sig = np.where(hi == 1, p, p << 1)
    e = 2 * (ex - 127) + hi
    t = (sig >> 8) + (((sig >> 7) & 1) & (((sig & 0x7F) != 0) | ((sig >> 8) & 1)))
    e = e + (t >> 8)
    return ((u >> 15) == 0) & (ex != 0) & (e + 127 >= 255)


def row_round_f32(acc, lsb):
    """row_round's f32: a row accumulator (signed integer, |acc| < 2^52) with LSB 2^lsb -> f32 bits,
    nearest even. acc and lsb: integers or integer arrays."""
    a = np.asarray(acc, dtype=np.int64)
    k = np.asarray(lsb, dtype=np.int64)
    mag = np.abs(a)
    n = np.frexp(mag.astype(np.float64))[1].astype(np.int64)     # bit length (exact below 2^53)
    r = np.maximum(n - 24, 0)
    sig = np.where(n <= 24, mag << np.maximum(24 - n, 0), mag >> r)
    g = np.where(r > 0, (mag >> np.maximum(r - 1, 0)) & 1, 0)
    s = np.where(r > 1, (mag & ((np.int64(1) << np.maximum(r - 1, 0)) - 1)) != 0, False)
    sig = sig + (g & (s | (sig & 1)))
    e = k + n - 1
    c = sig >> 24
    sig = np.where(c == 1, sig >> 1, sig)
    e = e + c
    sg = (a < 0).astype(np.int64) << 31
    f = sg | (((e + 127) & 0xFF) << 23) | (sig & 0x7FFFFF)
    f = np.where(e + 127 <= 0, sg, f)                    # below 2^-126 after rounding: the signed zero
    return np.where(n == 0, 0, f).astype(np.uint32)


def row_round(acc, lsb):
    """row_round: accumulator -> f32 -> bf16 bits (both nearest even; stream64's double rounding)."""
    f = np.asarray(row_round_f32(acc, lsb)).astype(np.int64)                 # int64: also for numpy 1.x scalars
    return ((f + 0x7FFF + ((f >> 16) & 1)) >> 16).astype(np.uint16)


def row_round_once(acc, lsb):
    """row_round's bf16_once: the accumulator acc * 2^lsb rounded ONCE to bf16 (nearest even), as
    fx_bf16 with out="bf16" (fx_kernel.c round_bf16, fx_bf16.bf16_round_exact) whenever the result is a
    normal bf16 number above 2^-126; 0 for acc = 0. Underflow: a result whose rounded exponent is below
    -126 is the signed zero (fx_bf16 would return a subnormal). Overflow
    is not modelled (the exponent field wraps; the RTL raises range_err, see row_round_overflow). Any int64 acc
    but -2^63; the RTL's row_round takes AW = 48 bits."""
    a = np.asarray(acc, dtype=np.int64)
    k = np.asarray(lsb, dtype=np.int64)
    mag = np.abs(a)
    n = np.frexp(mag.astype(np.float64))[1].astype(np.int64)     # bit length ...
    n = n - ((n > 0) & ((mag >> np.maximum(n - 1, 0)) == 0))     # ... exact past 2^53 (the conversion can round up)
    r = np.maximum(n - 8, 0)
    q = np.where(n <= 8, mag << np.maximum(8 - n, 0), mag >> r)
    g = np.where(r > 0, (mag >> np.maximum(r - 1, 0)) & 1, 0)
    s = np.where(r > 1, (mag & ((np.int64(1) << np.maximum(r - 1, 0)) - 1)) != 0, False)
    q = q + (g & (s | (q & 1)))
    c = q >> 8
    q = np.where(c == 1, q >> 1, q)
    e = k + n - 1 + c
    sg = (a < 0).astype(np.int64) << 15
    b = sg | (((e + 127) & 0xFF) << 7) | (q & 0x7F)
    b = np.where(e + 127 <= 0, sg, b)                    # underflow flushes to the signed zero
    return np.where(n == 0, 0, b).astype(np.uint16)


def row_round_overflow(acc, lsb):
    """row_round's range_err (overflow only): acc != 0 and acc * 2^lsb rounded to f32 (24 bits) or to bf16
    once (8 bits), exponent unbounded, is at or above 2^128, or the f32 rounded on to bf16 (row_round's bf16, the
    FP4 rows' double rounding) is (+-Inf: an f32 just below 2^128 that rounds up)."""
    a = np.asarray(acc, dtype=np.int64)
    k = np.asarray(lsb, dtype=np.int64)
    mag = np.abs(a)
    n = np.frexp(mag.astype(np.float64))[1].astype(np.int64)
    n = n - ((n > 0) & ((mag >> np.maximum(n - 1, 0)) == 0))
    out = np.zeros(np.broadcast(a, k).shape, bool)
    for w in (24, 8):                                    # the f32 rounding and the bf16_once rounding
        r = np.maximum(n - w, 0)
        q = np.where(n <= w, mag << np.maximum(w - n, 0), mag >> r)
        g = np.where(r > 0, (mag >> np.maximum(r - 1, 0)) & 1, 0)
        s = np.where(r > 1, (mag & ((np.int64(1) << np.maximum(r - 1, 0)) - 1)) != 0, False)
        q = q + (g & (s | (q & 1)))
        e = k + n - 1 + (q >> w)
        out |= (n > 0) & (e + 127 >= 255)
    f = np.asarray(row_round_f32(np.where(out, 0, a), k)).astype(np.int64)    # in range: its bits are exact
    bd = ((f + 0x7FFF + ((f >> 16) & 1)) >> 16) & 0xFFFF
    out |= (n > 0) & (((bd >> 7) & 0xFF) == 0xFF)
    return out


def row_scale(f_bits, s_bits):
    """ergo_row_scale (rtl/ergo_vec.sv), bit for bit: returns (bf16 bits, range_err). f is row_round's f32 (a normal
    number or a signed zero), s the row's scale s_r. p = f * s rounded once to f32 (nearest even, exponent
    unbounded); out = bf16(p) (top 16 bits, ties to even). An f with exponent field 0 gives the zero with the sign of
    f (the sign of s is not used); a p below 2^-126 gives the zero with the sign of f * s. range_err: f (unless zero) has exponent field 255, s has exponent field 0
    or 255, or p or out has exponent field 255 or more (overflow). Underflow is not a range error."""
    f = np.asarray(f_bits).astype(np.int64)
    s = np.asarray(s_bits).astype(np.int64)
    fe, se = (f >> 23) & 0xFF, (s >> 23) & 0xFF
    fz = fe == 0
    sg = ((f >> 31) ^ np.where(fz, 0, s >> 31)) & 1                      # a zero f: its own sign
    p = (0x800000 | (f & 0x7FFFFF)) * (0x800000 | (s & 0x7FFFFF))          # [2^46, 2^48)
    e = fe + se - 127
    hi = (p >> 47) & 1
    m = np.where(hi == 1, p >> 24, p >> 23) & 0xFFFFFF
    g = np.where(hi == 1, (p >> 23) & 1, (p >> 22) & 1)
    st = np.where(hi == 1, (p & ((1 << 23) - 1)) != 0, (p & ((1 << 22) - 1)) != 0)
    mr = m + (g & (st | (m & 1)))
    c = mr >> 24
    eb = e + hi + c
    pb = (sg << 31) | ((eb & 0xFF) << 23) | (np.where(c == 1, mr >> 1, mr) & 0x7FFFFF)
    b = ((pb + 0x7FFF + ((pb >> 16) & 1)) >> 16) & 0xFFFF
    bad = ~fz & ((fe == 0xFF) | (se == 0) | (se == 0xFF))
    rng = ~fz & (bad | (eb >= 255) | ((eb > 0) & (((b >> 7) & 0xFF) == 0xFF)))
    out = np.where(fz | (eb <= 0), sg << 15, b)
    return out.astype(np.uint16), rng


def act_quant_token(x_bits):
    """act_quant128 over a whole vector (one exponent per token, the FP4 experts' input codes):
    returns (int16 codes, emax); x = code * 2^(emax - 127 - 14)."""
    x = np.asarray(x_bits).astype(np.int64)
    ex = (x >> 7) & 0xFF
    m = 0x80 | (x & 0x7F)
    emax = int(ex.max()) if x.size else 0
    d = emax - ex
    r = np.clip(d - 7, 1, 8)
    t = m >> r
    g = (m >> (r - 1)) & 1
    s = (m & ((1 << (r - 1)) - 1)) != 0
    mag = np.where(d <= 7, m << np.maximum(7 - d, 0), np.where(d > 15, 0, t + (g & (s | (t & 1)))))
    mag = np.where((ex == 0) | (emax == 0), 0, mag)
    return np.where(x >> 15, -mag, mag).astype(np.int16), emax


# ------------------------------------------------------------------ selftest against stream64's float formulas
def _s64_bf16(x):                                        # stream64.bf16
    x = np.ascontiguousarray(x, dtype=np.float32)
    u = x.view(np.uint32)
    r = ((u >> 16) & 1) + np.uint32(0x7FFF)
    return ((u + r) & np.uint32(0xFFFF0000)).view(np.float32)


def _s64_rmsnorm(x, w, eps):                             # stream64.rmsnorm
    x = x.astype(np.float32, copy=False)
    return x / np.sqrt(np.mean(x * x, axis=-1, keepdims=True) + np.float32(eps)) * w


def _b16(x):
    return (np.ascontiguousarray(x, np.float32).view(np.uint32) >> 16).astype(np.uint16)


def _ulps(a, b, bits):
    """distance in units in the last place between two bit-pattern arrays (sign-magnitude order)."""
    top = 1 << (bits - 1)
    a, b = np.asarray(a).astype(np.int64), np.asarray(b).astype(np.int64)
    ka = np.where(a & top, -(a & (top - 1)), a)
    kb = np.where(b & top, -(b & (top - 1)), b)
    return np.abs(ka - kb)


class _Tally:
    def __init__(self, name):
        self.name, self.n, self.hist, self.model_nearer, self.float_nearer = name, 0, {}, 0, 0

    def add(self, d, model_err=None, float_err=None):
        self.n += d.size
        for v, c in zip(*np.unique(d[d > 0], return_counts=True)):
            self.hist[int(v)] = self.hist.get(int(v), 0) + int(c)
        if model_err is not None:
            bad = d > 0
            self.model_nearer += int((model_err[bad] < float_err[bad]).sum())
            self.float_nearer += int((float_err[bad] < model_err[bad]).sum())

    def line(self):
        bad = sum(self.hist.values())
        it = sorted(self.hist.items())
        h = " ".join(f"{k}:{v}" for k, v in it[:4]) or "-"
        if len(it) > 4:
            h += f" more:{sum(v for _, v in it[4:])}"
        return (f"{self.name:<44s} outputs {self.n:>9d}  differ {bad:>6d} ({bad / max(self.n, 1):.2e})  "
                f"largest {max(self.hist, default=0)} ulp  [ulp:count {h}]  nearer to float64: model {self.model_nearer}, "
                f"float32 {self.float_nearer}")


def _check_norm(t, x_bits, fmt, w, eps, out_fmt="bf16"):
    """One norm, model against float32, with a float64 evaluation to say which is nearer."""
    xf = bf16_to_f32(x_bits) if fmt == "bf16" else np.asarray(x_bits).view(np.float32)
    got, (R, er) = norm(x_bits, fmt, f32_bits(w), out_fmt, _eps_bits(eps))
    ref32 = _s64_rmsnorm(xf, w, eps)
    x64 = xf.astype(np.float64)
    ex = x64 / np.sqrt(np.mean(x64 * x64) + float(np.float32(eps))) * w.astype(np.float64)
    if out_fmt == "bf16":
        ref = _b16(_s64_bf16(ref32))
        t.add(_ulps(got, ref, 16), np.abs(bf16_to_f32(got).astype(np.float64) - ex), np.abs(bf16_to_f32(ref).astype(np.float64) - ex))
    else:
        ref = f32_bits(ref32)
        t.add(_ulps(got, ref, 32), np.abs(got.view(np.float32).astype(np.float64) - ex), np.abs(ref32.astype(np.float64) - ex))
    r_exact = 1.0 / np.sqrt(np.mean(x64 * x64) + float(np.float32(eps)))
    return got, (R, er), abs(R * 2.0 ** er / r_exact - 1.0)


def _check_gate(t, y_bits, h_bits, n, bg, rg, eps, ref_bits=None):
    """One residual gate, model against float32 (stream64.gate's formula, or ref_bits when given).
    Returns (model bits, largest difference relative to the larger of the two gate terms)."""
    yf = bf16_to_f32(y_bits)
    hf = np.asarray(h_bits).view(np.float32)
    R, er = rsqrt(*ssq_merge([ssq_partial(p, "bf16") for p in np.split(np.asarray(y_bits), 8)]), yf.size, _eps_bits(eps))
    got = resgate(f32_bits(bg), y_bits, "bf16", R, er, f32_bits(n), f32_bits(rg), h_bits)
    if ref_bits is None:
        ref = (bg * _s64_rmsnorm(yf, n, eps) + rg * hf).astype(np.float32)    # stream64.gate
    else:
        ref = np.asarray(ref_bits).view(np.float32)
    y64 = yf.astype(np.float64)
    t1 = bg.astype(np.float64) * (y64 / np.sqrt(np.mean(y64 * y64) + float(np.float32(eps))) * n.astype(np.float64))
    t2 = rg.astype(np.float64) * hf.astype(np.float64)
    ex = t1 + t2
    gf = got.view(np.float32).astype(np.float64)
    t.add(_ulps(got, f32_bits(ref), 32), np.abs(gf - ex), np.abs(ref.astype(np.float64) - ex))
    rel = np.abs(gf - ref.astype(np.float64)) / np.maximum(1e-30, np.maximum(np.abs(t1), np.abs(t2)))
    return got, float(rel.max())


def selftest(real=None, ntok=4, nrand=8, seed=488, verbose=True):
    """The models against stream64's float32 formulas. real: an optional dict of arrays from
    a trace of real values (not included). Returns the list of report lines; the largest difference of each
    unit in ulps is in each line. The float32 formulas round two to four times where the units
    round once, so differences of one ulp are expected; 'nearer to float64' says which side is
    closer to a double-precision evaluation on the outputs that differ."""
    rng = np.random.default_rng(seed)
    H = 8192
    eps = np.float32(real["eps"]) if real is not None and "eps" in real else np.uint32(EPS_BITS).view(np.float32)
    assert _eps_bits(eps) == EPS_BITS, "the trace's eps is not the checkpoint's"
    lines = []
    worst_r = 0.0

    # --- unit identities
    assert unpack_partial(pack_partial(123456789 << 40, 131)) == (123456789 << 40, 131)
    for fmt in ("bf16", "f32"):
        x = rng.standard_normal(H).astype(np.float32) * np.float32(3.7)
        xb = _b16(_s64_bf16(x)) if fmt == "bf16" else f32_bits(x)
        s, e = ssq_merge([ssq_partial(p, fmt) for p in np.split(xb, 8)])
        xf = (bf16_to_f32(xb) if fmt == "bf16" else x).astype(np.float64)
        from fractions import Fraction
        exact = sum(Fraction(float(v)) ** 2 for v in xf)
        got = Fraction(s) * Fraction(2) ** (2 * e - 316)
        assert 0 <= exact - got <= exact * Fraction(1, 1 << 48), "sum of squares outside its window"
        # the same sum from one share of 8,192 (a different chunking) agrees to the truncation bound
        s1, e1 = ssq_partial(xb, fmt)
        assert e1 == e and 0 <= s1 - s < 8 * 8192
    u = rng.integers(0, 1 << 16, 4096).astype(np.uint16)
    u = u[((u >> 7) & 0xFF > 66) & ((u >> 7) & 0xFF < 188)]         # squares inside the normal range
    assert np.array_equal(relu2(u), _b16(_s64_bf16(np.maximum(bf16_to_f32(u), 0) ** 2))), "relu2"
    acc = rng.integers(-(1 << 47), 1 << 47, 4096)
    acc[:64] = rng.integers(-300, 300, 64)
    ref = _b16(_s64_bf16((acc.astype(np.float64) * 2.0 ** -30).astype(np.float32)))
    assert np.array_equal(row_round(acc, -30), ref), "row_round"
    # one rounding: the definition (fx_bf16.bf16_round_exact, quoted) on the same accumulators
    def e2d_round(num, den_pow):
        import math
        if num == 0:
            return 0.0
        neg, a_ = num < 0, abs(num)
        shift = a_.bit_length() - 8
        if den_pow + shift < -133:
            shift = -133 - den_pow
        if shift <= 0:
            q_, te = a_, den_pow
        else:
            q_, rem, half = a_ >> shift, a_ & ((1 << shift) - 1), 1 << (shift - 1)
            if rem > half or (rem == half and q_ & 1):
                q_ += 1
            te = den_pow + shift
        v = math.ldexp(float(q_), te)
        return -v if neg else v
    acc2 = np.concatenate([acc, (rng.integers(1, 256, 512) << rng.integers(0, 40, 512)) + rng.integers(-1, 2, 512),
                           ((2 * rng.integers(64, 128, 512) + 1) << 23) * rng.choice([-1, 1], 512)])   # near ties, exact ties
    lsb2 = rng.integers(-60, 20, acc2.size)
    ref1 = _b16(np.array([e2d_round(int(v), int(l)) for v, l in zip(acc2, lsb2)], np.float32))
    assert np.array_equal(row_round_once(acc2, lsb2), ref1), "row_round_once"
    n_two = int((row_round_once(acc2, lsb2) != row_round(acc2, lsb2)).sum())
    xq = _b16(_s64_bf16(rng.standard_normal(H).astype(np.float32)))
    q, em = act_quant_token(xq)
    xf = bf16_to_f32(xq).astype(np.float64)
    exq = np.ceil(np.log2(np.abs(xf).max() / 32767.0))
    assert em - 127 - 14 == exq and np.array_equal(q, np.clip(np.rint(xf / np.exp2(exq)), -32767, 32767)), "act_quant_token"
    lines.append("identities: partial word, sum of squares within its window (bf16, f32), relu2, row_round, "
                 "act_quant_token equal to stream64's formulas: OK")
    lines.append(f"row_round_once equal to bf16_round_exact on {acc2.size} accumulators: OK "
                 f"(the two-rounding row_round differs from it on {n_two} of them)")

    tal = {}
    worst_gate = {}
    for i in range(nrand):
        scale = np.float32(10.0 ** rng.uniform(-3, 3))
        x = rng.standard_normal(H).astype(np.float32) * scale
        if i % 3 == 2:                                   # a few outliers, as in real residual streams
            x[rng.integers(0, H, 6)] *= np.float32(200.0)
        w = (1 + 0.5 * rng.standard_normal(H)).astype(np.float32)
        for fmt, out_fmt in (("f32", "bf16"), ("bf16", "bf16"), ("f32", "f32")):
            xb = f32_bits(x) if fmt == "f32" else _b16(_s64_bf16(x))
            key = f"norm {fmt} -> {out_fmt} (random)"
            _, _, rr = _check_norm(tal.setdefault(key, _Tally(key)), xb, fmt, w, eps, out_fmt)
            worst_r = max(worst_r, rr)
        # combine: 8 normalized expert outputs, weights summing to 2 sqrt 2, a shared term
        on = _b16(_s64_bf16(rng.standard_normal((8, H)).astype(np.float32) * w))
        wt = rng.uniform(0.05, 1.0, 8)
        wt = _b16(_s64_bf16((wt / wt.sum() * 2.8284271247461903).astype(np.float32)))
        sn = _b16(_s64_bf16(rng.standard_normal(H).astype(np.float32)))
        routed, y = combine(on, wt, sn)
        accf = np.zeros(H, np.float32)
        for k in range(8):
            accf += bf16_to_f32(on[k]) * bf16_to_f32(wt[k])
        rref = _b16(_s64_bf16(accf))
        ex = (bf16_to_f32(on).astype(np.float64) * bf16_to_f32(wt).astype(np.float64)[:, None]).sum(0)
        tal.setdefault("c1", _Tally("combine: routed (random)")).add(
            _ulps(routed, rref, 16), np.abs(bf16_to_f32(routed) - ex), np.abs(bf16_to_f32(rref) - ex))
        yref = _b16(_s64_bf16(bf16_to_f32(routed) + bf16_to_f32(sn)))      # from the model's own routed
        ey = bf16_to_f32(routed).astype(np.float64) + bf16_to_f32(sn).astype(np.float64)
        tal.setdefault("c2", _Tally("combine: y = routed + sn (random)")).add(
            _ulps(y, yref, 16), np.abs(bf16_to_f32(y) - ey), np.abs(bf16_to_f32(yref) - ey))
        # gate: a bf16 branch against an f32 residual
        g = rng.standard_normal(H).astype(np.float32)
        bg = (1 / (1 + np.exp(-g))).astype(np.float32)
        rg = (np.sqrt(1 + bg) * np.exp(-0.5 * np.logaddexp(0, g))).astype(np.float32)
        yb = _b16(_s64_bf16(rng.standard_normal(H).astype(np.float32) * np.float32(0.3)))
        key = "residual gate, bf16 branch, f32 h (random)"
        _, rel = _check_gate(tal.setdefault(key, _Tally(key)), yb, f32_bits(x), w, bg, rg, eps)
        worst_gate[key] = max(worst_gate.get(key, 0.0), rel)
    if real is not None:
        # against the trace itself (stream64's own results, computed in its batch shapes).
        # h_emb: the token rows of the f32 embedding (the trace's 'emb' keeps only their top 16 bits).
        for hin, wn, out in (("h_emb", "a0_n_in", "a0_xn"), ("a0_h", "f0_n_ff", "f0_x"), ("f0_h", "a1_n_in", "a1_xn")):
            if hin not in real or out not in real:
                continue
            key = f"norm f32 -> bf16, real: {out} from {hin}"
            t = tal.setdefault(key, _Tally(key))
            for i in range(min(ntok, real[hin].shape[0])):
                hb = f32_bits(real[hin][i])
                got, (R, er) = norm(hb, "f32", f32_bits(real[wn]), "bf16", _eps_bits(eps))
                x64 = real[hin][i].astype(np.float64)
                ex = x64 / np.sqrt(np.mean(x64 * x64) + float(eps)) * real[wn].astype(np.float64)
                t.add(_ulps(got, real[out][i], 16), np.abs(bf16_to_f32(got) - ex), np.abs(bf16_to_f32(real[out][i]) - ex))
        for br, hin, n, pre in (("a0_ao", "h_emb", "a0_n_pa", "a0"), ("f0_d", "a0_h", "f0_n_pf", "f0"), ("a1_ao", "f0_h", "a1_n_pa", "a1")):
            if br not in real or hin not in real:
                continue
            key = f"residual gate, real: {pre}_h from {br} and {hin}"
            t = tal.setdefault(key, _Tally(key))
            for i in range(min(ntok, real[br].shape[0])):
                _, rel = _check_gate(t, real[br][i], f32_bits(real[hin][i]), real[n].astype(np.float32),
                                     real[pre + "_bg"].astype(np.float32), real[pre + "_rg"].astype(np.float32), eps,
                                     ref_bits=f32_bits(real[pre + "_h"][i]))
                worst_gate[key] = max(worst_gate.get(key, 0.0), rel)
    lines += [t.line() for t in tal.values()]
    for k, v in worst_gate.items():
        lines.append(f"{k}: largest difference relative to the larger of the two gate terms {v:.3e}")
    lines.append(f"1/sqrt (random norms): largest relative difference of R * 2^er from the float64 value: {worst_r:.3e}")
    if verbose:
        print("\n".join(lines))
    return lines


if __name__ == "__main__":
    import sys
    real = None
    if len(sys.argv) > 1:
        z = np.load(sys.argv[1])
        nt = int(sys.argv[2]) if len(sys.argv) > 2 else 4
        keep = ("a0_h", "f0_h", "a1_h", "a0_ao", "f0_d", "a1_ao", "a0_xn", "f0_x", "a1_xn")
        real = {k: (z[k][:nt] if k in keep else z[k]) for k in z.files
                if k in keep or k.endswith(("_n_in", "_n_pa", "_n_ff", "_n_pf", "_bg", "_rg"))}
        if len(sys.argv) > 3:                            # the f32 embedding rows of the trace's tokens, [T, 8192] .npy
            real["h_emb"] = np.load(sys.argv[3], mmap_mode="r")[:nt]
        selftest(real, ntok=nt)
    else:
        selftest()
    print("ELEM_FX_SELFTEST_DONE")
