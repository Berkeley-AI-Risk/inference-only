#!/usr/bin/env python3
"""Fixed-point golden model of the Ergo lane with per-32-block activation scales ( revision 2,
the design team). Pure numpy; no weights, no repository data.

Derived from two models in  the arithmetic reference (analysis/trillion-scale/e2c/ at an earlier revision):
  stream64.fx_matmul   int16 activation codes with ONE power-of-two scale per token, MXFP4 weights,
                       a W-bit row accumulator top-aligned to the row's largest E8M0 scale, blocks
                       below the LSB truncated (floor). This is revision 1's lane ( revision 1).
  noise_floor_blk.q16blk  the float version of per-block scales: int16 codes with one power-of-two
                       scale per 32-element block (aligned with the weights' E8M0 blocks), float64 sums.

Definitions (exact integers throughout; x is BF16, given as uint16 bit patterns):

  Quantizer.  E(x) is the biased BF16 exponent field, M(x) = 128 + mantissa (8-bit significand).
    Per block b of 32 elements: Eb = max E over the block (0 if the block is all zero).
    Per token: Etok = max over blocks of Eb (= revision 1's emax).
    code(x) = rint(M * 2^(E - Eref + 7)), half to even, Eref = Eb (per-block) or Etok (per-token).
    The code's unit is 2^(Eref - 141). For BF16 input this equals q16blk / fx_matmul's
    ex = ceil(log2(amax / 32767)), and |code| <= 32,640 (the clip at 32,767 never acts).
    BF16 subnormals are not expected (none in Ergo's activations) and are rejected.

  Weights.  m = 2 * E2M1 in [-12, 12] (integers), weight = m * 2^(e8 - 128), e8 the E8M0 byte.

  Block product.  s[r, b] = sum_{i in block b} m[r, i] * code[i]   (exact, |s| < 2^24)
    Its real value is s * 2^(e8[r, b] - 128) * 2^(Eb - 141).

  Accumulator (W = acc_bits, the same rule as revision 1, unchanged in both modes):
    C = ceil(log2(nb) + log2(32 * 12 * 32767)) + 1          (33 for nb = 256, 32 for nb = 128)
    lsb8[r] = max_b e8[r, b] + C - W                          (E8M0 units, as revision 1)
    The accumulator's LSB is 2^(lsb8 - 128) * 2^(Etok - 141): top-aligned to the row's largest
    weight scale AND the token's largest activation scale. Since e8 + Eb <= max e8 + Etok, the
    worst-case sum still fits W bits (the same bound as per-token).
    Block shift: sh[r, b] = e8[r, b] - lsb8[r] + d_b, with d_b = Eb - Etok (<= 0) in per-block
    mode and d_b = 0 in per-token mode.
    contribution = s << sh if sh >= 0, else floor(s / 2^-sh) (arithmetic right shift).
    A[r] = sum_b contribution (exact; fits W bits).
  Output.  value = A * 2^(lsb8 - 128 + Etok - 141), rounded once to float32 (nearest even), then to
    BF16 from the float32 (stream64's double rounding), exactly what row_round does.
  Per-token mode with these definitions is stream64.fx_matmul(acc_bits=W) bit for bit (checked by
  blk_vectors.py against fx_matmul itself).

  acc_bits=None: no truncation, sums in float64 (as q16blk; float64 is exact for the per-token case
  and within 2^-53 of the largest term otherwise; used for accuracy only, never as an RTL golden).
"""
import numpy as np

E2M1 = np.array([0, .5, 1, 1.5, 2, 3, 4, 6, -0., -.5, -1, -1.5, -2, -3, -4, -6], np.float64)
PROD_BITS = np.log2(32 * 12 * 32767)


def c_bits(nb):
    return int(np.ceil(np.log2(nb) + PROD_BITS)) + 1


def bf16_fields(xb):
    xb = np.asarray(xb, dtype=np.uint16).astype(np.int64)
    E = (xb >> 7) & 0xFF
    man = xb & 0x7F
    if ((E == 0) & (man != 0)).any():
        raise ValueError("BF16 subnormal input")
    M = np.where(E == 0, 0, 128 + man)
    S = np.where((xb >> 15) & 1, -1, 1)
    return S, E, M


def quantize(xb, per_block=True):
    """xb: uint16 [n, C] BF16 bits. Returns codes int64 [n, C], Eb int64 [n, C/32], Etok int64 [n]."""
    S, E, M = bf16_fields(xb)
    n, C = E.shape
    Eb = E.reshape(n, C // 32, 32).max(2)
    Etok = Eb.max(1)
    Eref = np.repeat(Eb, 32, axis=1) if per_block else np.repeat(Etok[:, None], C, axis=1)
    # M * 2^(E - Eref + 7): exact in float64 (M < 2^8), rint is half-to-even like act_quant_elem
    mag = np.rint(M.astype(np.float64) * np.exp2((E - Eref + 7).astype(np.float64)))
    codes = (S * mag).astype(np.int64)
    codes[E == 0] = 0
    return codes, Eb, Etok


def weights_m(blocks):
    b = np.asarray(blocks).astype(np.int64)
    m = np.empty((b.shape[0], b.shape[1] * 2), np.int64)
    m[:, 0::2], m[:, 1::2] = (2 * E2M1[b & 15]).astype(np.int64), (2 * E2M1[b >> 4]).astype(np.int64)
    return m


def fx_blk(xb, blocks, scales, acc_bits, per_block=True, stats=None):
    """y = x @ W.T. xb uint16 [n, C] BF16 bits; blocks [R, C/2] uint8; scales [R, C/32] uint8.
    Returns (f32 [n, R], A int64 [n, R] or None, lsb8 [R] or None, Etok [n])."""
    codes, Eb, Etok = quantize(xb, per_block)
    m = weights_m(blocks).astype(np.float64)
    e8 = np.asarray(scales).astype(np.int64)
    R, nb = e8.shape
    n = codes.shape[0]
    cf = codes.astype(np.float64)
    d = (Eb - Etok[:, None]) if per_block else np.zeros_like(Eb)
    d = np.where(Eb == 0, 0, d)                  # all-zero block: s = 0, any shift gives 0
    if acc_bits is None:
        y = np.zeros((n, R), np.float64)
        for b in range(nb):
            s = cf[:, 32 * b:32 * b + 32] @ m[:, 32 * b:32 * b + 32].T          # exact, < 2^24
            y += s * np.exp2((e8[None, :, b] - 128 + d[:, b:b + 1]).astype(np.float64))
        y = y * np.exp2((Etok - 141).astype(np.float64))[:, None]
        y[:, :] = np.where(Etok[:, None] == 0, 0.0, y)
        return y.astype(np.float32), None, None, Etok
    lsb8 = e8.max(1) + c_bits(nb) - acc_bits
    A = np.zeros((n, R), np.int64)
    for b in range(nb):
        s = (cf[:, 32 * b:32 * b + 32] @ m[:, 32 * b:32 * b + 32].T).astype(np.int64)
        sh = (e8[None, :, b] - lsb8[None, :]) + d[:, b:b + 1]                  # [n, R]
        left = np.clip(sh, 0, 62)
        right = np.clip(-sh, 0, 62)
        c = np.where(sh >= 0, np.left_shift(s, left), np.right_shift(s, right))
        if stats is not None:
            lost = (sh < 0) & ((s & ((np.int64(1) << right) - 1)) != 0)
            stats["blocks"] = stats.get("blocks", 0) + s.size
            stats["blocks_cut"] = stats.get("blocks_cut", 0) + int((sh < 0).sum())
            stats["blocks_lost_bits"] = stats.get("blocks_lost_bits", 0) + int(lost.sum())
        A += c
    lim = np.int64(1) << (acc_bits - 1)
    if (A >= lim).any() or (A < -lim).any():
        raise OverflowError("accumulator overflow: the top-alignment bound is violated")
    k = (lsb8[None, :] - 128 + Etok[:, None] - 141).astype(np.float64)
    y = A.astype(np.float64) * np.exp2(k)       # exact: |A| < 2^63 and fits in 53 bits for W <= 53
    if acc_bits > 53:
        raise ValueError("acc_bits > 53: float64 conversion would not be exact")
    return y.astype(np.float32), A, lsb8, Etok


def bf16_round(f):
    """float32 -> BF16 bits (ties to even), as stream64.bf16 and row_round."""
    u = np.ascontiguousarray(f, dtype=np.float32).view(np.uint32).astype(np.uint64)
    return (((u + 0x7FFF + ((u >> 16) & 1)) >> 16) & 0xFFFF).astype(np.uint16)


def bits_to_f32(b16):
    return (np.asarray(b16).astype(np.uint32) << 16).view(np.float32)


def relu2(u_f32):
    """bf16(max(bf16(u), 0)^2) as BF16 bits (stream64's moe(); relu2_bf16 in the RTL)."""
    ub = bits_to_f32(bf16_round(u_f32))
    return bf16_round(np.maximum(ub, 0) ** 2)
