"""BF16 decode arithmetic and exact reference checks."""
import ctypes
import hashlib
import math
import os
import subprocess
import sys

import numpy as np

BLOCK = 32


def head_bits(K, smax=255):
    return int(math.ceil(math.log2(K * smax * 32767))) + 1


def decode_bf16(bits):
    """uint16 BF16 patterns [R, K] -> (S int16 signed significand, E int16, count of inf/NaN)."""
    b = np.asarray(bits).astype(np.int32)
    eb = (b >> 7) & 0xFF
    man = b & 0x7F
    S = np.where(eb == 0, man, man | 0x80)
    S = np.where((b >> 15) == 1, -S, S).astype(np.int16)
    E = (np.where(eb == 0, 1, eb) - 134).astype(np.int16)
    return np.ascontiguousarray(S), np.ascontiguousarray(E), int((eb == 255).sum())


def row_top(S, E):
    """Etop per row: the largest E over nonzero significands (rows of zeros get the smallest E)."""
    return np.where(S != 0, E, np.int16(-134)).max(1).astype(np.int32)


def l1_msb(S_row, E_row):
    """ceil(log2(32767 * (1 + 2^-20) * sum |S| 2^E)) + 1 in exact integers; None for a row of zeros."""
    nz = S_row != 0
    if not nz.any():
        return None
    e = E_row[nz].astype(np.int64)
    emin = int(e.min())
    per_exp = np.bincount(e - emin, weights=np.abs(S_row[nz].astype(np.int64)).astype(np.float64))   # each < 2^53: exact
    total = sum(int(v) << i for i, v in enumerate(per_exp) if v)                                    # sum |S| 2^(E - emin)
    n = 32767 * total * ((1 << 20) + 1)                                                               # the bound times 2^(20 - emin)
    return emin + (n - 1).bit_length() - 20 + 1                                                       # ceil(log2 n) = (n - 1).bit_length()


def _l1_msb_float(S_row, E_row, etop):
    """The float64 form this module used until 2026-12-05 (kept for the regression check in the self-test)."""
    l1 = float((np.abs(S_row).astype(np.float64) * np.exp2((E_row.astype(np.int32) - etop).astype(np.float64))).sum())
    return None if l1 == 0 else int(etop) + int(math.ceil(math.log2(32767.0 * l1 * (1 + 2.0 ** -20)))) + 1


def row_msb(S, E, header):
    """The row header MSB[i] (see the module docstring). int32 [R]. "l1" and "mat" hold for any int16 S."""
    etop = row_top(S, E)
    worst = etop + head_bits(S.shape[1], max(255, int(np.abs(S.astype(np.int32)).max())))
    if header == "max":
        return worst
    if header == "mat":
        return np.full(S.shape[0], row_msb(S, E, "l1").max(), np.int32)
    assert header == "l1"
    out = np.empty(S.shape[0], np.int32)
    for i in range(S.shape[0]):
        v = l1_msb(S[i], E[i])
        out[i] = worst[i] if v is None else v
    return np.minimum(out, worst)


def codes(x, mode):
    """float [n, K] -> (c int16 [n, K], ex_tok int32 [n], exd int16 [n, K // 32] = ex_tok - ex_block)."""
    x = np.asarray(x, dtype=np.float64)
    n, K = x.shape
    if K % BLOCK or not np.isfinite(x).all():
        raise ValueError(f"inputs must be finite and a multiple of {BLOCK} wide (got K = {K})")

    def ex_of(amax):
        return np.where(amax > 0, np.ceil(np.log2(np.maximum(amax, 1e-300) / 32767.0)), 0.0)

    if mode == "token":
        ex = ex_of(np.abs(x).max(1))
        c = np.clip(np.rint(x / np.exp2(ex)[:, None]), -32767, 32767).astype(np.int16)
        return c, ex.astype(np.int32), np.zeros((n, K // BLOCK), np.int16)
    assert mode == "block"
    xb = x.reshape(n, K // BLOCK, BLOCK)
    exb = ex_of(np.abs(xb).max(2))
    c = np.clip(np.rint(xb / np.exp2(exb)[:, :, None]), -32767, 32767).astype(np.int16).reshape(n, K)
    # A token of zeros has no positive block; give it exponent 0 like mode "token".
    any_pos = (np.abs(xb).max(2) > 0)
    ex_tok = np.where(any_pos.any(1), np.where(any_pos, exb, -np.inf).max(1), 0.0)
    exd = np.where(any_pos, ex_tok[:, None] - exb, 0.0)
    return c, ex_tok.astype(np.int32), np.minimum(exd, 30000).astype(np.int16)


def _load_kernel():
    """Build fx_kernel.c once per source version (needs a C compiler) and load it."""
    src = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fx_kernel.c")
    tag = hashlib.sha256(open(src, "rb").read()).hexdigest()[:16]
    cache = os.environ.get("FX_BF16_CACHE", os.path.join(os.path.expanduser("~"), ".cache", "fx_bf16"))
    lib = os.path.join(cache, f"fx_kernel-{tag}.so")
    if not os.path.exists(lib):
        os.makedirs(cache, exist_ok=True)
        tmp = f"{lib}.{os.getpid()}.tmp"
        subprocess.run([os.environ.get("CC", "cc"), "-O3", "-shared", "-fPIC", "-o", tmp, src, "-lpthread", "-lm"], check=True)
        os.replace(tmp, lib)
    k = ctypes.CDLL(lib).fx_kernel
    P = ctypes.c_void_p
    k.argtypes = [P, P, P, P, P, P, ctypes.c_int64, ctypes.c_int64, ctypes.c_int, ctypes.c_int, ctypes.c_int64, ctypes.c_int64,
                  P, P, P, ctypes.c_int]
    k.restype = None
    return k


_KERNEL = None
RNDS = {"floor": 0, "rhu": 1, "floor2": 2, "rhu2": 3}     # kernel flags: bit 0 round half up, bit 1 two-stage shifts
THREADS = int(os.environ.get("FX_BF16_THREADS", os.cpu_count() or 1))


def _kernel(c, exd, ex_tok, S, shb, lsb_row, rhu, kind, t0, t1, out, acc_out):
    global _KERNEL
    if _KERNEL is None:
        _KERNEL = _load_kernel()
    for a, dt in ((c, np.int16), (exd, np.int16), (ex_tok, np.int32), (S, np.int16), (shb, np.int16), (lsb_row, np.int32)):
        assert a.dtype == dt and a.flags.c_contiguous
    R, K = S.shape
    assert c.shape[1] == K and exd.shape == (c.shape[0], K // BLOCK) and shb.shape == S.shape
    ptr = lambda a: a.ctypes.data_as(ctypes.c_void_p)       # noqa: E731
    _KERNEL(ptr(c), ptr(exd), ptr(ex_tok), ptr(S), ptr(shb), ptr(lsb_row), K, R, int(rhu), kind, t0, t1,
            ptr(out) if kind == 0 else None, ptr(out) if kind == 1 else None, ptr(acc_out) if kind == 2 else None, THREADS)


class Weights:
    """Decoded BF16 matrix, rows = outputs. Build once per matrix; reuse for every width."""

    def __init__(self, bits, header="l1", se=None, msb=None):
        """bits: uint16 BF16 patterns [R, K]. Or se=(S, E): any int16 significands and exponents with
        weight = S * 2^E (for example weights recoded to int16 per row); the header must then be "l1" or "mat".
        msb: with header "mat", the region's constant when these rows are only a part of the region (it must
        be at least every row's own "l1" bound)."""
        if se is None:
            self.S, self.E, self.bad = decode_bf16(bits)
        else:
            assert header in ("l1", "mat")
            self.S, self.E, self.bad = np.ascontiguousarray(se[0], np.int16), np.ascontiguousarray(se[1], np.int16), 0
        self.R, self.K = self.S.shape
        self.header = header
        self.etop = row_top(self.S, self.E)
        self.msb = row_msb(self.S, self.E, header)
        if msb is not None:
            if header != "mat" or int(msb) < int(row_msb(self.S, self.E, "l1").max()):
                raise ValueError("msb= needs header 'mat' and a constant no smaller than every row's own bound")
            self.msb = np.full(self.R, int(msb), np.int32)
        self.d = (self.msb[:, None] - self.E.astype(np.int32)).astype(np.int16)      # MSB - E, > 0 where S != 0
        self._shb = {}

    def shb(self, W):
        if W not in self._shb:
            self._shb = {W: np.ascontiguousarray((self.d.astype(np.int32) - W).astype(np.int16))}
        return self._shb[W]


def fx_bf16_matmul(x, w, acc_bits=62, mode="token", rnd="floor", out="bf16", tblock=64):
    """x float [n, K]; w a Weights. Returns float32 [n, R] (out "bf16": BF16 values), float64 (out "raw"),
    or (acc int64 [n, R], lsb int32 [n, R]) (out "acc")."""
    assert 36 <= acc_bits <= 62 and rnd in RNDS and out in ("bf16", "raw", "acc")
    assert w.K <= 32768                                    # the headers' margin covers K rounding steps of 2^-36
    if w.bad:
        raise ValueError(f"{w.bad} weights are infinity or NaN patterns; the lane has no rule for them")
    c, ex_tok, exd = (np.ascontiguousarray(a) for a in codes(x, mode))
    assert c.shape[1] == w.K and int(exd.min()) >= 0       # a block's scale is never above its token's
    n = c.shape[0]
    res = np.empty((n, w.R) if out != "acc" else (1, 1), np.float64 if out == "raw" else np.float32)
    acc = np.empty((n, w.R) if out == "acc" else (1, 1), np.int64)
    shb = w.shb(acc_bits)
    lsb_row = np.ascontiguousarray((w.msb - acc_bits).astype(np.int32))
    kind = {"bf16": 0, "raw": 1, "acc": 2}[out]
    for t0 in range(0, n, tblock):                         # token blocks keep the codes in cache
        _kernel(c, exd, ex_tok, w.S, shb, lsb_row, RNDS[rnd], kind, t0, min(n, t0 + tblock), res, acc)
    if out == "acc":
        return acc, lsb_row[None, :] + ex_tok[:, None]
    return res


def bf16_round_exact(num, den_pow):
    """num * 2^den_pow (Python int, int) -> nearest BF16 as float (ties to even)."""
    if num == 0:
        return 0.0
    neg, a = num < 0, abs(num)
    shift = a.bit_length() - 8
    if den_pow + shift < -133:
        shift = -133 - den_pow
    if shift <= 0:
        q, te = a, den_pow
    else:
        q, rem, half = a >> shift, a & ((1 << shift) - 1), 1 << (shift - 1)
        if rem > half or (rem == half and q & 1):
            q += 1
        te = den_pow + shift
    v = math.ldexp(float(q), te)
    return -v if neg else v


def exact_reference(x, bits, mode="token", acc_bits=None, rnd="floor", header="l1"):
    """The same definition in Python integers (slow). acc_bits None = the unbounded exact sum."""
    S, E, _ = decode_bf16(bits)
    c, ex_tok, exd = codes(x, mode)
    R, K = S.shape
    msb = row_msb(S, E, header)
    out = np.empty((c.shape[0], R), np.float32)
    for t in range(c.shape[0]):
        for i in range(R):
            if acc_bits is None:
                base = int(E[i].min()) + int(ex_tok[t]) - int(exd[t].max())
                acc = 0
                for j in range(K):
                    e = int(E[i, j]) + int(ex_tok[t]) - int(exd[t, j >> 5])
                    acc += (int(c[t, j]) * int(S[i, j])) << (e - base)
                out[t, i] = bf16_round_exact(acc, base)
            else:
                lsb = int(msb[i]) + int(ex_tok[t]) - acc_bits
                half_up, two = rnd.startswith("rhu"), rnd.endswith("2")

                def shr(v, sh):
                    if sh <= 0:
                        return v << (-sh)
                    return (v + (1 << (sh - 1))) >> sh if half_up else v >> sh

                acc = 0
                for b in range(K // BLOCK):
                    e = int(exd[t, b])
                    bs = 0
                    for j in range(BLOCK * b, BLOCK * b + BLOCK):
                        p = int(c[t, j]) * int(S[i, j])
                        if p:
                            bs += shr(p, int(msb[i]) - int(E[i, j]) - acc_bits + (0 if two else e))
                            assert abs(acc + bs) < 1 << (acc_bits - 1) and abs(bs) < 1 << (acc_bits - 1)
                    acc += shr(bs, e) if two else bs
                out[t, i] = bf16_round_exact(acc, lsb)
    return out


def _selftest():
    rng = np.random.default_rng(7)
    bad = 0
    cases = exact_cases = 0
    for trial in range(8):
        R, K, n = 5, 64 * (1 + trial % 2), 4
        # weights over a wide exponent range, with zeros, subnormals and both signs
        # (trials 6 and 7: spreads past 40 and 63 binades, for the kernel's long-shift branches)
        mag = np.ldexp(rng.uniform(1, 2, (R, K)), rng.integers(-8 - 3 * trial - (50 if trial >= 6 else 0), 3, (R, K)))
        wf = (mag * rng.choice([-1.0, 1.0], (R, K))).astype(np.float32)
        wf[rng.random((R, K)) < 0.05] = 0
        bits = (wf.view(np.uint32) >> 16).astype(np.uint16)
        if trial == 5:
            bits[0, :8] = np.array([1, 0x8001, 0x7F, 0x80, 0x8080, 0, 0x8000, 3], np.uint16)   # subnormals, zeros
        x = (rng.standard_normal((n, K)) * np.exp2(rng.integers(-6, 6, (n, 1)))).astype(np.float32)
        x[:, : K // 4] *= 2.0 ** (-9 if trial < 6 else -70)       # blocks of small activations
        if trial == 4:
            x[1] = 0
        S_, E_, _ = decode_bf16(bits)                              # the integer bound is the old float64 one here
        cases += 1
        if any(l1_msb(S_[i], E_[i]) != _l1_msb_float(S_[i], E_[i], row_top(S_, E_)[i]) for i in range(R)):
            bad += 1
            print("MISMATCH integer bound against the float64 form", trial)
        for header in ("max", "l1", "mat"):
            w = Weights(bits, header)
            for mode in ("token", "block"):
                for W in (36, 40, 48, 62):
                    for rnd in RNDS:
                        a = fx_bf16_matmul(x, w, W, mode, rnd)
                        b = exact_reference(x, bits, mode, W, rnd, header)
                        acc, lsb = fx_bf16_matmul(x, w, W, mode, rnd, out="acc")
                        r = np.array([[bf16_round_exact(int(acc[t, i]), int(lsb[t, i])) for i in range(R)] for t in range(n)], np.float32)
                        cases += 1
                        if not (np.array_equal(a.view(np.uint32), b.view(np.uint32)) and np.array_equal(r.view(np.uint32), b.view(np.uint32))
                                and int(np.abs(acc).max()) < 1 << (W - 1)):
                            bad += 1
                            print("MISMATCH", trial, header, mode, W, rnd, int((a != b).sum()))
                # when every product lands at or above the LSB, the bounded accumulator is the unbounded sum
                a = fx_bf16_matmul(x, w, 62, mode, "floor")
                b = exact_reference(x, bits, mode, None)
                if int((w.d[w.S != 0]).max()) + int(codes(x, mode)[2].max()) <= 62:
                    cases += 1
                    exact_cases += 1
                    if not np.array_equal(a.view(np.uint32), b.view(np.uint32)):
                        bad += 1
                        print("MISMATCH vs unbounded", trial, header, mode)
    print(f"selftest: {cases} cases ({exact_cases} against the unbounded sum), {bad} mismatches")
    return bad


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        sys.exit(1 if _selftest() else 0)
