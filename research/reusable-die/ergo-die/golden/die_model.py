"""Fixed-point tensor-parallel decode and per-rank word-stream writer.

It models DM_LAYERS layers (default 2). With more than two layers every layer from 1 on reads layer 1's weights, so a
run with DM_LAYERS=64 has the clock counts of the whole model but not its tokens. "stream64" in the comments is the
project's float32 model of Ergo; it isn't part of this release."""
import os
import sys

for _v in ("VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "FX_BF16_THREADS"):
    os.environ.setdefault(_v, "8")

import argparse  # noqa: E402
import decimal  # noqa: E402
import hashlib  # noqa: E402
import json  # noqa: E402
import math  # noqa: E402
import subprocess  # noqa: E402
from fractions import Fraction  # noqa: E402
import time  # noqa: E402

import numpy as np  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
ND, H, SH = 8, 8192, 1024             # dies, hidden, one die's share of an 8,192-channel vector
NQ, HD = 8, 128                       # query heads per die, head dimension
WIN = 512                             # sliding window (ring length)
ACC = 48                              # accumulator bits, BF16 lanes and FP4 lanes
LANE_RND = "rhu2"                     # the lane's alignment rounding (--rnd): "rhu2" (two-stage shift), "rhu" (one shift), ...
RNDS = ("rhu2", "rhu", "floor2", "floor")
NL = int(os.environ.get("DM_LAYERS", "2"))   # layers modelled; the head's stages carry layer id NL
# With DM_LAYERS = 64, layers 1..63 are byte copies of layer 1's regions, constants,
# router and biases. So layer L >= 1 reads layer 1's tensors here (WL), while everything that depends on the layer
# INDEX (sliding or global: (L + 1) % GLOBAL_EVERY; the record names; the collective's layer field) keeps L.
# The float-trace comparison and the rounding-form and gate reports stay on layers 0 and 1 (the trace has no more).


def WL(L):
    return L if L <= 1 else 1
S = FXB = BLK = ATT = ROPE = ELEM = RFX = None
T0 = time.time()


def log(*a):
    print(f"{time.strftime('%H:%M:%SZ', time.gmtime())} [{time.time() - T0:7.1f}s]", *a, flush=True)


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def load_models(args):
    """Load the checkpoint reader and numerical units shared by image and stream generation."""
    global S, FXB, BLK, ATT, ROPE, ELEM, RFX
    sys.path.insert(0, HERE)
    import ergo_checkpoint as S
    import fx_bf16 as FXB
    import blk_fx as BLK
    import attn_fx as ATT
    import rope_fx as ROPE
    import elem_fx as ELEM
    import router_fx as RFX
    S.configure(args.wdir)

def b16(x):
    """BF16-valued float32 -> uint16 bit patterns."""
    return (np.ascontiguousarray(x, np.float32).view(np.uint32) >> 16).astype(np.uint16)


def f16(u):
    """uint16 bit patterns -> float32, C-contiguous (numpy's float32 sums depend on the memory layout)."""
    return (np.ascontiguousarray(u).astype(np.uint32) << 16).view(np.float32)


def act_in(xb):
    """The vector path's quantizer input: a BF16 value with exponent field 0 (a subnormal) is the zero with its sign,
    as act_quant_elem (rtl/moe_vec.sv) codes it (code 0). The attention output is the only subnormal that reaches the
    quantizer (its AV sum underflows gradually, as HardFloat's; RoPE's q and k can be subnormal too, but they feed only
    the scores and the K/V record, IEEE on both sides); fx_bf16.codes would code it as a value. """
    xb = np.asarray(xb, np.uint16)
    return np.where(((xb >> 7) & 0xFF) == 0, xb & np.uint16(0x8000), xb).astype(np.uint16)


def fb(x):
    return np.ascontiguousarray(x, np.float32).view(np.uint32)


def bf(u):
    return np.ascontiguousarray(u, np.uint32).view(np.float32)


def split(full):
    """[T, 8n] -> [8, T, n]: die d's share is columns d*n .. d*n + n - 1."""
    T = full.shape[0]
    return np.ascontiguousarray(full.reshape(T, ND, -1).transpose(1, 0, 2))


def join(parts):
    """[8, T, n] -> [T, 8n] (what every die holds after an all-gather, rank order)."""
    return np.ascontiguousarray(np.asarray(parts).transpose(1, 0, 2).reshape(parts.shape[1], -1))


def words_bf16(v):
    """BF16 payload [..., 16w] uint16 -> 256-bit words [..., w, 32] bytes: value k of a word at bits [16k +: 16]."""
    v = np.ascontiguousarray(v, dtype="<u2")
    assert v.shape[-1] % 16 == 0
    return v.view(np.uint8).reshape(v.shape[:-1] + (v.shape[-1] // 16, 32))


def words_int(vals, shape):
    """Python ints (each one 256-bit word) -> [*shape, 1, 32] bytes, little endian."""
    out = np.frombuffer(b"".join(int(x).to_bytes(32, "little") for x in vals), np.uint8)
    return out.reshape(tuple(shape) + (1, 32))


def i128(vals, shape):
    out = np.frombuffer(b"".join(int(x).to_bytes(16, "little", signed=True) for x in vals), np.uint8)
    return out.reshape(tuple(shape) + (16,))


def gate_parts_np(w):
    """The gate's two factors as stream64.gate computes them (numpy float32 exp and logaddexp): the float
    reference's constants. Not a definition: the last bits depend on numpy."""
    bg = 1 / (1 + np.exp(-w))
    rg = np.sqrt(1 + bg) * np.exp(-0.5 * np.logaddexp(0, w))
    return bg.astype(np.float32), rg.astype(np.float32)


def round_f32(q):
    """A positive rational -> (the nearest float32, ties to even; how far q is from a rounding boundary, in
    units of the last place). Exact integer arithmetic; subnormal results are handled."""
    n, d = q.numerator, q.denominator
    assert n > 0
    e = n.bit_length() - d.bit_length()
    if (n << max(-e, 0)) < (d << max(e, 0)):
        e -= 1                                                   # 2^e <= q < 2^(e + 1)
    el = max(e, -126) - 23                                       # exponent of the last place
    num, den = (n, d << el) if el >= 0 else (n << -el, d)
    m, r = divmod(num, den)
    margin = abs(Fraction(2 * r - den, 2 * den))                 # distance from the tie point, last-place units
    if 2 * r > den or (2 * r == den and m & 1):
        m += 1
    v = math.ldexp(m, el)
    assert v < 3.4e38
    return np.float32(v), margin


_GATE = {}


def gate_parts(w):
    """The residual gate's two constants for the float32 gate scale w:
        bg = sigmoid(w) = e^w / (1 + e^w)
        rg = sqrt(1 + bg) * exp(-softplus(w) / 2) = sqrt((1 + bg) / (1 + e^w))
    each the REAL value at the float32 w, rounded once to float32 (nearest, ties to even). Computed with
    60 decimal digits; a value closer than 1e-30 of a last place to a rounding boundary stops the build
    (none can be a tie unless w = 0, where bg = 1/2 exactly). -> (bg, rg) float32 arrays."""
    w = np.ascontiguousarray(w, np.float32)
    key = hashlib.sha256(w.tobytes()).hexdigest()
    if key not in _GATE:
        if not np.isfinite(w).all() or float(np.abs(w).max()) > 80:
            raise ValueError("gate scale: non-finite, or beyond +-80")
        bg, rg = np.empty(w.size, np.float32), np.empty(w.size, np.float32)
        lim = Fraction(1, 10 ** 30)
        memo = {}
        with decimal.localcontext() as c:
            c.prec = 60
            for i, v in enumerate(w.ravel().tolist()):
                if v not in memo:
                    ew = decimal.Decimal(v).exp()                # Decimal(float) is exact
                    b = ew / (1 + ew)
                    r = ((1 + b) / (1 + ew)).sqrt()
                    out = []
                    for z in (b, r):
                        val, margin = round_f32(Fraction(z))
                        if margin < lim and not (v == 0.0 and z is b):
                            raise ValueError(f"gate constant of w = {v!r} is within 1e-30 of a float32 boundary")
                        out.append(val)
                    memo[v] = out
                bg[i], rg[i] = memo[v]
        _GATE[key] = (bg.reshape(w.shape), rg.reshape(w.shape))
    return _GATE[key]


# ------------------------------------------------------------------ record of every value
class Rec:
    """Every value of the stream. put(): per-die arrays come as [8, T, ...] and are stored [T, 8, ...]."""

    def __init__(self, T, pos=None):
        self.T, self.vals, self.order, self.hist = T, {}, [], []
        self.pos = list(range(T)) if pos is None else [int(x) for x in pos]      # token t is decode position pos[t]

    def history(self, L, name, arr):
        """A K or V record row of EVERY position 0..N-1 (cover streams: what the K/V area must hold before
        the stream's positions run). arr [8, N, 128] BF16 bits."""
        a = np.ascontiguousarray(np.moveaxis(np.asarray(arr), 0, 1))
        self.vals[f"L{L}_hist_{name}"] = a
        self.hist.append((f"L{L}_hist_{name}", name, L))

    def put(self, L, name, arr, die=True, kind="V", stage=-1, dt=None):
        a = np.asarray(arr)
        if die:
            assert a.shape[0] == ND and a.shape[1] == self.T, (name, a.shape)
            a = np.moveaxis(a, 0, 1)
        else:
            assert a.shape[0] == self.T, (name, a.shape)
        key = f"L{L}_{name}" if kind == "V" else f"L{L}_g{stage:02d}_{name}"
        assert key not in self.vals, key
        self.vals[key] = np.ascontiguousarray(a)
        self.order.append((key, kind, name, L, stage, die, dt))

    def gather(self, L, stage, name, words):
        """words [8, T, nwords, 32] bytes: the payload die d sends in collective (L, stage)."""
        self.put(L, name, words, kind="G", stage=stage, dt="w256")

    def write(self, out, meta):
        """die_stream.npz (all arrays), die_stream.bin (flat little-endian values) and die_stream.idx:
        one text line per (record, token, die):  kind name layer stage token die dtype count offset
          kind    G = gather payload (what the die sends), V = expected value, H = a K/V record row that
                  memory holds beforehand (cover streams; the token column is then the POSITION)
          token   index into the stream's positions (0..T-1; position = token in the main stream; a cover
                  stream lists its positions in the second comment line)
          die     0..7, or -1 for a value common to all dies
          dtype   u8 u16 i16 u32 i32 u64 i64, w256 (32 bytes, little endian: bit 0 is bit 0 of byte 0),
                  i128 (16 bytes, little endian two's complement)
          count   elements of that dtype; offset: byte offset in die_stream.bin"""
        dts = {"uint8": "u8", "uint16": "u16", "int16": "i16", "uint32": "u32", "int32": "i32", "uint64": "u64", "int64": "i64"}
        np.savez(os.path.join(out, "die_stream.npz.tmp.npz"), meta=np.array(json.dumps(meta)), **self.vals)
        os.replace(os.path.join(out, "die_stream.npz.tmp.npz"), os.path.join(out, "die_stream.npz"))
        lines = ["# kind name layer stage token die dtype count offset   (die_model.py)"]
        if self.pos != list(range(self.T)) or self.hist:
            lines.append("# positions " + " ".join(str(x) for x in self.pos))
        nhead = len(lines)
        off = 0
        with open(os.path.join(out, "die_stream.bin.tmp"), "wb") as fh:
            for key, kind, name, L, stage, die, dt in self.order:
                a = self.vals[key]
                if a.dtype.kind == "f":                      # float views kept for the comparison only (npz)
                    continue
                tag = dt or dts[a.dtype.name]
                unit = {"w256": 32, "i128": 16}.get(tag, a.dtype.itemsize)
                for t in range(self.T):
                    for d in (range(ND) if die else (-1,)):
                        blob = np.ascontiguousarray(a[t, d] if die else a[t]).tobytes()
                        assert len(blob) % unit == 0
                        fh.write(blob)
                        lines.append(f"{kind} {name} {L} {stage} {t} {d} {tag} {len(blob) // unit} {off}")
                        off += len(blob)
            for key, name, L in self.hist:
                a = self.vals[key]
                for pp in range(a.shape[0]):
                    for d in range(ND):
                        blob = np.ascontiguousarray(a[pp, d]).tobytes()
                        fh.write(blob)
                        lines.append(f"H {name} {L} -1 {pp} {d} u16 {len(blob) // 2} {off}")
                        off += len(blob)
        os.replace(os.path.join(out, "die_stream.bin.tmp"), os.path.join(out, "die_stream.bin"))
        with open(os.path.join(out, "die_stream.idx.tmp"), "w") as fh:
            fh.write("\n".join(lines) + "\n")
        os.replace(os.path.join(out, "die_stream.idx.tmp"), os.path.join(out, "die_stream.idx"))
        return off, len(lines) - nhead


class Board:
    """The die link. gather(): every die sends its payload; the return value is what EVERY die then holds
    (origin 0..7 in rank order). The payload words are logged per sender."""

    def __init__(self, rec, fx):
        self.rec, self.fx = rec, fx

    def vector(self, L, stage, name, parts, frames=1):
        """parts [8, T, n] BF16 bits -> full [T, 8n]. frames > 1: stage, stage+1, ... carry n/frames each."""
        if self.fx:
            n = parts.shape[2] // frames
            for f in range(frames):
                self.rec.gather(L, stage + f, name, words_bf16(parts[:, :, f * n:(f + 1) * n]))
        return join(parts)

    def words(self, L, stage, name, w):
        if self.fx:
            self.rec.gather(L, stage, name, w)


# ------------------------------------------------------------------ weights of one lane region
class Region:
    """A matrix as the dies hold it. layout "oi": tensor [out, in] (x @ W.T); "io": tensor [in, out] (x @ W).
    rows(d): the output rows die d holds, in the die's local order."""

    def __init__(self, name, tensor, layout, rows, pad):
        self.name, self.tensor, self.layout, self.rows, self.pad = name, tensor, layout, rows, pad

    def bits(self, d):
        _, arr = S.tensor(self.tensor)
        r = self.rows(d)
        if self.layout == "oi":
            return np.ascontiguousarray(arr[r[0]:r[-1] + 1] if np.array_equal(r, np.arange(r[0], r[-1] + 1)) else arr[r])
        return np.ascontiguousarray(np.asarray(arr[:, r[0]:r[-1] + 1]).T)


def rows_eq(n):
    return lambda d: np.arange(d * n, (d + 1) * n)


def rows_qkv(d):
    """q heads 8d..8d+7 (local rows 0..1023), k head d (1024..1151), v head d (1152..1279)."""
    return np.concatenate([np.arange(1024 * d, 1024 * d + 1024), 8192 + np.arange(128 * d, 128 * d + 128),
                           9216 + np.arange(128 * d, 128 * d + 128)])


# ------------------------------------------------------------------ fixed-point units
class Fx:
    fx = True

    def __init__(self, eps_bits):
        self.eps = eps_bits
        self.rl = {}
        self.bounds = {}
        self.forced = {}                 # region name -> a constant per die instead of its own bound (cover head-bounds)

    # -- norms ------------------------------------------------------------------------------
    def _rsq(self, v, fmt, n):
        """v [8, T, m] bits: each die's partial, the merged sum, 1/sqrt. -> partial words [8, T], R [T], er [T]."""
        T = v.shape[1]
        words, Rs, ers = [[None] * T for _ in range(ND)], [], []
        for t in range(T):
            parts = [ELEM.ssq_partial(v[d, t], fmt) for d in range(ND)]            # die d: its own share
            for d in range(ND):
                words[d][t] = ELEM.pack_partial(*parts[d])                         # die d sends
            R, er = ELEM.rsqrt(*ELEM.ssq_merge(parts), n, self.eps)                # every die: the same merge
            Rs.append(R)
            ers.append(er)
        w = words_int([words[d][t] for d in range(ND) for t in range(T)], (ND, T))
        return w, np.array(Rs, np.uint64), np.array(ers, np.int32)

    def norm(self, v, fmt, w):
        """x = v * R * w rounded once to BF16. v [8, T, 1024] bits (f32 or bf16), w float32 [8192]."""
        pw, R, er = self._rsq(v, fmt, v.shape[2] * ND)
        wb = split(fb(w)[None, :])[:, 0]                                            # die d's 1,024 weights
        x = np.empty(v.shape, np.uint16)
        for d in range(ND):
            for t in range(v.shape[1]):
                x[d, t] = ELEM.norm_mul(v[d, t], fmt, int(R[t]), int(er[t]), wb[d], "bf16")
        return {"x": x, "pw": pw, "R": R, "er": er}

    def gate(self, y, n, graw, h):
        """h' = bg * (y * R * n) + rg * h, rounded once to f32. y [8, T, 1024] bf16 bits, h f32 bits."""
        pw, R, er = self._rsq(y, "bf16", H)
        bg, rg = gate_parts(graw)
        nb, bgb, rgb = (split(fb(z)[None, :])[:, 0] for z in (n, bg, rg))
        hn = np.empty(h.shape, np.uint32)
        for d in range(ND):
            for t in range(y.shape[1]):
                hn[d, t] = ELEM.resgate(bgb[d], y[d, t], "bf16", int(R[t]), int(er[t]), nb[d], rgb[d], h[d, t])
        return {"h": hn, "pw": pw, "R": R, "er": er}

    def relu2(self, u):
        """elem_fx.relu2. A square below 2^-126 (input exponent field below 64) is +0, as in the RTL.
        Overflow (the rounded square at or above 2^128) is the RTL's range error: the model stops
        there instead of defining a value the RTL would have to copy."""
        if ELEM.relu2_overflow(u).any():
            raise ValueError("relu2: the square of an input is at or above 2^128 (num_err in the RTL)")
        return ELEM.relu2(u)

    # -- quantizer ---------------------------------------------------------------------------
    def quant(self, xb):
        """Block codes of a gathered BF16 vector [T, C]: (codes int16, eb uint8 [T, C/32], etok uint8 [T])."""
        xb = act_in(xb)
        codes, Eb, Etok = BLK.quantize(xb, per_block=True)
        c, ex_tok, exd = FXB.codes(f16(xb), "block")                                # the lane model's own coding
        assert np.array_equal(c, codes), "blk_fx.quantize and fx_bf16.codes disagree"
        nz = Etok > 0
        assert np.array_equal(ex_tok[nz], (Etok - 141)[nz]) and np.array_equal(exd[Eb > 0], (Etok[:, None] - Eb)[Eb > 0])
        return codes.astype(np.int16), Eb.astype(np.uint8), Etok.astype(np.uint8)

    # -- lanes -------------------------------------------------------------------------------
    def lane(self, reg, xb, out="bf16", rnd=None):
        """BF16 lane region on every die. xb [T, K] gathered BF16 bits.
        out "bf16": -> (bits [8, T, R/8], bound [8]); "acc": -> (acc int64 [8, T, R/8], lsb [8, T], bound):
        the W-bit row sums before any rounding to BF16, acc * 2^lsb, lsb = bound + (etok - 141) - W;
        "both": -> (bits, bound, acc, lsb). rnd: the alignment rounding (default LANE_RND)."""
        xf = f16(act_in(xb))
        rnd = rnd or LANE_RND
        bits, accs, lsbs, bound = [], [], [], np.zeros(ND, np.int32)
        for d in range(ND):
            forced = self.forced.get(reg.name)
            w = FXB.Weights(reg.bits(d), "mat", msb=None if forced is None else int(forced[d]))   # the rows die d holds
            if w.bad:
                raise ValueError(f"{reg.name}: {w.bad} Inf/NaN weights on die {d}")
            bound[d] = int(w.msb[0])
            acc = None
            if out in ("acc", "both"):
                acc, lsb = FXB.fx_bf16_matmul(xf, w, ACC, "block", rnd, "acc")
                assert (lsb == lsb[:, :1]).all()
                accs.append(acc)
                lsbs.append(lsb[:, 0].astype(np.int32))
            if out in ("bf16", "both"):
                y = b16(FXB.fx_bf16_matmul(xf, w, ACC, "block", rnd, "bf16"))
                # the RTL (row_round bf16_once) flushes a result below 2^-126 to the signed zero; fx_bf16 gives
                # a subnormal there, and its subnormal rounding can also reach +-2^-126 itself. Those entries (exponent
                # field 0, or magnitude exactly 2^-126) are recomputed from the accumulator with elem_fx's rule.
                sus = (((y >> 7) & 0xFF) == 0) | ((y & 0x7FFF) == 0x0080)
                if sus.any():
                    if acc is None:
                        acc, lsb = FXB.fx_bf16_matmul(xf, w, ACC, "block", rnd, "acc")
                        lsb = lsb[:, :1]
                    else:
                        lsb = lsbs[-1][:, None]
                    y = np.where(sus, ELEM.row_round_once(acc, lsb), y)
                if (((y >> 7) & 0xFF) == 0xFF).any():                                # fx_bf16's Inf: overflow
                    raise ValueError(f"{reg.name} die {d}: a row at or above 2^128 (row_round range_err)")
                # row_round's range_err also covers its other two roundings (F32; F32 then BF16): they can reach 2^128
                # only for a result at or above 2^127, so those entries are checked from the accumulator
                if (((y >> 7) & 0xFF) >= 0xFE).any():
                    if acc is None:
                        acc, lsb = FXB.fx_bf16_matmul(xf, w, ACC, "block", rnd, "acc")
                        lsb = lsb[:, :1]
                    else:
                        lsb = lsbs[-1][:, None]
                    if ELEM.row_round_overflow(acc, lsb).any():
                        raise ValueError(f"{reg.name} die {d}: a row's F32 rounding reaches 2^128 (row_round range_err)")
                bits.append(y)
            del w
        self.bounds[reg.name] = bound
        if out == "bf16":
            return np.stack(bits), bound
        if out == "acc":
            return np.stack(accs), np.stack(lsbs), bound
        return np.stack(bits), bound, np.stack(accs), np.stack(lsbs)

    def fp4(self, blocks, scales, xb):
        """FP4 lane region, all rows of one expert matrix (rows are independent, so die d's rows are a slice).
        xb [n, C] BF16 bits -> BF16 bits [n, R]."""
        y, A, lsb8, Etok = BLK.fx_blk(xb, np.asarray(blocks), np.asarray(scales), ACC, per_block=True)
        k = lsb8[None, :] - 128 + Etok[:, None] - 141
        if ELEM.row_round_overflow(A, k).any():
            raise ValueError("FP4 rows: a row at or above 2^128 (row_round range_err)")
        out = ELEM.row_round(A, k)
        out = np.where(Etok[:, None] == 0, np.uint16(0), out)                       # an all-zero token
        # blk_fx's float32 y has gradual underflow; elem_fx (and the RTL) flush below 2^-126 to the signed
        # zero. Above 2^-126 the two agree bit for bit; at or below it out must be a zero or +-2^-126.
        big = np.abs(np.asarray(y, np.float32)) > np.float32(2.0 ** -126)
        assert np.array_equal(out[big], BLK.bf16_round(y)[big]), "elem_fx.row_round and blk_fx's rounding disagree"
        assert np.isin(out[~big] & 0x7FFF, (0, 0x0080)).all(), "elem_fx.row_round below 2^-126 is not a zero or 2^-126"
        return out

    # -- Q/K preparation ---------------------------------------------------------------------
    def qk_prep(self, raw, wn, rope, pos):
        """raw [T, nh, 128] BF16 bits; pos [T] absolute positions -> bits, as ergo_qk_head: the norm with the
        elementwise units at n = 128 (BF16 once), then, on a sliding layer, the released rotation."""
        out = np.empty(raw.shape, np.uint16)
        wb = fb(wn)
        for t in range(raw.shape[0]):
            for hd in range(raw.shape[1]):
                R, er = ELEM.rsqrt(*ELEM.ssq_merge([ELEM.ssq_partial(raw[t, hd], "bf16")]), HD, self.eps)
                out[t, hd] = ELEM.norm_mul(raw[t, hd], "bf16", R, er, wb, "bf16")
            if rope:
                out[t] = rope_rotate(out[t], int(pos[t]))
        return out

    # -- attention ---------------------------------------------------------------------------
    def attention(self, q, k, v, sliding, at=None):
        """k and v [8, N, 128] bits: die d's K and V record rows of positions 0..N-1. q [8, n, 8, 128]: the
        queries of positions `at` (default: every position, n = N). -> o [8, n, 1024] bits. Die d, position i:
        its 8 query heads against its own records in record (ring) order, the newest in its ring place."""
        at = range(k.shape[1]) if at is None else at
        assert q.shape[1] == len(at)
        o = np.empty((ND, len(at), NQ * HD), np.uint16)
        for d in range(ND):
            kf, vf = f16(k[d]), f16(v[d])
            for n, i in enumerate(at):
                order = ring_order(int(i), sliding)
                r = ATT.attention(f16(q[d, n]), kf[order], vf[order], P=16, A=2)
                assert not r["error"], f"attention arithmetic error, die {d} position {i}"
                o[d, n] = b16(r["out"]).reshape(-1)
        return o

    # -- router ------------------------------------------------------------------------------
    def router(self, P, xb):
        """golden/router_fx.py, called per token. Die d: the logits of experts 32d..32d+31, their sigmoids
        and scores; then every die: the top 8 of the 256 scores and the weights. xb [T, 8192] bits."""
        key = P["router"]
        if key not in self.rl:
            _, Wk = S.tensor(key)                                                    # [8192, 256] BF16 bits
            self.rl[key] = RFX.Layer(np.asarray(Wk), S.f32(P["router_bias"]))
        RL = self.rl[key]
        T = xb.shape[0]
        logit = [[None] * T for _ in range(ND)]
        sig = np.zeros((ND, T, 32), np.uint64)
        score = np.zeros((ND, T, 32), np.int64)
        exmax = np.zeros(T, np.int32)
        sel, wts = np.zeros((T, 8), np.uint8), np.zeros((T, 8), np.uint16)
        for t in range(T):
            r = RFX.router(RL, xb[t])
            exmax[t] = r["exmax"]
            for d in range(ND):
                logit[d][t] = r["lg"][32 * d:32 * d + 32]
                sig[d, t] = r["sig"][32 * d:32 * d + 32]
                score[d, t] = r["score"][32 * d:32 * d + 32]
            sel[t], wts[t] = r["idx"], r["w"]
        lg128 = i128([v for d in range(ND) for t in range(T) for v in logit[d][t]], (ND, T, 32))
        return {"logit": lg128, "sig": sig, "score": score, "sel": sel, "w": wts, "exmax": exmax,
                "ewmax": RL.ewmax, "logit_f": np.array([[float(v) * 2.0 ** (int(exmax[t]) + RL.ewmax - 268 - RFX.F)
                                                         for d in range(ND) for v in logit[d][t]] for t in range(T)])}

    def combine(self, on, w, sn):
        """on [8, T, 8, 1024] (die, token, the token's experts in index order), w [T, 8], sn [8, T, 1024]."""
        routed, y = np.empty(sn.shape, np.uint16), np.empty(sn.shape, np.uint16)
        for d in range(ND):
            for t in range(sn.shape[1]):
                routed[d, t], y[d, t] = ELEM.combine(on[d, t], w[t], sn[d, t])
        return routed, y


def ring_order(i, sliding):
    """Positions held by records 0..n-1 when position i is the newest (DESIGN.md section 4)."""
    if not sliding:
        return np.arange(i + 1)
    n = min(i + 1, WIN)
    j = np.arange(n)
    return i - ((i - j) % WIN)


def rope_rotate(n_bits, pos):
    """The rotation of the Q/K head at absolute position pos: BF16 bits [..., 128] -> BF16 bits. The one place
    the die model takes its RoPE from: golden/rope_fx.py's rotate (the unit's float32 cos and sin of the
    released rule, float32 products and sum, one rounding to BF16)."""
    return b16(ROPE.rotate(f16(n_bits), int(pos)))


# ------------------------------------------------------------------ float counterparts (stream64's arithmetic)
def layer_params(L, pad):
    p = f"layers.{WL(L)}."
    P = {"n_in": S.f32(p + "attention_norm.weight"), "n_pa": S.f32(p + "post_attention_norm.weight"),
         "g_a": S.f32(p + "post_attention_residual.scale"), "n_ff": S.f32(p + "ffn_norm.weight"),
         "n_pf": S.f32(p + "post_ffn_norm.weight"), "g_f": S.f32(p + "post_ffn_residual.scale"),
         "qn": S.f32(p + "attention.q_norm.weight"), "kn": S.f32(p + "attention.k_norm.weight"),
         "sliding": (L + 1) % S.GLOBAL_EVERY != 0,
         "qkv": Region(f"L{L}.qkv", p + "attention.wqkv.weight", "oi", rows_qkv, pad[0]),
         "o": Region(f"L{L}.o", p + "attention.wo.weight", "oi", rows_eq(1024), pad[0])}
    if L == 0:
        P["up"] = Region("L0.up", p + "feed_forward.up.weight", "oi", rows_eq(4096), pad[0])
        P["down"] = Region("L0.down", p + "feed_forward.down.weight", "oi", rows_eq(1024), pad[0])
    else:
        P["sh_up"] = Region(f"L{L}.shared_up", p + "feed_forward.shared_up_proj", "io", rows_eq(1024), pad[1])
        P["sh_dn"] = Region(f"L{L}.shared_down", p + "feed_forward.shared_down_proj", "io", rows_eq(1024), pad[1])
        P["sh_n"] = S.f32(p + "feed_forward.shared_expert_output_norm.scale")
        P["router"], P["router_bias"] = p + "feed_forward.gate_kernel", p + "feed_forward.router_bias"
        P["norm_w"] = S.f32(p + "feed_forward.expert_output_norm.scale")
        for nm in ("up_proj", "up_proj_scale", "down_proj", "down_proj_scale"):
            P[nm] = S.tensor(p + "feed_forward." + nm)[1]
    return P


def put_norm(rec, bd, L, stage, name, r, T):
    """A norm's partial exchange (collective `stage`) and its 1/sqrt, common to all dies."""
    if "pw" in r:
        bd.words(L, stage, "ssq_" + name, r["pw"])
        rec.put(L, "R_" + name, r["R"], die=False)
        rec.put(L, "er_" + name, r["er"], die=False)


def put_bound(rec, L, name, bound):
    """The region's bound on die d (the 'mat' header MSB over the rows the die holds), repeated per token."""
    if bound is not None:
        rec.put(L, "bound_" + name, np.repeat(np.asarray(bound, np.int32)[:, None, None], rec.T, 1))


def put_codes(rec, L, name, q):
    if q is not None:
        rec.put(L, "codes_" + name, q[0], die=False)
        rec.put(L, "eb_" + name, q[1], die=False)
        rec.put(L, "etok_" + name, q[2], die=False)


def attention_half(U, P, L, h, rec, bd, hist=None):
    """hist: (k, v) [8, N, 128], every position's K and V record rows (cover streams). Without it the run's
    own tokens are positions 0..T-1 and the history is theirs."""
    T = h.shape[1]
    pos = np.asarray(rec.pos)
    r = U.norm(h, "f32", P["n_in"])                                        # stage 1: ssq(h) partials; R
    put_norm(rec, bd, L, 1, "in", r, T)
    rec.put(L, "xn", r["x"])
    xn = bd.vector(L, 2, "xn", r["x"])                                     # stage 2: gather xn
    put_codes(rec, L, "xn", U.quant(xn))
    raw, bound, acc, lsb = U.lane(P["qkv"], xn, out="both")                # QKV region: [8, T, 1280]
    put_bound(rec, L, "qkv", bound)
    rec.put(L, "raw", raw)
    if acc is not None:                                                    # the 48-bit row sums before the vector path
        rec.put(L, "acc_qkv", acc)
        rec.put(L, "lsb_qkv", lsb[:, :, None])
    q = np.stack([U.qk_prep(raw[d][:, :1024].reshape(T, NQ, HD), P["qn"], P["sliding"], pos) for d in range(ND)])
    k = np.stack([U.qk_prep(raw[d][:, 1024:1152].reshape(T, 1, HD), P["kn"], P["sliding"], pos)[:, 0] for d in range(ND)])
    v = np.ascontiguousarray(raw[:, :, 1152:])
    rec.put(L, "q", q.reshape(ND, T, NQ * HD))
    rec.put(L, "k", k)                                                     # the K record row of each position
    rec.put(L, "v", v)                                                     # the V record row
    if hist is None:
        assert np.array_equal(pos, np.arange(T))
        o = U.attention(q, k, v, P["sliding"])
    else:
        assert np.array_equal(hist[0][:, pos], k) and np.array_equal(hist[1][:, pos], v)
        o = U.attention(q, hist[0], hist[1], P["sliding"], at=pos)
    rec.put(L, "o", o)
    of = bd.vector(L, 3, "o", o)                                           # stage 3: gather o
    put_codes(rec, L, "o", U.quant(of))
    ao, bound = U.lane(P["o"], of)                                         # O region
    put_bound(rec, L, "o", bound)
    rec.put(L, "ao", ao)
    g = U.gate(ao, P["n_pa"], P["g_a"], h)                                 # stage 4: ssq(ao); residual gate
    put_norm(rec, bd, L, 4, "pa", g, T)
    rec.put(L, "h_a", g["h"])
    return g["h"]


def ffn_norm(U, P, L, h, rec, bd):
    r = U.norm(h, "f32", P["n_ff"])                                        # stage 5: ssq(h); R
    put_norm(rec, bd, L, 5, "ff", r, h.shape[1])
    rec.put(L, "x", r["x"])
    x = bd.vector(L, 6, "x", r["x"])                                       # stage 6: gather x
    put_codes(rec, L, "x", U.quant(x))
    return x


def ffn_dense(U, P, L, h, rec, bd):
    x = ffn_norm(U, P, L, h, rec, bd)
    u, bound = U.lane(P["up"], x)                                          # dense up region: [8, T, 4096]
    put_bound(rec, L, "up", bound)
    a = U.relu2(u)
    rec.put(L, "u", u)
    rec.put(L, "a", a)
    af = bd.vector(L, 7, "a", a, frames=2)                                 # stages 7, 8: gather a (two frames)
    put_codes(rec, L, "a", U.quant(af))
    dn, bound = U.lane(P["down"], af)                                      # dense down region
    put_bound(rec, L, "down", bound)
    rec.put(L, "dn", dn)
    g = U.gate(dn, P["n_pf"], P["g_f"], h)                                 # stage 9: ssq(dn); residual gate
    put_norm(rec, bd, L, 9, "pf", g, h.shape[1])
    rec.put(L, "h_f", g["h"])
    return g["h"]


def router_words(rt):
    """The score exchange (stage 7): 16 words per die, two experts per word. Local expert j (global 32d + j)
    is in word j // 2 at bit offset 128 * (j % 2): bits [32:0] the sigmoid (Q0.32, 33 bits), bits [100:64] the
    score = sigmoid + bias (Q.32, 37-bit two's complement); every other bit is zero."""
    ND_, T = rt["sig"].shape[:2]
    out = np.zeros((ND_, T, 16, 32), np.uint8)
    lo = rt["sig"].astype("<u8")
    hi = (rt["score"].astype(np.int64) & ((1 << 37) - 1)).astype("<u8")
    for j in range(32):
        o = 16 * (j % 2)
        out[:, :, j // 2, o:o + 8] = lo[:, :, j:j + 1].view(np.uint8)
        out[:, :, j // 2, o + 8:o + 16] = hi[:, :, j:j + 1].view(np.uint8)
    return out


def ffn_moe(U, P, L, h, rec, bd):
    T = h.shape[1]
    x = ffn_norm(U, P, L, h, rec, bd)
    rt = U.router(P, x)                                                    # router region; stage 7: gather scores
    if U.fx:
        for nm in ("sig", "score"):
            rec.put(L, "router_" + nm, rt[nm])
        rec.put(L, "router_logit", rt["logit"], dt="i128")
        rec.put(L, "router_exmax", rt["exmax"], die=False)
        rec.put(L, "router_ewmax", np.full(T, rt["ewmax"], np.int32), die=False)
        bd.words(L, 7, "scores", router_words(rt))
    rec.put(L, "logit_f", rt["logit_f"].astype(np.float64), die=False)     # the logits as floats (comparison only)
    rec.put(L, "sel_desc", rt["sel"], die=False)                           # descending score (router order)
    rec.put(L, "w_desc", rt["w"], die=False)
    order = np.argsort(rt["sel"], axis=1, kind="stable")
    sel = np.take_along_axis(rt["sel"], order, 1)                          # expert-index order: slot k
    w = np.take_along_axis(rt["w"], order, 1)
    rec.put(L, "sel", sel, die=False)
    rec.put(L, "w", w, die=False)

    su, bound = U.lane(P["sh_up"], x)                                      # shared up region
    put_bound(rec, L, "up", bound)
    sa = U.relu2(su)
    rec.put(L, "su", su)
    rec.put(L, "sa", sa)
    saf = bd.vector(L, 8, "sa", sa)                                        # stage 8
    put_codes(rec, L, "sa", U.quant(saf))
    sd, bound = U.lane(P["sh_dn"], saf)                                    # shared down region
    put_bound(rec, L, "down", bound)
    rec.put(L, "sd", sd)
    r = U.norm(sd, "bf16", P["sh_n"])                                      # stage 9: ssq(sd); sn
    put_norm(rec, bd, L, 9, "sh", r, T)
    sn = r["x"]
    rec.put(L, "sn", sn)

    eu = np.zeros((ND, T, 8, 512), np.uint16)                              # expert up rows of die d, slot k
    ea = np.zeros_like(eu)
    eo = np.zeros((ND, T, 8, SH), np.uint16)
    on = np.zeros_like(eo)
    pw = np.zeros((ND, T, 8, 1, 32), np.uint8)
    Rk, erk = np.zeros((T, 8), np.uint64), np.zeros((T, 8), np.int32)
    codes_ea = np.zeros((T, 8, 4096), np.int16)
    eb_ea, etok_ea = np.zeros((T, 8, 128), np.uint8), np.zeros((T, 8), np.uint8)
    for e in np.unique(sel).tolist():                                      # (the die: the token's 8 experts in index order)
        tok, slot = np.nonzero(sel == e)
        if U.fx:
            uf = U.fp4(P["up_proj"][e], P["up_proj_scale"][e], x[tok])     # expert up region (block codes of x)
            af = U.relu2(uf)
            of = U.fp4(P["down_proj"][e], P["down_proj_scale"][e], af)     # stage 10+k gathers af; expert down region
            qa = U.quant(af)
            codes_ea[tok, slot], eb_ea[tok, slot], etok_ea[tok, slot] = qa
        else:
            uf = U.fp4_f(S.mxfp4(P["up_proj"][e], P["up_proj_scale"][e]), x[tok])
            af = U.relu2(uf)
            of = U.fp4_f(S.mxfp4(P["down_proj"][e], P["down_proj_scale"][e]), af)
        rn = U.norm(split(of), "bf16", P["norm_w"][e])                     # stage 18+k: ssq(o_k); on_k
        eu[:, tok, slot], ea[:, tok, slot] = split(uf), split(af)
        eo[:, tok, slot], on[:, tok, slot] = split(of), rn["x"]
        if U.fx:
            pw[:, tok, slot], Rk[tok, slot], erk[tok, slot] = rn["pw"], rn["R"], rn["er"]
    for k in range(8):
        rec.put(L, f"eu{k}", eu[:, :, k])
        rec.put(L, f"ea{k}", ea[:, :, k])
        if U.fx:
            bd.vector(L, 10 + k, f"ea{k}", ea[:, :, k])                    # stage 10+k
            rec.put(L, f"codes_ea{k}", codes_ea[:, k], die=False)
            rec.put(L, f"eb_ea{k}", eb_ea[:, k], die=False)
            rec.put(L, f"etok_ea{k}", etok_ea[:, k], die=False)
        rec.put(L, f"eo{k}", eo[:, :, k])
        if U.fx:
            bd.words(L, 18 + k, f"ssq_e{k}", pw[:, :, k])                  # stage 18+k
            rec.put(L, f"R_e{k}", Rk[:, k], die=False)
            rec.put(L, f"er_e{k}", erk[:, k], die=False)
        rec.put(L, f"on{k}", on[:, :, k])
    routed, y = U.combine(on, w, sn)
    rec.put(L, "routed", routed)
    rec.put(L, "y", y)
    g = U.gate(y, P["n_pf"], P["g_f"], h)                                  # stage 26: ssq(y); residual gate
    put_norm(rec, bd, L, 26, "pf", g, T)
    rec.put(L, "h_f", g["h"])
    return g["h"]


def head(U, h, rec, bd, pad):
    """After the last layer (layer id NL): final norm, head region, candidate reduction."""
    T = h.shape[1]
    r = U.norm(h, "f32", S.f32("norm.weight"))                             # stage 1
    put_norm(rec, bd, NL, 1, "fin", r, T)
    rec.put(NL, "x", r["x"])
    x = bd.vector(NL, 2, "x", r["x"])                                      # stage 2
    put_codes(rec, NL, "x", U.quant(x))
    reg = Region("head", "output.weight", "oi", rows_eq(32768), pad)
    if not U.fx:                                                           # stream64.lm_eval's slices and argmax rule
        _, Wb = S.tensor("output.weight")
        lg = np.empty((T, Wb.shape[0]), np.float32)
        xf = f16(x)
        for v0 in range(0, Wb.shape[0], 16384):
            Wv = (np.asarray(Wb[v0:v0 + 16384]).astype(np.uint32) << 16).view(np.float32)
            lg[:, v0:v0 + 16384] = U.mm(xf, Wv, "oi", pad)
        rec.put(NL, "logit_f", lg, die=False)
        rec.put(NL, "token", lg.argmax(1).astype(np.int32), die=False)
        return
    acc, lsb, bound = U.lane(reg, x, out="acc")                            # [8, T, 32768] int64; lsb [8, T]; bound [8]
    rec.put(NL, "head_acc", acc)
    rec.put(NL, "head_lsb", lsb[:, :, None])                              # exponent of the accumulator's last bit
    put_bound(rec, NL, "head", bound)
    idx = acc.argmax(2)                                                    # die d keeps its largest (lower index on ties)
    best = np.take_along_axis(acc, idx[:, :, None], 2)[:, :, 0]
    rec.put(NL, "cand_idx", idx.astype(np.int32)[:, :, None])
    rec.put(NL, "cand_acc", best[:, :, None])
    bd.words(NL, 3, "cand", cand_words(best, bound, idx))                  # stage 3: {accumulator, bound, index}
    rec.put(NL, "token", head_reduce(best, bound, idx), die=False)
    rec.put(NL, "logit_f", (acc.astype(np.float64) * np.exp2(lsb.astype(np.float64))[:, :, None]).transpose(1, 0, 2)
            .reshape(T, -1).astype(np.float32), die=False, kind="V")


def cand_words(best, bound, idx):
    """Die d's candidate word: bits [47:0] the accumulator (48-bit two's complement), [63:48] the die's head
    bound (16-bit two's complement), [78:64] the local index."""
    ND_, T = best.shape
    return words_int([(int(best[d, t]) & ((1 << 48) - 1)) | ((int(bound[d]) & 0xFFFF) << 48) | (int(idx[d, t]) << 64)
                      for d in range(ND_) for t in range(T)], (ND_, T))


def head_reduce(best, bound, idx, ignore_bounds=False):
    """Every die picks the same candidate: the largest VALUE acc_d * 2^bound_d (the dies' accumulators have
    the same activation exponent, so the last place of die d's accumulator is 2^(bound_d - 48) times a common
    factor); equal values: the lower rank. Exact: acc_d << (bound_d - min bound). -> token = 32768 * rank + index."""
    T = best.shape[1]
    tok = np.zeros(T, np.int32)
    m0 = int(bound.min())
    for t in range(T):
        vals = [int(best[d, t]) << (0 if ignore_bounds else int(bound[d]) - m0) for d in range(ND)]
        d = max(range(ND), key=lambda j: (vals[j], -j))
        tok[t] = 32768 * d + int(idx[d, t])
    return tok


def run_stream(U, ids, rec):
    T = len(ids)
    bd = Board(rec, U.fx)
    emb = S.tensor("tok_embeddings.weight")[1]                              # F32 [V, 8192]
    rows = np.stack([np.asarray(emb[int(i)], dtype=np.float32) for i in ids])
    if not np.isfinite(rows).all():
        raise ValueError("Inf/NaN in an embedding row")
    h = split(fb(rows))                                                    # die d: its 1,024 channels of the row
    rec.put(0, "emb", h)
    pads = (U.pad_a, U.pad_t) if not U.fx else (0, 0)
    for L in range(NL):
        P = layer_params(L, pads)
        h = attention_half(U, P, L, h, rec, bd)
        log(f"layer {L}: attention half done")
        h = ffn_dense(U, P, L, h, rec, bd) if L < S.CFG["num_dense_blocks"] else ffn_moe(U, P, L, h, rec, bd)
        log(f"layer {L}: FFN done")
    head(U, h, rec, bd, pads[1])
    log("head done")
    return rec


# ------------------------------------------------------------------ the float trace (stream64, released RoPE)

def main():
    parser = argparse.ArgumentParser(description="Generate the fixed-point word stream for all eight ranks.")
    parser.add_argument("--wdir", required=True, help="local Ergo checkpoint directory")
    parser.add_argument("--ids", required=True, help="file with whitespace-separated input token IDs")
    parser.add_argument("--tokens", required=True, type=int)
    parser.add_argument("--layers", choices=(2, 64), type=int, required=True)
    parser.add_argument("--out", required=True, help="a new output directory outside the checkout")
    args = parser.parse_args()
    with open(args.ids) as f:
        tokens = [int(token) for token in f.read().split()]
    if not 1 <= args.tokens <= len(tokens):
        parser.error("--tokens must select at least one input and fit the supplied ID file")
    global NL
    NL = args.layers
    load_models(args)
    ids = np.asarray(tokens[:args.tokens], dtype=np.int64)
    eps = int(np.float32(S.EPS).view(np.uint32))
    os.makedirs(args.out)
    rec = Rec(len(ids))
    unit = Fx(eps)
    run_stream(unit, ids, rec)
    meta = dict(T=len(ids), layers=NL, ids=ids.tolist(), positions=rec.pos, lane_rnd=LANE_RND,
                acc_bits=ACC, eps_bits=eps, bounds={name: value.tolist() for name, value in unit.bounds.items()})
    size, records = rec.write(args.out, meta)
    log(f"Wrote {records} records, {size} bytes in {args.out}")

if __name__ == "__main__":
    main()
