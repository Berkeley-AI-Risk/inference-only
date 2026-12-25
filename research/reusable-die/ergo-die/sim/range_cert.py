#!/usr/bin/env python3
"""Sealing-time weight-only range certificate of the Ergo die.

WHY. On the Ergo die a numeric range error (row_round / ergo_row_scale / relu2_bf16 range_err, the Q/K head's
float error, attn_err) halts the token stream and counts as a fault. Underflow flushes to zero, so what is
left are OVERFLOW checks (a value at or above 2^128, Inf or NaN) and non-normal row scales. This tool shows, from the
weights alone, that no prompt can reach any of them: every value they look at is bounded by weights times a vector that
an RMSNorm bounds whatever the prompt is. An image for which a bound does not hold with at least one bit to spare is
REFUSED, and sim/seal_image.py will not seal it. The checks then fire only on a hardware fault.

THE ARGUMENT (DESIGN.md section 2's step; every bound is an upper bound for ANY prompt and ANY context):
  RMSNorm   x_i = h_i * R * n_i with R <= 1/sqrt(mean(h^2)), so |h_i| * R <= sqrt(N) for any h (h_i^2 <= sum h^2):
            |x_i| <= sqrt(N) * max|n| * s.  N = 8192 for xn and x, 128 for the Q/K head.
  Row       a lane row computes sum_j w_j * xq_j with xq the block-quantized input (|xq_j| <= max|x| (1 + 2^-15)),
            then rounds once to BF16 (FP4: to F32 then BF16; INT: to F32, times s_r, BF16):
            |y_r| <= (L1(row r) + slack) * max|x| * s   (INT: L1 of the codes times s_r; the F32 value before the
            scale is bounded with L1 of the codes alone). The slack is the lanes' own rounding below their LSB
            (the code unit 2^(Etok - 141) is at most 2^-13 max|x|):
              BF16  each product and each block sum is rounded half up to the region's LSB 2^(bound - W) code units
                    (rhu2; bound = the region's word): under K LSB a row, slack = K 2^(bound - W - 13). A row far
                    below its region's bound can be several times its own L1 * max|x|, but never past this.
              FP4   the accumulator's LSB is 2^(max_b e8 + cmw - 128) code units (lsb8 = the row's LARGEST E8M0 byte +
                    cmw, cmw = C - W) and every block below it is floored: one LSB a block, slack = nb 2^(max e8 + cmw
                    - 128 - 13), per row. A large scale on an all-zero block adds nothing to L1 but moves the LSB; the
                    row's bound is max over rows of (L1 + slack). The W-bit accumulator itself cannot overflow: nb
                    blocks of at most 32 * 12 * 32767 2^(-cmw) plus the floors stay below 2^(W - 1) (checked).
              INT   each group of 16 (INT8) or 8 (INT16) codes is summed exactly and floored to the token's LSB when
                    its block is below the token's: slack = rb * 4 * 2^-13 code L1 (times s_r).
  relu^2    |relu2(u)| <= u^2 * s.
  Norms     every RMSNorm output is packed to BF16 by moe_elem, where a value at or above 2^128 would wrap silently.
            So xn, x, the post-attention and post-FFN norms, the Q/K head norms, the expert and shared
            output norms and the final norm before the head are each bounded by sqrt(N) max|n| s and refused at 2^127.
  Attention q and k are RMSNorm outputs at N = 128 rotated by RoPE (c^2 + s^2 <= 1 + 2^-22): ||q||_2 <=
            sqrt(128) max|q_norm| s^2, and every partial sum of q.k is at most ||q||_2 ||k||_2 (Cauchy-Schwarz), so
            |score| <= 128 max|q_norm| max|k_norm| s^4. One RoPE output is at most 2 sqrt(128) max|q_norm| s^2.
            The output is a convex combination of V rows (probabilities <= 1 are checked by the unit):
            |o| <= max|v| * s_att.
  Gathered  an input vector of a region is gathered from all eight dies, so its bound is the maximum over the
            dies' shares: max|n| over all 8,192 channels, the V rows of all dies (O region), the up rows of all dies
            (dense, shared and each expert's down region). Hence `check` needs the summaries of all eight ranks.
  Residual  h' = bg * norm(y) * n + rg * h (two gates per layer; F32, rounded once): |h'| <= max|bg| sqrt(N) max|n|
            s + max|rg| |h| s, from the largest embedding value. Not a fault (the unit wraps silently), but an image
            whose residual can leave the F32 range is refused too.
  s         one rounding stage's factor, 1.01 (each stage above rounds at most 2^-8 relative, the quantizer
            2^-15, R's truncation and the lane's alignment far less); s_att = 1.02 for attention (bf16 probabilities,
            F32 sums over the context, up to 131,072 places on a global layer: the probabilities' BF16 rounding adds
            at most 2^-8 and an F32 sum of n terms at most n 2^-24 < 0.8 % relative, 1.012 in all). s covers only
            the roundings to F32 and BF16; the lanes' alignment rounding is the additive slack above, not a factor.
  Combine   the routed experts' outputs times their router weights (top 8; the router scales the weights to sum
            to RSF = 2 sqrt(2) < 3, moe_router.sv) plus the shared expert's, each times its output-norm scale (expert
            const pages, sh_n): at most (2.83 + 1) x the largest output, bounded here by 9 x the larger of the
            down-row bound and sqrt(N) (an RMS-normalized output) x the largest scale. Taking the down-row bound as
            well is more than needed (the output is RMS-normalized first); it makes this the smallest margin.
  Refused   any bound at or above 2^127 (one bit below the 2^128 the units call overflow; it also covers the
            double rounding F32 -> BF16 reaching 2^128); a BF16 weight (the head's included: an Inf or NaN there is
            bad_weight on every token), F32 constant or embedding value that is Inf or NaN; an E8M0 scale byte
            255 (NaN); an INT row scale s_r that is not a positive normal F32; a region, const page or expert that some
            rank lacks; an idx line that is not a region of token_shapes.py's layout at its own base and length, or a
            second line with one label (the statistics are taken per label, so a label must name the bytes the die
            reads as that region). A sealable certificate also needs the head scanned on every rank.
  Not covered (no fault path, or not a weight-only property): the router (its window arithmetic has no range
            error); the head's values (an argmax of accumulators, no rounding; only its weights' Inf and NaN are
            refused); the BF16 and INT lane accumulators (their width is fixed by the region bound word).
  Deployment obligations (what the die cannot check): the eight dies of a board must load one certificate's set.
            The salt ledger refuses a second certificate under one master key and salt, and `verify-set` checks the
            eight manifests, but wkey_salt is a board input that the die does not authenticate: if two sets
            were ever sealed under one master key and die build, a host could give each die another set's salt, and
            the gathered bounds would then cover neither set. So a master key seals ONE certified set of a model;
            a new set (or a new certificate) needs a new master key.

MODES
  summarize IMAGE [--out S.json]     one rank's image (IMAGE + IMAGE.idx, build_image.py's
                                     format) -> the statistics the check needs (row L1 maxima per region and row group,
                                     norm and gate maxima, expert L1 maxima, scale validity) and the image's SHA-256.
                                     --overlay NAME:LAYER:EXPERT=FILE replaces one region's bytes with FILE's (a
                                     tamper control; the summary is then marked and the sealer refuses it).
  summarize-packer --die D [...]     the same summary from the bytes build_image.py would write for die D, computed in
                                     memory (no image is written): for ranks whose image is not on this machine.
  check S0.json ... [--out CERT]     the certificate: every bound, its margin in bits below 2^128, PASS or REFUSED.
                                     Complete only with the summaries of ranks 0..7, all from image files.
Exit status: 0 PASS, 1 REFUSED (or incomplete), 2 usage.

  python3 -I -B sim/range_cert.py summarize IMAGES/die3.img --out s3.json
"""
import argparse
import hashlib
import json
import math
import os
import subprocess
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
LANES, NH, HD = 128, 8192, 128
SIG, SIG_ATT = 1.01, 1.02
LIMIT_LOG2 = 127.0                       # refuse at or above 2^127
E2M1 = np.array([0, .5, 1, 1.5, 2, 3, 4, 6, 0, .5, 1, 1.5, 2, 3, 4, 6], np.float64)     # |value| of each nibble
BF16_ROLES = {0: "qkv", 3: "o", 11: "dense_up", 12: "dense_down", 5: "shared_up", 6: "shared_down"}
BOUND_WORD = {0: 0, 3: 1, 11: 2, 5: 2, 12: 3, 6: 3}       # const-page words 320 + i: the region's bound (ergo_vec row_bound)
INT_BOUND = 48                                           # an INT region's bound word: ACC (die_model_int.int_bound)
ACC_BITS = 48
# The model a sealable certificate must cover whole, from token_shapes.py itself (NL, E, V, and TPP = PAGE * 64 / (CH * 4)
# embedding rows a page, CH = H / W / 128 channels a lane)
sys.path.insert(0, HERE)
import token_shapes as _TS  # noqa: E402
MODEL = {"layers": _TS.NL, "experts": _TS.E, "vocab": _TS.V,
         "emb_rows_per_page": _TS.PAGE * 64 // (_TS.H // _TS.W // LANES * 4)}
MODEL_EXPERTS_MAX = _TS.E
# Rounding slack of the lanes, in units of max|x| (the largest input magnitude):
# the code unit 2^(Etok - 141) of the quantized input is at most 2^-14 max|x| (the largest element has exponent field
# Etok, so |x| >= 2^(Etok - 127)); 2^-13 is used.
CODE_UNIT_LOG2 = -13


def head_bits(K, smax=255):
    """As head_bits in golden/fx_bf16.py."""
    return int(math.ceil(math.log2(K * smax * 32767))) + 1


def l1_msb_exact(S_row, E_row):
    """fx_bf16.l1_msb: ceil(log2(32767 (1 + 2^-20) sum |S| 2^E)) + 1 in exact integers; None for a row of zeros."""
    nz = S_row != 0
    if not nz.any():
        return None
    e = E_row[nz].astype(np.int64)
    emin = int(e.min())
    per_exp = np.bincount(e - emin, weights=np.abs(S_row[nz].astype(np.int64)).astype(np.float64))
    total = sum(int(v) << i for i, v in enumerate(per_exp) if v)
    n = 32767 * total * ((1 << 20) + 1)
    return emin + (n - 1).bit_length() - 20 + 1


def mat_msb(w):
    """fx_bf16's "mat" header MSB of BF16 rows w (uint16 [R, K]): the largest row "l1" MSB (fx_bf16.row_msb), each
    capped by etop + head_bits(K, max(255, max|S|)). The exact form runs on the rows within 2 of the float64 estimate's
    maximum (the estimate errs far below one unit). The lane's row_bound must equal it (build_image.py bound_of)."""
    b = w.astype(np.int32)
    eb = (b >> 7) & 0xFF
    man = b & 0x7F
    S = np.where(eb == 0, man, man | 0x80)
    S = np.where((b >> 15) == 1, -S, S).astype(np.int16)
    E = (np.where(eb == 0, 1, eb) - 134).astype(np.int16)
    K = w.shape[1]
    nzr = S != 0
    etop = np.where(nzr, E, np.int16(-134)).max(1).astype(np.int64)
    worst = etop + head_bits(K, max(255, int(np.abs(S.astype(np.int32)).max()) if S.size else 255))
    l1 = (np.abs(S).astype(np.float64) * np.exp2(E.astype(np.float64))).sum(1)
    with np.errstate(divide="ignore"):
        est = np.where(l1 > 0, np.ceil(np.log2(32767.0 * l1 * (1 + 2.0 ** -20))) + 1, -1e9)
    est = np.minimum(np.where(nzr.any(1), est, worst), worst)
    cand = np.flatnonzero(est >= est.max() - 2)
    best = None
    for i in cand:
        v = l1_msb_exact(S[i], E[i])
        m = int(worst[i]) if v is None else min(v, int(worst[i]))
        best = m if best is None else max(best, m)
    return best
SCALE_BASE = {0: 0, 3: 10, 11: 18, 5: 18, 6: 26, 12: 50}         # ergo_vec.sv rq[0].sk: entry of row group g = base + g
CONST_VECS = ("n_in", "n_pa", "bg_a", "rg_a", "n_ff", "n_pf", "bg_f", "rg_f", "sh_n")
VERSION = "ergo-range-cert-v2"


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 24), b""):
            h.update(chunk)
    return h.hexdigest()


def layout(layers, tokens, wfmt):
    """token_shapes.py's role table {rid: dict(name, off, beats, rows, rb, sb, kind, cmw)} (rows per lane, beats per
    row; cmw = C - W of an FP4 region, the lane's LSB offset) and its base configuration {key: int}."""
    out = subprocess.run([sys.executable, "-B", os.path.join(HERE, "token_shapes.py"), "--layers", str(layers),
                          "--tokens", str(tokens), "--wfmt", wfmt], capture_output=True, text=True, check=True).stdout
    roles, cfg = {}, {}
    for line in out.splitlines():
        f = line.split()
        if not f or f[0] in ("#", "param"):
            continue
        if f[0] == "role":
            roles[int(f[1])] = dict(name=f[2], off=int(f[3]), beats=int(f[4]), rows=int(f[5]), rb=int(f[6]), sb=int(f[8]),
                                    kind=int(f[9]), cmw=int(f[10]))
        elif len(f) == 2:
            cfg[f[0]] = int(f[1])
    return roles, cfg


def layout_roles(layers, tokens, wfmt):
    return layout(layers, tokens, wfmt)[0]


def expected_region(roles, cfg, layers, role, layer, expert):
    """(base, nbeats) of a region as build_image.py places it (token_shapes.py's bases), or None
    for a region the layout does not have. The embedding (role 14) is checked by check_layout itself."""
    r = roles.get(role)
    if r is None:
        return None
    dense = 0 <= layer < cfg["dense_layers"]
    if role in (0, 3, 11, 12, 4, 5, 6):
        if not 0 <= layer < layers or expert != -1 or (role in (11, 12) and not dense) or (role in (4, 5, 6) and dense):
            return None
        lbase = cfg["l0_base"] + layer * cfg["l0_stride"] if dense else cfg["moe_base"] + (layer - cfg["dense_layers"]) * cfg["layer_stride"]
        return lbase + r["off"], r["beats"]
    if role in (7, 8):
        if dense or not 0 <= layer < layers or not 0 <= expert < MODEL_EXPERTS_MAX:
            return None
        return cfg["ebase"] + layer * cfg["estride"] + expert * cfg["eregion"] + r["off"], r["beats"]
    if role == 17:
        if dense or not 0 <= layer < layers or expert != -1:
            return None
        return cfg["econst_base"] + layer * cfg["econst_stride"], cfg["econst_stride"]
    if role == 16:
        if not 0 <= layer <= layers or expert != -1:
            return None
        return cfg["lconst_base"] + layer * r["beats"], r["beats"]
    if role == 13:
        if layer != layers or expert != -1:
            return None
        return cfg["head_base"] + r["off"], r["beats"]
    return None


def sched_rom_of(layers, wfmt):
    """The schedule ROM (sim/sched_rom.py, as the die build makes it from token_shapes.py --tokens 0) of a summary's
    layout: its bytes. A die built from another layout or weight format has another schedule (the idx header names the format, so the sealer ties it to the die build's schedule)."""
    import tempfile
    with tempfile.TemporaryDirectory() as t:
        cfg = os.path.join(t, "run.cfg")
        with open(cfg, "w") as f:
            f.write(subprocess.run([sys.executable, "-B", os.path.join(HERE, "token_shapes.py"), "--layers", str(layers),
                                    "--tokens", "0", "--wfmt", wfmt], capture_output=True, text=True, check=True).stdout)
        return subprocess.run([sys.executable, "-B", os.path.join(HERE, "sched_rom.py"), cfg], capture_output=True,
                              check=True).stdout


def check_layout(roles, cfg, layers, regs, vocab):
    """Every idx line must be a region of the layout, at its own base and length, once.
    The certificate's statistics are taken per (role, layer, expert) label; a label at another base, a duplicate, or
    a region the layout does not have would let the summary describe bytes the die does not read as that region.
    Returns the problems."""
    out, seen = [], set()
    for role, name, layer, expert, base, n, off in regs:
        if role == 14:
            pg, rem = divmod(base - cfg["emb_base"], cfg["page"])
            ok = layer == -1 and expert == -1 and rem == 0 and 0 <= pg < -(-vocab // cfg["tpp"]) and n == cfg["page"]
            key = (14, pg)
        else:
            want = expected_region(roles, cfg, layers, role, layer, expert)
            ok = want is not None and want == (base, n) and roles[role]["name"] == name
            key = (role, layer, expert)
        if not ok:
            out.append(f"idx line '{role} {name} {layer} {expert} {base} {n}': not a region of the layout at its base "
                       f"and length (token_shapes.py --layers {layers})")
        if key in seen:
            out.append(f"idx line '{role} {name} {layer} {expert} {base} {n}': a second region with this label")
        seen.add(key)
    return out


def parse_idx(path):
    """(header facts, regions [(role, name, layer, expert, base, nbeats, offset)])."""
    regs, hdr = [], {"wfmt": "bf16", "layers": None, "tokens": None, "die": None}
    with open(path) as fh:
        text = fh.read().splitlines()
    for line in text:
        if line.startswith("#"):
            if "# layout:" in line:
                w = line.split()
                for k, key in (("--layers", "layers"), ("--tokens", "tokens"), ("--wfmt", "wfmt")):
                    if k in w:
                        v = w[w.index(k) + 1].rstrip(":")
                        hdr[key] = v if key == "wfmt" else int(v)
            if line.startswith("# build_image") and ": die " in line:
                hdr["die"] = int(line.split(": die ")[1].split(";")[0])
            continue
        f = line.split()
        if len(f) == 7:
            regs.append((int(f[0]), f[1], int(f[2]), int(f[3]), int(f[4]), int(f[5]), int(f[6])))
    return hdr, regs


def f32_of(u8):
    return np.ascontiguousarray(u8).view("<f4").astype(np.float64)


class Summary:
    """Statistics of one rank's regions, fed region by region (role, name, layer, expert, data [128, nbeats*64])."""

    def __init__(self, roles, wfmt):
        self.roles, self.wfmt = roles, wfmt
        self.int_rb = {}
        self.s = {"version": VERSION, "wfmt": wfmt, "regions": {}, "const": {}, "experts": {}, "econst": {},
                  "emb_max": 0.0, "emb_rows_pages": 0, "router_max": {}, "problems": []}
        self.pending_int = []                  # int regions wait for their layer's const page (row scales)
        self.scales = {}                       # layer -> [128, 64] float64 (entry k of lane l), int images

    def bad(self, msg):
        self.s["problems"].append(msg)

    def bf16_rows(self, data, r, name):
        """|BF16| L1 per row: [rows per lane, 128] and the largest |w|."""
        rows, rb = r["rows"], r["rb"]
        w = np.ascontiguousarray(data[:, :rows * rb * 64]).view("<u2").reshape(LANES, rows, rb * 32)
        ex = (w >> 7) & 0xFF
        nf = int((ex == 0xFF).sum())
        if nf:
            self.bad(f"{name}: {nf} BF16 weights are Inf or NaN")
        v = (w.astype(np.uint32) << 16).view(np.float32).astype(np.float64)
        v = np.where(ex == 0xFF, 0.0, np.abs(v))
        return v.sum(axis=2).T, float(v.max()) if v.size else 0.0

    def int_rows(self, data, r):
        rows, rb = r["rows"], r["rb"]
        dt = "<i1" if self.wfmt == "int8" else "<i2"
        q = np.ascontiguousarray(data[:, :rows * rb * 64]).view(dt).reshape(LANES, rows, -1).astype(np.int64)
        return np.abs(q).sum(axis=2).T.astype(np.float64)           # [rows (= row group g), 128]

    def region(self, role, name, layer, expert, data):
        r = self.roles.get(role)
        key = f"L{layer}.{name}"
        if role in BF16_ROLES:
            if r["kind"] == 5:
                l1, wmax = self.bf16_rows(data, r, key)
                rows, rb = r["rows"], r["rb"]
                w = np.ascontiguousarray(data[:, :rows * rb * 64]).view("<u2").reshape(LANES * rows, rb * 32)
                msb = mat_msb(w)
                K = rb * 32
                # D7: the lane rounds each product and each block sum half up to an LSB of 2^(bound + etok - 141 - W)
                # (ergo_lane_mac.sv's rhu2 form; bound = this region's word = msb): at most 16.5 LSB a block of 32, so
                # under K LSB a row, i.e. |y| <= (L1 + K 2^(msb - W) 2^-13) max|x|, whatever the row's own L1.
                slack = K * 2.0 ** ((msb if msb is not None else -10 ** 6) - ACC_BITS + CODE_UNIT_LOG2)
                self.s["regions"][key] = {"kind": "bf16", "role": role, "g_max_l1": [float(x) for x in l1.max(axis=1)],
                                          "max_abs": wmax, "mat_msb": msb, "K": K, "slack": slack}
            elif r["kind"] in (0, 4):
                self.int_rb[key] = r["rb"]
                self.pending_int.append((key, layer, role, self.int_rows(data, r)))
            else:
                self.bad(f"{key}: region kind {r['kind']} not known to this tool")
        elif role in (7, 8):                                          # FP4 expert up / down
            rows, rb, sb = r["rows"], r["rb"], r["sb"]
            K = (rb - sb) * 128
            nb = K // 32
            a = np.ascontiguousarray(data[:, :rows * rb * 64]).reshape(LANES, rows, rb * 64)
            sc = a[:, :, :nb].astype(np.int64)
            if (sc == 255).any():
                self.bad(f"{key} expert {expert}: {int((sc == 255).sum())} E8M0 scale bytes are NaN (255)")
            blk = a[:, :, sb * 64:]
            m = E2M1[blk & 15] + E2M1[blk >> 4]                       # |w| / scale of the two elements of a byte
            bs = m.reshape(LANES, rows, nb, 16).sum(axis=3)            # per 32-element block
            l1 = (bs * np.ldexp(1.0, np.where(sc == 255, 0, sc) - 127)).sum(axis=2)
            # D1: the lane puts the accumulator's LSB at 2^(max e8 + C - W - 128) 2^(Etok - 141) (lsb8 = the row's
            # largest E8M0 byte + cmw, cmw = C - W) and floors every block below it: each block can add -1 LSB however
            # small, so |y| <= (L1 + nb 2^(max e8 + cmw - 128) 2^-13) max|x|. A large scale on an all-zero block moves
            # the LSB without adding to L1; this term is what bounds it.
            emax = np.where(sc == 255, 0, sc).max(axis=2)
            eff = l1 + nb * np.ldexp(1.0, emax + r["cmw"] - 128 + CODE_UNIT_LOG2)
            e = self.s["experts"].setdefault(f"L{layer}", {}).setdefault(str(expert), {})
            part = "up" if role == 7 else "down"
            e[f"{part}_l1"] = float(eff.max())
            e[f"{part}_l1_weights"] = float(l1.max())
            e[f"{part}_scale_max"] = int(sc.max())
            self.s.setdefault("fp4_acc", {})[part] = [nb, r["cmw"]]
        elif role == 13:                                              # the head: no bound, but an Inf/NaN weight faults
            w = np.ascontiguousarray(data[:, :r["rows"] * r["rb"] * 64]).view("<u2")
            nf = int((((w >> 7) & 0xFF) == 0xFF).sum())                # (bad_weight, every token)
            if nf:
                self.bad(f"{key} (head): {nf} BF16 weights are Inf or NaN")
            self.s["head_scanned"] = True
        elif role == 16:                                              # layer const page
            vec = f32_of(data[:, :9 * 64].reshape(LANES, 9, 64)[:, :, :32])     # [128, 9, 8]
            words = np.ascontiguousarray(data[0, 9 * 64:30 * 64]).view("<u4")
            c = {}
            nf = int((~np.isfinite(vec)).sum())
            if nf:
                self.bad(f"{key}: {nf} const-vector values are Inf or NaN")
            for i, nm in enumerate(CONST_VECS):
                v = vec[:, i, :]
                c[nm] = float(np.abs(np.where(np.isfinite(v), v, 0)).max())
            qk = f32_of(words[:256].view(np.uint8))
            if (~np.isfinite(qk)).any():
                self.bad(f"{key}: q_norm or k_norm has Inf or NaN")
            c["qn"], c["kn"] = float(np.abs(qk[:128]).max()), float(np.abs(qk[128:256]).max())
            c["bound_words"] = [int(x) for x in words[320:324].view("<i4")]     # qkv, o, up, down (signed)
            if self.wfmt != "bf16":
                self.scales[layer] = f32_of(data[:, 30 * 64:34 * 64])        # [128, 64]: entry k at word k
                c["scale_beats"] = 1
            self.s["const"][str(layer)] = c
        elif role == 17:                                              # expert const block: beat e = expert e's norm scale
            v = f32_of(data.reshape(LANES, -1, 64)[:, :, :32])           # [128, beats, 8]
            if (~np.isfinite(v)).any():
                self.bad(f"{key}: an expert norm scale is Inf or NaN")
            self.s["econst"][str(layer)] = float(np.abs(np.where(np.isfinite(v), v, 0)).max())
        elif role == 14:
            v = f32_of(data)
            if (~np.isfinite(v)).any():
                self.bad(f"embedding page at {key}: Inf or NaN")
            self.s["emb_max"] = max(self.s["emb_max"], float(np.abs(np.where(np.isfinite(v), v, 0)).max()))
            self.s["emb_rows_pages"] += 1
        elif role == 4:
            w = np.ascontiguousarray(data).view("<u2")
            self.s["router_max"][key] = float(np.abs((w.astype(np.uint32) << 16).view(np.float32)).max())

    def finish(self):
        for key, layer, role, l1 in self.pending_int:
            if layer not in self.scales:
                self.bad(f"{key}: an INT region without its layer's const page (row scales)")
                continue
            G = l1.shape[0]
            s = self.scales[layer][:, SCALE_BASE[role]:SCALE_BASE[role] + G].T          # [G, 128]
            sb = np.ascontiguousarray(s.astype(np.float32)).view(np.uint32)
            ok = ((sb >> 31) == 0) & (((sb >> 23) & 0xFF) > 0) & (((sb >> 23) & 0xFF) < 255)
            if not ok.all():
                self.bad(f"{key}: {int((~ok).sum())} row scales s_r are not positive normal F32 numbers")
            sv = np.where(ok, s, 0.0)
            # D7 for INT rows: the lane sums each group (16 INT8 or 8 INT16 codes, rb * 4 a row) exactly and floors it
            # to the token's LSB 2^(Etok - 141) when its block is below the token's: under rb * 4 LSB a row
            slack_codes = self.int_rb[key] * 4 * 2.0 ** CODE_UNIT_LOG2
            self.s["regions"][key] = {"kind": self.wfmt, "role": role, "g_max_l1": [float(x) for x in (l1 * sv).max(axis=1)],
                                      "g_max_l1_codes": [float(x) for x in l1.max(axis=1)],
                                      "s_min": float(sv[ok].min()) if ok.any() else 0.0, "s_max": float(sv.max()),
                                      "slack_codes": slack_codes, "slack": slack_codes * float(sv.max())}
        self.pending_int = []
        return self.s


def summarize_image(path, overlays=()):
    hdr, regs = parse_idx(path + ".idx")
    roles, cfg = layout(hdr["layers"] or 2, hdr["tokens"] or 8, hdr["wfmt"])
    S = Summary(roles, hdr["wfmt"])
    for p in check_layout(roles, cfg, hdr["layers"] or 2, regs, MODEL["vocab"]):
        S.bad(p)
    mm = np.memmap(path, np.uint8, "r")
    ov = {}
    for o in overlays:
        k, f = o.split("=", 1)
        ov[k] = f
    used = set()
    for role, name, layer, expert, base, n, off in regs:
        k = f"{name}:{layer}:{expert}"
        if k in ov:
            data = np.fromfile(ov[k], np.uint8)
            assert data.size == LANES * n * 64, f"overlay {ov[k]}: {data.size} bytes, the region has {LANES * n * 64}"
            used.add(k)
        else:
            data = np.asarray(mm[off:off + LANES * n * 64])
        S.region(role, name, layer, expert, data.reshape(LANES, n * 64))
    if set(ov) - used:
        raise SystemExit(f"overlay regions not in the image: {sorted(set(ov) - used)}")
    s = S.finish()
    s.update(source="image", image=os.path.abspath(path), sha256=sha256_file(path), idx_sha256=sha256_file(path + ".idx"),
             rank=hdr["die"], layers=hdr["layers"], overlays={k: [v, sha256_file(v)] for k, v in ov.items()})
    return s


def summarize_packer(die, wdir, stream, experts):
    """build_image.py's build() with its Image writer replaced by the summarizer (BF16 images only)."""
    sys.path.insert(0, HERE)
    import build_image as BI
    DM = BI.DM
    DM.load_models(argparse.Namespace(wdir=wdir))
    z = np.load(stream)
    meta = json.loads(str(z["meta"]))
    ids = meta["ids"]
    ex = list(range(256)) if experts == "all" else sorted(set(z["L1_sel"].ravel().tolist())) if experts is None \
        else [int(x) for x in experts.split(",")]
    roles, cfg = layout(DM.NL, len(ids), "bf16")
    S = Summary(roles, "bf16")
    regs = []

    class Sink:
        def __init__(self, path):
            self.path, self.off, self.lines = path, 0, []

        def region(self, role, name, layer, expert, base, data):
            self.lines.append(name)
            regs.append((role, name, layer, expert, base, data.shape[1] // 64, self.off))
            self.off += data.size
            S.region(role, name, layer, expert, data)

        def close(self, header):
            for p in check_layout(roles, cfg, DM.NL, regs, MODEL["vocab"]):
                S.bad(p)

    BI.Image = Sink
    a = argparse.Namespace(die=die, ids=ids, experts=ex, out="", stream_bounds=meta["bounds"])
    BI.build(a)
    s = S.finish()
    s.update(source="packer", rank=die, layers=DM.NL, overlays={}, sha256=None, idx_sha256=None,
             packer={"ids": ids, "experts": ex, "wdir": wdir})
    return s


def cert_digest(sums):
    """SHA-256 of the summaries (canonical JSON, by rank): the certificate's identity. Every rank's seal records it,
    and verify-set requires the eight sealed manifests to name the same one."""
    canon = json.dumps(sorted(sums, key=lambda s: (s.get("rank") if isinstance(s.get("rank"), int) else -1)),
                       sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(b"ERGO-RANGE-CERT-v2\0" + canon.encode()).hexdigest()


def lg(x):
    return -math.inf if x <= 0 else math.log2(x)


def check(sums):
    """The certificate of a set of rank summaries."""
    rows, problems = [], []
    ranks = sorted(s["rank"] for s in sums)
    complete = ranks == list(range(8))
    if len(set(ranks)) != len(ranks):
        problems.append(f"two summaries for one rank: {ranks}")
    for s in sums:
        if s.get("version") != VERSION:
            problems.append(f"rank {s['rank']}: summary version {s.get('version')}")
        for p in s["problems"]:
            problems.append(f"rank {s['rank']}: {p}")
        if s.get("overlays"):
            problems.append(f"rank {s['rank']}: summary of an image with overlaid regions {sorted(s['overlays'])} (a tamper control)")
    wf = {s["wfmt"] for s in sums}
    if len(wf) != 1:
        problems.append(f"the ranks differ in weight format: {wf}")
    layers = sorted({int(L) for s in sums for L in s["const"]})
    model_layers = [L for L in layers if any(k.startswith(f"L{L}.") for s in sums for k in s["regions"])]

    def L1(r, g=None):
        """A region's row bound factor: its largest row L1 (or row group g's) plus the lanes' rounding slack."""
        return (max(r["g_max_l1"]) if g is None else r["g_max_l1"][g]) + r.get("slack", 0.0)

    def L1c(r):
        return max(r["g_max_l1_codes"]) + r.get("slack_codes", 0.0)

    def need(s, key):
        if key not in s["regions"]:
            problems.append(f"rank {s['rank']}: region {key} missing")
            return None
        return s["regions"][key]

    def put(what, rank, bound, detail):
        m = 128.0 - lg(bound)
        rows.append({"check": what, "rank": rank, "bound": bound, "log2_bound": lg(bound), "margin_bits": m, "detail": detail})
        if not lg(bound) < LIMIT_LOG2:
            problems.append(f"{what} (rank {rank}): bound 2^{lg(bound):.2f} is not below 2^{LIMIT_LOG2:.0f}")

    def cmax(L, nm):
        vals = [s["const"][str(L)][nm] for s in sums if str(L) in s["const"]]
        if len(vals) != len(sums):
            problems.append(f"layer {L}: a rank lacks the const page")
        return max(vals) if vals else 0.0

    h = max(s["emb_max"] for s in sums)
    h_trace = [("embedding", h)]
    for L in model_layers:
        moe = any(f"L{L}.shared_up" in s["regions"] for s in sums)
        A_xn = math.sqrt(NH) * cmax(L, "n_in") * SIG
        # D4: the RMSNorm outputs themselves are packed to BF16 (moe_elem; a value at or above 2^128 would wrap there
        # silently, not fault), so each is bounded on its own as well as a factor of the rows it feeds
        put(f"L{L} RMSNorm output xn", None, A_xn, f"sqrt(N) max|n_in| s, max|n_in| {cmax(L, 'n_in'):.4g}")
        put(f"L{L} post-attention norm output", None, math.sqrt(NH) * cmax(L, "n_pa") * SIG, "sqrt(N) max|n_pa| s")
        put(f"L{L} Q/K head norm output", None, math.sqrt(HD) * max(cmax(L, "qn"), cmax(L, "kn")) * SIG, "sqrt(128) max|q_norm, k_norm| s")
        qn, kn = cmax(L, "qn"), cmax(L, "kn")
        put(f"L{L} Q/K head RoPE output", None, 2 * math.sqrt(HD) * max(qn, kn) * SIG ** 2, f"max|q_norm| {qn:.4g}, max|k_norm| {kn:.4g}")
        put(f"L{L} attention score q.k", None, HD * qn * kn * SIG ** 4, "128 max|q_norm| max|k_norm| s^4")
        vmax = 0.0
        for s in sums:
            r = need(s, f"L{L}.qkv")
            if r is None:
                continue
            put(f"L{L} QKV rows", s["rank"], L1(r) * A_xn * SIG, f"max row L1 + slack {L1(r):.4g} x A_xn {A_xn:.4g}")
            if r["kind"] != "bf16":
                put(f"L{L} QKV rows before s_r (F32)", s["rank"], L1c(r) * A_xn * SIG, "L1 of the codes + slack x A_xn")
            vmax = max(vmax, L1(r, 9) * A_xn * SIG)                   # row group 9: the V head, with the region's slack
        A_o = vmax * SIG_ATT
        put(f"L{L} attention output (O input)", None, A_o, f"max |V row| over the dies {vmax:.4g} x s_att")
        for s in sums:
            r = need(s, f"L{L}.o")
            if r is not None:
                put(f"L{L} O rows", s["rank"], L1(r) * A_o * SIG, f"max row L1 + slack {L1(r):.4g} x A_o")
                if r["kind"] != "bf16":
                    put(f"L{L} O rows before s_r (F32)", s["rank"], L1c(r) * A_o * SIG, "")
        bg_a, rg_a, n_pa = cmax(L, "bg_a"), cmax(L, "rg_a"), cmax(L, "n_pa")
        h = bg_a * math.sqrt(NH) * n_pa * SIG + rg_a * h * SIG
        h_trace.append((f"L{L} after the attention gate", h))
        A_x = math.sqrt(NH) * cmax(L, "n_ff") * SIG
        put(f"L{L} RMSNorm output x", None, A_x, f"sqrt(N) max|n_ff| s, max|n_ff| {cmax(L, 'n_ff'):.4g}")
        put(f"L{L} post-FFN norm output", None, math.sqrt(NH) * cmax(L, "n_pf") * SIG, "sqrt(N) max|n_pf| s")
        pairs = [("shared_up", "shared_down")] if moe else [("dense_up", "dense_down")]
        for upn, dnn in pairs:
            umax = 0.0
            for s in sums:
                r = need(s, f"L{L}.{upn}")
                if r is None:
                    continue
                u = L1(r) * A_x * SIG
                put(f"L{L} {upn} rows", s["rank"], u, f"max row L1 + slack {L1(r):.4g} x A_x {A_x:.4g}")
                if r["kind"] != "bf16":
                    put(f"L{L} {upn} rows before s_r (F32)", s["rank"], L1c(r) * A_x * SIG, "")
                put(f"L{L} {upn} relu^2", s["rank"], u * u * SIG, "")
                umax = max(umax, u)
            A_a = umax * umax * SIG
            for s in sums:
                r = need(s, f"L{L}.{dnn}")
                if r is not None:
                    put(f"L{L} {dnn} rows", s["rank"], L1(r) * A_a * SIG, f"max row L1 + slack {L1(r):.4g} x A_a {A_a:.4g}")
                    if r["kind"] != "bf16":
                        put(f"L{L} {dnn} rows before s_r (F32)", s["rank"], L1c(r) * A_a * SIG, "")
        if moe:
            ex_sets = [set(s["experts"].get(f"L{L}", {})) for s in sums]
            allx = set().union(*ex_sets)
            for s, es in zip(sums, ex_sets):
                if es != allx:
                    problems.append(f"rank {s['rank']}: layer {L} lacks experts {sorted(allx - es)[:8]} that another rank holds")
            worst_up, worst_dn, worst_sq = (0.0, None), (0.0, None), (0.0, None)
            for s in sums:
                for e, x in sorted(s["experts"].get(f"L{L}", {}).items()):
                    for part in ("up_l1", "down_l1"):
                        if part not in x:
                            problems.append(f"rank {s['rank']}: layer {L} expert {e} has no {part[:-3]} region")
                            x[part] = math.inf
            for e in sorted(allx, key=int):
                ue = [s["experts"][f"L{L}"][e]["up_l1"] * A_x * SIG for s in sums if e in s["experts"].get(f"L{L}", {})]
                A_e = max(ue) ** 2 * SIG
                worst_up = max(worst_up, (max(ue), e), key=lambda t: t[0])
                worst_sq = max(worst_sq, (A_e, e), key=lambda t: t[0])
                for s in sums:
                    x = s["experts"].get(f"L{L}", {}).get(e)
                    if x is not None:
                        worst_dn = max(worst_dn, (x["down_l1"] * A_e * SIG, e), key=lambda t: t[0])
            if allx:
                put(f"L{L} expert up rows (worst of {len(allx)} experts)", None, worst_up[0], f"expert {worst_up[1]}")
                put(f"L{L} expert relu^2 (worst)", None, worst_sq[0], f"expert {worst_sq[1]}")
                put(f"L{L} expert down rows (worst)", None, worst_dn[0], f"expert {worst_dn[1]}")
            ec = max([s["econst"].get(str(L), 0.0) for s in sums] + [cmax(L, "sh_n")])
            put(f"L{L} expert and shared output norm outputs", None, math.sqrt(NH) * ec * SIG, "sqrt(N) max output-norm scale s")
            dn_sh = max([r["bound"] for r in rows if r["check"] == f"L{L} shared_down rows"] + [0.0])
            comb = 9 * max(worst_dn[0], dn_sh, math.sqrt(NH) * SIG) * max(ec, 1.0) * SIG
            put(f"L{L} expert combine (top 8 + shared)", None, comb, f"largest output-norm scale {ec:.4g}")
        bg_f, rg_f, n_pf = cmax(L, "bg_f"), cmax(L, "rg_f"), cmax(L, "n_pf")
        h = bg_f * math.sqrt(NH) * n_pf * SIG + rg_f * h * SIG
        h_trace.append((f"L{L} after the FFN gate", h))
    put("residual stream h (largest over the layers)", None, max(v for _, v in h_trace), "; ".join(f"{k} {v:.4g}" for k, v in h_trace))
    final = [L for L in layers if L not in model_layers]
    for L in final:                                                   # the final const page: the norm before the head
        put(f"final RMSNorm output (head input, page {L})", None, math.sqrt(NH) * cmax(L, "n_in") * SIG, "sqrt(N) max|norm| s")
    # The FP4 accumulator: every block's contribution is at most 32 * 12 * 32767 * 2^(e8 - lsb8) <= that times
    # 2^(-cmw), plus one LSB from the floor; nb of them must stay inside W bits (blk_fx's top alignment). Weight-free,
    # but checked here from the layout the summaries were made with.
    for s in sums:
        for part, (nb, cmw) in sorted(s.get("fp4_acc", {}).items()):
            worst = nb * 32 * 12 * 32767 * 2.0 ** (-cmw) + nb
            if not worst < 2.0 ** (ACC_BITS - 1):
                problems.append(f"rank {s['rank']}: FP4 {part} rows: {nb} blocks at cmw {cmw} can reach 2^{lg(worst):.2f}, "
                                f"past the {ACC_BITS}-bit accumulator")
    # The region bound words: row_round's exponent is bound + etok - ACC - 141, so every
    # bound above holds only if the word is the region's own fx_bf16 "mat" MSB (an INT region's is ACC). A word that
    # differs scales every row value of the region by a power of two, whatever the weights.
    for s in sums:
        for key, r in sorted(s["regions"].items()):
            L = key.split(".")[0][1:]
            c = s["const"].get(L)
            if c is None or "bound_words" not in c:
                problems.append(f"rank {s['rank']}: {key} has no const page with its bound word")
                continue
            word = c["bound_words"][BOUND_WORD[r["role"]]]
            want = r["mat_msb"] if r["kind"] == "bf16" else INT_BOUND
            if want is None or word != want:
                problems.append(f"rank {s['rank']}: {key}'s bound word (const word {320 + BOUND_WORD[r['role']]}) is "
                                f"{word}, the region's own bound is {want}")
    if not complete:
        problems.append(f"incomplete: summaries of ranks {ranks}; a certificate needs ranks 0..7")
    not_image = [s["rank"] for s in sums if s.get("source") != "image"]
    # Coverage: a PASS speaks only of what the images hold. A sealable certificate must hold
    # the whole model: every layer, every expert of every MoE layer, the whole embedding.
    gaps = []
    for s in sums:
        if s.get("layers") != MODEL["layers"]:
            gaps.append(f"rank {s['rank']}: the image declares {s.get('layers')} layers, the model has {MODEL['layers']}")
        for L in range(MODEL["layers"]):
            if str(L) not in s["const"]:
                gaps.append(f"rank {s['rank']}: no const page of layer {L}")
                break
            reg = s["regions"]
            if f"L{L}.qkv" not in reg or f"L{L}.o" not in reg or not (
                    {f"L{L}.dense_up", f"L{L}.dense_down"} <= set(reg) or {f"L{L}.shared_up", f"L{L}.shared_down"} <= set(reg)):
                gaps.append(f"rank {s['rank']}: layer {L} lacks a region")
                break
            if f"L{L}.shared_up" in reg and len(s["experts"].get(f"L{L}", {})) != MODEL["experts"]:
                gaps.append(f"rank {s['rank']}: layer {L} holds {len(s['experts'].get(f'L{L}', {}))} of {MODEL['experts']} experts")
                break
        if not s.get("head_scanned"):
            gaps.append(f"rank {s['rank']}: no head region (its weights must be scanned for Inf and NaN)")
        if s.get("emb_rows_pages", 0) * MODEL["emb_rows_per_page"] < MODEL["vocab"]:
            gaps.append(f"rank {s['rank']}: the embedding holds {s.get('emb_rows_pages', 0)} pages, the vocabulary needs "
                        f"{-(-MODEL['vocab'] // MODEL['emb_rows_per_page'])}")
    verdict = "PASS" if not problems else "REFUSED"
    sealable = verdict == "PASS" and not not_image and not gaps
    return {"version": VERSION, "verdict": verdict, "sealable": sealable, "complete": complete, "digest": cert_digest(sums),
            "model": dict(MODEL), "not_covered": gaps,
            "ranks_not_from_image": not_image, "limit_log2": LIMIT_LOG2, "s": SIG, "s_att": SIG_ATT,
            "min_margin_bits": min(r["margin_bits"] for r in rows) if rows else None,
            "problems": problems, "bounds": rows, "summaries": sums}


def report(cert):
    out = [f"range certificate ({cert['version']}): {cert['verdict']}" +
           ("" if cert["sealable"] else " (not sealable: " + ("REFUSED" if cert["verdict"] != "PASS" else "; ".join(
               ([f"ranks {cert['ranks_not_from_image']} summarized from the packer, not from image files"] if cert["ranks_not_from_image"] else [])
               + ([f"the images do not hold the whole model ({len(cert['not_covered'])} gaps, first: {cert['not_covered'][0]})"] if cert["not_covered"] else []))) + ")"),
           f"digest {cert['digest']}",
           f"ranks: " + ", ".join(f"{s['rank']} ({s['source']}{', sha256 ' + s['sha256'][:16] if s.get('sha256') else ''})" for s in cert["summaries"]),
           f"refuse at 2^{cert['limit_log2']:.0f}; s = {cert['s']}, s_att = {cert['s_att']}; smallest margin "
           f"{cert['min_margin_bits']:.1f} bits below 2^128",
           f"{'check':52s} {'rank':>4s} {'bound':>11s} {'log2':>8s} {'margin':>7s}  detail"]
    for r in cert["bounds"]:
        out.append(f"{r['check']:52s} {'' if r['rank'] is None else r['rank']:>4} {r['bound']:11.4g} {r['log2_bound']:8.2f} "
                   f"{r['margin_bits']:7.1f}  {r['detail']}")
    for p in cert["problems"]:
        out.append("REFUSED: " + p)
    return "\n".join(out)


def verify_set(cert_path, manifests):
    """Before deployment: the eight sealed manifests (seal_image.py) must name this certificate (its digest,
    recomputed from its summaries), one per rank 0..7, each for the image the certificate summarized. Returns the
    problems (none: PASS)."""
    with open(cert_path) as f:
        cert = json.load(f)
    again = check(cert["summaries"])
    out = [] if again["verdict"] == "PASS" and again["sealable"] else [f"the certificate is not a sealable PASS: {(again['problems'] + again['not_covered'])[:3]}"]
    seen = {}
    for m in manifests:
        with open(m) as f:
            lines = f.read().splitlines()
        rank = next((int(x.split()[1]) for x in lines if x.startswith("rank ")), None)
        dig = next((x.split()[1] for x in lines if x.startswith("range_cert_digest ")), None)
        img = next((x.rsplit(" sha256 ", 1)[1] for x in lines if x.startswith("image ") and " sha256 " in x), None)
        if rank is None or dig is None:
            out.append(f"{m}: no rank or range_cert_digest line (sealed without a certificate?)")
            continue
        if rank in seen:
            out.append(f"{m}: rank {rank} also in {seen[rank]}")
        seen[rank] = m
        if dig != again["digest"]:
            out.append(f"{m}: rank {rank} was sealed under range certificate {dig[:16]}, not this one ({again['digest'][:16]})")
        ent = [s for s in cert["summaries"] if s.get("rank") == rank]
        if len(ent) != 1 or ent[0].get("sha256") != img:
            out.append(f"{m}: rank {rank}'s image (sha256 {str(img)[:16]}) is not the one the certificate summarized")
    if sorted(seen) != list(range(8)):
        out.append(f"manifests of ranks {sorted(seen)}; a deployment needs ranks 0..7")
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("summarize")
    p.add_argument("image"); p.add_argument("--out"); p.add_argument("--overlay", action="append", default=[])
    p = sub.add_parser("summarize-packer")
    p.add_argument("--die", type=int, required=True); p.add_argument("--out")
    p.add_argument("--wdir", required=True)
    p.add_argument("--stream", required=True); p.add_argument("--experts", default=None)
    p = sub.add_parser("check")
    p.add_argument("summaries", nargs="+"); p.add_argument("--out")
    p = sub.add_parser("verify-set")
    p.add_argument("cert"); p.add_argument("manifests", nargs="+")
    a = ap.parse_args()
    if a.cmd == "verify-set":
        probs = verify_set(a.cert, a.manifests)
        print("verify-set: " + ("PASS: ranks 0..7 sealed under this certificate" if not probs else "REFUSED") +
              "".join("\n  " + x for x in probs))
        return 0 if not probs else 1
    if a.cmd == "summarize":
        s = summarize_image(os.path.abspath(a.image), a.overlay)
    elif a.cmd == "summarize-packer":
        ex = lambda k: os.path.abspath(os.path.expanduser(k))
        s = summarize_packer(a.die, ex(a.wdir), ex(a.stream), a.experts)
    if a.cmd in ("summarize", "summarize-packer"):
        txt = json.dumps(s, indent=1, sort_keys=True)
        if a.out:
            with open(a.out, "w") as f:
                f.write(txt + "\n")
        print(f"rank {s['rank']} ({s['source']}): {len(s['regions'])} regions, {sum(len(v) for v in s['experts'].values())} "
              f"expert entries, problems {len(s['problems'])}" + "".join("\n  " + p for p in s["problems"]))
        return 0
    cert = check([json.load(open(x)) for x in a.summaries])  # noqa: SIM115
    if a.out:
        with open(a.out, "w") as f:
            f.write(json.dumps(cert, indent=1, sort_keys=True) + "\n")
    print(report(cert))
    return 0 if cert["verdict"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
