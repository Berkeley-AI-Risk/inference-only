#!/usr/bin/env python3
"""The plaintext memory image of one revision-3 Ergo die ( revision 3, the design team).

Die d's HBM contents for layers 0 and 1, the head, the const pages and the embedding pages of the test's
tokens, placed as sim/token_shapes.py lays them out (run here with --layers 2) and as the sequencer in
rtl/ergo_die.sv (ergo_token_seq) addresses them. The image is plaintext: the test bench's memory model seals
pages itself. K/V records are written by the die at run time and are not in the image.

Every lane of a die is one address space of 64-byte beats and every lane has the same layout, so the image
is a list of regions; a region is written for all 128 lanes and is a whole number of pages (PAGE = token_shapes.py's
page, 68 beats since  revision 3 C1; it was 34):

  IMG       raw bytes. Region i's data is 128 blocks of nbeats * 64 bytes, lane 0 first.
            The beat at (lane l, address a) with base <= a < base + nbeats is at
                offset + (l * nbeats + (a - base)) * 64
            A beat is 512 bits little endian: bit 0 is bit 0 of its first byte.
  IMG.idx   text, one line per region:  role name layer expert base nbeats offset
            (role = token_shapes.py's role id; layer = 2 for the final const page and the head;
            expert = -1 unless the region is one expert's; base and nbeats in beats; offset in bytes)
            and comment lines (#) with the die, the tokens, the experts written, every region bound and
            the sha256 of each const page (128 lanes x PAGE beats, as stored).
  A beat no region covers is not in the image (never written; the K/V area starts empty).

What a region holds (d = die, l = lane, local row r = g * 128 + l is on lane l, row group g):
  BF16 matrices (qkv, o, dense up/down, shared up/down, head): row group g of lane l at beats
      base + g * (K / 32) ..: the K weights of the die's local row r, 32 per beat, weight j of a beat at bits
      [16j +: 16], column order. Local rows: qkv q heads 8d..8d+7 (g = 0..7), k head d (g = 8), v head d (g = 9);
      every other matrix: global row = d * R/8 + r. shared_up_proj and shared_down_proj are stored [in, out]
      in the checkpoint; the image holds them by output row like the others.
  router: beat k of lane l = gate_kernel[64 l + k, 32 d + j], j = 0..31 at bits [16j +: 16]
      (router_lane in rtl/moe_router.sv: lane l holds x elements 64 l .. 64 l + 63).
  FP4 expert regions (base = ebase + L * estride + e * eregion, down at + 272; L is the absolute layer, as
      the sequencer computes it): per row group the scale beats first (the row's E8M0 bytes, 64 per beat),
      then the data beats (the row's MXFP4 bytes, 64 per beat = 128 weights, low nibble = even element).
      up: local row r = global row 512 d + r, 4 + 64 beats; down: global row 1024 d + r, 2 + 32 beats.
  layer const page (lconst_base + L * PAGE; L = 2: the final page): beat v of lane l, v = 0..8: the lane's 8
      channels g * 128 + l (global 1024 d + g * 128 + l) of vector v as F32 at bits [32g +: 32]; vectors
      n_in, n_pa, bg_a, rg_a, n_ff, n_pf, bg_f, rg_f, sh_n (sh_n zero on a dense layer). bg and rg are
      die_model.gate_parts: bg = sigmoid(w), rg = sqrt((1 + bg) / (1 + e^w)) for the float32 gate scale w, the
      real value rounded once to float32 (not numpy's float32 exp). The final page's vector 0 is norm.weight.
      Lane 0 only, beats 9..29: 32-bit words, word w at beat 9 + w // 16, bits [32 (w % 16) +: 32]: 0..127
      q_norm, 128..255 k_norm (F32), 256..319 this die's 32 router biases as router_fx.bias_q32 (the float32
      bias times 2^32, rounded to the nearest integer, ties to even) in 64-bit two's complement (low word
      first), 320 qkv bound, 321 o
      bound, 322 up bound (dense up or shared up), 323 down bound, 324 head bound (final page only), 325 the
      router's ewmax (largest BF16 exponent field in gate_kernel, MoE layers; DESIGN.md does not fix this word).
      A bound is fx_bf16's "mat" header MSB over the rows this die holds, a signed 32-bit integer.
  expert const (econst_base + L * econst_stride, L absolute as in the sequencer's S_EC): beat e of the block
      (page e // EPP, beat e % EPP, EPP = PAGE; that is beat e of the block): lane l's 8 channels of expert_output_norm.scale[e], as above.
  embedding (emb_base + (t // TPP) * PAGE, TPP = 2 * PAGE): the page of token t holds rows TPP (t // TPP) .. + TPP - 1;
      row t is the 32 bytes at byte (t % TPP) * 32 of the page: the lane's 8 channels as F32 at bits [32g +: 32] of that half beat.

Loader checks: a BF16 weight with exponent field 255 (Inf/NaN), an E8M0 scale byte 255 (NaN), and a
non-finite F32 constant or embedding value stop the build. --verify (default on) reads the finished image
back through the address rule above and compares sampled beats with the checkpoint.

  python3 -I -B sim/build_image.py [--die 0] [--stream $WORK/reference2/die_stream.npz]
Tokens and experts come from the golden stream (its ids and its layer-1 expert choices) unless --ids or
--experts (a list, or "all") is given. Output (real weights: outside the repository): OUT/die<d>.img, .idx.
An existing image is not replaced without --force (a build may be reading it).
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "golden"))
import die_model as DM  # noqa: E402

LANES, PAGE = 128, 68                  # PAGE is set from the layout's configuration in layout()
T0 = time.time()


def log(*a):
    print(f"{time.strftime('%H:%M:%SZ', time.gmtime())} [{time.time() - T0:6.1f}s]", *a, flush=True)


def layout(n_tokens):
    """token_shapes.py's configuration for the 2-layer build: roles and bases."""
    out = subprocess.run([sys.executable, "-B", os.path.join(HERE, "token_shapes.py"), "--layers", str(DM.NL),
                          "--tokens", str(n_tokens)], capture_output=True, text=True, check=True).stdout
    cfg, roles = {}, {}
    for line in out.splitlines():
        f = line.split()
        if not f or f[0] in ("#", "param"):
            continue
        if f[0] == "role":
            roles[int(f[1])] = dict(name=f[2], off=int(f[3]), beats=int(f[4]), rows=int(f[5]), rb=int(f[6]), sb=int(f[8]))
        else:
            cfg[f[0]] = int(f[1])
    global PAGE
    PAGE = cfg.get("page", 34)
    assert cfg["ch"] == 8 and cfg["vb"] == 1 and cfg["tpp"] == 2 * PAGE and cfg["epp"] == PAGE
    return cfg, roles, out


class Image:
    def __init__(self, path):
        self.path, self.off, self.lines, self.regions = path, 0, [], []
        self.fh = open(path + ".tmp", "wb")

    def region(self, role, name, layer, expert, base, data):
        """data uint8 [128, nbeats * 64]."""
        assert data.dtype == np.uint8 and data.shape[0] == LANES and data.shape[1] % (PAGE * 64) == 0, (name, data.shape)
        nbeats = data.shape[1] // 64
        assert base % PAGE == 0
        for b0, n0 in self.regions:
            assert base + nbeats <= b0 or b0 + n0 <= base, f"{name}: overlaps another region"
        self.regions.append((base, nbeats))
        self.fh.write(np.ascontiguousarray(data).tobytes())
        self.lines.append(f"{role} {name} {layer} {expert} {base} {nbeats} {self.off}")
        self.off += data.size

    def close(self, header):
        self.fh.close()
        os.replace(self.path + ".tmp", self.path)
        with open(self.path + ".idx.tmp", "w") as fh:
            fh.write("\n".join(header + ["# role name layer expert base nbeats offset"] + self.lines) + "\n")
        os.replace(self.path + ".idx.tmp", self.path + ".idx")


def by_lane(rows, nbeats):
    """rows uint8 [G * 128, bytes per row] (local row r = g * 128 + l) -> [128, nbeats * 64], zero padded."""
    G = rows.shape[0] // LANES
    out = np.zeros((LANES, nbeats * 64), np.uint8)
    a = rows.reshape(G, LANES, rows.shape[1]).transpose(1, 0, 2)
    out[:, :G * rows.shape[1]] = a.reshape(LANES, -1)
    return out


def bf16_rows(bits, what):
    bits = np.ascontiguousarray(bits, dtype="<u2")
    bad = int((((bits >> 7) & 0xFF) == 0xFF).sum())
    if bad:
        raise SystemExit(f"{what}: {bad} BF16 weights are Inf or NaN; no image written")
    return bits.view(np.uint8).reshape(bits.shape[0], -1)


def bound_of(bits):
    w = DM.FXB.Weights(bits, "mat")
    assert w.bad == 0
    return int(w.msb[0])


def f32_vec(v, d, what):
    """An 8,192-channel F32 vector -> [128, 32] bytes: lane l's channels g * 128 + l of die d, g = 0..7."""
    x = np.asarray(v, np.float32)[1024 * d:1024 * d + 1024]
    if not np.isfinite(x).all():
        raise SystemExit(f"{what}: a non-finite value; no image written")
    return np.ascontiguousarray(x.reshape(8, LANES).T).astype("<f4").view(np.uint8).reshape(LANES, 32)


def const_page(vectors, d, words, what):
    page = np.zeros((LANES, PAGE * 64), np.uint8)
    for v, vec in enumerate(vectors):
        if vec is not None:
            page[:, v * 64:v * 64 + 32] = f32_vec(vec, d, f"{what} vector {v}")
    w = np.zeros(21 * 16, "<u4")
    for i, val in words.items():
        w[i] = val
    page[0, 9 * 64:30 * 64] = w.view(np.uint8)
    return page


def f32_words(v, what):
    v = np.asarray(v, np.float32)
    if not np.isfinite(v).all():
        raise SystemExit(f"{what}: a non-finite value; no image written")
    return DM.fb(v)


def build(a):
    S = DM.S
    d = a.die
    cfg, roles, cfg_text = layout(len(a.ids))
    img = Image(os.path.join(a.out, f"die{d}.img"))
    bounds, const_sha = {}, []
    header = [f"# build_image.py: die {d}; tokens {a.ids}; layer-1 experts {a.experts}",
              f"# layout: token_shapes.py --layers {DM.NL} --tokens {len(a.ids)}: " +
              " ".join(f"{k}={cfg[k]}" for k in ("l0_base", "moe_base", "head_base", "emb_base", "lconst_base", "econst_base",
                                                 "econst_stride", "ebase", "estride", "eregion", "kv_base", "kv_hi"))]

    def matrix(L, role, reg, base):
        bits = reg.bits(d)
        bounds[reg.name] = bound_of(bits)
        r = roles[role]
        assert bits.shape[0] == r["rows"] * LANES and bits.shape[1] == r["rb"] * 32, (reg.name, bits.shape, r)
        img.region(role, r["name"], L, -1, base + r["off"], by_lane(bf16_rows(bits, reg.name), r["beats"]))
        log(f"{reg.name}: {bits.shape[0]} rows x {bits.shape[1]}, bound {bounds[reg.name]}")

    for L in range(DM.NL):
        P = DM.layer_params(L, (0, 0))
        dense = L < cfg["dense_layers"]
        lbase = cfg["l0_base"] + L * cfg["l0_stride"] if dense else cfg["moe_base"] + (L - cfg["dense_layers"]) * cfg["layer_stride"]
        matrix(L, 0, P["qkv"], lbase)
        matrix(L, 3, P["o"], lbase)
        words = {}
        if dense:
            matrix(L, 11, P["up"], lbase)
            matrix(L, 12, P["down"], lbase)
            up, dn = P["up"].name, P["down"].name
        else:
            _, Wk = S.tensor(P["router"])
            Wk = np.asarray(Wk)
            ewmax = int(((Wk >> 7) & 0xFF).max())
            rt = bf16_rows(np.ascontiguousarray(Wk[:, 32 * d:32 * d + 32]), "gate_kernel").reshape(LANES, 64 * 64)
            page = np.zeros((LANES, roles[4]["beats"] * 64), np.uint8)
            page[:, :64 * 64] = rt
            img.region(4, "router", L, -1, lbase + roles[4]["off"], page)
            matrix(L, 5, P["sh_up"], lbase)
            matrix(L, 6, P["sh_dn"], lbase)
            up, dn = P["sh_up"].name, P["sh_dn"].name
            bias = S.f32(P["router_bias"])
            if not np.isfinite(bias).all():
                raise SystemExit("router_bias: a non-finite value; no image written")
            bq = np.array(DM.RFX.bias_q32(bias[32 * d:32 * d + 32]), "<i8").view("<u4")       # ties to even
            words.update({256 + i: int(v) for i, v in enumerate(bq)})
            words[325] = ewmax
            # expert const block: beat e of the block = expert e's norm scale
            nw = P["norm_w"]
            blk = np.zeros((LANES, cfg["econst_stride"] * 64), np.uint8)
            for e in range(nw.shape[0]):
                blk[:, e * 64:e * 64 + 32] = f32_vec(nw[e], d, f"expert_output_norm.scale[{e}]")
            img.region(17, "econst", L, -1, cfg["econst_base"] + L * cfg["econst_stride"], blk)
            for e in a.experts:
                eb = cfg["ebase"] + L * cfg["estride"] + e * cfg["eregion"]
                for role, bn, sn, rows in ((7, "up_proj", "up_proj_scale", np.arange(512 * d, 512 * d + 512)),
                                           (8, "down_proj", "down_proj_scale", np.arange(1024 * d, 1024 * d + 1024))):
                    r = roles[role]
                    blocks = np.asarray(P[bn][e][rows[0]:rows[-1] + 1])
                    scales = np.asarray(P[sn][e][rows[0]:rows[-1] + 1])
                    if (scales == 255).any():
                        raise SystemExit(f"expert {e} {sn}: an E8M0 scale byte is NaN; no image written")
                    assert len(rows) == r["rows"] * LANES and scales.shape[1] <= r["sb"] * 64 and \
                        r["sb"] * 64 + blocks.shape[1] == r["rb"] * 64
                    row = np.zeros((len(rows), r["rb"] * 64), np.uint8)
                    row[:, :scales.shape[1]] = scales
                    row[:, r["sb"] * 64:] = blocks
                    img.region(role, r["name"], L, e, eb + r["off"], by_lane(row, r["beats"]))
            log(f"layer {L}: router, expert const block, {len(a.experts)} experts")
        bg_a, rg_a = DM.gate_parts(P["g_a"])
        bg_f, rg_f = DM.gate_parts(P["g_f"])
        for i, v in enumerate(f32_words(P["qn"], f"layer {L} q_norm")):
            words[i] = int(v)
        for i, v in enumerate(f32_words(P["kn"], f"layer {L} k_norm")):
            words[128 + i] = int(v)
        words.update({320: bounds[P["qkv"].name] & 0xFFFFFFFF, 321: bounds[P["o"].name] & 0xFFFFFFFF,
                      322: bounds[up] & 0xFFFFFFFF, 323: bounds[dn] & 0xFFFFFFFF})
        vecs = [P["n_in"], P["n_pa"], bg_a, rg_a, P["n_ff"], P["n_pf"], bg_f, rg_f, None if dense else P["sh_n"]]
        page = const_page(vecs, d, words, f"layer {L} const")
        const_sha.append(f"layer {L} {hashlib.sha256(page.tobytes()).hexdigest()}")
        img.region(16, "lconst", L, -1, cfg["lconst_base"] + L * roles[16]["beats"], page)

    head = DM.Region("head", "output.weight", "oi", DM.rows_eq(32768), 0)
    matrix(DM.NL, 13, head, cfg["head_base"])
    page = const_page([S.f32("norm.weight")], d, {324: bounds["head"] & 0xFFFFFFFF}, "final const")
    const_sha.append(f"final {hashlib.sha256(page.tobytes()).hexdigest()}")
    img.region(16, "lconst", DM.NL, -1, cfg["lconst_base"] + DM.NL * roles[16]["beats"], page)
    emb = S.tensor("tok_embeddings.weight")[1]
    for pg in sorted({t // cfg["tpp"] for t in a.ids}):
        rows = np.asarray(emb[pg * cfg['tpp']:pg * cfg['tpp'] + cfg['tpp'], 1024 * d:1024 * d + 1024], dtype=np.float32)
        if not np.isfinite(rows).all():
            raise SystemExit(f"embedding page {pg}: a non-finite value; no image written")
        page = np.zeros((LANES, PAGE * 64), np.uint8)
        b = np.ascontiguousarray(rows.reshape(rows.shape[0], 8, LANES).transpose(2, 0, 1)).astype("<f4").view(np.uint8)
        page[:, :rows.shape[0] * 32] = b.reshape(LANES, -1)
        img.region(14, "emb", -1, -1, cfg["emb_base"] + pg * PAGE, page)
    header.append("# bounds (fx_bf16 'mat' header MSB over this die's rows): " + json.dumps(bounds))
    header.append("# const pages sha256 (gate constants: exact value rounded once; router biases: ties to even): " + "; ".join(const_sha))
    if a.stream_bounds is not None:
        for k, v in bounds.items():
            assert a.stream_bounds[k][d] == v, f"bound of {k} differs from the golden stream's"
        header.append("# bounds equal to the golden stream's (die_stream.npz meta)")
    img.close(header)
    log(f"wrote {img.path} ({img.off:,} bytes, {len(img.lines)} regions) and .idx")
    return img.path, cfg, roles


class Reader:
    """The address rule of the docstring, as a test bench would implement it."""

    def __init__(self, path):
        self.mm = np.memmap(path, np.uint8, "r")
        self.regs = []
        for line in open(path + ".idx"):
            if not line.startswith("#"):
                f = line.split()
                self.regs.append((int(f[4]), int(f[5]), int(f[6]), f[1], int(f[2]), int(f[3])))

    def beat(self, lane, addr):
        for base, n, off, *_ in self.regs:
            if base <= addr < base + n:
                o = off + (lane * n + (addr - base)) * 64
                return np.asarray(self.mm[o:o + 64])
        return None


def verify(a, path, cfg, roles):
    """Sampled beats of the finished image against the checkpoint, through independent index arithmetic."""
    S, d, R = DM.S, a.die, Reader(path)
    rng = np.random.default_rng(488)
    n = 0

    def u16(b):
        return b.view("<u2")

    for L, tensor, role, base, glob, K in (
            (0, "layers.0.attention.wqkv.weight", 0, cfg["l0_base"], None, 8192),
            (0, "layers.0.attention.wo.weight", 3, cfg["l0_base"], lambda r: 1024 * d + r, 8192),
            (0, "layers.0.feed_forward.up.weight", 11, cfg["l0_base"], lambda r: 4096 * d + r, 8192),
            (0, "layers.0.feed_forward.down.weight", 12, cfg["l0_base"], lambda r: 1024 * d + r, 32768),
            (1, "layers.1.attention.wqkv.weight", 0, cfg["moe_base"], None, 8192),
            (1, "layers.1.attention.wo.weight", 3, cfg["moe_base"], lambda r: 1024 * d + r, 8192),
            (2, "output.weight", 13, cfg["head_base"], lambda r: 32768 * d + r, 8192)):
        W = S.tensor(tensor)[1]
        for _ in range(64):
            r = int(rng.integers(roles[role]["rows"] * LANES))
            c = int(rng.integers(K // 32))
            if glob is None:                                   # qkv: q heads, then k, then v
                g, l = divmod(r, 128)
                grow = 1024 * d + r if g < 8 else (8192 if g == 8 else 9216) + 128 * d + l
            else:
                grow = glob(r)
            got = u16(R.beat(r % 128, base + roles[role]["off"] + (r // 128) * roles[role]["rb"] + c))
            assert np.array_equal(got, np.asarray(W[grow, 32 * c:32 * c + 32])), (tensor, r, c)
            n += 1
    for tensor, role in (("layers.1.feed_forward.shared_up_proj", 5), ("layers.1.feed_forward.shared_down_proj", 6)):
        W = S.tensor(tensor)[1]                                 # [in, out]
        for _ in range(64):
            r, c = int(rng.integers(1024)), int(rng.integers(256))
            got = u16(R.beat(r % 128, cfg["moe_base"] + roles[role]["off"] + (r // 128) * 256 + c))
            assert np.array_equal(got, np.asarray(W[32 * c:32 * c + 32, 1024 * d + r])), (tensor, r, c)
            n += 1
    Wk = S.tensor("layers.1.feed_forward.gate_kernel")[1]
    for _ in range(64):
        l, k = int(rng.integers(128)), int(rng.integers(64))
        assert np.array_equal(u16(R.beat(l, cfg["moe_base"] + roles[4]["off"] + k)), np.asarray(Wk[64 * l + k, 32 * d:32 * d + 32]))
        n += 1
    p = "layers.1.feed_forward."
    for e in a.experts[:8]:
        eb = cfg["ebase"] + 1 * cfg["estride"] + e * cfg["eregion"]
        for nm, off, rows_die, sbeats, dbeats in (("up_proj", 0, 512, 4, 64), ("down_proj", 272, 1024, 2, 32)):
            Bk, Sc = S.tensor(p + nm)[1], S.tensor(p + nm + "_scale")[1]
            for _ in range(8):
                r = int(rng.integers(rows_die))
                grow = (512 if nm == "up_proj" else 1024) * d + r
                rowbase = eb + off + (r // 128) * (sbeats + dbeats)
                s = int(rng.integers(sbeats))
                assert np.array_equal(R.beat(r % 128, rowbase + s), np.asarray(Sc[e, grow, 64 * s:64 * s + 64]))
                b = int(rng.integers(dbeats))
                assert np.array_equal(R.beat(r % 128, rowbase + sbeats + b), np.asarray(Bk[e, grow, 64 * b:64 * b + 64]))
                n += 2
    nw = S.f32(p + "expert_output_norm.scale")
    for _ in range(64):
        e, l = int(rng.integers(256)), int(rng.integers(128))
        got = R.beat(l, cfg["econst_base"] + 1 * cfg["econst_stride"] + (e // cfg["epp"]) * PAGE + e % cfg["epp"])[:32].view("<f4")
        assert np.array_equal(got, nw[e, 1024 * d + np.arange(8) * 128 + l])
        n += 1
    emb = S.tensor("tok_embeddings.weight")[1]
    for t in a.ids:
        for l in (0, 1, 77, 127):
            tp = cfg["tpp"]
            beat = R.beat(l, cfg["emb_base"] + (t // tp) * PAGE + (t % tp) // 2)
            got = beat[32 * ((t % tp) % 2):][:32].view("<f4")
            assert np.array_equal(got, np.asarray(emb[t, 1024 * d + np.arange(8) * 128 + l], dtype=np.float32))
            n += 1
    for L in range(DM.NL + 1):
        vec0 = S.f32("norm.weight" if L == DM.NL else f"layers.{L}.attention_norm.weight")
        for l in (0, 5, 127):
            got = R.beat(l, cfg["lconst_base"] + L * roles[16]["beats"])[:32].view("<f4")
            assert np.array_equal(got, vec0[1024 * d + np.arange(8) * 128 + l])
            n += 1
    qn = S.f32("layers.1.attention.q_norm.weight")
    assert np.array_equal(R.beat(0, cfg["lconst_base"] + roles[16]["beats"] + 9)[:].view("<f4"), qn[:16])
    b0 = DM.RFX.bias_q32(S.f32("layers.1.feed_forward.router_bias")[32 * d:32 * d + 1])[0]
    assert int(R.beat(0, cfg["lconst_base"] + roles[16]["beats"] + 9 + 16).view("<i8")[0]) == b0          # word 256 = beat 25, word 0
    assert R.beat(0, cfg["kv_base"]) is None
    log(f"verify: {n + 3} sampled beats read back through the address rule equal the checkpoint; the K/V area is empty")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--die", type=int, default=0)
    ap.add_argument("--stream", default="die_stream.npz")
    ap.add_argument("--ids", default=None, help="comma-separated token ids (default: the stream's)")
    ap.add_argument("--experts", default=None, help='comma-separated layer-1 experts, or "all" (default: the stream\'s choices)')
    ap.add_argument("--wdir", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--no-verify", action="store_true")
    ap.add_argument("--force", action="store_true", help="replace an existing image")
    a = ap.parse_args()
    for k in ("stream", "wdir", "out"):
        setattr(a, k, os.path.abspath(os.path.expanduser(getattr(a, k))))
    os.makedirs(a.out, exist_ok=True)
    if os.path.exists(os.path.join(a.out, f"die{a.die}.img")) and not a.force:
        raise SystemExit(f"{a.out}/die{a.die}.img exists; a build may be reading it. Use another --out, or --force")
    DM.load_models(a)
    a.stream_bounds = None
    if a.ids is None or a.experts is None:
        z = np.load(a.stream)
        meta = json.loads(str(z["meta"]))
        a.stream_bounds = meta["bounds"]
        ids, experts = meta["ids"], sorted(set(z["L1_sel"].ravel().tolist()))
    a.ids = [int(x) for x in a.ids.split(",")] if a.ids else ids
    a.experts = list(range(256)) if a.experts == "all" else [int(x) for x in a.experts.split(",")] if a.experts else experts
    path, cfg, roles = build(a)
    if not a.no_verify:
        verify(a, path, cfg, roles)


if __name__ == "__main__":
    main()
