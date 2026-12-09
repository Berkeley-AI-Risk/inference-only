#!/usr/bin/env python3
"""Region layout of one Ergo die, revision 3 (revision 3).

Derived from revision 2's sim/token_shapes.py (../moe-die-ergo-r2). What changed (DESIGN.md section 5):
  * no gaps: a region starts when the vector path says its inputs are ready, so the layout holds sizes only;
  * region kinds 0 INT8, 1 FP4, 2 data, 3 K/V record, 4 INT16, 5 BF16; non-expert matrices are native BF16
    by default (--wfmt bf16: 32 weights per beat), int8 per row (--wfmt int8) or int16 per row (--wfmt int16);
    with int8 or int16 the regions qkv, o, dense up/down and shared up/down are INT rows and the head stays BF16;
    an INT row's scale s_r is in its layer's const region (below);
  * a layer const region per layer (role 16; the one after the last layer is the final norm's) and an expert
    const page per EPP experts and layer (role 17). A lane owns CH = 1,024 / lanes channels of every
    8,192-channel vector (channels g * lanes + l). A const vector is VB = max(1, CH * 4 / 64) beats per lane
    (F32, low bytes first). Layer const region: vectors 0..8 = n_in, n_pa, bg_a, rg_a, n_ff, n_pf, bg_f,
    rg_f, sh_n at beats v * VB; then 21 beats of 16 32-bit words on lane 0 only (word w of beat b is bits
    32w +: 32): words 0..127 q_norm (F32), 128..255 k_norm (F32), 256..319 this die's 32 router biases as
    round(bias * 2^32), 64-bit two's complement, low word first (the router's Q.32 score format), 320 qkv
    bound, 321 o bound, 322 up bound (dense or shared), 323 down bound, 324 head bound (the final region;
    its vector 0 is the final norm weight). A bound is the region's largest weight MSB of fx_bf16's "mat"
    header for the rows this die holds, a signed 32-bit integer. bg_a, rg_a, bg_f, rg_f are the gate's two
    factors as float32 (die_model.gate_parts). Beats 30 to 33 hold the per-row scales s_r (F32) of the layer's
    INT rows, on every lane: entry k of lane l is bits 32 (k mod 16) +: 32 of beat 30 + k / 16, and is s_r of the
    lane's local row g * 128 + l of the region at offset o: k = o + g, o = 0 qkv, 10 o, 18 dense or shared up,
    50 dense down, 26 shared down (rtl/ergo_vec.sv; zero on a BF16 layer). An INT region's bound word is ACC
    (int_lsb = 0, as rtl/ergo_die.sv fixes it).
    Expert const page: expert e's norm scale at beats (e mod EPP) * VB of page e div EPP, EPP = PAGE / VB;
  * the embedding is F32 and sharded: TPP = PAGE * 64 / (CH * 4) token rows per page and lane, row t at
    byte (t mod TPP) * CH * 4 of page t div TPP (128 lanes, 68-beat pages: 136 rows per page, half a beat each);
  * pages are PAGE = 68 beats (4,352 B; --page, CONTROLS.md C1 of revision 3: the opener's margin is 27% at 68 beats and
    1.5% at revision 2's 34); the die's PAGE_BEATS parameter must equal it;
  * every K/V record region is in one K/V area at KV_LO .. KV_HI (the write fence), outside the weight
    regions: per layer, per user, K then V; a sliding layer holds WIN records per user and kind (a ring),
    a global layer CTX records.

Prints the configuration read by sim/sched_rom.py (the die's schedule ROM), by the test benches and by
sim/build_image.py. All addresses are beats (64 B) inside one lane; every lane of a die has the same layout.

  python3 -B token_shapes.py [--B 1] [--wfmt bf16] [--layers 64] [--ctx 4096] [--lanes 128] [--win 512] > run.cfg
"""
import argparse
import sys

H, NQ, NKV, HD, E, K, FE, FS, FD, V, NL = 8192, 64, 8, 128, 256, 8, 4096, 8192, 32768, 262144, 64
W, PAGE, REC = 8, 68, 5
ROLES = {0: "qkv", 1: "k", 2: "v", 3: "o", 4: "router", 5: "shared_up", 6: "shared_down", 7: "expert_up",
         8: "expert_down", 9: "k_glob", 10: "v_glob", 11: "dense_up", 12: "dense_down", 13: "head", 14: "emb",
         16: "lconst", 17: "econst"}
cd = lambda a, b: -(-a // b)


def main():
    global PAGE
    ap = argparse.ArgumentParser()
    ap.add_argument("--B", type=int, default=1)
    ap.add_argument("--G", type=int, default=32)
    ap.add_argument("--wfmt", default="bf16", choices=("bf16", "int16", "int8"))
    ap.add_argument("--tokens", type=int, default=2, help="decode steps before the sequencer stops (0 = no limit)")
    ap.add_argument("--layers", type=int, default=NL)
    ap.add_argument("--dense-layers", dest="dense_layers", type=int, default=1)
    ap.add_argument("--ctx", type=int, default=4096, help="records per user and kind on a global layer (CTX_MAX)")
    ap.add_argument("--win", type=int, default=512, help="sliding window (ring length)")
    ap.add_argument("--lanes", type=int, default=128)
    ap.add_argument("--acc", type=int, default=48)
    ap.add_argument("--ap", type=int, default=16, help="attention positions per clock (build parameter, recorded)")
    ap.add_argument("--pos0", type=int, default=0, help="test only: position of the first step")
    ap.add_argument("--glob-all", dest="glob_all", type=int, default=0)
    ap.add_argument("--page", type=int, default=PAGE, help="beats per page (the die's PAGE_BEATS)")
    a = ap.parse_args()
    PAGE = a.page
    B, LANES = a.B, a.lanes
    assert H // W % LANES == 0 and a.ctx % LANES == 0 and a.win % LANES == 0
    CH = H // W // LANES
    VB = max(1, CH * 4 // 64)
    TPP = PAGE * 64 // (CH * 4)
    EPP = PAGE // VB
    CBEATS = 9 * VB + 21 + 4                       # + the 4 scale beats (the region is one page either way)

    def pad(n):
        return cd(n, PAGE) * PAGE

    wk, wpb = {"bf16": (5, 32), "int16": (4, 32), "int8": (0, 64)}[a.wfmt]
    rep = cd(B, a.G)
    roles = {}

    def mat(rows_die, cols, per_beat=None):        # a non-expert matrix: rows per lane, beats per row, beats
        rpl, rb = rows_die // LANES, cols // (per_beat or wpb)
        return rpl, rb, pad(rpl * rb)

    # role: (beats per lane, rows per lane, beats per row, passes, scale beats, kind, common-mode weight)
    r, rb, bt = mat((NQ + 2 * NKV) * HD // W, H)
    roles[0] = (bt, r, rb, rep, 0, wk, 0)
    for rid, n in ((1, a.win), (2, a.win), (9, a.ctx), (10, a.ctx)):
        roles[rid] = (n // LANES * REC, n // LANES, REC, 1, 0, 3, 0)
    r, rb, bt = mat(H // W, NQ * HD)
    roles[3] = (bt, r, rb, rep, 0, wk, 0)
    # router: lane l holds x[(H/LANES) l ..]; one beat per x element, 32 BF16 gate weights (this die's experts)
    roles[4] = (pad(H // LANES), 1, H // LANES, 1, 0, 2, 0)
    r, rb, bt = mat(FS // W, H)
    roles[5] = (bt, r, rb, rep, 0, wk, 0)
    r, rb, bt = mat(H // W, FS)
    roles[6] = (bt, r, rb, rep, 0, wk, 0)
    up_rows, dn_rows = FE // W // LANES, H // W // LANES
    up_rb, dn_rb = cd(H // 32, 64) + H // 128, cd(FE // 32, 64) + FE // 128
    roles[7] = (pad(up_rows * up_rb), up_rows, up_rb, 0, cd(H // 32, 64), 1, 33 - a.acc)
    roles[8] = (pad(dn_rows * dn_rb), dn_rows, dn_rb, 0, cd(FE // 32, 64), 1, 32 - a.acc)
    r, rb, bt = mat(FD // W, H)
    roles[11] = (bt, r, rb, rep, 0, wk, 0)
    r, rb, bt = mat(H // W, FD)
    roles[12] = (bt, r, rb, rep, 0, wk, 0)
    r, rb, bt = mat(V // W, H, 32)                 # the head is BF16 in every mode (its argmax compares raw sums)
    roles[13] = (bt, r, rb, rep, 0, 5, 0)
    roles[14] = (PAGE, 1, PAGE, 1, 0, 2, 0)
    roles[16] = (pad(CBEATS), 1, pad(CBEATS), 1, 0, 2, 0)
    roles[17] = (PAGE, 1, PAGE, 1, 0, 2, 0)

    # weight layout of a layer block (beats per lane): dense layers, then MoE layers
    off, l0 = 0, {}
    for rid in (0, 3, 11, 12):
        l0[rid] = off
        off += roles[rid][0]
    l0_size = off
    off, ml = 0, {}
    for rid in (0, 3, 4, 5, 6):
        ml[rid] = off
        off += roles[rid][0]
    layer_stride = off
    assert l0[0] == ml[0] and l0[3] == ml[3]
    nd = min(a.dense_layers, a.layers)
    l0_base = 0
    moe_base = l0_base + nd * l0_size
    head_base = moe_base + (a.layers - nd) * layer_stride
    emb_base = head_base + roles[13][0]
    emb_pages = cd(V, TPP)
    lconst_base = emb_base + emb_pages * PAGE
    econst_base = lconst_base + (a.layers + 1) * roles[16][0]
    econst_stride = cd(E, EPP) * PAGE
    ebase = pad(1 << 27)
    eregion = roles[7][0] + roles[8][0]
    estride = E * eregion
    assert econst_base + a.layers * econst_stride < ebase
    # K/V area: per layer a block of users x {K, V}; sliding and global blocks differ in size
    s_reg, g_reg = roles[1][0], roles[9][0]
    kv_s, kv_g = B * 2 * s_reg, B * 2 * g_reg
    kv_base = pad(1 << 28)
    assert ebase + a.layers * estride < kv_base
    if a.glob_all:
        n_glob = a.layers
        kv_s_eff, kv_d = kv_g, 0
    else:
        n_glob = a.layers // 4
        kv_s_eff, kv_d = kv_s, kv_g - kv_s
    kv_hi = kv_base + a.layers * kv_s_eff + n_glob * kv_d
    assert kv_hi < 1 << 32

    print(f"# token_shapes.py (revision 3) {' '.join(sys.argv[1:])}")
    print(f"# Ergo rev 6c3135eb; W={W} lanes={LANES} page={PAGE} record={REC}; B={B} G={a.G} wfmt={a.wfmt}; layers={a.layers}")
    for k, v in sorted(a.__dict__.items()):
        print(f"param {k} {v}")
    for rid in sorted(roles):
        bt, rows, rb, rp, sb, kind, cmw = roles[rid]
        o = ml.get(rid, l0.get(rid, roles[7][0] if rid == 8 else 0))
        print(f"role {rid} {ROLES[rid]} {o} {bt} {rows} {rb} {rp} {sb} {kind} {cmw}")
        print(f"#   {ROLES[rid]}: {rows} rows/lane x {rb} beats; {bt} beats/lane = {bt * 64 * LANES:,} B per die")
    for k, v in (("l0_base", l0_base), ("moe_base", moe_base), ("head_base", head_base), ("emb_base", emb_base),
                 ("lconst_base", lconst_base), ("econst_base", econst_base), ("econst_stride", econst_stride),
                 ("layer_stride", layer_stride), ("l0_stride", l0_size), ("ebase", ebase), ("eregion", eregion),
                 ("estride", estride), ("dense_layers", nd), ("glob_all", a.glob_all),
                 ("kv_base", kv_base), ("kv_s", kv_s_eff), ("kv_d", kv_d), ("kv_hi", kv_hi),
                 ("win", a.win), ("ctx_max", min(a.ctx, 32768)), ("ch", CH), ("vb", VB), ("tpp", TPP), ("epp", EPP), ("page", PAGE)):
        print(f"{k} {v}")
    print(f"# l0 role offsets {l0}; moe role offsets {ml}")
    print(f"# fence: -GKV_LO={kv_base} -GKV_HI={kv_hi}")


if __name__ == "__main__":
    main()
