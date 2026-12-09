#!/usr/bin/env python3
"""Create a 64-layer aliased .idx for die r from a 2-layer all-expert image ( the card integration, the design team).

Follows the exact address mapping of S1 (full-depth/scripts/make_image64.py):
  * layer 0 (dense): qkv, o, dense_up, dense_down, lconst at layer 0 addresses;
  * layers 1..NL-1 (MoE): every layer L >= 1 points to layer 1's plaintext byte offsets in die{r}.img,
    placed at layer L's true 64-layer addresses (qkv, o, router, shared_up, shared_down, all 256 experts'
    up/down, econst, lconst);
  * final: head and final lconst at layer NL addresses;
  * embedding: every token page present in the 2-layer image at emb_base + offset.

Because tb_card_s8 seals each weight page on the fly under its true 64-layer beat address (rank, lane, lp),
aliasing layers 1..63's plaintext byte offsets inside the 1.8 GB 2-layer die{r}.img produces bit-exact identical
plaintext beats and bit-exact identical AES-256-GCM ciphertexts/tags as an expanded 72 GB image, while keeping
all eight dies under 15 GB total instead of 576 GB.

Usage:
  python3 -B make_card_idx64.py DIE_DIR IMG_DIR [--dies 0..7] [--layers 64] [--suffix .64.idx] [--compare-die0 PATH]
"""
import argparse
import os
import subprocess
import sys
import numpy as np

LANES = 128


def layout(shapes_py, layers):
    out = subprocess.run([sys.executable, "-B", shapes_py, "--layers", str(layers), "--tokens", "0"],
                         capture_output=True, text=True, check=True).stdout
    cfg, roles = {}, {}
    for line in out.splitlines():
        f = line.split()
        if not f or f[0] in ("#", "param"):
            continue
        if f[0] == "role":
            roles[int(f[1])] = dict(name=f[2], off=int(f[3]), beats=int(f[4]))
        else:
            cfg[f[0]] = int(f[1])
    return cfg, roles


def read_idx(path):
    regs, header = [], []
    for line in open(path):
        if line.startswith("#"):
            header.append(line.rstrip("\n"))
            continue
        f = line.split()
        if not f:
            continue
        regs.append(dict(role=int(f[0]), name=f[1], layer=int(f[2]), expert=int(f[3]),
                         base=int(f[4]), n=int(f[5]), off=int(f[6])))
    return regs, header


def make_reader(img_path, idx_path):
    mm = np.memmap(img_path, np.uint8, "r")
    rr = []
    for line in open(idx_path):
        if not line.startswith("#") and line.strip():
            f = line.split()
            rr.append((int(f[4]), int(f[5]), int(f[6])))
    rr.sort()
    bases = np.array([x[0] for x in rr], np.int64)

    def beat(lane, addr):
        i = int(np.searchsorted(bases, addr, side="right")) - 1
        if i < 0:
            return None
        b, n, o = rr[i]
        if not (b <= addr < b + n):
            return None
        o += (lane * n + (addr - b)) * 64
        return np.asarray(mm[o:o + 64])

    return beat


def build_one(die, img_dir, c2, r2, c64, r64, nl, suffix, compare_path=None):
    page = c64["page"]
    lc = r64[16]["beats"]
    src_img = os.path.join(img_dir, f"die{die}.img")
    src_idx = src_img + ".idx"
    out_idx = os.path.join(img_dir, f"die{die}{suffix}")
    regs, hdr2 = read_idx(src_idx)
    experts = sorted({r["expert"] for r in regs if r["role"] in (7, 8)})
    if experts != list(range(256)):
        raise SystemExit(f"die {die}: expected all 256 layer-1 experts in {src_idx}, got {len(experts)}")

    plan = []
    for r in regs:
        role, L, b = r["role"], r["layer"], r["base"]
        if role in (0, 3, 11, 12) and L == 0:
            plan.append((role, r["name"], 0, -1, c64["l0_base"] + (b - c2["l0_base"]), r))
        elif role in (0, 3, 4, 5, 6) and L == 1:
            rel = b - c2["moe_base"]
            assert 0 <= rel < c2["layer_stride"]
            for Ln in range(1, nl):
                plan.append((role, r["name"], Ln, -1, c64["moe_base"] + (Ln - 1) * c64["layer_stride"] + rel, r))
        elif role in (7, 8) and L == 1:
            rel = b - (c2["ebase"] + 1 * c2["estride"])
            assert rel == r["expert"] * c2["eregion"] + (0 if role == 7 else r2[7]["beats"]), r
            for Ln in range(1, nl):
                plan.append((role, r["name"], Ln, r["expert"], c64["ebase"] + Ln * c64["estride"] + rel, r))
        elif role == 17 and L == 1:
            assert b == c2["econst_base"] + c2["econst_stride"]
            for Ln in range(1, nl):
                plan.append((role, r["name"], Ln, -1, c64["econst_base"] + Ln * c64["econst_stride"], r))
        elif role == 16:
            assert b == c2["lconst_base"] + L * lc, r
            if L == 0:
                plan.append((role, r["name"], 0, -1, c64["lconst_base"], r))
            elif L == 1:
                for Ln in range(1, nl):
                    plan.append((role, r["name"], Ln, -1, c64["lconst_base"] + Ln * lc, r))
            else:
                plan.append((role, r["name"], nl, -1, c64["lconst_base"] + nl * lc, r))
        elif role == 13:
            plan.append((role, r["name"], nl, -1, c64["head_base"] + (b - c2["head_base"]), r))
        elif role == 14:
            plan.append((role, r["name"], -1, -1, c64["emb_base"] + (b - c2["emb_base"]), r))
        else:
            raise SystemExit(f"die {die}: unexpected region {r}")

    spans = sorted((p[4], p[5]["n"], p[1], p[2], p[3]) for p in plan)
    for (b0, n0, *i0), (b1, n1, *i1) in zip(spans, spans[1:]):
        assert b0 + n0 <= b1, f"die {die}: overlap {i0} {i1}"
    for b, n, *_ in spans:
        assert b % page == 0 and n % page == 0 and b + n <= c64["kv_base"]

    have = {(p[0], p[2], p[3]) for p in plan}
    for Ln in range(1, nl):
        for role in (0, 3, 4, 5, 6, 16, 17):
            assert (role, Ln, -1) in have, (die, role, Ln)
        for e in range(256):
            assert (7, Ln, e) in have and (8, Ln, e) in have, (die, Ln, e)
    for role in (0, 3, 11, 12, 16):
        assert (role, 0, -1) in have
    assert (13, nl, -1) in have and (16, nl, -1) in have

    lines = [f"{role} {name} {L} {e} {base} {r['n']} {r['off']}" for role, name, L, e, base, r in plan]
    header = [
        f"# make_card_idx64.py: die {die}, {nl} layers aliased onto 2-layer {src_img}",
        f"# layout: token_shapes.py --layers {nl}: " + " ".join(f"{k}={c64[k]}" for k in (
            "l0_base", "moe_base", "head_base", "emb_base", "lconst_base", "econst_base",
            "econst_stride", "layer_stride", "ebase", "estride", "eregion", "kv_base", "kv_hi")),
    ] + ["# source header: " + h.lstrip("# ")[:300] for h in hdr2[:2]] + ["# role name layer expert base nbeats offset"]

    with open(out_idx + ".tmp", "w") as fh:
        fh.write("\n".join(header + lines) + "\n")
    os.replace(out_idx + ".tmp", out_idx)

    # Self-check 4,000 random beats against 2-layer source addresses
    new_rd = make_reader(src_img, out_idx)
    old_rd = make_reader(src_img, src_idx)
    cmp_rd = make_reader(compare_path, compare_path + ".idx") if compare_path else None
    rng = np.random.default_rng(506 + die)
    checked = 0
    for _ in range(4000):
        L = int(rng.integers(1, nl))
        lane = int(rng.integers(LANES))
        kind = int(rng.integers(5))
        if kind == 0:
            rel = int(rng.integers(c64["layer_stride"]))
            a_new, a_old = c64["moe_base"] + (L - 1) * c64["layer_stride"] + rel, c2["moe_base"] + rel
        elif kind == 1:
            rel = int(rng.integers(256 * c64["eregion"]))
            a_new, a_old = c64["ebase"] + L * c64["estride"] + rel, c2["ebase"] + c2["estride"] + rel
        elif kind == 2:
            rel = int(rng.integers(c64["econst_stride"]))
            a_new, a_old = c64["econst_base"] + L * c64["econst_stride"] + rel, c2["econst_base"] + c2["econst_stride"] + rel
        elif kind == 3:
            rel = int(rng.integers(lc))
            a_new, a_old = c64["lconst_base"] + L * lc + rel, c2["lconst_base"] + lc + rel
        else:
            if rng.integers(2):
                rel = int(rng.integers(r64[13]["beats"]))
                a_new, a_old = c64["head_base"] + rel, c2["head_base"] + rel
            else:
                rel = int(rng.integers(c64["l0_stride"]))
                a_new, a_old = c64["l0_base"] + rel, c2["l0_base"] + rel
        bn, bo = new_rd(lane, a_new), old_rd(lane, a_old)
        assert bn is not None and bo is not None and np.array_equal(bn, bo), (die, L, kind, lane, a_new, a_old)
        if cmp_rd is not None:
            bc = cmp_rd(lane, a_new)
            assert bc is not None and np.array_equal(bn, bc), (die, L, kind, lane, a_new)
        checked += 1
    assert new_rd(0, c64["kv_base"]) is None
    extra = f", also byte-equal to {compare_path}" if compare_path else ""
    print(f"die {die}: wrote {out_idx} ({len(lines)} regions); verified {checked} random beats{extra}", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("die_dir", help="path to moe-die-ergo-r3")
    ap.add_argument("img_dir", help="directory holding die{r}.img and die{r}.img.idx")
    ap.add_argument("--dies", default="0,1,2,3,4,5,6,7")
    ap.add_argument("--layers", type=int, default=64)
    ap.add_argument("--suffix", default=".64.idx")
    ap.add_argument("--compare-die0", default=None, help="optional expanded 64-layer die0.img to cross-check")
    a = ap.parse_args()
    shapes_py = os.path.join(a.die_dir, "sim/token_shapes.py")
    c2, r2 = layout(shapes_py, 2)
    c64, r64 = layout(shapes_py, a.layers)
    assert c2["page"] == c64["page"] and c2["moe_base"] == c64["moe_base"] and c2["l0_base"] == c64["l0_base"]
    assert all(r2[k] == r64[k] for k in r2)
    for d in [int(x) for x in a.dies.split(",")]:
        cmp_p = a.compare_die0 if d == 0 else None
        build_one(d, a.img_dir, c2, r2, c64, r64, a.layers, a.suffix, cmp_p)


if __name__ == "__main__":
    main()
