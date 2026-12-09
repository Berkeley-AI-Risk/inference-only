#!/usr/bin/env python3
"""HBM capacity per die for Ergo on 8 dies with native BF16 non-expert weights (revision 2, worker
the design team). The same formulas and constants as sim/capacity.py (revision 2, which runs only
under Python >= 3.12), with the bytes of each 16-bit format written out:

  native BF16, header "mat"   2 B per weight; the header is one constant per matrix in the region table (0 B)
  native BF16, header "l1"    2 B per weight + 1 B per output row (the row header MSB)
  int16 per row               2 B per weight + 4 B per output row (f32 scale)
and the embedding table either as 2 B per weight (capacity.py's assumption) or as released: Ergo's
tok_embeddings.weight is F32 in the checkpoint, and its values are not BF16 values (checked on 2,000 rows:
the low 16 bits are zero in 1.5e-5 of them), so "as released" is 4 B per weight. The head (output.weight)
is BF16. All [D] from Ergo's config.
  python3 -B capacity_native16.py
"""
H, NQ, NKV, HD, E, FE, FS, V, L = 8192, 64, 8, 128, 256, 4096, 8192, 262144, 64
W, WIN, KVROW = 8, 512, 5 * 64
G = 1e9


def rows_and_weights():
    attn_w = (NQ + 2 * NKV) * HD * H + H * NQ * HD
    attn_r = (NQ + 2 * NKV) * HD + H
    moe_w = attn_w + 2 * FS * H + E * H                   # attention, shared up/down, router
    moe_r = attn_r + FS + H + E
    l0_w = attn_w + 2 * 32768 * H
    l0_r = attn_r + 32768 + H
    return 63 * moe_w + l0_w, 63 * moe_r + l0_r


def main():
    expert = (FE * H + H * FE) * (0.5 + 1 / 32)
    experts = 63 * E * expert
    nw, nr = rows_and_weights()
    hbm = 4 * 24 * G
    print("format of non-expert weights | non-expert per die GB | embedding | embedding per die GB | weights per die GB | free GB | "
          "B=16 max ctx | B=64 max ctx | users at 32K")
    for fmt, per_row in (("native BF16, header mat", 0), ("native BF16, header l1", 1), ("int16 per row", 4)):
        nonexp = nw * 2 + nr * per_row + V * 1 * per_row      # head rows carry the same per-row bytes
        for emb_name, emb_b, shard in (("2 B, replicated", 2, 1), ("F32 as released, replicated", 4, 1),
                                      ("2 B, sharded", 2, W), ("F32 as released, sharded", 4, W)):
            emb = V * H * emb_b / shard
            head = V * H * 2
            die = experts / W + nonexp / W + emb + head / W
            free = hbm - die
            n_glob, n_slide = L // 4, L - L // 4
            ctx = {B: (free / B / (2 * KVROW) - n_slide * WIN) / n_glob for B in (16, 64)}
            kv32 = (n_slide * min(32768, WIN) + n_glob * 32768) * 2 * KVROW
            print(f"{fmt} | {nonexp / W / G:.3f} | {emb_name} | {emb / G:.2f} | {die / G:.2f} | {free / G:.2f} | "
                  f"{ctx[16]:,.0f} | {ctx[64]:,.0f} | {free / kv32:,.0f}")


if __name__ == "__main__":
    main()
