# k3-lka1-z2s16 (read-only)

This tree is k3-lka1-z2s (manifest `14b547bc…a68c`) plus two files. Every z2s file is byte-identical to z2s.

- `card_rank_shape.sv`: module `card_rank` shaped by a script (not in this folder) from the frozen 8-bank `card_rank.sv` (`a4e08913…` as exported in `rtl/die-source/`). The shaped copy uses CARD_BANKS and KV_ADDRESS_BITS in place of the 8x8 literals.
  - Yosys equivalence at the default 8x8 shape: PASS, 28,671 cells proven, 0 unproven (run not in this folder).
  - Controls: mut-kvbits FAILs with 1 unproven cell; mut-last-bank FAILs on a port mismatch.
- `whole-die-sources.f`: the 79 die files (`source/…`, in sources.f order), then `card_rank_shape.sv`.
- Build the 16x4 whole die with `-DQWEN_CARD_RANKS=16 -DQWEN_CARD_BANKS=4` and top `card_rank_shape.sv` in place of `card_rank.sv`.
- `card_rank.sv` (8x8) and `card/` are kept unchanged for comparison.
