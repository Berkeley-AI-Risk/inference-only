# 16x4 die: die bench and native references

The 16x4 die is the release die source with a shaped top: `rtl/die-source-16x4/`. It holds the 90 files of
`rtl/die-source/` (same bytes) plus `card_rank_shape.sv`, `whole-die-sources.f` and `README.md`. Every
build uses `-DQWEN_CARD_RANKS=16 -DQWEN_CARD_BANKS=4`, with `card_rank_shape.sv` as top. All results are
Verilator 5.050 simulations.

## Die bench (`die-bench/`)

The die-level bench drives one die through link agreement, binds and faults. The 16x4 bench differs from the
8x8 bench only in the declared port widths (`tests/sig-8x8.txt`, `tests/sig-core.txt`, `tests/core-16x4.json`).

**The link fixture depends on the die count.** The 16-die fixture (`tests/gen_fixture_n.py` with N=16, made
from the reference model `tests/ref/lka_ref.py`) puts the neighbours at positions 1 and 15. At N=8 the same
generator reproduces the 8x8 fixtures byte for byte.

| Run | Result |
|---|---|
| 49 (+full) | PASS: 499,636 edges, 1,498,910 phase comparisons; WIPED 49-edge withdrawal at edge 249,836 |
| CLEAR | PASS: 858,733 edges, 5 checks, 4 sessions; WIPED at 109,210, 359,117, 608,925 and 858,733; REFUSED at 608,924 |

Every edge count and every WIPED, REFUSED and LINKED edge equals the 8x8 run. The traces differ only in pin
widths. Their hashes are in `results/*/traces.sha256`; the traces themselves are not included.

## Native references (`native-refs/`)

These are the same three replays as for the 8x8 die, with the demonstration key and seeds derived from
published labels (`fixtures/EMULATION-SEEDS-16x4.json`):
- kv seed for rank r: SHA-256("LKA1 emulation host kv seed r/16"), r = 0..15;
- peer seed: SHA-256("LKA1 emulation host peer seed 16").

The 16x4 card simulation uses the same labels. The die ran natively, and again as the whole-die FPGA
wrapper driven through its pin map.

| Replay | Edges | Native | Whole-die wrapper | Native = wrapper | Trace sha256 |
|---|---:|---|---|---|---|
| Control | 499,636 | PASS | PASS | identical | `88aa9180474384facf7d0aa0f6ae30c467ffea0eb58d51394153bfd084346c17` |
| Trained, clean | 299,105 | PASS | PASS | identical | `3e415048c44dc05ed43d67cceb9c9e85a6c6f0e5b82b48b00ab998ec901bc7ab` |
| Trained, damaged | 269,174 | PASS | PASS | identical | `95267687df59446a209c498ea353f9962972cd211d49f3949355dcc09958cc13` |

- The `errors` criterion passed on every run.
- A second machine gave the same six hashes.
- `refs-labelled/` holds the three native traces (gzip) and their run logs.
- `results/savio-42365519/` holds the run lines, trace hashes and `cmp` results.
- Step `native-refs-traces-16x4` in `REPRODUCE-STEPS.json` checks the three traces against the hashes above.

The same replays on the F2 FPGA, and full-token and board results for the 16x4 card, are pending (P11).
