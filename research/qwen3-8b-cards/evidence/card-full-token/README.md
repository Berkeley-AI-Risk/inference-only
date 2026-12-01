# Full card: 8x8 position 1 and 16x4 positions 0 and 1, receipts

**Scope:** one position per folder. At that position, layers 0–34 are checked bit-exact on every die. Layer 35 and
the output head are checked only through the token. These are simulation results only (Verilator 5.050).

Each card simulation ran twice from the same binary: a full run and a rerun. The reference is the dense oracle
shipped in `rtl/card/memory-fabric/validation/full-decoder/receipts/oracle.json.gz` (sha256 `3f769b6a…e475`;
decompressed `623dd37d…72af`). Its sequence for prompt token 9707 begins 11, 358.

| Folder | Card | Runs | Position | Token line (both runs) |
|---|---|---|---|---|
| `8x8-position1/` | 8x8, release tree z2s, binary `74c78df7…7b6c` | full `full-42343082`, rerun `rerun-42343083` | 1 | `TOKEN 1 11 358 12482001 12482019 64 8601993216 108818432` |
| `16x4-position0/` | 16x4, release tree z2s16, binary `cb0c3161…5980` | full `full-42364569`, rerun `rerun-42364570` | 0 | `TOKEN 0 9707 11 13014889 13014907 64 9142534144 156196864` |
| `16x4-position1/` | 16x4, release tree z2s16, binary `cb0c3161…5980` | full `full-42364569`, rerun `rerun-42364570` | 1 | `TOKEN 1 11 358 12555371 12555389 64 9142534144 154394624` |

The 8x8 position-0 receipts of the same two 8x8 runs are in `../card-8x8-position0/`.

| File | What |
|---|---|
| `*/full-*/POSITION-P-LINES.txt`, `*/rerun-*/POSITION-P-LINES.txt` | The run's `BIND_READY`, `COMMAND` and `WEIGHT_KEYS` lines, its 35 `BOUNDARY P` lines and its `TOKEN` lines for positions 0..P, unedited and in log order. A `COMMAND 1 151935` line is the STEP for position 1. STEP does not read the token field, so 151935 is a placeholder, not a model input. |
| `*/full-*/CAPTURE-SHA256.txt`, `*/rerun-*/CAPTURE-SHA256.txt` | For each die: the sha256 of its whole position-P capture (286,720 bytes = 35 × 8,192) and of each layer's 8,192-byte residual. The captures themselves are not included. |
| `compare_position.py` | `make DIES POSITION` writes the two files above from a run folder. `check DIES POSITION` compares them with the oracle. With 8 dies and position 0 it makes the same checks as `../card-8x8-position0/compare_position0.py`. |
| `8x8-position1/CHECK.json`, `16x4-position0/CHECK.json`, `16x4-position1/CHECK.json` | Output of `check` on the two runs. |

**Result.**
- **8x8, position 1.** Each run passes 280 of 280 layer checks (8 dies × layers 0–34) with 0 mismatches. The
  card took token 11, the position-0 output, and published 358, the oracle's step-1 token. The rerun agrees bit
  for bit: the line files are `e7639cc0…a1bd` and the capture-hash files `9540f776…2c86` in both runs. The eight
  position-1 captures concatenated hash to `bf0c2d2b…4e87` in both runs.
- **16x4, position 0.** Each run passes 560 of 560 layer checks (16 dies × layers 0–34) with 0 mismatches. The
  card took the prompt token 9707 and published 11. The rerun agrees bit for bit: the line files are
  `cbbbadf6…5ebd` and the capture-hash files `743042f3…3867` in both runs. The sixteen position-0 captures
  concatenated hash to `3215d56a…e94a` in both runs.
- The 16x4 position-0 receipts were made while both 16x4 runs were computing position 1.
- **16x4, position 1** (addition 5). Each run passes 560 of 560 layer checks (16 dies × layers 0–34) with 0
  mismatches. The card took token 11, the position-0 output, and published 358, the oracle's step-1 token. The
  rerun agrees bit for bit: the line files are `a9ce6fa8…6d7a` and the capture-hash files `3871c0ec…92b8` in
  both runs. The sixteen position-1 captures concatenated hash to `a1610268…5d92` in both runs.

Reproduce the comparisons (steps `position1-receipts-8x8`, `position0-receipts-16x4` and, from addition 5,
`position1-receipts-16x4` in `REPRODUCE-STEPS.json`):

```
python3 -I evidence/card-full-token/compare_position.py check 8 1 \
  rtl/card/memory-fabric/validation/full-decoder/receipts/oracle.json.gz \
  evidence/card-full-token/8x8-position1/full-42343082 evidence/card-full-token/8x8-position1/rerun-42343083 \
  --json OUT-8x8.json
python3 -I evidence/card-full-token/compare_position.py check 16 0 \
  rtl/card/memory-fabric/validation/full-decoder/receipts/oracle.json.gz \
  evidence/card-full-token/16x4-position0/full-42364569 evidence/card-full-token/16x4-position0/rerun-42364570 \
  --json OUT-16x4.json
python3 -I evidence/card-full-token/compare_position.py check 16 1 \
  rtl/card/memory-fabric/validation/full-decoder/receipts/oracle.json.gz \
  evidence/card-full-token/16x4-position1/full-42364569 evidence/card-full-token/16x4-position1/rerun-42364570 \
  --json OUT-16x4-position1.json
```
