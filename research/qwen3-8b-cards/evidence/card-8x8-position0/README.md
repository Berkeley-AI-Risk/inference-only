# 8x8 card, position 0: receipts

**Scope:** position 0 only. Layers 0–34 are checked bit-exact on every die. Layer 35 and the output head are
checked only through the token. These are simulation results only.

The full 8x8 card simulation (z2s release die, Verilator 5.050) ran twice from the same binary: the full run
(`full-42343082`) and the rerun (`rerun-42343083`). Prompt token 9707; expected token 11 (the dense oracle's
step 0).

| File | What |
|---|---|
| `full-42343082/POSITION-0-LINES.txt`, `rerun-42343083/POSITION-0-LINES.txt` | The run's `BIND_READY`, `COMMAND`, `WEIGHT_KEYS`, 35 `BOUNDARY 0` and `TOKEN 0` lines, unedited and in log order. The last `COMMAND 1 151935` line is the STEP for position 1. STEP does not read the token field, so 151935 is a placeholder, not a model input. |
| `full-42343082/CAPTURE-SHA256.txt`, `rerun-42343083/CAPTURE-SHA256.txt` | For each of the 8 dies: the sha256 of its whole position-0 capture (286,720 bytes = 35 × 8,192) and of each layer's 8,192-byte residual. The captures themselves are not included. |
| `compare_position0.py` | `make` writes the two files above from a run folder. `check` compares them with the oracle. |
| `POSITION0-CHECK.json` | Output of `check` on the two runs with the oracle shipped in `rtl/card/memory-fabric/validation/full-decoder/receipts/oracle.json.gz` (sha256 `3f769b6a…e475`). |

**Result.**
- Each run passes 280 of 280 layer checks (8 dies × layers 0–34) with 0 mismatches. Both runs print
  `TOKEN 0 9707 11 12857711 12857729 64 8601993216 109572096`.
- The rerun agrees bit for bit:
  - The line files are identical, sha256 `757d567a…0aa4`.
  - The capture hashes are identical, `a9cebfd8…fe10`.
  - The eight captures concatenated hash to `f97abe79defc4f385e5fe4baab90c304ebdb1ebb0e847f4328f7be2d1e3a15a3` on both runs.

Position 1 (expected token 358) and its rerun are pending (P8).

Reproduce the comparison (step `position0-receipts` in `REPRODUCE-STEPS.json`):

```
python3 -I evidence/card-8x8-position0/compare_position0.py check \
  rtl/card/memory-fabric/validation/full-decoder/receipts/oracle.json.gz \
  evidence/card-8x8-position0/full-42343082 evidence/card-8x8-position0/rerun-42343083 --json OUT.json
```
