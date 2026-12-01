# Both cards built and run from this folder (P12)

**Scope:** layer 0 of one STEP at position 0, on each card shape. These are simulation results only
(Verilator 5.050).

Each card was built from this folder's sources and run to the layer-0 stop by an unpublished wrapper script,
which ran the steps of `REPRODUCE-STEPS.json` from `outdir` to `start-up-signer`, followed by
`card-layer0-8x8` or `card-layer0-16x4`. Each job ran on its own 32-core Linux x86_64 node. Every step ran in
bubblewrap with all namespaces unshared and no network. The sandbox saw only the folder, the toolchain and the
two public inputs (`qwen-w8-model` and `lms-reference`, both hash-checked), and the demonstration key derived
from its public label. Local paths are left out of the two reports. The numbers in the report filenames are
the cluster job IDs of the two runs. A reader repeats the runs with `tools/run_reproduce.py`, steps
`card-layer0-8x8` and `card-layer0-16x4` in `REPRODUCE-STEPS.json` (see
[Reproduce](../../README.md#reproduce)).

| Report | Card | Steps | Result line | Simulation binary | Wire log |
|---|---|---|---|---|---|
| `RUN-8x8-42432454.json` | 8x8 | 10 of 10 PASS | `LAYER0_STOP 0 9707 785443 11312 8 8 222298112 3833856` | `74c78df7…7b6c` | `83b21fec…95f9` |
| `RUN-16x4-42432455.json` | 16x4 | 10 of 10 PASS | `LAYER0_STOP 0 9707 789347 24960 16 16 238288896 6055936` | `cb0c3161…5980` | `6c7b3fa1…bcae` |

- **Result lines.** Each equals the published line for its card, and the step checks it by hash.
- **Binaries.** Each simulation binary has the same sha256 as the binary of that card's tested full-card runs:
  `74c78df7…7b6c` for the 8x8 card (P14, P15) and `cb0c3161…5980` for the 16x4 card (P16, P20).
- **Static checks.** Before running, the replay found 0 open path or pinned-hash gaps (24 and 8 waived in
  `REPRODUCE-STEPS.json`, with reasons).
- **Time.** Building the simulation took 11 minutes (8x8) and 18 minutes (16x4), and the layer-0 stop 26 and
  40 minutes. The whole replay took 44 and 65 minutes.

**The replayed tree.** Both jobs replayed the same tree of 952 files (`tree_sha256` `5098e6ed…914b` in each
report), a draft of this folder made before these reports existed. It differs from this folder only as follows:

- `README.md`, `MANIFEST.json`, `SHA256SUMS` and `evidence/card-full-token/README.md` changed.
- `evidence/start-up-signer/check_signer.py` and its README were revised when the start-up fixtures were
  published, after these runs; the replay ran the earlier check. The step `start-up-signer` now also lists
  `rtl/card/SOURCES.json` among its needs; its command and expected output are unchanged.
- `evidence/card-from-folder/` (this folder) and `evidence/card-full-token/16x4-position1/` were added.
- `REPRODUCE-STEPS.json` gained the step `position1-receipts-16x4`, which checks the files of
  `evidence/card-full-token/16x4-position1/`, and its `about` now gives the memory of `card-layer0-16x4`.
  Every other step is unchanged.

No file under `rtl/`, `card-sim/`, `demo-key/` or `inputs/` changed, and the build and layer-0 steps that ran
are the same.

**Reproduce.** See step 5 of "Reproduce" in the package README. The step `card-layer0-8x8` peaked at 16.0 GiB of
memory and `card-layer0-16x4` at 41.0 GiB (about 44 GB); each ran for under an hour on 32 cores.
