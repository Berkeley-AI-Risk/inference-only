# RC2 gate `long-context`: per-position cost of the release K/V unit

Run on 2026-11-30, from 08:37Z (`date -u`); runs finished 08:48Z.
Release gate `long-context`.

## Result

| Figure (release parameters) | Value | Kind |
|---|---:|---|
| Die clocks per earlier position per token, one die, all 36 layers | **2,448** (= 36 × 68) | measured, unit simulation |
| Context lengths simulated (new token at position P = N−1) | N = 64, 65, 128, 256, 512, 1,024, 2,048, 4,096, 8,192, and every N from 1 to 1,024 in one run from an empty history | measured, unit simulation |
| K/V history clocks per token at 2,048 positions (P = 2,047), one die, all layers | **4,937,652** | extrapolated from the per-position cost |
| K/V history clocks per token at 8,192 positions (P = 8,191), one die, all layers | **19,978,164** | extrapolated from the per-position cost |

**Fit.** For one job of the unit (one layer, new row at position P ≥ 64):

    clocks(P) = 68 · P − 2,039        (slope 68.000, intercept −2,039.000)

Ordinary least squares over the eight lengths P = 64 … 8,191 gives these values with every residual
exactly 0 clocks (`logs/fit.txt`). The 960 jobs P = 64 … 1,023 of the honest sweep give the same line,
again with zero residuals, and every step clocks(P) − clocks(P−1) is exactly 68 there. Below the buffer
(P ≤ 63) each step is 34, because the value pass starts at position 64. The one exception is the step
from P = 0 to P = 1, which is 25. A job at P = 0 takes 112 clocks.

For one die and one token at position P ≥ 64, over all 36 layers:

    die K/V clocks(P) = 36 · (68 · P − 2,039) = 2,448 · P − 73,404

The negative intercept comes from the first 64 positions, which cost 34 clocks each, not 68: their values
are kept on the die, so the value pass does not reread them. The same count, exact for every P ≥ 1 that was
simulated, is `34 · R(P) + 69`, where R(P) = (P+1) + max(0, P−63) is the number of records the job reads.
The 69 clocks are the 14-clock key expansion, the write of the new record and its acknowledgement, and the
tag check of the first record.

**Convention.** "At N positions" means the new token sits at position P = N − 1, so it has N − 1 earlier
positions and the job reads N records in the key pass. For P = N instead, add 2,448 clocks:
4,940,100 at P = 2,048 and 19,980,612 at P = 8,192.

**Check on the extrapolation.** The unit itself was simulated at P = 2,047 and P = 8,191 (one layer):
137,157 and 554,949 clocks, equal to the fit. Only the scaling to 36 layers is extrapolated.

**Die clock.** The README draft gives no die clock frequency, and these figures need none. They are die
clock counts. (On F2 the die clock is host-stepped, and the ASIC has no frequency yet.)

## What was measured

- **Unit:** `rank_kv_history.sv` with its AES pipeline `kv_aes256_pipe.sv`, from the frozen release
  tree **k3-lka1-z2**:
  `PRIVATE_TREES/k3-lka1-z2/source/`.
  - The manifest is `k3-lka1-z2-source.sha256`, with sha256 `af81a2ec434faeb07408767e62dc04a6b4859dbfa4f543a1afd207adfdcb9ccb`.
    All 90 entries rehash OK.
  - `rank_kv_history.sv` is `e0954e57…48ef`, the history that was reviewed independently.
  - `kv_aes256_pipe.sv` is `953b7d1c…2acd`, and `kv_record_key.sv` is `9e53f2f6…857cff`.
  - All three match the manifest. The z2s tree has the same three files byte for byte.
  - `bench/build.sh` rechecks the manifest hash and every compiled file before each build.
- **Parameters:** read from the release instance, not assumed.
  - `rank_authenticated_attention.sv:61` instantiates the history with `RESCAN_VALUES(1)` and `FOLD(2)`,
    and passes `BUFFERED_ROWS` and `TWO_TAPES` down.
  - `BUFFERED_ROWS` is 64, the default of `residual_attention_rank.sv:5`. `qwen_compute_die.sv:170` does not
    override it.
  - `TWO_TAPES` is 0: `card_rank.sv:90` and the card burst group tie `bind_tape` and `job_tape` low and
    pass no `TWO_TAPES`.
  - `OUTSTANDING`, `RECORD_BUFFERS` and `KS_DEPTH` are not overridden anywhere on the die, so the module
    defaults apply: 4, 2 and 34.
  - The build uses exactly `-GRESCAN_VALUES=1 -GBUFFERED_ROWS=64 -GFOLD=2 -GTWO_TAPES=0`.
- **Record key:** `kv_record_key.sv` (the on-die KDF) is hash-checked but not compiled. As in the
  independent review benches, the bench supplies the 256-bit record key on `bind_key`, and the history's ports
  and timing do not depend on where the key comes from. The KDF runs at bind and rotation, not per job.
- **Traffic:** only legal protocol traffic.
  - The **sweep** binds once and appends positions 0 … 1,023 of one layer from an empty history. Every
    record the unit reads is one it wrote itself.
  - The **preset** runs (one job at P = N−1) load N−1 records sealed by pyca/cryptography under the same
    key, nonce and header rules, then set the history's per-layer `next_position` to P through the
    simulator. This is the state the unit reaches after P honest appends.
  - At every shared position (P = 63, 64, 127, 255, 511, 1,023), preset and sweep clocks are equal.
  - Every released row is compared with its plaintext, in order. Every record the unit wrote
    (1,033 in all) opens under the independent pyca model (`logs/check-writes.log`). The residue probe
    is zero after every job. Totals: 36 scenarios PASS, `FAILURES 0` in every log (`logs/summary.txt`).
- **Data:** synthetic. Random 512-byte K/V payloads and a key come from Python `random.Random(1)`
  (`bench/gen_image.py`). No lab key and no demo key were used. No AWS and no Savio.
- **Memory model (baseline):** the bench models the untrusted record memory.
  - Returns are in order, the first beat comes 12 clocks after the command, and up to 8 commands can queue.
  - The read and write buses run at full rate, and `row_ready` is high on every clock.
- **Where the clocks go (`PHASES` lines):**
  - The append handshake is clock 0.
  - The write command is at 15, after the key expansion.
  - The write acknowledgement is at 79, and the first read beat at 92.
  - The first verified row is at 111.
  - After that, one record is verified every 34 clocks. The AES pipeline at FOLD 2 issues one J0 and
    16 counter-block pairs per record, two clocks each (17 × 2 = 34). The bus would allow 18.
  - `done` comes one clock after the last row.

## Sensitivity (one job at P = 1,023 and P = 4,095)

| Variation | Slope (clocks/position, one layer) | Change per job |
|---|---:|---|
| baseline (lat 12, 8 queued, full rate, row every clock) | 68 | — |
| memory latency 40 / 100 / 110 / 118 clocks | 68 | +30 / +150 / +170 / +186 (intercept only) |
| memory latency 120 / 130 / 150 / 200 / 400 clocks | 69 / 74 / 84 / 109 / 209 | latency-bound |
| 2 queued commands; harness bus pattern (cmd 6/7, write 4/5, read 5/6 clocks) | 68 | 0 |
| consumer takes a row every 2nd / 4th clock | 68 | +1 |

**Qualification for the README.** The 68 clocks per position per layer (2,448 per die and token) holds
while the round-trip latency of the record memory is **at most 118 die clocks**. With
`OUTSTANDING = 4` reads in flight, four records cover 4 × 34 = 136 clocks, which is 118 clocks of latency
plus 18 beats. Above that, the unit is latency-bound. The measured slope is then (L + 18)/2 clocks per
position per layer: 69 at L = 120 and 209 at L = 400. The bus pattern and the consumer do not matter at
FOLD 2: the AES pipeline, not the bus, sets the 34 clocks per record.

## Scaling to one die and all layers

- **One history unit per die.** Each die (rank) of the 8 × 8 card instantiates one `rank_kv_history`:
  `qwen_compute_die.sv:170` → `residual_attention_rank.sv:117` → `rank_authenticated_attention.sv:61`.
  The die owns K/V head `rank >> KV_SHIFT`, which is one head per die on eight ranks
  (`qwen_card_shape.sv`).
- **K and V share the unit and the record.** One 576-byte record carries a position's 2,048-bit key and
  2,048-bit value: a header beat, 16 data beats and a tag beat. One job seals the new row and reads K
  (key pass, positions 0 … P) and V (value pass, positions 64 … P; positions below 64 come from the
  64-row on-die buffer) for one layer.
- **Layer loop.** A token runs layers 0 … 35 in sequence (`append_layer < 36`,
  `qwen_compute_die.sv:188` `final_layer(layer==35)`), with one attention job, and therefore one history
  job, per layer. Each layer needs the previous layer's output, so the 36 jobs do not overlap. The die
  figure is 36 × the unit figure.
- **Not included:** anything outside the history unit.
  - The 128-clock query load and the pairs' work after the last row.
  - The projections, FFN, links and the token head.
  - The bench consumer is never the limit, even at one row per 4 clocks, but this run did not measure
    the die's `qwen_attention_pair` rate. An earlier attention-level bench (`long-context-gcm`, FOLD 1,
    an older `rank_authenticated_attention.sv` `a09ca16a…`) ran at about 18.5 clocks per record. That
    suggests the pairs keep up with the release unit's 34 clocks per record, but it is context, not
    release evidence.
  - Adding these clocks to the Result 1 card count is not a measurement of a long-context token (README
    Result 2 already says so).

## Files

- `bench/tb_kv_cost.cpp` is the bench. It is a copy of `long-context-gcm/tests/tb_kv.cpp` (`a501143c…cfeb`)
  plus `PHASES` stamps and the `sweep:M` scenario. Nothing else changed.
- `bench/gen_image.py`, `bench/check_writes.py` and `bench/peer_gcm.py` are copies of the
  `long-context-gcm` originals (`1e31be2c…`, `599c1534…`, `cd3df867…`). The only change is that the
  import path now points at this folder.
- `bench/build.sh` builds the bench and `bench/run.sh` runs every measurement. The run takes about 7 min,
  single thread, with a peak RSS of 49 MB. The build peak is 268 MB.
- `fit.py` does the fit, the residuals, the sensitivity table and the die scaling. It writes `fit.json`.
- `logs/`:
  - one log per run;
  - `fit.txt`;
  - `summary.txt`;
  - `check-writes.log`;
  - `images.sha256`, the synthetic images, which are regenerated deterministically by `run.sh`;
  - `binary.sha256`, the bench binary `41a8e903…941a`;
  - `build.log` and `verilator.version` (Verilator 5.050).
- `SHA256SUMS` covers every file in this folder.

Reproduce, from a checkout on the build host (the tree path is the default argument of `build.sh`):

    analysis/rc2-long-context/bench/build.sh WORK/build
    analysis/rc2-long-context/bench/run.sh WORK analysis/rc2-long-context/logs
    python3 analysis/rc2-long-context/fit.py analysis/rc2-long-context/logs --json analysis/rc2-long-context/fit.json
