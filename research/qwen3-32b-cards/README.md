# Qwen3-32B on four encrypted cards

**One connected RTL simulation produced token 25 at 45,727,903 management clocks.**
The four cards passed live activations between them. Card 0 published the result
after eight authenticated returns agreed. [Token rate](#token-rate) gives the
measurement and a separate four-tape estimate. [Check the records](#check-the-receipts)
with Python. The 32B die source, images and reference tools remain unpublished.

## Results at a glance

| ID | Result | Status | Evidence |
|---|---|---|---|
| Q1 | One Qwen3-32B die (the four-bank die of card 0) split over the two FPGAs of an AWS `f2.12xlarge`: smoke tests and three replays (h49, db49, dbclear) pass, and every replay trace is byte-identical to the same bench run on the whole die in simulation (4 of 4). The benches use their own built-in demonstration seeds, **not the model weights**. | **Final** (FPGA functional test; no weights, no 32B arithmetic) | [FPGA: one 32B die on two F2 FPGAs](#fpga-one-32b-die-on-two-f2-fpgas), `evidence/fpga-f2/` |
| Q2 | Card 0 with the **real Qwen3-32B weights**, sealed under the published demonstration key: the 5,120-value token embedding is authenticated on all eight dies, and the residual after layer 0 equals the dense reference on every die, 1,132,945 clocks after STEP. | **Final** (simulation only) | [Real weights in simulation](#real-weights-in-simulation), `evidence/real-weights-sim/step-a-42412598/` |
| Q3 | Card 0, real weights: the residual after **each of layers 0 to 14** equals the dense reference on all eight dies (boundary 14 at 11,352,895 clocks). Layer 15 ran, but its output was not compared (see the section). | **Final** for layers 0–14 (simulation only) | [Real weights in simulation](#real-weights-in-simulation), `evidence/real-weights-sim/step-b-42418348/` |
| Q4 | Hand-off between cards, real weights: a one-layer card 0 sends its output (equal to the reference on all eight dies) as card OUT, in plaintext and over the authenticated, encrypted card link; card 1, given the reference output of layer 15 as card IN (in plaintext and over the card link), computes layer 16 equal to the reference on all eight dies. | **Final** for each side of the hand-off separately (simulation only) | [Hand-off between cards](#hand-off-between-cards), `evidence/real-weights-sim/handoff-*` |
| Q5 | One STEP across four connected 8×8 cards with real weights. Card 0 published the reference token 25 once, after 45,727,903 clocks. | **Measured in RTL simulation** for one request. Four-tape throughput is an estimate. | [Token rate](#token-rate) · [Records](evidence/token-rate/README.md) |

The simulations use Verilator 5.050. Q5 measures global management clocks from
card 0's STEP acceptance through its publication handshake. The local stage
counters start immediately before APPEND. No chip frequency has been measured.

## Four cards in a layer pipeline

Qwen3-32B has the same tokenizer, vocabulary, operators, norms and head width as Qwen3-8B. Only the dimensions change:

| | Qwen3-32B | Qwen3-8B (released card) |
|---|---|---|
| Decoder layers | 64 | 36 |
| Hidden width | 5,120 | 4,096 |
| Query heads : K/V heads (head width 128) | 64 : 8 | 32 : 8 |
| FFN width | 25,600 | 12,288 |
| Vocabulary | 151,936, untied head | 151,936, untied head |

The 32B model is split by layers over **four 8x8 cards** (eight dies with eight memory banks each, as in the
Qwen3-8B 8x8 card):

| Card | Layers | Stage image sha256 | Bytes | Pages (64 KiB) |
|---|---|---|---|---|
| 0 | embedding + 0–15 | `16f8da29…0bcde` | 9,370,599,424 | 142,984 |
| 1 | 16–31 | `daabd5f7…74832` | 7,814,774,784 | 119,244 |
| 2 | 32–48 | `d984e9fc…b1d9a` | 8,302,690,304 | 126,689 |
| 3 | 49–63 + final norm + head | `1ddd9c37…0f437` | 8,106,016,768 | 123,688 |

Within a card, each die holds a share of every layer of its stage, as on the 8B card, and the dies exchange
partial results around an encrypted ring. Between cards, the last die output of a stage (the 5,120-value BF16
residual) travels as **card OUT** to the next card's **card IN**. The card link uses the same link-key agreement
(LKA1) as the dies, and carries the residual as ten AES-256-GCM frames bound to the tape, position and layer. A
receiving card releases nothing until all ten frames have verified. Card 3 computes the final norm, the head and
the greedy token, and returns the token ID.

**The die.** The 32B die is the profiled version of the release die (the version that reads its model's
dimensions from an approved stage record, mentioned in the [root README](../../README.md)), widened for 32B: hidden
width 5,120, 64 query heads, FFN width up to 25,600, up to 64 layers, 64-row weight units, and a longer erase hold
(8,192 clocks instead of 4,096, because the widest on-die memory now has 5,120 words). Each card's stage record and
model root are built into its die. The die source is **not** part of this release.

**Model and numerics.** Upstream checkpoint `Qwen/Qwen3-32B`, revision
`9216db5781bf21249d130ec9da846c4624c16137` (Apache-2.0). All 25 upstream files were checked against the hashes in
`evidence/real-weights-sim/REFERENCE.json` before use. The stage images use the fixed W8 numerics of the Qwen3-8B
card (signed 8-bit projection weights with per-row FP32 scales, BF16 embeddings and norms, greedy token selection),
so they are not bit-for-bit identical to the upstream floating-point model. As a check of the export tool, the
same tool run on Qwen3-8B reproduces the published Qwen3-8B card layout (`611c8b86…19df`) byte for byte. The dense
reference computes the same W8 numerics from the stage images. Workload: prompt token 9707 at position 0; the
reference's greedy token after layer 63 is **25**.

## FPGA: one 32B die on two F2 FPGAs

**What was tested.** The simulations below use 8x8 cards. For the FPGA test, card 0's die was built in the other
card shape of the Qwen3-8B release, sixteen dies with four banks each, with card 0's stage record and model root
built in. Like the Qwen3-8B dies, this four-bank die was split between the two FPGAs of one `f2.12xlarge`: side A holds bank pairs 0, 2 and 3 with the control, link, prepare and
enrolment logic; side B holds bank pair 1 and the attention engine. Both sides report identity tag `0x32042C` and
have no debug probe (probe width 0). The split crosses 4,073 bits from A to B and 917 bits from B to A, which the host
moves between the FPGAs at every die clock edge.

**F2 run** (2026-12-01, 16:24–16:36 UTC). Both slots were reloaded before every step.

| Step | Stimulus | Result | Die clock edges (host = side A = side B) |
|---|---|---|---:|
| smoke | identity, single step, register timing | PASS | — |
| h49 | the 16x4 host harness, control arm (key withdrawal, two binds, stalled bank burst, bad memory reply, invalid STEP) | PASS; trace `8344b4c3…6e35` identical to the whole-die run | 507,828 |
| db49 | the 16x4 die bench, scenario 49 (same events) | PASS; traces `ad9821a1…1ba6` and `5007cb74…dace` identical | 507,828 |
| dbclear | the die bench, clear scenario: CLEAR during the X25519 ladder, CLEAR before CONFIRM, a refused data frame in place of CONFIRM, then a full link and withdrawal | PASS; trace `e31ece01…d20f` identical | 875,117 |

- The reference for each replay is the **same bench run on the whole, unsplit 32B die** in simulation. No other
  Qwen3-32B reference trace exists. In all, about 1.9 million die clock edges match pin for pin.
- **No weight, plaintext or key files were loaded.** The benches carry their own demonstration seeds. They exercise
  key provisioning, binding, the link handshake, the memory interface and erasure, not 32B arithmetic.
- The die bench's checks of internal state (handshake residue, link masters, entropy residue) cannot be observed
  on the FPGA. They hold in the simulations of the same stimulus.
- The build records give setup slack WNS +0.711 ns on both sides and hold slack +0.010 ns (A) and +0.009 ns (B).
  The routed timing reports are not part of this folder.
- **The images are not public.** This folder gives no image identifiers or load steps, and the host kit that drove
  the run is not published. The receipts can be checked for consistency (step `f2-receipts-q32s16`), not rerun.

Receipts: `evidence/fpga-f2/q32s16-pair/`, described in [`evidence/fpga-f2/README.md`](evidence/fpga-f2/README.md).

## Real weights in simulation

Card 0 (eight dies, eight banks each, layers 0–15 plus the embedding) was simulated with its real stage image,
sealed under the published demonstration key, on a compute cluster. The simulation runner reads each die's
copy of the residual after every layer and prints `STAGE_BOUNDARY_OK` only if all eight copies equal the dense
reference.

| Run (cluster job ID) | What ran | Result |
|---|---|---|
| step (a), 42412598 | card 0 to the end of layer 0 | embedding authenticated on all eight dies at 409,787 clocks; layer 0 equal to the reference at 1,132,945 clocks, 20,048 ring flits |
| step (b), 42418348 | card 0, layers 0–3, then layers 0–15 | layers 0–14 equal to the reference on every die; boundary 14 at 11,352,895 clocks |

- **Per-layer clocks.** Layers 1–14 took 690,153 to 767,631 clocks each (mean 729,996). Layer 0 includes
  the embedding and start-up.
- **Identity control.** In the step (a) job, the same widened source built without the 32B options reproduced
  the published Qwen3-8B 8x8 layer-0 stop line (`LAYER0_STOP 0 9707 785443 11312 8 8 222298112 3833856`) and the
  profiled die's Mistral-7B layer-0 result.
- **Layer 15.** This run's build had no card ports, so after its last layer the stage tried to go on to the final
  norm, which a card without the head does not have. The die refused the address and the card faulted at
  12,037,515 clocks, after layer 15's computation. Layer 15's output was therefore not compared. Card builds with
  card ports send the residual out as card OUT. The [connected run](#token-rate) checked the layer-15 output
  and the input that card 1 consumed on all eight ranks.

## Hand-off between cards

These runs use a **one-layer** card 0 (embedding and layer 0) and the first layer of card 1, with the real weights.

| Run (cluster job ID) | Path | Result |
|---|---|---|
| 42424206 | card 0 → card OUT, plaintext | card OUT equal to the reference after layer 0 on all eight dies; done at 1,096,502 clocks |
| 42429660 | card 0 → card OUT over the card link | the same, through LKA1-bound GCM frames inside the simulated card; retired at 772,430 and done at 774,158 clocks |
| 42424484 | card IN → card 1, plaintext | card 1, given the reference output of layer 15, computes layer 16 equal to the reference on all eight dies at 1,078,957 clocks |
| 42424483 | card IN → card 1 over the card link | the same at 747,793 clocks; link bind 331,164 clocks before STEP |

- Each side of the hand-off was run separately: card 1 starts from the **reference** output of layer 15, not from
  card 0's simulated output.
- In job 42424206 the card-1 half stopped before simulating anything: the runner script looked up a reference
  token that card 1's reference file does not have (`KeyError: 'token'`; card 1 has no head). After the runner was
  corrected, job 42424484 reran that half and passed. Both are recorded.
- In job 42424483 the card-0 half stopped on a test-harness error after the card retired (the harness counted a
  held done signal as a second retirement). After the harness was corrected, job 42429660 reran that half and
  passed. Both are recorded.
- In the link runs the 331,164-clock link bind comes before STEP and overlaps the memory warm-up, so their clock
  counts are smaller than the plaintext runs' and not directly comparable with them.

Receipts: `evidence/real-weights-sim/`, described in [`evidence/real-weights-sim/README.md`](evidence/real-weights-sim/README.md).

## Token rate

**One connected STEP took 45,727,903 management clocks.** On Dec 16, 2026, the
simulated four-card system returned greedy token **25** for prompt token 9707 at
position 0, matching the dense W8 reference. The reciprocal of this latency is
**0.0218685 tokens/s/MHz**. This is a clock-normalized figure for a single request.
There is no measured chip frequency.

Each card had eight dies with eight memory banks per die. Only card 0 embedded
the prompt. At layers 15, 31 and 48 the sending card passed its live residual
to the next compute group through the shared LKA1 and AES-256-GCM link circuits.
Each of the eight rank pairs transferred 5,120 BF16 values in ten frames. The
receiver held each vector until all ten frames authenticated. The simulator
enabled the next card after the sender retired and all eight vectors were ready.
Inactive compute clocks were gated. Link clocks continued to advance.

| Event in the [global trace](evidence/token-rate/connected/fabric.log) | Management clock |
|---|---:|
| Card 0 accepts STEP | 0 |
| Card 1 starts after layer 15 | 11,800,266 |
| Card 2 starts after layer 31 | 22,904,383 |
| Card 3 starts after layer 48 | 34,711,000 |
| Card 3 accepts the collective winner | 45,727,756 |
| All eight return lanes authenticate token 25 | 45,727,902 |
| Card 0 publishes token 25 once | **45,727,903** |

Card 3 sent the same collective decision on eight independently authenticated
lanes. Card 0 required agreement on all eight for tape 0, generation 0 and
position 0. The return took **147 clocks**. Two overlapped the end of card 3's
active interval. The total includes 45,725,951 active clocks, 1,807 clocks waiting
for the three forward transfers to finish, and the remaining 145 return clocks.
It excludes signed admission, the 245,708-clock link setup, APPEND and a further
256 clocks of observation with no duplicate publication.

All 480 internal layer/rank checks matched the reference. The 24 received
vectors matched the corresponding transmitted bytes and reference hashes.
All five simulator processes exited successfully. [Check the records](evidence/token-rate/README.md)
using the [original result](evidence/token-rate/connected/result.json) and
the [rate summary](evidence/token-rate/TOKEN-RATE.json).

**Four-tape estimate.** Perfectly overlapping four independent sequences would
give about **0.08529 tokens/s/MHz** if the slowest stage alone set the interval
between outputs. This estimate divides one million by 11,724,206 clocks, the
maximum of the [separate stage counts](evidence/token-rate/isolated-stages.txt)
of 11,717,856, 11,021,707, 11,724,206 and 10,931,301. Those runs timed each
stage from just before APPEND and supplied reference inputs to cards 1–3.
The simulated link interface has a one-bit tape identifier. The connected
run used a single tape and did not demonstrate four concurrent sequences
or measure sustained throughput.

## What this does not show

- **Sustained throughput.** The timing covers one request at position 0. It does
  not include overlapping tapes or generation at later positions.
- **One signed deployment across all four cards.** Each compute group used a
  separate signed permission fixture. The emulated links used placeholder
  model and stage descriptors for key agreement. They authenticated the frames
  in this test without binding the four real images into one signed deployment.
- **32B weights on the FPGA.** The F2 run used the benches' demonstration seeds, not the weights, and checks
  control, keys, binding, links and erasure, not 32B arithmetic.
- **A hardware result with real weights.** The real-weight evidence is simulation only.
- **A full 32B card, or the four-card pipeline, on FPGAs.** Only one four-bank die of card 0 was tested, on two
  FPGAs. A full card, and the four-card pipeline, would need many more FPGAs, and on AWS the links between dies
  and between cards would pass through the host.
- **Any secret.** The weights are sealed under the published demonstration key. On the FPGA, the link and K/V
  keys come from host-written seeds, and in the two-FPGA test the host sees the wires between the halves in the
  clear.
- **Physical attacks**, fault injection, side channels, and the provisioning chain (how a real die gets its keys),
  as for the [Qwen3-8B card](../qwen3-8b-cards/README.md#threat-model).
- **A real start-up authority.** The simulations' signed start-up fixtures use the demonstration signer of the
  Qwen3-8B card, whose private keys anyone can derive.
- **An end-to-end proof.** No formal proof covers the 32B die, the card link or the pipeline.
- **Reproduction from this repository.** The 32B die source, the stage images, the whole-die reference traces and
  the export and reference tools are not published here. A reader can check the receipts' consistency and the
  reference hashes, but cannot rerun the simulations or the F2 run from this folder.
- **Full design verification.** Independent review of the connected records and timing does not cover every RTL change.

## Check the receipts

From this folder, with Python 3 (standard library only):

```sh
python3 -I -B evidence/fpga-f2/check_q32_f2_receipts.py evidence/fpga-f2/q32s16-pair --json f2.json
python3 -I -B evidence/real-weights-sim/check_sim_receipts.py evidence/real-weights-sim --json sim.json
python3 -I -B evidence/token-rate/check_token_rate.py evidence/token-rate --json token-rate.json
```

Each prints a PASS or FAIL line and exits 1 on any failure. `REPRODUCE-STEPS.json` lists the same steps with the
expected sha256 of each JSON output, and `SHA256SUMS` lists every file of this folder.

## Evidence files

| Path | Contents |
|---|---|
| `evidence/fpga-f2/q32s16-pair/` | the F2 run's receipts: summary, identity reads, reloads, smoke tests, per-replay checks and host logs, trace sha256 |
| `evidence/fpga-f2/check_q32_f2_receipts.py` | checks the receipts (step `f2-receipts-q32s16`) |
| `evidence/real-weights-sim/REFERENCE.json` | dense reference sha256 after every layer (0–63), the stage image and layout hashes, the reference token, and the upstream file hashes |
| `evidence/real-weights-sim/<run>-<job>/` | per run: the simulation runner's log and the job's result lines |
| `evidence/real-weights-sim/check_sim_receipts.py` | checks every printed hash against `REFERENCE.json` (step `sim-receipts`) |
| `evidence/token-rate/` | [connected logs, per-rank hashes, timing and the estimate](evidence/token-rate/README.md) |

## Changelog

- On Dec 19, 2026, Q5 gained the connected Dec 16 measurement and a separate four-tape estimate.
- 2026-12-01: first version: Q1–Q4 final, Q5 pending.
