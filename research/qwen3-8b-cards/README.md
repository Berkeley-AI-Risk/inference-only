# Encrypted inference card for Qwen3-8B: release die k3-lka1-z2s (preview)

**Status: PREVIEW, 2026-11-30.** This is not a release, and the overall independent release check is on
**HOLD**. The table below marks each result **Final**, **Pending** (with the open check named) or
**Extrapolated**. New evidence is added as new rows and new files; see the [Changelog](#changelog).

This folder describes a proposed inference-only card that serves one model, Qwen3-8B. The card is built from
identical dies. The design encrypts weight pages in external memory, inference payloads on the ring and
attention-cache records stored off-die. The host supplies input token IDs and receives output token IDs.
Control traffic is visible. The card has not been manufactured. No chip clock frequency exists, so performance
figures are clock counts from simulation. The FPGA work is a functional test only: on the FPGA the host holds
or computes every key (see [What this does not show](#what-this-does-not-show)).

## Results at a glance

| ID | Result | Status | Evidence |
|---|---|---|---|
| P1 | Native references: the release die, unsplit and split into its two FPGA halves, replays the control, trained-clean and trained-damaged fixtures with the demonstration key. 12 of 12 split-pin traces are byte-identical to native. | **Final** | [Native references](#native-references), `evidence/native-refs/` |
| P2 | The 8x8 card matches the reference after layer 0 on both z2 and the release tree z2s. After CLEAR mid-token, a weight fault or a K/V fault, the replay also matches at the layer-0 stop. The weight-fault and K/V-fault arms are the r3 harness runs, and each replays to the layer-0 stop. | **Final** | [Card arms](#card-arms-8x8-card), `evidence/card-arms/` |
| P3 | Per-position cost of the release K/V unit: 2,448 die clocks per earlier position per token (one die, all layers). | **Final** (measured, unit simulation) | [Context length](#context-length), `evidence/long-context/` |
| P4 | K/V history clocks per token at 2,048 and 8,192 positions: 4,937,652 and 19,978,164. | **Extrapolated** from P3 | [Context length](#context-length) |
| P5 | LKA1 link-key agreement, ProVerif model: 7 of 7 experiments as expected (4 security experiments, 3 weakened-design controls that find the attack). | **Final** | [Link-key agreement](#link-key-agreement-lka1), `evidence/link-keys/model/` |
| P6 | Independent reviews of the release die's RTL changes. | **Final** for the items listed; overall check on **HOLD** | [Reviews](#reviews), `evidence/reviews/REVIEWS.md` |
| P7 | Side A of the eight-bank die (FPGA 1 of 2) meets its post-route timing constraints. | **Superseded** by P17: this fit is of the z2s pair, which is not the release pair, and it is withdrawn from the release | [FPGA](#fpga-side-a-of-the-eight-bank-die) |
| P8 | The 8x8 full-card test expects 9707 → 11 → 358. At each position it compares 35 intermediate layer outputs on every die, then compares the final token. A second run of the same binary must agree. | **Final** (simulation only; position 0 in P14, position 1 in P15) | [8x8 full card, position 0](#8x8-full-card-position-0), [position 1](#8x8-full-card-position-1) |
| P9 | Erasure on the whole die: residue bench at every cause (CLEAR, reset, permit loss, internal fault). | **Final** (simulation, both release shapes; one reset line is the next session's key derivation inside the hold, see the section) | [Erasure on the whole die](#erasure-on-the-whole-die), `evidence/residue/` |
| P10 | Side B of the eight-bank die: route, timing and image; then the two-FPGA board run of the three replays. | **Final** in P17 (the release pair z2sc) | [FPGA: the release pair z2sc](#fpga-the-release-pair-z2sc) |
| P11 | Full-token simulation, rerun and board checks for the 16x4 card. | **Pending** (the board checks only; the full token passed in simulation: position 0 in P16, position 1 in P20) | [First-layer timing](#first-layer-timing), [16x4 full card, position 0](#16x4-full-card-position-0) |
| P12 | Card simulation reproducible from this folder (`card-sim/run.sh` build and layer-0 stop). | **Final** for both shapes (simulation; built from this folder, binaries identical to the tested runs) | [Card simulation from this folder](#card-simulation-from-this-folder), `evidence/card-from-folder/` |
| P13 | 16x4 die (four banks; source `rtl/die-source-16x4/` = the 90 files of the release die plus the shaped top `card_rank_shape.sv`): die bench 49 and CLEAR pass with the same edge counts as the 8x8 die; native references for control, trained clean and trained damaged pass, and the whole-die FPGA wrapper's traces are byte-identical to native (3 of 3). | **Final** (simulation) | [16x4 die](#16x4-die-die-bench-and-native-references), `evidence/16x4/` |
| P14 | 8x8 full card, position 0 (part of P8): token 9707 → 11, equal to the dense reference. Layers 0–34 are checked bit-exact on every die (280 of 280 checks in each run), and the rerun is bit-identical. Layer 35 and the head are checked only through the token. | **Final** (simulation only; position 0 only) | [8x8 full card, position 0](#8x8-full-card-position-0), `evidence/card-8x8-position0/` |
| P15 | 8x8 full card, position 1 (completes P8): the card took token 11, its own position-0 output, and published 358, equal to the dense reference. Layers 0–34 are checked bit-exact on every die (280 of 280 checks in each run), and the rerun is bit-identical. Layer 35 and the head are checked only through the token. | **Final** (simulation only; position 1 only) | [8x8 full card, position 1](#8x8-full-card-position-1), `evidence/card-full-token/8x8-position1/` |
| P16 | 16x4 full card, position 0 (part of P11): token 9707 → 11, equal to the dense reference. Layers 0–34 are checked bit-exact on all 16 dies (560 of 560 checks in each run), and the rerun is bit-identical. Layer 35 and the head are checked only through the token. | **Final** (simulation only; position 0 only) | [16x4 full card, position 0](#16x4-full-card-position-0), `evidence/card-full-token/16x4-position0/` |
| P17 | The two-FPGA release pair z2sc (the release die source, split along cut `0x2a`): both halves meet their post-route timing constraints (setup WNS +0.711 ns on each side), and on an F2 instance the control, trained-clean and trained-damaged replays with the demonstration key give traces byte-identical to the native references (3 of 3). The F2 variant of the strict trace checker passes 3 of 3; the unmodified simulation checker fails 3 of 3, only on the simulation-only CONTRACT lines. Replaces P7: the side-A fit and the F2 pair now both come from z2sc. | **Final** (FPGA functional test with the demonstration key; timing of both sides independently read from the routed reports by the checker) | [FPGA: the release pair z2sc](#fpga-the-release-pair-z2sc) |
| P18 | The card's 8 signed start-up fixture files (treaty votes and Home leases, for both card shapes) are regenerated byte for byte from public files. The demonstration signer derives its keys from public data. These fixtures exercise the start-up protocol. | **Final** | [Signed start-up fixtures](#signed-start-up-fixtures), `evidence/start-up-signer/` |
| P19 | 16x4 card arms: CLEAR mid-token, a weight fault and a K/V fault, each followed by a replay to the layer-0 stop that matches the reference. Weight keys return only after each die's erase hold, at the same offsets as on the 8x8 card, and the faulted die's 44 key and packed-data registers read zero until CLEAR. | **Final** (simulation) | [Card arms (16x4 card)](#card-arms-16x4-card), `evidence/card-arms/RESULT-LINES-16x4.txt` |
| P20 | 16x4 full card, position 1 (completes the full token of P11): the card took token 11, its own position-0 output, and published 358, equal to the dense reference. Layers 0–34 are checked bit-exact on all 16 dies (560 of 560 checks in each run), and the rerun is bit-identical. Layer 35 and the head are checked only through the token. | **Final** (simulation only; position 1 only) | [16x4 full card, position 1](#16x4-full-card-position-1), `evidence/card-full-token/16x4-position1/` |

**Pending and open, stated plainly.**
- The overall independent release check is on **HOLD**. It has not issued an overall pass.
- Four review findings were raised before this preview. Two are known limitations and two are closed
  (details in `evidence/reviews/REVIEWS.md`, section 6):
  1. **Key binding: known limitation.** The card's management interface can accept the host's bind
     command while the dies are still erasing; it holds the command, and no die binds or starts until its
     own erasure has finished and its weight key has been admitted.
  2. **Scratch memory between exchanges: known limitation.** Within one session, the RTL has no minimum
     idle interval between ring exchanges. Two consecutive exchanges can leave time for only two writes of
     the sweep that clears a lane's 384-word scratch memory, so old activation words can remain until a
     later exchange overwrites them or the sweep reaches them. A real per-exchange scrub needs an RTL
     change. The 8x8 and 16x4 tests read 0 stale words out of scratch; a control with a deliberately broken
     copy returned stale words. Every CLEAR, reset, permit loss and internal fault erases the whole scratch
     inside the 4,096-clock hold.
  3. **Lane readback test gap: closed** by a new test with controls (see [Reviews](#reviews)).
  4. **RAM-rewrite proofs: completed.** The design author's Yosys equivalence proofs of the four one-port
     RAM rewrites all pass. In the independent checker's words, they were "completed at reduced depth (8)
     with the module's default 8x8 parameters; negative controls only for ffn_residual and
     projection_bank". Full depth is covered by the independent RTL reviewer's own SMT check (07:07 UTC).
     A later replay by another reviewer (16:14 UTC) added data mutants, which fail as they should, for
     `ffn_residual`, `ffn_sequence` and `qwen_softmax`.
- **Link handshake liveness: known limitation (availability only).** The release link-key agreement has no
  timeout or abort message: if a die faults or stops mid-handshake, its neighbours wait in the handshake until
  the card's CLEAR or reset. A die that faults raises the card's fault at once and the card refuses work, but a
  die that stops silently leaves the bind pending with no fault, so the host must time out and issue CLEAR or
  reset. No key or data is released while the neighbours wait. A watchdog and an abort notice, as tested in
  the multi-card work, would need an RTL change.
- P11 identifies the evidence still missing from this preview: the board checks of the 16x4 card. P8 is
  complete (P14 and P15), P9 is complete for both release shapes, P10 is complete with the z2sc pair (P17),
  the 16x4 full token is complete in simulation (P16 and P20), and P12 is complete for both shapes.

## The model

| Item | Value |
|---|---|
| Upstream checkpoint | `Qwen/Qwen3-8B`, revision `b968826d9c46dd6066d109eabc6255188de91218` (Apache-2.0) |
| Numerics | The fixed W8 numerics of our [Qwen3-8B F2 release](../../demos/qwen3-8b/README.md): signed 8-bit projection weights with per-row FP32 scales, BF16 embeddings and norms, greedy token selection. Not bit-for-bit identical to the upstream floating-point model |
| Fixed image | `model.bin`, sha256 `a1e8a91912dfa79fb602601e256a4a07da64c57dda146529c08886532d42f833` |
| Card layout | The same values regrouped into whole 32-row tiles per projection engine: sha256 `611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df`, 8,828,026,880 bytes; layout sha256 `47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a` |
| Workload | Prompt token 9707. Greedy decoding gives 11, then from 11 the dependent token 358 |

## What the card is

Both configurations are **fixed-commitment AWICs (F-AWICs) with periodic reauthorization**. The card’s
authorization logic binds committee votes to the model commitment built into the hardware. Each die
needs a current signed grant, and the card requires every die’s grant to remain valid to continue inference.
The model commitment is fixed in `rtl/card/integrated/treaty/qwen_field_authority.sv`.
The check in `treaty_gate.sv` requires every vote to name that commitment. The multi-die S-AWIC (in development)
would also accept a new model commitment authorized by the signers.

The card runs one approved model and nothing else. A user has three commands: `APPEND(token)`, `STEP` and
`CLEAR`. Through the die's command interface the host supplies token IDs and receives token IDs. That
interface offers no way to submit a matrix product, choose a memory address or read an intermediate tensor.
This is a property of the die design, checked by reading the source; no formal proof covers it.

- **Each die owns a share of every layer:** a slice of the rows of each weight matrix, one of Qwen3-8B's
  eight key/value (K/V) heads, and its part of the attention cache.
- **Each die has its own memory banks.** Each bank has its own memory port and reads only that die's weight
  pages. Weights stream from memory for every token.
- **The dies form a ring.** Each die exchanges partial results with its two neighbours: four exchanges per
  layer, and one more to pick the final token.
- **One stream at a time.** Two users would share one card's time; they would not add throughput.

The release die is configured as: shared root verification, greedy head, four AES lanes per die, no early
root fetch (`EARLY_ROOT=0`), and the debug register `PROBE` removed (`PROBE_ENABLE=0`).

### Two card shapes

| | 8x8 card | 16x4 card |
|---|---|---|
| Dies on the ring | 8 | 16 |
| Memory banks per die | 8 | 4 |
| Build | the die source as is | the same source with `-DQWEN_CARD_RANKS=16 -DQWEN_CARD_BANKS=4` |
| FPGA test of one die | split over the two FPGAs of an AWS `f2.12xlarge` | whole on one FPGA |
| Status in this preview | results P1–P6; full card at positions 0 and 1 (P8: P14, P15); the two-FPGA pair z2sc on F2 (P17, which replaces P7) | first-layer simulation below; die bench and native references (P13); full card at positions 0 and 1 (P16, P20); card arms (P19); board checks pending |

The [original scaling proposal](../../docs/PROPOSED-REUSABLE-AWIC.md) explains how identical dies
could share larger models, using a 32-die Llama 3.1 405B deployment as an example.

### First-layer timing

Starting at the first `STEP` after binding, the 8x8 card reached the end of layer 0 in **785,443**
management clocks and the 16x4 card in **789,347**. Both runs used prompt token 9707 and include
initial link setup. The simulator recorded these layer-stop lines:

```text
LAYER0_STOP 0 9707 785443 11312 8 8 222298112 3833856
LAYER0_STOP 0 9707 789347 24960 16 16 238288896 6055936
```

The dependent-token comparison uses the next step in the reference sequence, 11 → 358.
The normalized rate is 1,000,000 divided by the full step's management-clock count.

### The release die source

`rtl/die-source/` is the release die tree `k3-lka1-z2s`. The results were produced on the private tree
`k3-lka1-z2s`, manifest `14b547bc…a68c` (90 files). The shipped `MANIFEST-k3-lka1-z2s.sha256` (`91b580ce…`)
lists the exported files. 66 are byte-identical to the private tree. In the other 24, only comments were
rewritten (internal names); no code changed. To check the exported die source, run
`shasum -a 256 -c SHA256SUMS` from `rtl/die-source/`.

`rtl/card/` contains the 8x8 ring, links, memory models and simulation harness around that die.

**Renames in the card harness.** In `rtl/card/`, `rtl/card-base/` and the reproduction tools, the export
also changed names and paths in harness code (Python, JSON and C++ test benches). The RTL under them
changed only in comments, as above.
- Private folder paths became folders inside this package, and a private revision identifier became
  `PRIVATE-REVISION`.
- Worker names became role names and private issue numbers became neutral labels, in comments and in one
  help string.
- The key file the harness opens was renamed to `card-key.bin`, for example in `run_arm.py`. In the
  tested runs the file had an older name that said "lab key", but the card runs, like this package, used
  the demonstration key, `demo-key.bin`.

The tested runs used the original names. Built from this folder with the renamed files, each card's simulation
binary has the same hash as the tested runs' binary (P12, see
[Card simulation from this folder](#card-simulation-from-this-folder)).

## Threat model

**Adversary.** Whoever controls everything outside the dies: the host, the board, the memories and the wires
between dies. The adversary can read, record, alter, delay, drop and replay any value outside a die, at any
time, across any number of resets, power cycles, CLEARs and sessions.

**Trusted.** Each die's logic, registers and on-die memories; the fixed model commitment (the root hashes
built into the die); and, in the ASIC design only, the die's entropy source and one-time-programmable
identity. Both are placeholders in this tree.

**Out of scope.** Physical attacks on a die (probing, decapsulation, fault injection, power,
electromagnetic or timing side channels); the parties who build, enrol or provision the card; FPGA
reprogramming; the cloud host, the AWS shell and the FPGA platform.

**This preview keeps no secret.** The weights are sealed under a published demonstration key (`demo-key/`).
The treaty votes and Home leases are signed by a demonstration signer. Its private keys are derived from
public strings (`signed_update.py`, `DemoAuthority`), so anyone can sign as it. It shows the start-up
protocol only. Never use it, or keys derived this way, for a real authority (see
[Signed start-up fixtures](#signed-start-up-fixtures)).

## Native references

We built the release die in Verilator 5.050, unsplit ("native") and as the two halves of the two-FPGA cut
joined pin to pin ("split"). We replayed three fixtures with the demonstration key and the emulation seeds
derived from published labels (`evidence/native-refs/fixtures/`):

| Replay | What it exercises | Die clock edges | Trace sha256 (published label seeds) |
|---|---|---:|---|
| Control | key withdrawal, two binds, a stalled memory burst, a bad memory reply, an invalid STEP, the erase holds and link agreement at each bind | 499,636 | `748f9fb8…7322` |
| Trained, clean | read, decrypt and check one trained embedding row from sealed pages | 299,105 | `ceaeb3f0…3b36` |
| Trained, damaged | the same with one ciphertext bit flipped: the die must refuse the page, fault, and hold `errors` high until CLEAR | 269,174 | `435d9ee7…0918` |

- On the tree z2 and on the release tree z2s, for two seed sets, every native run passed (12 runs), and
  every split-pin trace is byte-identical to its native trace (12 of 12). The z2s traces equal the z2 traces.
- The `errors` criterion passed on every run: high 8 clocks after the bad memory reply in the control
  replay, and high on the 16 clocks after the damaged page.
- The traces record the sampled output pins only; `evidence/native-refs/refs/PINS.md` lists them.
- This preview ships the references and run results for the published-label seeds. The second seed set
  (fixed test constants of the die bench) gave the same pass results; its files are not included.
- These are simulation results. The same three replays on the F2 FPGAs, with the release pair z2sc, give
  byte-identical traces (P17).

## 16x4 die: die bench and native references

The 16x4 die is the release die source with a shaped top, built with `-DQWEN_CARD_RANKS=16
-DQWEN_CARD_BANKS=4` (`rtl/die-source-16x4/`: the 90 files of `rtl/die-source/`, byte for byte, plus
`card_rank_shape.sv`, `whole-die-sources.f` and a README). We ran the die bench and the three native-reference
replays on it in Verilator 5.050 (`evidence/16x4/`).

| Check | Result |
|---|---|
| Die bench 49 (+full) | PASS: 499,636 edges, 1,498,910 phase comparisons; WIPED at edge 249,836 |
| Die bench CLEAR | PASS: 858,733 edges, 5 checks, 4 sessions; WIPED at 109,210, 359,117, 608,925 and 858,733; REFUSED at 608,924 |
| Native reference, control | 499,636 edges; native and whole-die wrapper PASS; traces identical, `88aa9180…6c17` |
| Native reference, trained clean | 299,105 edges; PASS; identical, `3e415048…c7ab` |
| Native reference, trained damaged | 269,174 edges; PASS; identical, `95267687…cc13` |

- Every die-bench edge count, and every WIPED and REFUSED edge, equals the 8x8 die's. The traces differ only
  in pin widths.
- The link fixture depends on the die count: the 16-die fixture puts the neighbours at positions 1 and 15.
- The emulation seeds come from published labels: SHA-256("LKA1 emulation host kv seed r/16") for r = 0..15
  and SHA-256("LKA1 emulation host peer seed 16"). The 16x4 card simulation uses the same labels.
- These are simulation results. The full token on the 16x4 card has passed in simulation (P16, P20); the F2
  runs and the board checks for the 16x4 card are pending (P11).

## Card arms (8x8 card)

We simulated the complete encrypted 8x8 card cycle by cycle with Verilator 5.050: eight dies, 64 encrypted
memory ports, the ring with GCM links and link agreement between real neighbouring dies, the signed start-up
and the token interface. Memory and the ring wires are C++ models. Each die opens real AES-256-GCM pages of
the real model, sealed under the demonstration key. Each arm checks, at the layer-0 stop, every die's
residual against the reference. These are **simulated** clock counts of the card's management clock.

| Arm (simulation) | z2 and z2s (identical lines) |
|---|---|
| **First layer.** One STEP, stopped after layer 0 | 785,443 clocks from STEP. `LAYER0_STOP 0 9707 785443 11312 8 8 222298112 3833856`: 11,312 ring flits after the 64 link-agreement flits of the first STEP after a bind |
| **CLEAR mid-token.** CLEAR during layer 2, with 28 memory bursts in flight | CLEAR at clock 6,904,284, no fault during CLEAR. Weight keys accepted again 4,233 to 5,522 clocks later, after each die's 4,096-die-clock erase hold. Settled with no fault; the replay's layer 0 took 765,357 clocks and matched the reference |
| **Weight fault.** One bit flipped in a weight beat of die 4, bank 7, layer 2 | Fault 2,039 clocks after the damage. From 256 clocks after the fault until CLEAR, all 88 weight-key and packed-data registers of die 4's eight weight ports read zero and the weight permit was down (1,237 checks over 19,772 clocks). The permit returned 2 clocks after the rebind; the replay matched |
| **K/V fault.** One bit flipped in a K/V record read by die 4 | Fault 35 clocks after the damage. The same checks held (1,235 checks over 19,744 clocks); the permit returned after 1 clock; the replay matched |

- **Scope of the fault arms:** on the card, a die fault also ends the card session, and the session end alone
  holds the permit down. So these arms show the wipe and the release after CLEAR; they cannot show the
  die's revocation latch. The die-level residue bench shows the latch (P9).
- **Harness:** the weight-fault and K/V-fault arms ran on the third revision (r3) of the card test harness. Their
  replay after CLEAR runs to the layer-0 stop, so they show recovery up to that point, not a whole token.
- The first STEP after every bind, including after CLEAR, pays for link agreement.
- Run lines and binary hashes are in `evidence/card-arms/RESULT-LINES.txt`, unedited, including the
  `WEIGHT_KEYS` lines. For the CLEAR run they record CLEAR at clock 6,904,284 and the first and last
  weight-key acceptances at 6,908,517 and 6,909,806. Those timestamps give the range in the table.

## Card arms (16x4 card)

The same arms on the 16x4 card (sixteen four-bank dies, harness `rtl/card-16x4/`), Verilator 5.050, demonstration
key. The weight-fault and K/V-fault arms damage die 8. These are **simulated** clock counts of the card's
management clock.

| Arm (simulation) | Result |
|---|---|
| **First layer.** One STEP, stopped after layer 0 | 789,347 clocks from STEP: `LAYER0_STOP 0 9707 789347 24960 16 16 238288896 6055936`, 24,960 ring flits after the 128 link-agreement flits of the first STEP after a bind |
| **CLEAR mid-token.** CLEAR during layer 2, with 50 memory bursts in flight on 18 ports | CLEAR at clock 11,729,244, no fault during CLEAR. Weight keys accepted again 4,233 to 5,522 clocks later, the same offsets as on the 8x8 card. Settled with no fault; the rebind ran link agreement again (128 flits), and the replay's layer 0 took 769,343 clocks and matched the reference |
| **Weight fault.** One bit flipped in a weight beat of die 8, bank 3, layer 2 | Fault 2,038 clocks after the damage. From 256 clocks after the fault until CLEAR, all 44 weight-key and packed-data registers of die 8's four weight ports read zero and the weight permit was down (1,237 checks over 19,772 clocks). The permit returned 2 clocks after the rebind; the replay took 783,826 clocks and matched |
| **K/V fault.** One bit flipped in a K/V record read by die 8 | Fault 35 clocks after the damage. The same checks held (1,236 checks over 19,764 clocks); the permit returned after 1 clock; the replay took 783,848 clocks and matched |

- The scope bullets of the 8x8 arms apply here too: on the card a die fault also ends the session, so these
  arms show the wipe and the release after CLEAR, not the die's revocation latch (P9 shows the latch), and the
  replays run to the layer-0 stop, not a whole token.
- Run lines and binary hashes are in `evidence/card-arms/RESULT-LINES-16x4.txt`, unedited. The first-layer and
  CLEAR arms ran from one build (binaries `cb0c3161…5980` and `ca1192fb…322c`), the fault arms from a build of
  the same tree with the fault probes (`d26c2e12…1519`).

## 8x8 full card, position 0

**Scope:** position 0 only. Layers 0–34 are checked bit-exact on every die. Layer 35 and the head are checked
only through the token. These are simulation results only.

The full 8x8 card simulation (release tree z2s, binary `74c78df7…7b6c`, listed in
`evidence/card-arms/RESULT-LINES.txt`) ran twice: a full run and a rerun. At position 0 the card took the prompt token 9707 and published token 11. That equals the
dense reference's step-0 token (`oracle.json.gz`, sha256 `3f769b6a…e475`, shipped in
`rtl/card/memory-fabric/validation/full-decoder/receipts/`).

| | Full run | Rerun |
|---|---|---|
| Token line | `TOKEN 0 9707 11 12857711 12857729 64 8601993216 109572096` | identical |
| Layer outputs equal to the reference (8 dies × layers 0–34) | 280 of 280 | 280 of 280 |
| Position-0 lines (`BIND_READY`, `COMMAND`, `WEIGHT_KEYS`, 35 `BOUNDARY 0`, `TOKEN 0`) | `757d567a…0aa4` | identical |
| Eight captures concatenated | `f97abe79…15a3` | identical |

- The comparison is bit-exact: one differing bit in any die's layer output fails it.
- `evidence/card-8x8-position0/` holds the run lines, the per-die and per-layer capture hashes and the
  comparison script, but not the captures.
- Position 1 has passed as well; see [8x8 full card, position 1](#8x8-full-card-position-1) (P15).

## 8x8 full card, position 1

**Scope:** position 1 only. Layers 0–34 are checked bit-exact on every die. Layer 35 and the head are checked
only through the token. These are simulation results only.

The same two 8x8 runs (release tree z2s, binary `74c78df7…7b6c`) continued to position 1. The card took token
11, its own position-0 output, and published token 358. That equals the dense reference's step-1 token, so the
card produced the whole sequence 9707 → 11 → 358 that P8 expects.

| | Full run | Rerun |
|---|---|---|
| Token line | `TOKEN 1 11 358 12482001 12482019 64 8601993216 108818432` | identical |
| Layer outputs equal to the reference (8 dies × layers 0–34) | 280 of 280 | 280 of 280 |
| Position-1 lines (`BIND_READY`, `COMMAND`, `WEIGHT_KEYS`, 35 `BOUNDARY 1`, `TOKEN 0`, `TOKEN 1`) | `e7639cc0…a1bd` | identical |
| Eight position-1 captures concatenated | `bf0c2d2b…4e87` | identical |

- The comparison is bit-exact: one differing bit in any die's layer output fails it.
- The two runs' whole run logs are byte-identical as well (the logs are not included).
- **Clocks.** Position 0 took 12,857,711 management clocks and position 1 took 12,482,001. The same card
  built from the previous die revision (k2), which has no link-key agreement, took 12,529,731 and 12,416,887
  (that run is not included here). The release die is therefore 327,980 clocks (+2.62%) slower at position 0
  and 65,114 clocks (+0.52%) slower at position 1. These are simulated clock counts, not a measured speed.
- `evidence/card-full-token/8x8-position1/` holds the run lines, the per-die and per-layer capture hashes and
  the check output; the comparison script is `evidence/card-full-token/compare_position.py`. The captures are
  not included.

## 16x4 full card, position 0

**Scope:** position 0 only. Layers 0–34 are checked bit-exact on every die. Layer 35 and the head are checked
only through the token. These are simulation results only.

The full 16x4 card simulation (16 dies built from `rtl/die-source-16x4/`, binary `cb0c3161…5980`) ran twice:
a full run and a rerun. At position 0 the card took the prompt token 9707 and published token 11, the dense
reference's step-0 token.

| | Full run | Rerun |
|---|---|---|
| Token line | `TOKEN 0 9707 11 13014889 13014907 64 9142534144 156196864` | identical |
| Layer outputs equal to the reference (16 dies × layers 0–34) | 560 of 560 | 560 of 560 |
| Position-0 lines (`BIND_READY`, `COMMAND`, `WEIGHT_KEYS`, 35 `BOUNDARY 0`, `TOKEN 0`) | `cbbbadf6…5ebd` | identical |
| Sixteen captures concatenated | `3215d56a…e94a` | identical |

- **Clocks.** 13,014,889 management clocks, 157,178 (+1.22%) more than the 8x8 card's 12,857,711 at
  position 0.
- The receipts were made while both runs were computing position 1. Both runs have since completed position
  1 (P20, next section); the board checks are pending (P11).
- `evidence/card-full-token/16x4-position0/` holds the run lines, the per-die and per-layer capture hashes
  and the check output. The captures are not included.

## 16x4 full card, position 1

**Scope:** position 1 only. Layers 0–34 are checked bit-exact on every die. Layer 35 and the head are checked
only through the token. These are simulation results only.

The same two 16x4 runs (binary `cb0c3161…5980`) continued to position 1. The card took token 11, its own
position-0 output, and published token 358, the dense reference's step-1 token. The 16x4 card therefore
produced the whole sequence 9707 → 11 → 358, as the 8x8 card did (P8).

| | Full run | Rerun |
|---|---|---|
| Token line | `TOKEN 1 11 358 12555371 12555389 64 9142534144 154394624` | identical |
| Layer outputs equal to the reference (16 dies × layers 0–34) | 560 of 560 | 560 of 560 |
| Position-1 lines (`BIND_READY`, `COMMAND`, `WEIGHT_KEYS`, 35 `BOUNDARY 1`, `TOKEN 0`, `TOKEN 1`) | `a9ce6fa8…6d7a` | identical |
| Sixteen position-1 captures concatenated | `a1610268…5d92` | identical |

- The two runs' whole run logs are byte-identical as well (the logs are not included).
- **Clocks.** Position 1 took 12,555,371 management clocks, 73,370 (+0.59%) more than the 8x8 card's
  12,482,001. Normalized as above (1,000,000 divided by the step's clock count), that is 0.0796 tokens per
  second per MHz of management clock for the 16x4 card and 0.0801 for the 8x8 card at position 1. These are
  simulated clock counts, not a measured speed, and no clock frequency exists.
- `evidence/card-full-token/16x4-position1/` holds the run lines, the per-die and per-layer capture hashes and
  the check output (step `position1-receipts-16x4`). The captures are not included.

## Erasure on the whole die

**Scope:** simulation only, one die of each release shape (8x8 z2s: 9,090 locations; 16x4 z2s16: 4,739).

The residue bench fills every state location of the die with nonzero values, applies a cause, and reads every
location on every clock edge through the 4,096-clock erase hold up to the first bind. It runs 29 trials:
CLEAR and reset held for several lengths, permit loss, die, arithmetic and layer faults, a held weight-key
offer, and each cause landing while the entropy source is seeding or generating. Details and the unedited
logs are in `evidence/residue/`.

| Cause | Result (8x8 z2s and 16x4 z2s16, identical lines) |
|---|---|
| CLEAR, permit loss and the internal faults (every length and entropy phase) | All seeded locations zero by edge 4,095 or 4,096; nothing reappears; no key ready or taken before the die is erased |
| Reset held 1 or 3 clocks (with and without a fresh seed or an entropy phase) | All seeded locations zero by edge 4,095; nothing reappears |
| Reset held 5,000 clocks | All seeded locations zero by edge 4,095. After release at 5,000 the record-key KDF derives the next session's key inside the 4,096-clock hold: its input word (`record_key_source.source.entropy`) is nonzero on edge 5,001 only and zero from 5,002. The key is not valid and no bind is accepted until edge 9,096 |

- The bench reports the 5,000-clock reset line as a FAIL, because a location became nonzero after the first
  all-zero edge. That location is the new derivation's input word, for one edge, under the hold. It is not
  state from before the reset. In all six reset arms the first all-zero edge is 4,095.
- The bench's r5 rule leaves out only the KDF's two working registers (`aes_key` and `state_q`), and only
  after a reset release while the derivation runs. They count everywhere else.
- **What this shows:** no state from before the cause reappears, and the new key is unusable until the hold
  ends. It does not show that every register reads zero until the bind.
- Reset erases the previous session. On the FPGA image the key derived after a reset is a deterministic
  function of the host-written emulation seed and repeats across resets (see [What this does not
  show](#what-this-does-not-show)). On an ASIC with the specified entropy source it would be a fresh draw.

## Context length

Attention cost grows with context, because each token reads and checks every earlier K and V record.

**The per-position cost of the release K/V unit, measured in simulation of that unit.** It is the number of
die clocks that the K/V history adds to one token for each earlier position (all layers, one die), at the
release parameters (`RESCAN_VALUES=1`, `BUFFERED_ROWS=64`, `FOLD=2`, `TWO_TAPES=0`). We simulated
`rank_kv_history.sv` alone, with Verilator 5.050, at nine context lengths, and swept every position from 0
to 1,023 in one run from an empty history (`evidence/long-context/`).

| Figure (release parameters) | Value | Kind |
|---|---:|---|
| Die clocks per earlier position per token, one die, all layers | **2,448** (36 layers × 68 per layer job) | measured, unit simulation |
| Context lengths simulated | 64, 65, 128, 256, 512, 1,024, 2,048, 4,096 and 8,192, and every position 0 to 1,023 | measured, unit simulation |
| K/V history clocks per token at 2,048 positions | **4,937,652** | **extrapolated** from the per-position cost |
| K/V history clocks per token at 8,192 positions | **19,978,164** | **extrapolated** from the per-position cost |

- **The fit.** One layer job, with the new row at position *P* ≥ 64, costs 68·*P* − 2,039 die clocks. Every
  simulated length fits exactly, with zero residual, and so do all 960 jobs of the sweep. Per die and per
  token (36 layer jobs in sequence) this is **2,448·*P* − 73,404** die clocks.
- **What 68 is.** Each record costs 34 clocks: the AES unit (`FOLD=2`) issues 17 block pairs per record, at
  2 clocks per pair. A job reads (*P*+1) key records plus (*P*−63) value records, because the value pass
  skips the 64 buffered rows.
- **Convention for "at N positions".** The new token is at *P* = *N* − 1. The unit itself was simulated at
  *P* = 2,047 and *P* = 8,191, where it took 137,157 and 554,949 clocks. Only the factor of 36, from one
  layer job to the whole die, is extrapolated.
- **Condition: memory latency.** The slope of 68 holds only while the record memory answers a read within
  **118 die clocks**. Above that the slope becomes (*L* + 18)/2 for a latency of *L* clocks.
- **Scope.** Synthetic data; the K/V unit only, not the rest of the token; the bench supplies the record key
  directly (the on-die key derivation is not simulated here).

**What we do not give:** a measured clock count for a whole-card token at long context, or any
tokens-per-second figure.

## Link-key agreement (LKA1)

Every frame of encrypted data between neighbouring dies is sealed with AES-256-GCM under a per-direction,
per-exchange key, after a key agreement that the two dies run at every bind: each die sends a 256-bit nonce
and an X25519 ephemeral; keys are derived from three Diffie–Hellman terms mixed with a pairwise pre-shared
key over the full transcript; and each die checks a key-confirmation flit before it accepts any data frame.

- **Symbolic model (ProVerif 2.05), `evidence/link-keys/model/`:** 7 of 7 experiments as expected. The four
  security experiments (honest, initially public pre-shared key, idealised broken Diffie–Hellman, forward
  secrecy) prove all 43 security properties, with all 12 reachability witnesses reachable. The three controls
  model a weakened design (a host-supplied master key, a host-seeded entropy source, no erasure) and each
  finds the attack, with a trace.
- **Limits of the model:** it shows session separation under fresh entropy. It does not model CLEAR,
  persistent counters, cancellation of an in-flight RTL operation, entropy quality, or leakage of live
  ephemerals. It covers the protocol, not the RTL that implements it.
- **On the FPGA image** the link keys come from host-written emulation seeds, so they protect nothing against
  the host and repeat across a host-driven reset.

## Reviews

`evidence/reviews/REVIEWS.md` summarises the independent reviews of the release die's RTL changes (reviewers
named by role, verdicts quoted). In short: link-key agreement integration, the entropy abort, weight-key
admission after erasure, the K/V key-derivation scratch, the per-record K/V history (ASIC structure), the
on-die K/V record key, weight-port revocation, the wipe patches, the four one-port RAM rewrites and the z2s
`projection_bank` rewrite each have a **PASS**, with the limits listed there. Its section 6 records the
follow-up checks on the four findings raised before this preview:

- **Lane readback.** With the lane output enabled on every clock, the test observed zero residual
  readbacks under CLEAR, reset and fault on both card shapes. Disabling the readback mask or shortening
  the erase hold produced residual readbacks.
- **RAM equivalence.** The design author's Yosys equivalence checks passed for all four one-port RAM
  rewrites at reduced depth. The independent reviewer's full-depth SMT check covered the memory writes.

The [two known review limitations](#results-at-a-glance) remain. The overall release check is on **HOLD**. The
whole-die erasure test (P9) is complete; see [Erasure on the whole die](#erasure-on-the-whole-die).

## FPGA: side A of the eight-bank die

**Superseded (addition 2).** This section describes side A of the z2s pair. The release pair is now z2sc (see
[FPGA: the release pair z2sc](#fpga-the-release-pair-z2sc), P17), and the z2s side-A fit below is withdrawn
from the release. The section is kept as first published.

One eight-bank die is too large for one FPGA, so the FPGA test splits it into two halves, one per FPGA of an
`f2.12xlarge`; the host carries the wires between them. Side A of the release tree z2s is placed and routed
with timing met. The independent checker read the routed reports (timing summary, asynchronous paths and
`check_timing`) and confirmed these figures:

| Side A, z2s (AWS Small Shell) | Value |
|---|---|
| Setup WNS / TNS | +0.711 ns / 0 |
| Hold WHS / THS | +0.009 ns / 0 |
| Asynchronous recovery / removal | +57.378 ns / +0.784 ns |
| `check_timing` | 0 unconstrained internal endpoints, 0 loops |
| Debug probes | none (empty probe set) |

The timing report covers side A alone. Side B and the two-FPGA board run are pending (P10).
This preview gives no image identifier and no load instruction.

## FPGA: the release pair z2sc

The release FPGA pair is z2sc: the release die source in `rtl/die-source/`, unchanged, split between the two
FPGAs of an `f2.12xlarge` along a different cut from z2s (cut identity `0x2a`, which places the die's control
logic and link ends on side A). The release pair was to be the first complete pair to route with timing met.
Side B of z2s never routed, and z2sc completed first, so the side-A fit and the F2 pair run now both come from
z2sc. The earlier z2s side-A fit (P7) is withdrawn from the release.

**Timing.** Figures read from each side's routed reports (AWS Small Shell). Both timing summaries report that
all user-specified timing constraints are met. The independent checker read both sides' routed reports and
confirmed every figure in this table.

| z2sc | Side A | Side B |
|---|---|---|
| Setup WNS / failing endpoints | +0.711 ns / 0 | +0.711 ns / 0 |
| Hold WHS / failing endpoints | +0.006 ns / 0 | +0.010 ns / 0 |
| Asynchronous recovery / removal | +54.499 ns / +1.514 ns | +54.734 ns / +0.129 ns |
| Pulse width WPWS / failing | 0.000 ns / 0 | 0.000 ns / 0 |
| `check_timing` | 35 endpoints without a clock, all on the AWS shell's PCIe clock; 1 low-severity pulse-width item; every other check 0 | the same pattern |
| Debug probes | none (probe width 0) | none (probe width 0) |

**F2 run of the pair** (2026-12-01, 01:30–01:38 UTC). Side A and side B were loaded on the two FPGAs of one
`f2.12xlarge`, with the demonstration key and the emulation seeds from the published labels. Both slots were
reloaded before every step. On every identity read both FPGAs reported cut `0x2a` and probe width 0.

| Replay | Result | Die clock edges (host = side A = side B) | Trace sha256 |
|---|---|---:|---|
| Control | PASS | 499,636 | `748f9fb8…7322`, identical to the native reference |
| Trained, clean | PASS: all 512 embedding words accepted, no fault | 299,105 | `ceaeb3f0…3b36`, identical |
| Trained, damaged | PASS: the die refused the damaged weights (fault raised, 0 words accepted) and released no token | 269,174 | `435d9ee7…0918`, identical |

- Each trace is byte-identical (`cmp`) to the published-label native reference in `evidence/native-refs/`, and
  each bench line equals the native run's.
- **Strict trace checkers, both as run.** The F2 variant, `strict_k3sc_f2.sh`, gives `STRICT_FINAL PASS
  rows=3/3`. It replaces the CONTRACT rows of the simulation checker with hardware criteria: the smoke test on
  both sides, the `0x2a` identity on every row and the F2 backend. The unmodified simulation checker,
  `strict_k3sc.sh`, gives `STRICT_FINAL FAIL rows_pass=0 failed=3 of 3`. Its identity row passes, and every
  row fails only because the CONTRACT lines are missing: a simulation-only monitor prints them, and a
  hardware run has no such monitor.
- In simulation, the split-pin replays of the z2sc cut are byte-identical to native (12 of 12), as for z2s.
- This is a functional test with the demonstration key. On the FPGA the host holds or computes every key (see
  [What this does not show](#what-this-does-not-show)). This preview gives no image identifier and no load
  instruction.

## Signed start-up fixtures

The card build compiles eight signed start-up fixture files from `rtl/card/integrated/treaty/`: the treaty
votes (`fixtures/`) and the Home leases (`home-fixtures/`) for the 8x8 card, and the same for the 16x4 card
(`fixtures-16/`, `home-fixtures-16/`). Their hashes are pinned in `rtl/card/SOURCES.json`, and the same files
were compiled into the tested card runs. They were held out of the first preview while the choice of
demonstration signer was open, and they are in this folder from addition 4.

**Demonstration signer.** The treaty votes and Home leases are signed by a demonstration signer. Its private
keys are derived from public strings (`signed_update.py`, `DemoAuthority`), so anyone can sign as it. It shows
the start-up protocol only. Never use it, or keys derived this way, for a real authority.

`evidence/start-up-signer/check_signer.py` (step `start-up-signer`) needs only this folder and the public LMS
reference `signed_update.py` (`a568a809…bd1b`). It regenerates all eight files with the published generators, compares the bytes with the distributed copies, and checks their hashes against the source manifest. The fixture hashes are listed in `evidence/start-up-signer/README.md`.

Shipping the files removes the reason P12 was pending, but P12 itself stays pending until the card is built
and run to the layer-0 stop from this folder. Addition 5 does that for both shapes (next section).

## Card simulation from this folder

From addition 5, both cards build and run to the layer-0 stop from this folder alone (P12). Each run executed
every step of `REPRODUCE-STEPS.json` from `demo-key` through the card's layer-0 stop, each in a sandbox with no
network that sees only this folder, the toolchain and the public model input: the demonstration key computed
from its published label, the layout from the public model, metadata, sealing, the independent seal check,
the card preflight, the start-up signer check, then `card-sim/run.sh --layer0-stop --shape …`.

| Card | Step | Simulation binary | Result line |
|---|---|---|---|
| 8x8 | `card-layer0-8x8` | `74c78df7…7b6c`, the binary of the 8x8 full-card runs (P14, P15) | `LAYER0_STOP 0 9707 785443 11312 8 8 222298112 3833856` |
| 16x4 | `card-layer0-16x4` | `cb0c3161…5980`, the binary of the 16x4 full-card runs (P16, P20) | `LAYER0_STOP 0 9707 789347 24960 16 16 238288896 6055936` |

- Both result lines equal the published layer-stop lines ([First-layer timing](#first-layer-timing)). The two
  steps pin the sha256 of these lines.
- The 16x4 card builds from `rtl/card-16x4/` over `rtl/card-16x4-base/`. These are the 8x8 card's
  `rtl/card/` and `rtl/card-base/` with two harness files changed, `test_group.cpp` and
  `test_group_arms.cpp`: they hold the labelled emulation seeds for 16 dies and count 128 link-agreement
  flits instead of 64. Every other file is byte-identical.
- Run summaries (steps, checked outputs, binary hashes, result lines) are in `evidence/card-from-folder/`. On a
  32-core node, building took 11 minutes (8x8) and 18 minutes (16x4), and the layer-0 stop 26 and 40 minutes;
  the whole replay took 44 and 65 minutes. The 8x8 step peaked at 16.0 GiB of memory and the 16x4 step at
  41.0 GiB.

## What this does not show

- **Speed.** No figure here is a measured speed. Card clock counts come from simulation; there is no ASIC
  clock frequency, area or power, and no tokens-per-second figure, measured or modelled.
- **Any secret.** The weights are sealed under a published demonstration key.
- **Freshness or confidentiality on the FPGA.** On the FPGA image, link and K/V keys are a deterministic
  function of host-written emulation seeds and repeat across a host-driven reset. In the two-FPGA test the
  host also sees the wires between the halves in the clear.
- **Physical attacks**, side channels, and the provisioning chain (how a real die gets its keys).
- **A real start-up authority.** The signed start-up fixtures use a demonstration signer whose private keys
  anyone can derive (P18).
- **A token on hardware.** No token has been produced on FPGAs.
- **An end-to-end proof.** The RAM equivalence checks cover specific RTL rewrites. The ProVerif model
  covers the link protocol. The complete card has no end-to-end formal proof.
- **The 16x4 card on boards.** The 16x4 full token has been simulated (P16, P20); the board results are
  pending (P11).

## Reproduce

Everything below uses only this folder and public inputs (the pinned checkpoint, Python 3.10+ with
`requirements.txt`, and Verilator 5.050 for the card). `REPRODUCE-STEPS.json` lists every command with its
expected output hashes.

1. **Prepare the model.** We do not host the 8.8 GB image. Rebuild `model.bin` (`a1e8a919…f833`) with the
   [Qwen3-8B guide](../../demos/qwen3-8b/README.md#prepare-the-fixed-model) (`tools/prepare_model.py
   --download` fetches `Qwen/Qwen3-8B` at revision `b968826d9c46dd6066d109eabc6255188de91218`). Place it at
   `tools/layout/inputs/model-export/model.bin`, run `python3 parallel_model_layout.py --output OUT` from
   `tools/layout/`, and check `611c8b86…19df` and the layout `47127659…0c0a`.
2. **Make the demonstration key and seal the image** with `demo-key/tools/` (steps `demo-key` to
   `check-seal`): compute the key from its published label, derive the root tables, seal, and check every
   page with an independent AES-GCM implementation.
3. **Check the card's inputs** (step `card-preflight`): `card-sim/run.sh --preflight` checks the model,
   metadata, demonstration key and the reference inputs.
4. **Check the shipped evidence** (steps `die-source`, `native-refs-traces`, `long-context-fit`, and from
   addition 1 `position0-receipts`, `native-refs-traces-16x4`, `die-source-16x4`, and from addition 2
   `position1-receipts-8x8`, `position0-receipts-16x4`, from addition 4 `start-up-signer`, which also
   needs the public `signed_update.py`, and from addition 5 `position1-receipts-16x4`): the die
   source against `SHA256SUMS`, the three published reference traces against their hashes, and the K/V cost
   fit recomputed from the logs, and the signed start-up fixtures regenerated from public files.
5. **Simulate the card** (steps `card-layer0-8x8` and `card-layer0-16x4`: `card-sim/run.sh --layer0-stop
   --shape 8x8` or `--shape 16x4`; `--full` runs the two-token sequence): from addition 5 both shapes build and
   reach the published layer-0 line from this folder (P12, see
   [Card simulation from this folder](#card-simulation-from-this-folder)). The 16x4 `--full` run also needs
   `attention/final-head-16.json`, which is not shipped; `run.sh` checks for it.

## Evidence files

| Path | What |
|---|---|
| `rtl/die-source/` | Release die source k3-lka1-z2s, its 90-entry manifest and `SHA256SUMS` of the exported files |
| `rtl/card/`, `rtl/card-base/`, `rtl/card/tools/` | 8x8 card RTL, harness and build tools (with the signed start-up fixtures from addition 4) |
| `rtl/card-16x4/`, `rtl/card-16x4-base/`, `rtl/card-16x4/tools/` | 16x4 card: the 8x8 card files with the 16-die harness (`test_group.cpp`, `test_group_arms.cpp`); used by `card-sim/run.sh --shape 16x4` |
| `demo-key/` | Demonstration key, sealing and independent check |
| `tools/layout/` | Card layout tool and inputs |
| `inputs/` | Card layout record and reference inputs |
| `evidence/native-refs/` | Native and split-pin reference results, published reference traces, emulation-seed labels |
| `evidence/card-arms/` | Card arm result lines (8x8; 16x4 in `RESULT-LINES-16x4.txt`) |
| `evidence/long-context/` | K/V unit bench, logs and fit |
| `evidence/link-keys/model/` | LKA1 ProVerif model, inputs and run logs |
| `evidence/reviews/REVIEWS.md` | Summary of independent review verdicts |
| `rtl/die-source-16x4/` | 16x4 die: the shaped top, its build list, the 93-entry manifest and `SHA256SUMS` |
| `evidence/16x4/` | 16x4 die bench and native references |
| `evidence/card-8x8-position0/` | 8x8 full card at position 0: run lines, capture hashes, comparison script |
| `evidence/card-full-token/` | 8x8 full card at position 1 and 16x4 full card at positions 0 and 1: run lines, capture hashes, comparison script |
| `evidence/residue/` | Whole-die residue bench (P9) for the 8x8 and 16x4 dies: run logs, summaries, inventory |
| `evidence/start-up-signer/` | Check the signed start-up fixtures against the public generators and source hashes (P18) |
| `evidence/card-from-folder/` | Both cards built and run to the layer-0 stop from this folder (P12): run reports, step results, binary hashes |

Some comments in shipped files name issues, pull requests or a folder of the authors' private development
repository: the headers of the ProVerif model files in `evidence/link-keys/model/` and the header of
`evidence/long-context/bench/tb_kv_cost.cpp`. They record where a file came from; they are not public links.
The files are kept unchanged because their hashes are recorded with the runs.

## Changelog

New entries go at the end. Earlier entries and rows are not edited, except to mark a row superseded.

- **2026-11-30, preview 1.** Results P1–P7 (Final or Extrapolated as marked); P8–P12 pending.
- **2026-11-30, first-layer timing.** Added the 16x4 layer-stop result alongside the 8x8 result and
  clarified what the card’s signed authorization permits.
- **2026-11-30, addition 1.** P13: the 16x4 die bench and native references (simulation), with the 16x4 die
  source in `rtl/die-source-16x4/`. P14: the 8x8 full card at position 0 (simulation; position 0 only).
  P8 stays pending, and its status cell now names the open check. The status row of "Two card shapes"
  names P13 and P14. In `evidence/reviews/REVIEWS.md` section 6, three corrections: a retired word outlived
  at most 8 sweep writes, not 383; the readback residue figures are clocks, not words; and two
  consecutive exchanges leave time for two sweep writes, not "2 clocks".
- **2026-12-01, addition 2.** P15: the 8x8 full card at position 1 (simulation; position 1 only), which
  completes P8; P8 is now Final. P16: the 16x4 full card at position 0 (simulation; position 0 only); P11
  stays pending, and its status cell names the open checks. "Pending and open" adds a known limitation on
  link handshake liveness (availability only). "Evidence files" adds a note on private provenance comments.
  P17: the two-FPGA release pair z2sc, with post-route timing of both halves and the F2 run of the three
  replays (3 of 3 byte-identical to native); it replaces P7, whose z2s side-A fit is withdrawn from the
  release, and it completes P10. To match, the status cells of P7 (marked superseded) and P10, the status rows
  of "Two card shapes", the last bullet of the position-0 section, the last bullet of "Native references",
  the 16x4 item of "What this does not show" and the head of the side-A section are updated.
- **2026-12-01, addition 3.** P9: the whole-die residue bench on both release shapes (simulation), with the
  logs in `evidence/residue/` and a new section "Erasure on the whole die"; P9 is now Final. P17: its status
  cell and the timing paragraph of the z2sc section now say that the independent checker read both sides'
  routed reports. To match, the last bullet of "Pending and open", the scope bullet of "Card arms" and the
  last sentence of "Reviews" are updated.

- **2026-12-01, README correction.** The main README now reports the published P8, P9 and P14–P17
  results. The Reviews section distinguishes the two review limitations from the separate link
  handshake liveness limitation.
- **2026-12-01, addition 4.** The 8 signed start-up fixture files are added under
  `rtl/card/integrated/treaty/` at their pinned hashes, with the label of the demonstration signer (in
  "Threat model" and a new section "Signed start-up fixtures"). P18: the check that the eight published files regenerate from public inputs, in `evidence/start-up-signer/` and step `start-up-signer`. In
  `REPRODUCE-STEPS.json`, the LMS reference is a new input (`lms-reference`), and eleven static waivers are
  removed: the eight for the held-out fixtures, and the three that said the reference was not used by any
  step. P12 stays pending, and its status cell now names the open check: a build and layer-0 stop from this
  folder. To match, steps 4 and 5 of "Reproduce", the `rtl/card/` row and a new row of "Evidence files", and
  "What this does not show" are updated.
- **2026-12-01, addition 5.** P12 is Final for both shapes: both cards build and reach the published layer-0 line
  from this folder, with the same simulation binaries as the tested runs (new section "Card simulation from this
  folder", `evidence/card-from-folder/`, steps `card-layer0-8x8` and `card-layer0-16x4`). The 16x4 card's files
  are added as `rtl/card-16x4/` and `rtl/card-16x4-base/`; they equal the 8x8 card's except two harness files, and
  `REPRODUCE-STEPS.json` gains the 8x8 card's static waivers mapped onto them and states the 16x4 step's memory.
  P19: the 16x4 card arms (new section "Card arms (16x4 card)", `evidence/card-arms/RESULT-LINES-16x4.txt`). P20:
  the 16x4 full card at position 1 (new section, `evidence/card-full-token/16x4-position1/`, step
  `position1-receipts-16x4`). P11 stays pending for the 16x4 board checks only, and its status cell says so. To
  match, the P12 status cell, the last bullet of "Pending and open", the 16x4 status row of "Two card shapes", the
  last sentence of "The release die source", the last bullets of the 16x4 die and 16x4 position-0 sections, the
  last paragraph of "Signed start-up fixtures", the 16x4 item of "What this does not show", steps 4 and 5 of
  "Reproduce" and "Evidence files" are updated, and `evidence/card-full-token/README.md` adds position 1 of the
  16x4 card.
