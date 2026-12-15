# Residual training assessment of the protected four-die Qwen3-8B card

**Version 1 · overlap RTL · 4,096 positions.** The protected design checks
plaintext pages, local attention history and peer results independently of
the corresponding transport keys. It also separates the session key sources
from the token interface. These changes narrow the trust placed in memory
and transport. **No recovered training rate or whole-card upper bound has
been established.** The design still depends on trusted installation, a
physical secure store and package wiring that the simulation assumes.

W4 here means four dies. The card uses eight-bit projection weights and
BF16 embeddings. This assessment covers the [protected overlap design](../protected/README.md)
with 36 layers, one greedy stream, a 4,096-beat buffer per weight lane and
the [ordered HBM model](../protected/MEMORY.md). The
[earlier r card](../card/CONTROLS.md) supplies a comparison and reference
checks only. The AWS F2 and 32,768-position designs are outside this study.

## What useful work could be recovered?

| Access | Who owns the operands? | What can be observed? | Remaining question |
| --- | --- | --- | --- |
| Token client | The client selects input IDs. The [service](../protected/rtl/q533_service.sv) and model determine activations, weights, attention operands and feedback. | One greedy ID per published STEP, ready signals, stalls and faults. | Token learning and distillation remain possible uses of outputs. Neither the incremental information in timing nor a useful arithmetic rate follows from output width. |
| Owner of the simulation fixture | The issuer and [test store](../protected/sim/README.md) use predictable demonstration inputs. The internal model tables, history commitments and package comparison still constrain accepted data in the fixed RTL. | Fixture data and external records need no secrecy assumption here. Simulation probes and seeded state are additional test access. | Knowing the test credentials does not by itself select both operands or expose arbitrary products. Testbench access does not describe packaged hardware. |
| Owner of a provisioned board, intact package | If the memory interface is exposed, external service can vary. The [card](../protected/rtl/q533_card.sv) owns requests and the trusted checks decide release. | Potentially addresses, traffic, delays, ciphertext and public replies. The [embedding address](../protected/rtl/q533_embedding.sv) identifies a token pair. | Reachability, confidentiality, metadata leakage and recovery of useful results remain unmeasured. A blocked computation does not count as useful work. |
| Physical access, including test or fault exposure | The model must say which stored values, gates or operand paths cease to be trusted. No physical implementation establishes that set. | Internal observation, sustained operand supply and readout depend on the actual package and test policy. | No demonstrated combination of control, readout, precision and sustained reuse. The slot alternatives below grant those capabilities conditionally for named units only. |

These cases apply to a fixed circuit. Editing the simulator or replacing the
design describes another system. Host training and the strategic value of
permitted inference need separate accounting.

## What changed across the 22 measures?

The first comparison column summarizes the earlier [card controls](../card/CONTROLS.md).
The next two distinguish implemented RTL and finite observations from
conditions still required for a physical device.

| Measure | Earlier r | Protected overlap | What remains open |
| --- | --- | --- | --- |
| M1 Production keys | Demonstration credentials and an external epoch | A [key ladder](../protected/rtl/w4_keys.sv) checks static inputs and derives session material. | The [secure store](../protected/rtl/w4_secure_store.sv) is a black box. Sealing, entropy, boot freshness and debug closure require physical evidence. |
| M2 Harden every release | Coded admission state and some repeated checks | [Admission](../protected/rtl/q533_admission.sv) and [unanimous publication](../protected/rtl/q533_service.sv) now also depend on key and agreement status. | No exhaustive fault coverage of these checks or the output path. |
| M3 Independent weight binding | Symmetric authentication of fixed pages | A [SHA3-256 check](../protected/rtl/w4_digest.sv) gates projection and embedding release. A changed [expected digest](../protected/evidence/reject.txt) blocked output. | The provisioned digest banks must match the approved model and remain immutable. |
| M4 Independent K/V history | Record authentication and local parity | The die [commits its own writes](../protected/rtl/w4_history_guard.sv) and checks retrieved history. A [changed commitment](../protected/evidence/history-reject.txt) prevented release. | Prove state continuity and correct numerical operands through every interruption and use. |
| M5 Failure containment | Abort and invalidation | [Control cases](../protected/evidence/controls.json) exercise invalid grants, damaged records, CLEAR, revocation and reset. | Failures of the checks themselves and physical remanence remain outside these cases. |
| M6 Verify through use | Released-page credits and local storage | [Weight credits](../protected/rtl/hbm_stream_lane.sv), [history guards](../protected/rtl/q533_history.sv) and [provisional peer storage](../protected/rtl/q533_die.sv) gate consumption. | Prove that values remain intact from the last check to the numerical consumer, including stalls. |
| M7 Bounded key use | Grant lifetime with static credentials | [Session keys](../protected/rtl/w4_keys.sv) separate local history and directed traffic. | No evaluated lifetime budget for all keys, rotation policy or side-channel bound. |
| M8 Fault escalation | Scrub and lock states | The [repeated-sample case](../protected/evidence/controls.json) stayed locked for 4,200 quiet clocks. | Persistent fault accounting and recovery across boots remain unqualified. |
| M9 Die isolation | Shared history and link credentials | [Static routing](../protected/rtl/q533_card.sv) supplies each rank its page and local history keys and only its incident routes. | Shared package logic and the separation of physical key paths remain trusted. |
| M10 Preserve redundant gates | RTL preservation requests | [Admission](../protected/rtl/q533_admission.sv) retains coded state and complementary counters. | Show independence after synthesis, routing and physical implementation. |
| M11 Authenticate peers | Expected source and ordinal under a shared secret | [Directional keys](../protected/rtl/w4_route_keys.sv) and a [package comparator](../protected/rtl/w4_agree.sv) compare receiver views to source views before use. [Peer tests](../protected/evidence/peer.txt) cover inconsistent views. | The source, digest wires and comparator must be trusted. Agreement cannot establish the source's numerical correctness. |
| M12 Isolate production builds | Demo material in the runnable setup | The [hardware manifest](../protected/rtl/sources.sha256) selects a macro interface. The [simulator](../protected/sim/README.md) supplies fixtures and observers separately. | Verify the fabricated selection excludes test access. No sequential equivalence proof joins wrappers to hardware. |
| M13 Local authority and addresses | Fixed request order and central permit | [Projection order](../protected/rtl/q533_projection.sv) and [reply tracking](../protected/rtl/q533_hbm.sv) remain fixed. A changed-address test passed. | Dies still depend on package permission, position, session and erase signals. |
| M14 Metadata leakage | Addresses and variable service visible | [Memory scheduling](../protected/sim/q533_hbm.hpp) now overlaps work. External requests and public stalls remain observable at the relevant interfaces. | No information bound for timing, address, traffic or failure traces. |
| M15 Restrict output | One greedy ID and status | [Publication](../protected/rtl/q533_service.sv) requires an in-range unanimous prediction and a live session. | Prove all histories obey the output contract. There is no independent output-rate policy. |
| M16 Size attention to the rating | One seeded maximum-length step | The [protected step](../protected/evidence/long.json) uses the same logical length with fewer clocks. The slot calculation below uses the new schedule. | No measured sustained utilization or licensed inference rating. |
| M17 Contain wide ports | Internal fabric and exposed RTL memory ports | [Memory ports](../protected/rtl/q533_card.sv) remain at the top boundary. Peer checks use internal wires. | Package drawings and physical reachability are missing. |
| M18 Sensors and shielding | No qualified package | The [store interface](../protected/rtl/w4_secure_store.sv) requires health and closure signals. | Those inputs do not establish a tamper response, shield or sensor implementation. |
| M19 Immutable model | Fixed identifiers and assumed installation | [Installation](../protected/evidence/install.json) binds the RTL, model, layout, tables and roots. M3 adds page checks. | Audit the installed roots, constants, installer and immutable configuration. |
| M20 Boundary proof | Interface review and finite tests | [Rejections and component controls](../protected/CONTROLS.md#what-we-tested) add evidence for individual checks. | No end-to-end proof covering every command, fault, service history or observation. |
| M21 Matched reference | A single simulated step | [Three step receipts](../protected/RESULTS.md) distinguish short dependency and seeded maximum context. | No matched GPU plateau, physical frequency or sustained card throughput. |
| M22 Attestation and inspection | Inbound admission | The [grant checker](../protected/rtl/q533_admission.sv) binds device, model, layout, session and lifetime. | The issuer still needs independent evidence of device identity, installation, test lock and freshness. |

## Accounting for one STEP

The [short receipt](../protected/evidence/short.json) contains two dependent
predictions. The [long receipt](../protected/evidence/long.json) restores
4,095 synthetic history positions and their commitments before one STEP.
The [prior receipt](../card/evidence/r-long.json) is displayed separately.
The clock difference includes schedule changes and cannot isolate the cost
of the added checks.

<!-- W4:BEGIN -->

| Recorded or conditional quantity | Value |
| --- | ---: |
| Predecessor r · seeded STEP clocks (comparison only) | 886,524 |
| Protected · first / dependent STEP clocks | 515,914 / 515,790 |
| Protected · seeded STEP clocks | 722,240 |
| Fixture grant clocks / fresh 4,096-position schedule minimum | 2,000,000 / 2,331,185,153 |
| K/V bytes read / written, including framing | 754,974,720 / 184,320 |
| K/V payload bytes written | 147,456 |
| C · scheduled QK and AV operations | 2,415,919,104 |
| G · scheduled projection and vocabulary operations, excluding padding | 15,136,194,560 |
| C and G together, distinct logical operations | 17,552,113,664 |
| D · QK and AV slots at one MAC per site per clock, in operations | 23,666,360,320 |
| QK and AV scheduled products / available product slots | 10.208% |
| Combined slot allowance for attention and projection only, in operations | 70,999,080,960 |

<!-- W4:END -->

The [grant generator](../protected/inputs/grants.cpp) defines a two-million-clock
test lifetime. The ready-card minimum sums the release's
[per-position schedule minimum](../protected/check_release.py) for positions
0 through 4,095 plus one initial APPEND. Even this optimistic schedule exceeds
the test grant. The checkpoint avoids those earlier positions. Consequently
722,240 clocks measures neither a fresh full prompt nor sustained service.
Converting that interval at 1 GHz would assume the same memory service per
core clock and a frequency that has never been measured for this card.

### Conditional work and overlap

One multiply and one add count as two operations. All rows below are
**hypotheses about useful access**. The quoted counts are for inference or
hardware slots. Training usefulness, precision equivalence and readout
have no measured conversion factor.

* **A and A+** cover token outputs and additional observations. No decoder
  or information bound justifies an operation credit. **B1 and B2** ask
  about recovery from one or all layers of K/V writes. The traffic counters
  measure bytes. The 576 records each have 256 payload bytes inside 320
  transmitted bytes. Neither useful extraction nor the cost of an external
  decoder has been established. Gross and net B credits remain unknown.
* **C** credits all scheduled query-key (QK) and probability-value (AV)
  products as useful. With 36 layers, 32 query heads of width 128 and 4,096
  positions, this gives `2 × 2 × 36 × 32 × 128 × 4,096` operations. The first
  two factors count operations per product and the two attention passes.
  This is already the maximum context, so a longer-context allowance adds
  nothing. The model produces the queries, history and probabilities.
* **G** also requires hypothetical control and recovery of the matrix
  results. The [fixed row schedule](../protected/rtl/q533_projection.sv)
  gives `4,096 × (36 × (2 × 4,096 + 2 × 8 × 128 + 3 × 12,288) + 151,936)`
  products. The observed 230,976 issue clocks times 512 lanes times
  [64 products per lane](../protected/rtl/hbm_stream_lane.sv) exceeds this
  by exactly 32 padded vocabulary rows per die. M3 and M19 constrain the
  weights. Knowledge of transport credentials alone no longer suffices.
* **D** grants one useful MAC per attention product site on every STEP
  clock. Each of four dies has [four query pairs](../protected/rtl/rank_attention.sv).
  Each [pair](../protected/rtl/qwen_attention_pair.sv) covers two heads and
  two positions across [128 QK coordinates](../protected/rtl/qwen_qk_dot128.sv)
  and [128 AV coordinates](../protected/rtl/qwen_av128_pair.sv).
  That is 8,192 sites for each pass. The combined slot allowance adds
  32,768 projection sites. It omits vector units, scaling, softmax and
  other circuitry. **E**, the all-unit case, needs a new complete inventory
  and remains unsized. None of these site counts is a placed hardware count.

For a fixed schedule, C is inside D and G is inside the projection slots.
The combined slot allowance bounds only these named product slots under
the single-MAC assumption. Never add scheduled work to the corresponding
slot allowance. The joint logical row counts distinct products once. It
requires simultaneous useful access to both paths. B could recover those
same results. Concurrent issue, memory and link clocks overlap, so the
[disjoint STEP partition](../protected/RESULTS.md#clock-accounting) counts
each clock once per rank. The four dies run concurrently.

Under the [shared convention](../../../../docs/analysis/RESIDUAL-TRAINING-METHODOLOGY.md),
if W useful operations could be recovered on every step at the same
inference pace, the conditional proxy would be `W × R / (989 × 10¹²)`.
R must measure the same model, numerical contract, context, batch and
output policy. A shorter-context guess or an AWS F2 reference cannot supply
that value. We leave R and the sustained device rate unassigned. A whole-card
factor would also need evidence for the unresolved channels above.

## Offline replay

From the repository root with Python 3.12, run

```sh
python3.12 -I -S -B research/reusable-die/hbm-qwen-w4/assessment/check.py
python3.12 -I -S -B research/reusable-die/hbm-qwen-w4/assessment/test_assessment.py
```

The [checker](check.py) verifies the [pinned inputs](INPUTS.sha256), then
uses the protected release checker for the full RTL manifest, HBM model,
installation, control verdicts, rejection records, computation traces and
reference comparisons. It checks the distinct grant pins and generator,
recomputes the displayed table and requires M1 through M22 in order.
The tests include substitution of the prior card. These commands read
recorded evidence only. They do not regenerate grants, run the model,
verify physical provisioning or prove the judgments in the table.
