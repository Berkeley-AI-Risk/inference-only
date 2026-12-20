# How far does the hardware evidence take us?

**We have run trained models on restricted hardware and proved that a small
fixed-weight circuit follows its inference program.** Whether a competitive,
large-model system would leave its owner little useful training capacity
remains open. Those results come from different circuits. A proof for one
does not transfer to a faster or more flexible design.

The [Hardwired Pause proposal](https://hardwired-pause.ai/paper) motivates
four questions. Here is what a reader can check for each one.

## 1. Can it run useful models?

**Physical measurements.** The FPGA designs accept token commands. The
circuit chooses the operations and memory addresses. These single-stream
rates measure cached generation between replies on the local host. The
[benchmark](benchmarks/FPGA-SPEED-BENCHMARK.md) marks the combined
SimpleStories F2 rate as supplemental. That host used wall-clock time before
reference comparison instead of a monotonic clock after validation.

| What the experiment tests | Hardware and result | What a reader can check |
| --- | --- | --- |
| Hardwire a small model | Tang Mega at 26.923 MHz ran stories260K at 6.77 tokens/s for each of two designs | [Greedy capture](../evidence/stories260k-fit14/board-common-speed.json) and [temperature-one capture](../evidence/stories260k-fit03/board/COMMON-SPEED.json) |
| Protect attention history in external memory | Tang Mega at 25 MHz ran reset-guarded SimpleStories at 7.05 tokens/s. Both 128-token trials matched the reference | [Board record](../evidence/simplestories-tang-reset-guard/README.md#cached-generation) and [runnable image](../demos/simplestories-v2-5m/prebuilt/kv-protected-reset-guarded/README.md) |
| Admit a signed model and renew permission | AWS F2 at 75 MHz ran the combined greedy SimpleStories design at 10.83 tokens/s | [Admission, renewal and generation trials](../evidence/simplestories-combined-sawic-f2/README.md). The image is private. [Model replacement](../demos/simplestories-v2-5m/variants/combined-security-simulation/README.md) was simulated |
| Run a billion-parameter model | AWS F2 at 100 MHz ran Qwen3-1.7B at 9.01 tokens/s with unchecked external history and 7.19 with authenticated history | [Runnable baseline](../demos/qwen3-1.7b/INSTALL.md) and [protected capture](../demos/qwen3-1.7b/evidence/protected-common-speed-2026-11-25/capture.json). Only the baseline image is public |

[TLM26](../demos/tlm26-moe/README.md) also demonstrates expert selection on
a physical FPGA. These experiments establish execution on specific inputs.
They leave model quality on downstream tasks and production security to be
evaluated separately.

## 2. What does the hardware enforce?

**Formal proofs.** The strongest results concern the small stories260K
hardwired designs. The distinction between checking every reply bit and
checking internal work matters when a request is cancelled before a reply.

| Digital model | Quantified claim and replay |
| --- | --- |
| Staged source RTL from a sampled service reset | For every finite binary reset and serial input history under the documented assumptions, ACL2 checks the serial output and ordered monitored work against the service specification. See [greedy fit14](../evidence/stories260k-fit14-rtl/README.md) and [seeded fit03](../evidence/stories260k-fit03-rtl/README.md). |
| Greedy synthesis netlist from configured power-up | [ACL2](../evidence/stories260k-fit14/README.md) checks serial output and monitored work, including the specified sharing of reads. [Lean 4](../evidence/stories260k-fit14-lean/README.md) checks the exported equations. |
| Seeded synthesis netlist from configured power-up | The [fit03 netlist theorem](../evidence/stories260k-fit03/README.md#what-acl2-proved) establishes serial output agreement on every clock. Use the source theorem above for the ordered work claim. |

These are digital models. They do not certify the programmed device, physical
timing or resistance to modification by its owner.

For the larger **guarded SimpleStories** design, ACL2 checks two parts of
the service under explicit reset, signal and timing conditions.

- [Successful STEP](../evidence/simplestories-g50-history/README.md).
  The hardware reads the unretired tape suffix in order and appends the
  selector's token once. With 10,855 further qualified clocks, the UART
  frame returns that token to the host.
- [Cancellation](../evidence/simplestories-g50-clear/THEOREMS.md).
  When CLEAR arrives during one qualifying, timely cache read, the circuit
  drains the request and rejects the stale payload. A serial-input proof
  derives the handshakes for one execution.

The [whole-device argument](FORMAL-ARGUMENT.md) still needs to establish
the numerical winner and account for the internal work on the same
execution. These results leave the board’s 25 MHz to 100 MHz clock
crossing open.

## 3. Can it compete at scale?

**RTL simulation and projections.** The simulations test how several dies
could share a prediction. A projected rate divides an assumed clock frequency
by a simulated cycle count. Neither design has a measured full-card rate.

- **Qwen3-8B.** [Four simulated dies](../research/reusable-die/hbm-qwen-w4/protected/README.md)
  ran all 36 layers with eight-bit projection weights. The first prediction
  took [515,914 clocks](../research/reusable-die/hbm-qwen-w4/protected/evidence/short.json).
  That would give about 1,938 tokens/s at 1 GHz on that short workload.
  [Some routed blocks](../research/reusable-die/hbm-qwen-w4/card/vector/timing/README.md)
  missed that clock. In a [separate renewable build](../research/reusable-die/hbm-qwen-w4/renewal/eight/README.md),
  four renewals preserved all eight predictions, all 1,215,488 scores and
  the step timings compared with uninterrupted generation.
- **Amazon Ergo.** The [64-layer simulation](../research/reusable-die/moe-die-ergo-r3/README.md#simulation-and-speed)
  used one RTL die, seven reference peers and repeated weights. The
  [eight-die test](../research/reusable-die/ergo-card/README.md#what-has-been-exercised)
  covered two layers on an earlier revision. With 16-bit non-expert weights at an assumed 565 MHz,
  [modeling memory timing](../research/reusable-die/ergo-card/timing/README.md)
  reduced the original 258.4 tokens/s estimate to 237.58 under nominal
  assumptions and 192.38 under conservative ones. The [physical F2 test](../research/reusable-die/ergo-card/README.md#clock-and-host-interface-test-on-one-fpga)
  exercised counters and the host interface only.

A competitive comparison needs sustained service on a complete implementation
and a conventional accelerator under matched workload, quality, latency,
power and cost assumptions. The [GPU references](benchmarks/H100-BENCHMARK.md)
use their own numerical functions and workloads.

## 4. How much training could an owner recover?

**No demonstrated design has a certified residual training factor.** The
[methodology](analysis/RESIDUAL-TRAINING-METHODOLOGY.md) compares a bound on
useful training arithmetic with the licensed inference rating, each in
equivalent accelerator units. Counting arithmetic used during inference
cannot tell us how much of it an owner could direct toward training.

For example, the [guarded SimpleStories inventory](../evidence/simplestories-g50-multiplier-inventory/README.md)
counts 102 multiplier blocks. At least one port is tied on 75. Signals reach
both ports on 27. That split alone establishes neither independent control
of the operands nor access to useful results. The [four-die assessment](../research/reusable-die/hbm-qwen-w4/assessment/README.md)
likewise identifies assumptions about installation, secure storage and wiring
that simulation leaves to the physical implementation.

**What would change the conclusion?** For one deployable design, establish
which model and arithmetic are authorized, verify the work the device can
perform across its lifetime, and bound useful training under physical
possession. Pair that bound with a measured inference rating for the same
configuration. Until then, keep [conditional estimates](../TRAINING-CAPACITY.md)
separate from licensed ratings. The [fleet calculation](analysis/fleet/README.md)
shows why a missing bound leaves the affected total unrated.

[Browse the designs](../README.md#designs-and-evidence) · [Architecture and trust boundaries](ARCHITECTURE.md)
