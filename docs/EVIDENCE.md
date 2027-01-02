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
[benchmark](benchmarks/FPGA-SPEED-BENCHMARK.md) lists both SimpleStories F2
rates separately. The greedy run used wall-clock time before reference
comparison. The seeded run used monotonic time at checked replies.

| What the experiment tests | Hardware and result | What a reader can check |
| --- | --- | --- |
| Hardwire a small model | Tang Mega at 26.923 MHz ran stories260K at 6.77 tokens/s for each of two designs | [Greedy capture](../evidence/stories260k-fit14/board-common-speed.json) and [temperature-one capture](../evidence/stories260k-fit03/board/COMMON-SPEED.json) |
| Protect attention history in external memory | Tang Mega at 25 MHz ran reset-guarded SimpleStories at 7.05 tokens/s. Both 128-token trials matched the reference | [Board record](../evidence/simplestories-tang-reset-guard/README.md#cached-generation) and [runnable image](../demos/simplestories-v2-5m/prebuilt/kv-protected-reset-guarded/README.md) |
| Admit a signed model and renew permission | AWS F2 at 75 MHz ran the combined greedy SimpleStories design at 10.83 tokens/s | [Admission, renewal and generation trials](../evidence/simplestories-combined-sawic-f2/README.md). The image is private. [Model replacement](../demos/simplestories-v2-5m/variants/combined-security-simulation/README.md) was simulated |
| Run a billion-parameter model | The K/V-protected Qwen3-1.7B design on AWS F2 at 100 MHz ran at 7.19 tokens/s | [Speed trials](../demos/qwen3-1.7b/evidence/protected-common-speed-2026-11-25/capture.json), [board tests with 59 prompts](../demos/qwen3-1.7b/evidence/protected-board-tests-2027-01-02/README.md) and the [install guide](../demos/qwen3-1.7b/INSTALL.md) |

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

The [proof replay records](PROOF-REPLAYS.md) list the checks for these
results and the SimpleStories components below. When a build input
changes, the [Lean image job](../.github/workflows/lean-image.yml) builds
the image and checks the Lean version. It does not rerun the proof.

These are digital models. They do not certify the programmed device, physical
timing or resistance to modification by its owner.

For the larger **guarded SimpleStories** design, this release presents
[flash sampling and loader order](../evidence/simplestories-four-bank-boot/README.md)
and two [service checks](PROOF-REPLAYS.md#simplestories) in ACL2 under
explicit reset, signal and timing conditions.

- [Successful STEP](../evidence/simplestories-g50-history/README.md).
  The hardware reads the unretired tape suffix in order and appends the
  selector's token once. With 10,855 further qualified clocks, the UART
  frame returns that token to the host.
- [Cancellation](../evidence/simplestories-g50-clear/THEOREMS.md).
  When CLEAR arrives during one qualifying, timely cache read, the circuit
  drains the request and rejects the stale payload. A serial-input proof
  derives the handshakes for one execution.

These checks cover particular conditions. The [whole-device argument](FORMAL-ARGUMENT.md)
still needs to show that the core performs only permitted work on every
execution and returns the correct numerical winner. The [first value vector](../evidence/simplestories-first-v-profile/README.md)
result covers the numerical reference for all 4,019 token IDs. Connecting
that reference to the value written by the circuit remains open. The
board’s 25 MHz to 100 MHz clock crossing also needs separate evidence.

**Component simulations.** Five short tests check how the circuits
refuse invalid inputs. [Four tests](../tools/hardware_ci/guards/README.md)
cover a changed TLM26 weight page, an unknown serial command, altered
SimpleStories model metadata and expired permission. The [fifth test](../demos/tlm26-moe/variants/five-external-kv-zero-hold-50mhz/README.md#test-acceptance-and-refusal)
changes a TLM26 K/V record. Each test also runs on a temporary copy
with the corresponding check disabled. The same input must then trigger
a specific assertion in the test. A [short Qwen3-1.7B simulation](../demos/qwen3-1.7b/variants/protected-kv-simulation/README.md#run-the-short-offline-regression)
elaborates the protected machine and checks five K/V store-to-attention
cases.

## 3. Can it compete at scale?

[TLM26](../demos/tlm26-moe/README.md) shows that a small mixture-of-experts
model can select experts and generate tokens on an FPGA. That does
not establish the speed or cost of serving a frontier-size model.

The [Ergo die](../research/reusable-die/ergo-die/README.md) is designed for a model with 1.1 trillion
parameters, split over eight dies. In the [card simulation](../research/reusable-die/ergo-card/README.md)
all eight dies matched the software model for two tokens with the first two of
the 64 layers. In two more tests, [one complete die with seven stand-ins](../research/reusable-die/ergo-die/LIMITS.md#what-has-been-tested)
ran these two layers and all 64 layers. None of these tests establishes hardware speed.

A competitive comparison needs sustained service on a complete implementation
and a conventional accelerator under matched workload, quality, latency,
power and cost assumptions. The [GPU references](benchmarks/H100-BENCHMARK.md)
use their own numerical functions and workloads.

## 4. How much training could an owner recover?

**No demonstrated design has a certified residual training factor.**
This is because the [methodology](analysis/RESIDUAL-TRAINING-METHODOLOGY.md)
for assigning a certified factor to a design is itself research in progress.

The method compares a bound on
useful training arithmetic with the licensed inference rating, each in
equivalent accelerator units. Counting arithmetic used during inference
cannot tell us how much of it an owner could direct toward training.

For **stories260K**, the [theorems in section 2](#2-what-does-the-hardware-enforce)
show that the digital models follow their fixed inference programs for every
finite history of reset and serial inputs, under the stated assumptions.
The seeded netlist theorem covers serial output only. They say nothing about
opened or modified chips, larger models, or what someone could compute
through the permitted token service.

The [guarded SimpleStories inventory](../evidence/simplestories-g50-multiplier-inventory/README.md)
counts 102 multiplier blocks. At least one port is tied on 75. Signals reach
both ports on 27. That split alone establishes neither independent control
of the operands nor access to useful results.

The [protected Qwen count](../demos/qwen3-1.7b/evidence/protected-dsp-counts.json)
gives 1,000 routed DSP blocks. The build report is private, so the public
files alone cannot reproduce the count. The split by input wiring remains
unknown. The [Qwen calculation](../demos/qwen3-1.7b/TRAINING-CAPACITY.md)
explains the per-clock case and the separate limit on ordinary tokens.

**What would change the conclusion?** For one deployable design, establish
which model and arithmetic are authorized, verify the work the device can
perform across its lifetime, and bound useful training under physical
possession. Pair that bound with a measured inference rating for the same
configuration. Until then, keep [conditional estimates](../TRAINING-CAPACITY.md)
separate from licensed ratings. The [fleet calculation](analysis/fleet/README.md)
shows why a missing bound leaves the affected total unrated.

[Browse the designs](../README.md#designs-and-evidence) · [Architecture and trust boundaries](ARCHITECTURE.md)
