# Inference-only hardware demonstrations and research

Can a chip run language models quickly while sharply limiting how much of its
computing power the owner could repurpose for training?

We design chips that **enforce the inference algorithm and the model approval
policy in hardware**. The user supplies tokens and asks for the next one.
The circuit decides which weights to read, which operations to perform and
where the results go. The token interface has no command to edit individual weights
or submit an arbitrary matrix multiplication.

We explore two architectures proposed in [Section 4.3 of
*The Feasibility of a Hardwired Pause of Frontier AI Training*](https://hardwired-pause.ai/paper).

- **Authenticated-Weight Inference-Only Chips (AWICs)** fetch weights from
  external memory and check them before use. A **fixed-commitment AWIC (F-AWIC)**
  accepts a model identified in hardware. A **signed-update AWIC (S-AWIC)**
  can accept a new model when designated authorities sign its commitment.
- **Hardwired-Weight Inference-Only Chips (HWICs)** build the weights directly
  into the circuit along with the inference algorithm.

<a href="docs/figures/ic-taxonomy.svg?v=179d8d2b038c#gh-light-mode-only"><img src="docs/figures/ic-taxonomy.svg?v=179d8d2b038c#gh-light-mode-only" alt="AI chips branch to inference-only chips on the left and training-capable chips on the right. Inference-only chips include AWICs, HWICs, and other possible designs. AWICs branch to F-AWICs and S-AWICs." width="680"></a>
<a href="docs/figures/ic-taxonomy-dark.svg?v=0177e969c59c#gh-dark-mode-only"><img src="docs/figures/ic-taxonomy-dark.svg?v=0177e969c59c#gh-dark-mode-only" alt="AI chips branch to inference-only chips on the left and training-capable chips on the right. Inference-only chips include AWICs, HWICs, and other possible designs. AWICs branch to F-AWICs and S-AWICs." width="680"></a>

*The branches describe what the hardware is designed to support. How much
computation an inference-only design can still contribute to training is a
separate question. No demonstrated design has a certified
[residual training factor](TRAINING-CAPACITY.md), because the method for
assigning one is itself research in progress.*

[**How far does the hardware evidence take us?**](docs/EVIDENCE.md)
Compare measured performance, formal guarantees, the limits of scaling and
the open question of how much training a physical owner could recover.

## What we are testing

**Single-FPGA demonstrations.** Can these restrictions work on real hardware?
We use field-programmable gate arrays (FPGAs) to build and benchmark AWICs
and HWICs. With [SimpleStories](#2-simplestories-v2-5m), for example, we can
compare fixed and signed model approval, check how the chip protects its
attention cache and run a chip that needs regular renewal of its permission.
A [simulation](demos/simplestories-v2-5m/variants/combined-security-simulation/README.md)
tests what happens when that permission expires.

**Multi-die inference.** Can we scale up inference without giving the host
more control over the computation? The [Ergo die and card](#5-ergo-die-and-card)
are designed for a model with **1.1 trillion parameters**. In simulation, one die
ran [all 64 layers](research/reusable-die/ergo-die/LIMITS.md#what-has-been-tested)
with Ergo's real weights and stand-ins for the other seven dies. Eight dies
together ran the first two layers on the [card](research/reusable-die/ergo-card/README.md).
In both tests, every simulated die returned the same two tokens as our software
model.

**Inference-only theorems.** Can any input make the circuit depart from its
fixed inference program? For the stories260K HWIC, we used ACL2 to prove that
the modeled circuit sends exactly the serial bit the program specifies on every clock,
for every finite sequence of digital inputs, including malformed and interrupted
requests. The source RTL proofs also check the monitored reads,
arithmetic operations and writes. Both [greedy decoding](#formal-verification-of-the-inference-only-design)
and [temperature-one sampling](#formal-verification-with-temperature-one-sampling)
have proofs from reset for the source RTL and from configured power-up for the
synthesized Verilog netlists. Lean 4 also checks the greedy netlist equations
exported from ACL2.

<a id="models-and-designs"></a>

## Designs and evidence

We chose each model to test a particular design idea. The links below lead to
the implementation, results and limits of each experiment.

| Design idea | Example | Evidence |
| --- | --- | --- |
| Hardwire the weights and prove the circuit follows its program | [1. stories260K](#1-stories260k-on-tang-mega-138k) | Tang Mega benchmarks and formal proofs |
| Compare fixed commitments, signed updates and expiring permissions | [2. SimpleStories-V2-5M](#2-simplestories-v2-5m) | Tang Mega and AWS F2 benchmarks, and a simulation of expiry and model replacement |
| Let the circuit choose which experts to run | [3. TLM26](#3-tlm26-top-2-of-8-moe-on-tang-mega-138k) | Tang Mega benchmarks, and routing tests in simulation |
| Authenticate weights for a billion-parameter model | [4. Qwen3-1.7B](#4-qwen3-17b-on-aws-f2) | AWS F2 benchmarks |
| Check every weight page of a trillion-parameter model before use | [5. Ergo die and card](#5-ergo-die-and-card) | Simulation of all 64 layers on one die, and of the first two on eight dies |

[Token interface](#token-interface) · [Benchmark conventions](#reading-the-benchmarks) · [Model guides](#model-guides) · [Run a demonstration](#run-a-demonstration) · [Technical documentation](#technical-documentation-and-licenses)

[Architecture and evidence map](docs/ARCHITECTURE.md) · [Hardwired-weight research](#experimental-hwic-research) · [What “inference-only” means](#in-what-sense-is-it-inference-only)

<a href="docs/figures/inference-only-chips.svg?v=da9a5c6081d3#gh-light-mode-only"><img src="docs/figures/inference-only-chips.svg?v=da9a5c6081d3#gh-light-mode-only" alt="Comparison of F-AWICs with a fixed model commitment, S-AWICs illustrated with a k-of-n signature policy, and HWICs with weights fixed in silicon." width="800"></a>
<a href="docs/figures/inference-only-chips-dark.svg?v=be1398ecbcc0#gh-dark-mode-only"><img src="docs/figures/inference-only-chips-dark.svg?v=be1398ecbcc0#gh-dark-mode-only" alt="Comparison of F-AWICs with a fixed model commitment, S-AWICs illustrated with a k-of-n signature policy, and HWICs with weights fixed in silicon." width="800"></a>

*F-AWIC, S-AWIC and HWIC schematics. The illustrated S-AWIC policy requires
at least k of n authorities to authorize a model commitment at boot. The
SimpleStories demonstration uses 2 of 3. Weight checks enforce the approved
commitment; private signing keys stay off-chip. The layer boxes are
schematic. Arithmetic may be shared across layers.
The diagrams leave out the checks on cached keys and values.*

## Token interface

*Inference* uses an already-trained model to produce outputs without changing
its learned weights. The idealized machine permits models from a fixed set
and only three user operations: add input tokens to a model's tape, generate
another token, and clear the tape. Each demonstration runs one admitted model
at a time, so model selection is implicit.

| Inference command | Effect |
| --- | --- |
| `APPEND(token)` | Add one input token to the tape. |
| `STEP` | Generate a token, append it to the tape, and return it. |
| `CLEAR` | Empty the logical tape and invalidate cached inference state. |

Tokens are the pieces of text a language model reads and generates. The
hardware provides no application command to change model weights, submit a
matrix multiplication, or read and write intermediate tensors. Hardware
controllers own the inference schedule and memory addresses; the user supplies
tokens, not tensor pointers. Startup loaders, status and transport handling
are described separately in each model's guide.

The [seeded-sampling SimpleStories configuration](demos/simplestories-v2-5m/STOCHASTIC-GENERATION.md)
adds two settings. While the tape is empty and the chip is idle, the user can
choose a temperature (0, 0.5, 1, or 2) and set a public 128-bit seed.
Temperature 0 selects greedy decoding. At a positive temperature, repeating
the same prompt with the same temperature and seed reproduces the same tokens.

<a id="the-demonstrated-designs-and-measurements"></a>

## Reading the benchmarks

While it generates text, a model reuses numbers computed from the earlier tokens. They are called keys and values (K/V) and act as its memory of the conversation. In the tables, “on-chip” means that a design keeps K/V on the chip. The other designs store K/V in external memory. “Checked” means that the chip detects a change before it uses them. “Encrypted” means that the contents are hidden as well. The three images marked this way use public demonstration keys, so they show the mechanism but keep nothing secret. The board trials reported here used unaltered K/V, so they do not show a board rejecting changed K/V. For some of the designs, simulations tested that.

In the [FPGA benchmarks](docs/benchmarks/FPGA-SPEED-BENCHMARK.md), cached tokens/s measures single-stream generation
between token replies on the local control host. “Inference core” is the
configured decoder clock of the benchmarked FPGA image. Cached tokens/s/MHz divides the unrounded board rate by that
core clock in MHz. [Full results](benchmarks/fpga-speed/results.json)

<a id="stories260k-on-tang-mega-138k"></a>

## 1. stories260K on Tang Mega 138K

The stories260K RTL implements a **hardwired-weight inference-only chip (HWIC)**.
On the Tang Mega FPGA, all 260,032 trained weights reside in on-chip read-only
memory. The host can append a token, request the next token or clear the sequence.
The temperature-one variant also accepts a public 128-bit seed on an empty tape.

### Measured generation speed

| Platform | Configuration | K/V cache | Inference core (MHz) | Cached tokens/s | Cached tokens/s/MHz | Release or evidence |
| --- | --- | --- | ---: | ---: | ---: | --- |
| Tang Mega 138K | HWIC, greedy | On-chip | 26.923 | 6.77 | 0.251 | [Board measurement](evidence/stories260k-fit14/README.md#common-fpga-speed-benchmark) · [Benchmark capture](evidence/stories260k-fit14/board-common-speed.json) |
| Tang Mega 138K | HWIC, seeded sampling (temperature 1) | On-chip | 26.923 | 6.77 | 0.251 | [Board measurement](evidence/stories260k-fit03/README.md#common-fpga-speed-benchmark) · [Benchmark capture](evidence/stories260k-fit03/board/COMMON-SPEED.json) |

Both greedy one-token trials returned all 128 expected outputs. The host timed the
validated token replies and pooled the 254 cached outputs across both trials.
The first STEP took 118.89 ms and 118.98 ms. Additional board tests covered the
128-token input limit. [Board tests and timing](evidence/stories260k-fit14/README.md#what-the-physical-board-did)

### Formal verification of the inference-only design

The greedy fit14 proofs compare the source RTL and the synthesized netlist
with the same fixed-point reference service. The netlist has proofs in ACL2
and Lean 4. The Lean replay checks the exported circuit equations before
applying the all-history theorem.

| Greedy fit14 design | Theorem statements | Reproduce the proof |
| --- | --- | --- |
| Staged SystemVerilog, from the first sampled reset (ACL2) | [Service-pin and board theorems](evidence/stories260k-fit14-rtl/source-inference-only.lisp) | [RTL proof guide and replay](evidence/stories260k-fit14-rtl/README.md#replay) |
| Gowin post-synthesis netlist, from configured power-up (ACL2) | [Post-reset theorem](evidence/stories260k-fit14/sources/fit14-inference-only.lisp) and [configured-power-up theorem](evidence/stories260k-fit14/sources/fit14-inference-from-powerup.lisp) | [Netlist proof guide and replay](evidence/stories260k-fit14/replay/README.md) |
| Same Gowin netlist checked from its exported circuit equations, from configured power-up (Lean 4) | [Reset-entry and configured-power-up theorems](evidence/stories260k-fit14-lean/Stories260k/Proof/SvexTransfer.lean#L168-L219) | [Lean proof guide and Docker replay](evidence/stories260k-fit14-lean/README.md) |

The **source RTL theorem** covers the staged SystemVerilog supplied to Gowin.
From the first rising edge that samples reset, the serial output and the
monitored reads, arithmetic operations and writes agree with the reference
on every finite binary reset and serial-input history. Each committed token
is the fresh greedy result on the token sequence just before the commit.
The source UART can have an unknown output before that first reset edge.
[Board assumptions and proof walkthrough](evidence/stories260k-fit14-rtl/README.md#board-clock-and-input-assumptions) ·
[ACL2 reference comparison](evidence/stories260k-fit14/sources/service-v2.lisp)

The **synthesized-netlist theorem** covers the fit14 post-synthesis Verilog
netlist. GowinSynthesis mapped the RTL onto FPGA logic, registers and memories.
The netlist records how those components are connected, before place and route. In the digital model derived from that netlist, the serial output
matches the bit specified by the fixed inference program on every rising
core-clock edge. This holds for every finite sequence of digital inputs,
including malformed or interrupted requests. Whenever the circuit commits a token, it chooses the same token
as a fresh greedy evaluation of the fixed-point model on the entire sequence.

The proof also compares the work visible through 47 observation lanes with
the program’s schedule. These lanes report operand reads, arithmetic issues
and writes. The program permits one physical read to serve repeated uses
of the same operand in the same group on one clock. An independent structural
check matches those signals to the enables of all 279 mapped memories and
the operand captures of all three clocked DSP multipliers.
[Binding and coverage checks](evidence/stories260k-fit14/replay/README.md#audit-the-service-bindings-and-primitive-coverage)

The model starts with the modeled startup registers at their configured values
and assumes settled digital inputs and clean clock edges. Its serial output is
idle before the first rising edge, and its internal reset is asserted on the
first two rising edges even if the reset-button input stays inactive.
Applying the theorem to a physical board assumes that the loaded bitstream
implements this netlist and that the hardware meets its timing requirements.
The clean rebuild certified all 1,190 project book instances and checked
the post-reset and configured-power-up netlist theorems in fresh ACL2 processes.
[Theorem and proof method](evidence/stories260k-fit14/README.md#what-was-proved) ·
[Proof sources and replay](evidence/stories260k-fit14/replay/README.md)

### Formal verification with temperature-one sampling

ACL2 proves two inference-only theorems for the temperature-one
stories260K design. The fitted-netlist theorem checks the serial output
on every clock from configured power-up. The source theorem also checks
ordered work after reset.

| Design and starting point | Formal statement | Proof guide and replay |
| --- | --- | --- |
| Staged fit03 SystemVerilog, from the first effective reset | [Source RTL theorem](evidence/stories260k-fit03-rtl/source-sampled-inference-only.lisp#L88) | [RTL assumptions and replay](evidence/stories260k-fit03-rtl/README.md#replay-the-source-books) |
| Fit03 post-synthesis Verilog netlist, from configured power-up | [Fitted-netlist theorem and scope](evidence/stories260k-fit03/README.md#what-acl2-proved) | [Netlist proof replay](evidence/stories260k-fit03/README.md#check-the-acl2-proof) |

The RTL theorem matches UART TX and ordered work effects for every finite
binary reset and RX history beginning with effective reset. Each committed
token and successor RNG state agrees with a fresh fixed-point computation
on the pre-commit tape. The proof covers SETTINGS, CLEAR, reset, interrupted
requests, and repeated requests under the stated digital board assumptions.

The Tang Mega separately passed 53 directed UART reply checks, including
18 sampled tokens. Both [temperature-one speed trials](evidence/stories260k-fit03/README.md#common-fpga-speed-benchmark)
matched all 128 expected tokens. [Exact fit03 netlist](evidence/stories260k-fit03/netlist/stories260k.vg)

[Back to designs and evidence](#designs-and-evidence)

<a id="simplestories-v2-5m-on-tang-mega-138k"></a>
<a id="simplestories-v2-5m-on-aws-f2"></a>

<a id="simplestories-v2-5m"></a>

<!-- COMMON-FPGA-SPEED:START -->

## 2. SimpleStories-V2-5M

| Platform | Configuration | K/V cache | Inference core (MHz) | Cached tokens/s | Cached tokens/s/MHz | Release or evidence |
| --- | --- | --- | ---: | ---: | ---: | --- |
| Tang Mega 138K | F-AWIC, greedy (reset-guarded) | External memory, checked | 25 | 7.05 | 0.282 | [Runnable release](demos/simplestories-v2-5m/prebuilt/kv-protected-reset-guarded/README.md) |
| Tang Mega 138K | F-AWIC, greedy, encrypted weights | External memory, checked and encrypted | 25 | 6.04 | 0.241 | [Runnable release](demos/simplestories-v2-5m/ENCRYPTED-MEMORY.md#install-or-restore) · public demonstration keys |
| Tang Mega 138K | F-AWIC, seeded sampling (temperature 1) | External memory, checked | 25 | 7.03 | 0.281 | [Runnable release](demos/simplestories-v2-5m/prebuilt/protected-seeded-sampling/README.md) |
| AWS F2 | S-AWIC, signed updates and periodic reauthorization (greedy) | External memory, checked and encrypted | 75 | 10.83 | 0.144 | [Board measured](evidence/simplestories-combined-sawic-f2/README.md#cached-generation-on-aws-f2) · private FPGA image |
| AWS F2 | S-AWIC, signed updates and periodic reauthorization (reset-guarded, seeded sampling at temperature 1) | External memory, checked and encrypted | 75 | 10.79 | 0.144 | [Board measured](evidence/simplestories-guarded-seeded-sawic-f2/README.md) · private FPGA image |

<!-- COMMON-FPGA-SPEED:END -->

SimpleStories-V2-5M is a small model that writes short stories. The three Tang Mega designs accept one fixed model. The two AWS F2 designs accept a model only if the approving authorities have signed it, and they need renewed permission to keep running. Their board runs admitted one signed model and renewed its permission. Replacing the model and letting permission expire were tested in a [simulation](demos/simplestories-v2-5m/variants/combined-security-simulation/README.md). All five check their K/V before use. “Reset-guarded” means the circuit blocks one internal K/V read while it resets. No proof covers the whole device.

The **reset-guarded greedy design** on Tang Mega matched all 256 reference outputs.
Both trials started from CLEAR and prompt token 378, then generated 128 tokens each.
[Run image `0e9a1772`](demos/simplestories-v2-5m/prebuilt/kv-protected-reset-guarded/README.md) · [Reset guard and board evidence](evidence/simplestories-tang-reset-guard/README.md#cached-generation)

**Which STEP owns a reply?** In the guarded RTL model, a successful STEP
replays the outstanding tape positions in order and appends the hardware
winner once. With 10,855 further qualified clocks, the serial reply carries
that same token. [The proof and replay](evidence/simplestories-g50-history/README.md)
explain the reset and clock assumptions. The proof links the hardware
winner to the reply on a successful step. It does not show that the
winner is numerically correct or that every request completes.

**What if CLEAR arrives during a read?** In an RTL model of the guarded
design with both clocks advancing together, ACL2 proves that a qualifying
outstanding K/V read retires without making the stale word
available to attention. A second theorem derives the starting state from a
qualifying history after reset. A third proof follows one serial command
sequence from reset through cancellation over **2,622,011 clocks**.
[Theorems and replay](evidence/simplestories-g50-clear/README.md) ·
[Assumptions and open obligations](demos/simplestories-v2-5m/FORMAL-STATUS.md#reset-guarded-greedy-design)

A [preliminary multiplier inventory](evidence/simplestories-g50-multiplier-inventory/README.md)
counts 102 mapped instances in this build. Of these, 75 have a constant
wired to at least one multiplicand port and 27 have signals on both.
Some share operands. The counts alone give no bound on training throughput
or resistance to physical changes.

The [seeded benchmark](evidence/simplestories-tang-protected-seeded-board/README.md#128-output-benchmark) uses image `490a5852`. Both 128-output trials matched the scalar reference.

The greedy F2 image matched 1,026 reference tokens across two passes of six prompts. Its cached rate uses UTC reply timestamps from the two 128-output trials. The reset-guarded seeded image matched all 128 reference tokens on both repetitions. Its rate uses monotonic timestamps at each checked reply. [Greedy board capture](evidence/simplestories-combined-sawic-f2/README.md#cached-generation-on-aws-f2) · [Seeded board capture](evidence/simplestories-guarded-seeded-sawic-f2/README.md)

[Back to designs and evidence](#designs-and-evidence)

<a id="tlm26-top-2-of-8-moe-on-tang-mega-138k"></a>

<!-- COMMON-FPGA-SPEED:START -->

## 3. TLM26 (top-2-of-8 MoE) on Tang Mega 138K

| Configuration | K/V cache | Inference core (MHz) | Cached tokens/s | Cached tokens/s/MHz | Release or evidence |
| --- | --- | ---: | ---: | ---: | --- |
| F-AWIC, greedy | External memory, checked | 50 | 10.71 | 0.214 | [Runnable release](demos/tlm26-moe/prebuilt/five-external-kv-zero-hold-50mhz/README.md) |

<!-- COMMON-FPGA-SPEED:END -->

[TLM26](demos/tlm26-moe/README.md) is a small mixture-of-experts model
with about 1.6 million parameters. For each token, the FPGA selects two
of eight experts in each layer.
This shows that a fixed circuit can route tokens among experts. It does
not establish how a frontier-size model would perform.

The [TLM26 guide](demos/tlm26-moe/README.md) covers reproduction and timing limits.

[Back to designs and evidence](#designs-and-evidence)

<a id="qwen3-17b-on-aws-f2"></a>

<!-- COMMON-FPGA-SPEED:START -->

## 4. Qwen3-1.7B on AWS F2

| Configuration | K/V cache | Inference core (MHz) | Cached tokens/s | Cached tokens/s/MHz | Release or evidence |
| --- | --- | ---: | ---: | ---: | --- |
| F-AWIC, greedy | External memory, checked | 100 | 7.19 | 0.0719 | [Runnable release](demos/qwen3-1.7b/INSTALL.md) · [Board measured](demos/qwen3-1.7b/evidence/protected-common-speed-2026-11-25/capture.json) |

<!-- COMMON-FPGA-SPEED:END -->

This design accepts one fixed model with about 1.7 billion parameters. It keeps the weights and K/V in the FPGA card's memory and checks both before use. You can [run it yourself](demos/qwen3-1.7b/INSTALL.md) on AWS. In the [board tests](demos/qwen3-1.7b/evidence/protected-board-tests-2027-01-02/README.md), all 8,355 output tokens for 59 prompts matched the software reference, and the FPGA refused three model files with one changed bit. A separate [full-model simulation](demos/qwen3-1.7b/variants/protected-kv-simulation/README.md) tests a different version of the circuit that reads K/V back.

[Back to designs and evidence](#designs-and-evidence)

<a id="ergo-on-an-eight-die-encrypted-inference-card"></a>
<a id="5-ergo-on-an-eight-die-encrypted-inference-card"></a>
<a id="ergo-die"></a>
<a id="5-ergo-die"></a>

## 5. Ergo die and card

[Amazon Ergo](https://huggingface.co/Amazon-FMR/Ergo#model-details) uses 55 billion of its 1.1 trillion parameters for each token. The [card](research/reusable-die/ergo-card/README.md) connects eight [Ergo dies](research/reusable-die/ergo-die/README.md) in an encrypted ring. Each die holds one eighth of the output rows of every expert matrix. All eight dies work together on each token.

**Each die checks each weight page against a built-in fingerprint before storing it for use.** A lane does not check the stored data again when it reads it. If the owner of the board encrypts other weights with a key they chose, the die refuses them. It also refuses attention rows that were changed in outside memory.

<a href="research/reusable-die/ergo-card/ergo-card.svg?v=46ffb8766a43#gh-light-mode-only"><img src="research/reusable-die/ergo-card/ergo-card.svg?v=46ffb8766a43#gh-light-mode-only" alt="Eight Ergo dies form a two-way encrypted ring. In a mixture-of-experts layer, each die scores 32 of 256 experts. The dies exchange scores and compute their rows for the same top eight and the shared expert. Each die checks each weight page against a built-in fingerprint before storing it for use. In simulation, one die ran all 64 layers and eight dies together ran the first two. The 768 GB of memory is planned." width="840"></a>
<a href="research/reusable-die/ergo-card/ergo-card-dark.svg?v=220af10fb651#gh-dark-mode-only"><img src="research/reusable-die/ergo-card/ergo-card-dark.svg?v=220af10fb651#gh-dark-mode-only" alt="Eight Ergo dies form a two-way encrypted ring. In a mixture-of-experts layer, each die scores 32 of 256 experts. The dies exchange scores and compute their rows for the same top eight and the shared expert. Each die checks each weight page against a built-in fingerprint before storing it for use. In simulation, one die ran all 64 layers and eight dies together ran the first two. The 768 GB of memory is planned." width="840"></a>

We simulated all eight dies together with real weights for layers 0 and 1. Each die returned the same two tokens as the two-layer software model.

In two more simulations, one complete die worked with seven stand-ins. It ran these two layers and, in the other test, **all 64 layers with Ergo's real weights**. Both times it returned the tokens of our software model. All three tests used a shorter context and emulated link identities. The eight-die and 64-layer tests ran a circuit with slightly different duplicate checks. The software model rounds like the chip, so it can pick a different token than Ergo's usual 16-bit arithmetic when two scores are close. That happened with the second token of the 64-layer test. [Results and limits](research/reusable-die/ergo-die/LIMITS.md#what-has-been-tested)

- Some protections need secrets that a real chip would make or store itself. The files here use published test keys instead. So they don't keep the attention cache private, prove which die is a neighbor, or limit who may grant permission.
- In the released design the board supplies the weight key in the clear.
- Protection against power measurement and deliberate faults isn't finished.
- No simulation shows all 64 layers running on eight dies together. We also haven't shown timing after layout or a working chip.

The [card guide](research/reusable-die/ergo-card/README.md) gives the results for correct inputs, a changed weight page and two ways of presenting a wrong neighbor. The [die guide](research/reusable-die/ergo-die/README.md) explains what the die enforces, what the board supplies and which tests you can run.

[Back to designs and evidence](#designs-and-evidence)

## Model guides

The Tang designs marked “Runnable release” include a ready-to-load
FPGA image, model, host software and installation instructions.
Each guide states the functional checks and timing, security and proof limits.
Availability does not guarantee every workload or independently attest a
loaded device. In all of these Tang images, some paths in the FPGA vendor's
memory controller miss their timing targets, so a memory reply could be wrong.
The board tests do not establish physical security.

- [stories260K / Tang Mega guide](evidence/stories260k-fit14/README.md) covers the
  fixed-weight FPGA pilot, board results, the power-up theorem and the public ACL2 checks.
- **[SimpleStories-V2-5M / Tang Mega guide](demos/simplestories-v2-5m/README.md):** hardware
  configurations, board selection, browser and token-client workflows, measured
  prompt/decode speeds, source, proofs and reproduction instructions.
- **[TLM26 MoE / Tang Mega guide](demos/tlm26-moe/README.md):** the pretrained
  top-2-of-8 model, Tang build and provisioning, board validation, expert-routing
  simulation and outstanding whole-image timing checks.
- The [Qwen3-1.7B / AWS F2 guide](demos/qwen3-1.7b/README.md) covers the
  installation, board tests, hardware sources and software reference.
- The [Ergo die guide](research/reusable-die/ergo-die/README.md) covers the page
  check, the board's inputs and the limits of the design. The
  [card guide](research/reusable-die/ergo-card/README.md) covers the four
  eight-die simulations.

<img src="demos/simplestories-v2-5m/fpga.jpeg" alt="The Tang Mega 138K board used for the SimpleStories inference-only demonstration, connected by USB." width="720">

*The physical Tang Mega board used for the small-model demo. We used the
[138K Basic Package](https://www.aliexpress.us/item/3256807078990410.html).
Board compatibility and installation details are in its guide.*

## In what sense is it inference-only?

An FPGA is configurable digital circuitry. Here it lets us test a proposed
circuit without manufacturing a custom chip. We assess each design **as if
its configuration were permanently frozen**, or implemented as a fixed
application-specific integrated circuit (ASIC). Reprogramming the development
FPGA is outside that assessment; resistance to other physical tampering is
not established by this assumption.

The F-AWICs check externally stored weights against fixed digests before use.
The released Ergo die checks each page before storing it. A lane does
not recheck the data when it reads it. The [board supplies the weight key](research/reusable-die/ergo-die/README.md#what-the-board-supplies)
in the clear. The S-AWICs check weights against a signed commitment. The designs in the tables
above either keep their K/V on the chip or check them when they come back from
external memory.

Internal multiplication is not an exposed general-purpose service. Attention
uses internally produced queries and probabilities, and sends its results to
later model operations. Fixed hardware, not host software, manages the
intermediate memory layout. This avoids exposing a direct matrix-multiplication
interface; it does not establish that every physical or indirect attack is
impossible.

The practical standard concerns **low residual training capacity even against
an adversary with physical possession**. Demonstrating the restricted
architecture is not the same as certifying that standard. External memory,
test/debug/scan paths and links between chips require their own
assessment. The Qwen FPGA experiments also have AWS management and diagnostic
facilities outside the token interface. Our inference-only assessment excludes the cloud platform.

The [SimpleStories assessment](demos/simplestories-v2-5m/TRAINING-CAPACITY.md#what-changes-with-access)
separates ordinary token commands from assumptions about internal access.
Its [verification report](demos/simplestories-v2-5m/FORMAL-STATUS.md)
lists partial proofs about loading the model, clearing a conversation,
cancelling a read and answering one request. Work on the
[whole-device theorem](docs/FORMAL-ARGUMENT.md) continues. For Qwen3-1.7B,
only an [address decoder](demos/qwen3-1.7b/FORMAL-STATUS.md) has been
formally checked.

The stories260K proofs establish clock-by-clock agreement with fixed
inference programs for the configured greedy and temperature-one digital
circuits. [Greedy theorem and scope](evidence/stories260k-fit14/README.md#what-was-proved) ·
[Temperature-one theorems and scope](#formal-verification-with-temperature-one-sampling)
The [training-capacity assessments](TRAINING-CAPACITY.md) give separate results
for SimpleStories and Qwen. How much useful training computation someone with
physical possession of each chip could obtain remains open.

### Optional periodic reauthorization

Both F-AWICs and S-AWICs can require **periodic reauthorization**. A remote authority grants
permission to run a particular model at startup and renews that permission during operation.
Signing a new model does not revoke the old one. The SimpleStories S-AWIC
can still load an older signed model. To stop it from running, the
authority must refuse new grants for that model. Any current grant lasts
until it expires unless the session ends sooner.

The [combined simulation](demos/simplestories-v2-5m/variants/combined-security-simulation/README.md)
checks model replacement, expiry and renewed permission under its stated
assumptions. A fresh challenge ties a grant to one request. Physical
freshness and secure provisioning require separate evidence.

<a href="docs/figures/s-awic-home-authorization.svg#gh-light-mode-only"><img src="docs/figures/s-awic-home-authorization.svg#gh-light-mode-only" alt="Optional S-AWIC feature: home base authorizes the exact model and fresh chip nonce; the deployment host relays messages, and current permission enables fixed inference circuitry." width="800"></a>
<a href="docs/figures/s-awic-home-authorization-dark.svg#gh-dark-mode-only"><img src="docs/figures/s-awic-home-authorization-dark.svg#gh-dark-mode-only" alt="Optional S-AWIC feature: home base authorizes the exact model and fresh chip nonce; the deployment host relays messages, and current permission enables fixed inference circuitry." width="800"></a>

The protected [greedy](evidence/simplestories-combined-sawic-f2/README.md)
and [seeded](evidence/simplestories-guarded-seeded-sawic-f2/README.md)
SimpleStories designs ran on F2. Both images are private.
You can run the [combined signed-update simulation](demos/simplestories-v2-5m/variants/combined-security-simulation/README.md)
locally without a board.

## Run a demonstration

For the Tang Mega, follow [its installation guide](demos/simplestories-v2-5m/README.md#run-the-web-demonstration).
The prebuilt configurations, model, tokenizer and browser app are included;
running them requires neither hardware compilation nor a paid FPGA design
license. Installing the model erases flash, so preserve the factory backup
first. The tested host workflow uses Apple Silicon macOS.

The [Qwen3-1.7B guide](demos/qwen3-1.7b/INSTALL.md) runs the prebuilt
image on an AWS F2 instance. Its [measurements](demos/qwen3-1.7b/VALIDATION.md)
can also be checked offline.

## Experimental HWIC research

The [SimpleStories-V2-5M HWIC checkpoint](research/hwic/simplestories-2026-10-27/README.md)
uses fixed ROM feeding shared arithmetic and reuses the AWIC token core. It
includes the complete RTL, reproduction tools and compact validation evidence.
Its seven complete-model numerical cases cover **53 token outputs and
2,605,355 selected tensor/logit comparisons**; the independent checker also
rejects a deliberately changed weight.

Later work explores spatial arithmetic, banked K/V memory and attention reuse.
The [configuration and evidence map](research/hwic/simplestories-2026-10-27/README.md#configuration-and-evidence)
distinguishes the public ROM checkpoint from those newer source selections.
The [integrated regression](research/hwic/PROGRESS-2026-11-04.md) records the
completed numerical and fault tests for its spatial implementation.

The next engineering decision is the memory system. The
[memory feasibility assessment](research/hwic/PROGRESS-2026-11-05-FEASIBILITY.md)
and [attention profile](research/hwic/PROGRESS-2026-11-05-ATTENTION.md) connect
storage and bandwidth requirements to candidate memory processes. Further
physical optimization awaits compatible ROM, SRAM and logic implementations
and a complete-model performance budget. The
[query-block comparison](research/hwic/PROGRESS-2026-11-04-PHYSICAL.md) and
[mapped-ROM16 results](research/hwic/PROGRESS-2026-11-03.md) are block studies.

**This is RTL research. The project has not fabricated or physically qualified
a complete HWIC.** [HNLPU](https://arxiv.org/abs/2508.16151v2) informs the research
direction, but its custom physical weight-routing implementation has not been
reproduced here. The ROM baseline has no established speed or area advantage.
HWIC simulation results and the FPGA measurements above have separate scopes.

## AI design experiment and attribution

A secondary goal is an experiment in AI capabilities in chip design.
Under the project owner's direction, GPT 5.6 Sol, GPT 6 Astra, GPT 6.1 Sol,
GPT 6.2 Astra, GPT 6.3 Astra, Claude Opus 5.5, Claude Opus 5.6,
Claude Fable 5.1, Claude Fable 5.2 and Gemini Carbon developed
the model datapaths, controllers, integration, verification and host tools,
and documentation. Fable supplied the TLM26 SHA-256 compressor. These credits
exclude the pretrained models, third-party libraries, FPGA silicon, boards,
vendor IP and tools.

Hardware is primarily SystemVerilog/Verilog; numerical references and tests
use Python and C++; host software uses Python and C++; implementation flows
use Tcl and constraints. Human oversight was part of this experiment. It did
not measure AI performance against human engineering teams.
The custom implementation builds on established algorithms and hardware
techniques; [design references and prior work](docs/REFERENCES.md) distinguish
those antecedents from directly reused components.

## Technical documentation and licenses

Start with the guide for [SimpleStories on Tang Mega](demos/simplestories-v2-5m/README.md), [TLM26 MoE on Tang Mega](demos/tlm26-moe/README.md), [Qwen3-1.7B on AWS F2](demos/qwen3-1.7b/README.md), or the [Ergo die](research/reusable-die/ergo-die/README.md). Each guide links to its implementation and evidence.

### Analysis

| Subject | Documentation |
| --- | --- |
| Residual training assessment and model comparison | [Overview](TRAINING-CAPACITY.md), [methodology](docs/analysis/RESIDUAL-TRAINING-METHODOLOGY.md), [architecture and workload analysis](docs/analysis/ARCHITECTURE-DEPENDENT-CAPACITY.md) |
| Model training-capacity assessments | [SimpleStories](demos/simplestories-v2-5m/TRAINING-CAPACITY.md), [Qwen3-1.7B](demos/qwen3-1.7b/TRAINING-CAPACITY.md) |
| FPGA speed comparison | [Common workload, timing and recorded results](docs/benchmarks/FPGA-SPEED-BENCHMARK.md) |
| GPU reference measurements | [H100 benchmarks and reproduction](docs/benchmarks/H100-BENCHMARK.md) |

### Demonstrations

A demonstration exercises an implementation on specified inputs, records the result, and provides a way to check it.
In an RTL simulation, a simulator computes how the circuit described by the register-transfer-level (RTL) code responds clock by clock.
In an FPGA test, the mapped circuit runs on a physical board.

| Model | Guide and availability | Hardware | Evidence and reproduction |
| --- | --- | --- | --- |
| stories260K / Tang Mega | [Board-tested pilot guide](evidence/stories260k-fit14/README.md) | [Fit and timing report](evidence/stories260k-fit14/board-timing.json) | [Board validation](evidence/stories260k-fit14/README.md#what-the-physical-board-did), [formal scope](evidence/stories260k-fit14/README.md#what-was-proved), [public checks](evidence/stories260k-fit14/README.md#checks-you-can-run) |
| stories260K temperature 1 / Tang Mega | [Source RTL proof](evidence/stories260k-fit03-rtl/README.md), [netlist proof](evidence/stories260k-fit03/README.md) | [Fit and timing report](evidence/stories260k-fit03/board/qualified.json) | [UART capture](evidence/stories260k-fit03/board/wire.json), [formal scope](evidence/stories260k-fit03/README.md#what-acl2-proved), [public replay](evidence/stories260k-fit03/README.md#check-the-acl2-proof) |
| SimpleStories-V2-5M / Tang Mega | [Guide](demos/simplestories-v2-5m/README.md), [installation](demos/simplestories-v2-5m/PROGRAMMING.md) | [Hardware](demos/simplestories-v2-5m/HARDWARE.md) | [Validation](demos/simplestories-v2-5m/VALIDATION.md), [formal scope](demos/simplestories-v2-5m/FORMAL-STATUS.md), [reproduction](demos/simplestories-v2-5m/REPRODUCE.md) |
| Qwen3-1.7B / AWS F2 | [Guide](demos/qwen3-1.7b/README.md), [installation](demos/qwen3-1.7b/INSTALL.md) | [Hardware](demos/qwen3-1.7b/HARDWARE.md) | [Validation](demos/qwen3-1.7b/VALIDATION.md), [formal scope](demos/qwen3-1.7b/FORMAL-STATUS.md), [reproduction](demos/qwen3-1.7b/REPRODUCE.md) |
| TLM26 MoE / Tang Mega | [Guide](demos/tlm26-moe/README.md), [installation](demos/tlm26-moe/prebuilt/overlap-r2-50mhz/README.md) | [Hardware and timing](demos/tlm26-moe/README.md#tang-build-and-provisioning) | [Validation](demos/tlm26-moe/VALIDATION.md), [formal scope](demos/tlm26-moe/FORMAL-STATUS.md), [reproduction](demos/tlm26-moe/REPRODUCE.md) |
| Ergo die and card (RTL simulation) | [Die tests](research/reusable-die/ergo-die/REPLAY.md), [card tests](research/reusable-die/ergo-card/README.md) | [Top module](research/reusable-die/ergo-die/rtl/ergo_die_top.sv), [how it works](research/reusable-die/ergo-die/DESIGN.md) | [Controls](research/reusable-die/ergo-die/CONTROLS.md), [limits](research/reusable-die/ergo-die/LIMITS.md) |

The linked validation reports identify the circuit and workload behind each measurement. Where available, the formal-status pages list the supplied proofs, their assumptions and open obligations.

The [protected SimpleStories prompt-378 replay](evidence/simplestories-protected-prompt378-uart/README.md) compares four generated positions and two repeated after CLEAR against an independent fixed-point reference. It includes the sampled digital UART replies from the four-bank simulation.

The [SimpleStories shared-cipher simulation](evidence/simplestories-combined-shared-kv/README.md) replays eight signed-command cases with one AES-SIV engine serving two model domains. The recorded results cover signed model replacement, cross-model K/V rejection and CLEAR recovery.

[Design references and prior work](docs/REFERENCES.md) credit the algorithms, arithmetic library and hardware antecedents.

Project-owned code, documentation and the photograph are Apache-2.0; the
packaged SimpleStories model assets use the upstream MIT declaration.
See [LICENSE](LICENSE), [NOTICE](NOTICE), [LICENSING.md](LICENSING.md) and
[third-party notices](THIRD-PARTY-NOTICES.md). Qwen's upstream model is Apache-2.0;
its [dependency notices](demos/qwen3-1.7b/NOTICES.md) distinguish project-owned
code from AWS, FPGA-vendor and other third-party components. The [TLM26 notices](demos/tlm26-moe/NOTICES.md) identify its upstream MIT declaration, board dependencies and SHA-256 source. The project license
does not replace those components' terms.
