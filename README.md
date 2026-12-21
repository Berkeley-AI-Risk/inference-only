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
separate question measured by its [residual training factor](demos/simplestories-v2-5m/TRAINING-CAPACITY.md#kv-protected-greedy-design).*

[**How far does the hardware evidence take us?**](docs/EVIDENCE.md)
Compare measured performance, formal guarantees, scaling projections and
the open question of how much training a physical owner could recover.

## What we are testing

**Single-FPGA demonstrations.** Can these restrictions work on real hardware?
We use field-programmable gate arrays (FPGAs) to build and benchmark AWICs
and HWICs. With [SimpleStories](#2-simplestories-v2-5m), for example, we can
keep the model fixed while we compare two AWIC approval policies, measure
the cost of protecting the attention cache and test what happens when
permission to run expires.

**High-performance multi-die cards.** Can we scale up inference without
giving the host more control over the computation? Several chips on a card can
read weights and compute different parts of a layer in parallel. We are designing
such cards for
[Qwen3-8B](#5-qwen3-8b-on-four-dies-with-high-bandwidth-memory),
[Qwen3-32B](research/qwen3-32b-cards/README.md) and [Amazon Ergo](#6-ergo-on-an-eight-die-encrypted-inference-card),
a model with **1.1 trillion parameters**. We use circuit simulations to study how much
speed we gain and what it costs to protect the data exchanged between chips.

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
| Compare fixed commitments, signed updates and expiring permissions | [2. SimpleStories-V2-5M](#2-simplestories-v2-5m) | Tang Mega and AWS F2 benchmarks |
| Let the circuit choose which experts to run | [3. TLM26](#3-tlm26-top-2-of-8-moe-on-tang-mega-138k) | Tang Mega benchmarks and routing tests |
| Authenticate weights for a billion-parameter model | [4. Qwen3-1.7B](#4-qwen3-17b-on-aws-f2) | AWS F2 benchmarks |
| Split each layer across four dies and protect the data they exchange | [5. Qwen3-8B](#5-qwen3-8b-on-four-dies-with-high-bandwidth-memory) | 36-layer RTL simulation and fault tests |
| Pass live activations between four cards running a 64-layer model | [Qwen3-32B](#qwen3-32b-on-four-encrypted-cards) | One connected RTL prediction with authenticated token return |
| Distribute a trillion-parameter mixture of experts across eight dies | [6. Ergo](#6-ergo-on-an-eight-die-encrypted-inference-card) | RTL simulations and throughput estimates |

[Token interface](#token-interface) · [Benchmark conventions](#reading-the-benchmarks) · [Model guides](#model-guides) · [Run a demonstration](#run-a-demonstration) · [Technical documentation](#technical-documentation-and-licenses)

[Architecture and evidence map](docs/ARCHITECTURE.md) · [Hardwired-weight research](#experimental-hwic-research) · [What “inference-only” means](#in-what-sense-is-it-inference-only)

<a href="docs/figures/inference-only-chips.svg?v=da9a5c6081d3#gh-light-mode-only"><img src="docs/figures/inference-only-chips.svg?v=da9a5c6081d3#gh-light-mode-only" alt="Comparison of F-AWICs with a fixed model commitment, S-AWICs illustrated with a k-of-n signature policy, and HWICs with weights fixed in silicon." width="800"></a>
<a href="docs/figures/inference-only-chips-dark.svg?v=be1398ecbcc0#gh-dark-mode-only"><img src="docs/figures/inference-only-chips-dark.svg?v=be1398ecbcc0#gh-dark-mode-only" alt="Comparison of F-AWICs with a fixed model commitment, S-AWICs illustrated with a k-of-n signature policy, and HWICs with weights fixed in silicon." width="800"></a>

*F-AWIC, S-AWIC and HWIC schematics. The illustrated S-AWIC policy requires
at least k of n authorities to authorize a model commitment at boot. The
SimpleStories demonstration uses 2 of 3. Weight checks enforce the approved
commitment; private signing keys stay off-chip. The layer boxes are
schematic; arithmetic may be shared across layers.*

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

Protected K/V means the chip verifies cached attention keys and values from external memory before using them.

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
| Tang Mega 138K | HWIC, greedy | On-chip block RAM | 26.923 | 6.77 | 0.251 | [Board measurement](evidence/stories260k-fit14/README.md#common-fpga-speed-benchmark) · [Benchmark capture](evidence/stories260k-fit14/board-common-speed.json) |
| Tang Mega 138K | HWIC, seeded sampling (temperature 1) | On-chip block RAM | 26.923 | 6.77 | 0.251 | [Board measurement](evidence/stories260k-fit03/README.md#common-fpga-speed-benchmark) · [Benchmark capture](evidence/stories260k-fit03/board/COMMON-SPEED.json) |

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
| Tang Mega 138K | F-AWIC, baseline | Unverified external DDR | 25 | 10.04 | 0.402 | [Runnable release](demos/simplestories-v2-5m/PROGRAMMING.md) |
| Tang Mega 138K | F-AWIC, protected K/V (reset-guarded greedy) | Authenticated in external DDR | 25 | 7.05 | 0.282 | [Runnable release](demos/simplestories-v2-5m/prebuilt/kv-protected-reset-guarded/README.md) |
| Tang Mega 138K | F-AWIC, encrypted weights and protected K/V | Authenticated and encrypted in external DDR | 25 | 6.04 | 0.241 | [Runnable release](demos/simplestories-v2-5m/ENCRYPTED-MEMORY.md#install-or-restore) · public demonstration keys |
| Tang Mega 138K | F-AWIC, seeded sampling (temperature 1) | Unverified external DDR | 25 | 9.93 | 0.397 | [Runnable release](demos/simplestories-v2-5m/STOCHASTIC-GENERATION.md#load-and-check-the-seeded-image) |
| Tang Mega 138K | F-AWIC, protected K/V and seeded sampling (temperature 1) | Authenticated in external DDR | 25 | 7.03 | 0.281 | [Runnable release](demos/simplestories-v2-5m/prebuilt/protected-seeded-sampling/README.md) |
| Tang Mega 138K | S-AWIC, signed updates | Unverified external DDR | 25 | 10.10 | 0.404 | [Runnable release](demos/simplestories-v2-5m/variants/signed-update/tang/README.md) · public demonstration keys |
| Tang Mega 138K | S-AWIC, periodic reauthorization | Unverified external DDR | 25 | 7.64 | 0.306 | [Runnable token-ID demonstration](demos/simplestories-v2-5m/variants/home-authorization/INSTALL.md) · public demonstration keys |
| AWS F2 | S-AWIC, signed updates and periodic reauthorization (greedy) | Protected K/V | 75 | 10.83 | 0.144 | [Board measured](evidence/simplestories-combined-sawic-f2/README.md#cached-generation-on-aws-f2) · private FPGA image |
| AWS F2 | S-AWIC, signed updates and periodic reauthorization (reset-guarded, seeded sampling at temperature 1) | Protected K/V | 75 | 10.79 | 0.144 | [Board measured](evidence/simplestories-guarded-seeded-sawic-f2/README.md) · private FPGA image |

<!-- COMMON-FPGA-SPEED:END -->

The **reset-guarded greedy design** on Tang Mega matched all 256 reference outputs.
Both trials started from CLEAR and prompt token 378, then generated 128 tokens each.
[Run image `0e9a1772`](demos/simplestories-v2-5m/prebuilt/kv-protected-reset-guarded/README.md) · [Reset guard and board evidence](evidence/simplestories-tang-reset-guard/README.md#cached-generation)

**Which STEP owns a reply?** In the guarded RTL model, a successful STEP
replays the outstanding tape positions in order and appends the hardware
winner once. With 10,855 further qualified clocks, the serial reply carries
that same token. [The proof and replay](evidence/simplestories-g50-history/README.md)
explain the reset and clock assumptions. Whether the winner is numerically
correct for the model remains open.

**What if CLEAR arrives during a read?** In an RTL model of the guarded
design with both clocks advancing together, ACL2 proves that a qualifying
outstanding K/V read retires without making the stale word
available to attention. A second theorem derives the starting state from a
qualifying history after reset. A third proof follows one serial command
sequence from reset through cancellation over **2,622,011 clocks**.
[Theorems and replay](evidence/simplestories-g50-clear/README.md) ·
[Assumptions and open obligations](demos/simplestories-v2-5m/FORMAL-STATUS.md#guarded-four-bank-clear)

A [preliminary multiplier inventory](evidence/simplestories-g50-multiplier-inventory/README.md)
counts 102 mapped instances in this build. Of these, 75 have a constant
wired to at least one multiplicand port and 27 have signals on both.
Some share operands. The counts alone give no bound on training throughput
or resistance to physical changes.

The [protected seeded benchmark](evidence/simplestories-tang-protected-seeded-board/README.md#128-output-benchmark) uses image `490a5852`. Both 128-output trials matched the scalar reference. The unverified external-K/V seeded row uses image `d271626a` and its own paired benchmark.

The greedy F2 image matched 1,026 reference tokens across two passes of six prompts. Its cached rate uses UTC reply timestamps from the two 128-output trials. The reset-guarded seeded image matched all 128 reference tokens on both repetitions. Its rate uses monotonic timestamps at each checked reply. [Greedy board capture](evidence/simplestories-combined-sawic-f2/README.md#cached-generation-on-aws-f2) · [Seeded board capture](evidence/simplestories-guarded-seeded-sawic-f2/README.md)

[Back to designs and evidence](#designs-and-evidence)

<a id="tlm26-top-2-of-8-moe-on-tang-mega-138k"></a>

<!-- COMMON-FPGA-SPEED:START -->

## 3. TLM26 (top-2-of-8 MoE) on Tang Mega 138K

| Configuration | K/V cache | Inference core (MHz) | Cached tokens/s | Cached tokens/s/MHz | Release or evidence |
| --- | --- | ---: | ---: | ---: | --- |
| F-AWIC, overlapped schedule | On-chip scratch RAM | 50 | 9.08 | 0.182 | [Runnable release](demos/tlm26-moe/prebuilt/overlap-r2-50mhz/README.md) |
| F-AWIC, protected K/V | Authenticated in external DDR (all five layers) | 50 | 10.71 | 0.214 | [Runnable release](demos/tlm26-moe/prebuilt/five-external-kv-zero-hold-50mhz/README.md) · [Held control](demos/tlm26-moe/prebuilt/five-external-kv-zero-hold-50mhz/README.md#older-held-control) |

<!-- COMMON-FPGA-SPEED:END -->

The [50 MHz overlapped schedule](demos/tlm26-moe/variants/overlap-r2-50mhz/README.md) fetches the next operands while the current product accumulates. The [TLM26 guide](demos/tlm26-moe/README.md) covers the earlier same-clock comparison, reproduction and timing limits.

Both TLM26 rows use validated generation-loop replies. The five-layer release omits the diagnostic first-weight-return hold. Its [matched held control and complete-frame results](demos/tlm26-moe/prebuilt/five-external-kv-zero-hold-50mhz/README.md#older-held-control) are recorded separately.

[Back to designs and evidence](#designs-and-evidence)

<a id="qwen3-17b-on-aws-f2"></a>

<!-- COMMON-FPGA-SPEED:START -->

## 4. Qwen3-1.7B on AWS F2

| Configuration | K/V cache | Inference core (MHz) | Cached tokens/s | Cached tokens/s/MHz | Release |
| --- | --- | ---: | ---: | ---: | --- |
| F-AWIC | Unverified external K/V | 100 | 9.01 | 0.0901 | [Runnable release](demos/qwen3-1.7b/INSTALL.md) · public AWS FPGA image |
| F-AWIC, protected K/V | Authenticated external K/V | 100 | 7.19 | 0.0719 | [Board measured](demos/qwen3-1.7b/evidence/protected-common-speed-2026-11-25/capture.json) · private AWS FPGA image |

<!-- COMMON-FPGA-SPEED:END -->

A separate [full-model simulation](demos/qwen3-1.7b/variants/protected-kv-simulation/README.md)
checks authenticated retained K/V and the operands used by the model.

[Back to designs and evidence](#designs-and-evidence)

<a id="qwen3-8b-on-multi-die-encrypted-cards"></a>
<a id="qwen3-8b-on-four-dies-with-high-bandwidth-memory"></a>
<a id="multi-die-performance"></a>

## 5. Qwen3-8B on four dies with high-bandwidth memory

We measured clocks per generated token in RTL simulation. The tokens/s column shows what those counts would imply at 1 GHz. We have not established an operating clock for this card.

**Four dies share the work of generating one token.** In RTL simulation they ran all 36 layers
of Qwen3-8B with signed eight-bit projection weights. Prompt token 9707 produced 11, then the card used
11 to generate 358. Each die can send finished rows while computing the next ones.
Its peers wait for the package to verify agreement before using those results.

<a href="research/reusable-die/hbm-qwen-w4/protected/card.svg#gh-light-mode-only"><img src="research/reusable-die/hbm-qwen-w4/protected/card.svg#gh-light-mode-only" alt="Four Qwen3-8B dies split each layer and the vocabulary. Each has 128 projection lanes, 128 modeled memory channels and two key/value heads. The package compares authenticated rows and releases one unanimous prediction." width="1180"></a>
<a href="research/reusable-die/hbm-qwen-w4/protected/card-dark.svg#gh-dark-mode-only"><img src="research/reusable-die/hbm-qwen-w4/protected/card-dark.svg#gh-dark-mode-only" alt="Four Qwen3-8B dies split each layer and the vocabulary. Each has 128 projection lanes, 128 modeled memory channels and two key/value heads. The package compares authenticated rows and releases one unanimous prediction." width="1180"></a>

### Single-stream decode speed

| Workload | Simulated core clocks | Tokens/s/MHz | Tokens/s at a hypothetical 1 GHz | Release or evidence |
| --- | ---: | ---: | ---: | --- |
| First prediction from a one-token prompt | 515,914 | 1.93831 | **1,938.31** | [First step](research/reusable-die/hbm-qwen-w4/protected/evidence/short.json) |
| Next prediction using the first output | 515,790 | 1.93877 | **1,938.77** | [Dependent step](research/reusable-die/hbm-qwen-w4/protected/evidence/short.json) |
| One step with 4,095 seeded history positions | 722,240 | 1.38458 | **1,384.58** | [Full context](research/reusable-die/hbm-qwen-w4/protected/evidence/long.json) |

Each STEP runs from command acceptance to a visible prediction. Including the initial APPEND,
time to first token for a one-token prompt projects to **0.516 ms** on a ready card at 1 GHz.
The last row restores synthetic history. It excludes the time to process a 4,096-token prompt.

**The card has no measured hardware clock.** The [memory model](research/reusable-die/hbm-qwen-w4/protected/sim/q533_hbm.hpp)
supplies HBM timing and about 386 MB of resident weights per die. Some
[routed arithmetic blocks](research/reusable-die/hbm-qwen-w4/card/vector/timing/README.md) missed 1 GHz.
Physical memory interfaces, the secure store and full layout still need implementation and qualification.

### What protects a prediction

Each die checks weight and embedding pages against fixed digests and checks retrieved
attention history against its own commitments. The package compares the contents of authenticated
messages across dies. A key ladder derives session keys from provisioned secrets.
The simulator supplies public test values at the secure-store boundary.

All four dies matched the reference after every layer. **All 151,936 vocabulary scores matched
bit for bit** at each position. The card withheld output in the [fault and reset tests](research/reusable-die/hbm-qwen-w4/protected/CONTROLS.md).
An inference-only theorem for this card remains open.

**Renewable grants.** The [renewable card build](research/reusable-die/hbm-qwen-w4/renewal/README.md)
can authenticate a longer deadline during inference without losing the session or
its attention history. In [eight trained predictions with four renewals](research/reusable-die/hbm-qwen-w4/renewal/eight/README.md),
all eight token IDs, all 1,215,488 vocabulary scores and the STEP timings
matched uninterrupted generation. This extends the [single-renewal test](research/reusable-die/hbm-qwen-w4/renewal/trained/README.md).
In [three trained cutoff tests](research/reusable-die/hbm-qwen-w4/renewal/cutoff/README.md),
withholding the third renewal stopped the sixth reply. A revoke on the renewal
verdict edge also stopped it. During a stall, revocation blocked transfer of
an already visible reply. A [controller proof](research/reusable-die/hbm-qwen-w4/renewal/formal/README.md)
covers arbitrary stall and renewal timing. The [issuer prototype](research/reusable-die/hbm-qwen-w4/renewal/live-issuer/README.md)
uses simulated device reports. The table above describes the original
[nonrenewable sessions](research/reusable-die/hbm-qwen-w4/protected/session/README.md).

> The published four-die Qwen3-8B experiment checks renewable grants in the package. That design has been superseded for future W4 development. The planned design moves admission and renewal checks into each die and uses the package only to carry messages. The issuer tests, controller proof and interruption simulations here cover the published design. They do not establish those properties for the planned design.

[Card guide](research/reusable-die/hbm-qwen-w4/protected/README.md) · [Performance and latency](research/reusable-die/hbm-qwen-w4/protected/RESULTS.md) · [Check the records without weights](research/reusable-die/hbm-qwen-w4/protected/REPRODUCE.md#check-the-release-without-weights) · [Rebuild and simulate](research/reusable-die/hbm-qwen-w4/protected/REPRODUCE.md)

[Back to designs and evidence](#designs-and-evidence)

### Qwen3-32B on four encrypted cards

One [Qwen3-32B RTL simulation](research/qwen3-32b-cards/README.md#token-rate)
ran all 64 layers with real weights across four cards of eight dies each.
The cards passed live activations over encrypted links. Card 0 published
**token 25** once, matching the dense reference, after all eight return
lanes authenticated the decision.

The [recorded interval](research/qwen3-32b-cards/evidence/token-rate/README.md)
from STEP to publication was **45,727,903 management clocks** for one request
at position 0. That corresponds to 0.0218685 tokens/s/MHz. The four-tape
figure of **0.08529 tokens/s/MHz is an estimate** from separate stage runs.
The simulation used demonstration keys and separate signed permissions.
Sustained throughput and hardware performance remain unmeasured.

<a id="ergo-on-an-eight-die-encrypted-inference-card"></a>

## 6. Ergo on an eight-die encrypted inference card

[Amazon Ergo](https://huggingface.co/Amazon-FMR/Ergo#model-details) uses 55 billion of its 1.1 trillion parameters for each token. Each mixture-of-experts layer selects eight of 256 routed experts and also uses one shared expert. The eight dies split the output rows of each matrix multiplication, so all eight contribute to each selected expert. The proposed memory system has four 24 GB HBM3E stacks per die, or 768 GB across the card.

<a href="research/reusable-die/ergo-card/ergo-card.svg#gh-light-mode-only"><img src="research/reusable-die/ergo-card/ergo-card.svg#gh-light-mode-only" alt="Eight Ergo dies share an encrypted ring. Each die has four planned 24 GB HBM3E stacks, for 768 GB across the card." width="1180"></a>
<a href="research/reusable-die/ergo-card/ergo-card-dark.svg#gh-dark-mode-only"><img src="research/reusable-die/ergo-card/ergo-card-dark.svg#gh-dark-mode-only" alt="Eight Ergo dies share an encrypted ring. Each die has four planned 24 GB HBM3E stacks, for 768 GB across the card." width="1180"></a>

### Estimated single-stream decode speed

| Configuration | Clocks per token at position 0 | Estimated tokens/s/MHz | Estimated tokens/s at 565 MHz | Release or evidence |
| --- | ---: | ---: | ---: | --- |
| 16-bit non-expert weights, original memory model | 2,186,754 (RTL simulation) | 0.4573 | 258.4 | [Full-depth token and word counts](research/reusable-die/moe-die-ergo-r3/evidence/bf16-word-counts.md) |
| 8-bit non-expert weights | 1,942,970 (derived) | 0.5147 | 290.8 | [Datapath simulation and handshake adjustment](research/reusable-die/moe-die-ergo-r3/README.md#simulation-and-speed) |

The 16-bit run exercised one complete RTL die with seven reference peers across 64 layers. It reused layer 1’s weights for layers 2–63. The token and all 242,207 received link words matched the numerical reference. The 8-bit estimate adjusts a datapath simulation by one clock per layer for handshaking. Tokens/s/MHz equals one million divided by the clocks per token. The 565 MHz clock assumes pre-layout cell delays. Physical card throughput remains unmeasured.

**How much does memory timing matter?** With the same 16-bit die RTL and workload, modeling HBM commands, queues and refresh lowers the projection to **237.58 tokens/s** under nominal assumptions and **192.38 tokens/s** under conservative assumptions. Both fall short of 250 tokens/s at 565 MHz before adding transport and commit delays. The [timing study](research/reusable-die/ergo-card/timing/README.md) includes the counters, a checker and a separate estimate of communication costs.

The [card guide](research/reusable-die/ergo-card/README.md) describes the eight instantiated dies and the card tests. The [die guide](research/reusable-die/moe-die-ergo-r3/README.md) gives the counters, timing assumptions and coverage of the controls.

[Back to designs and evidence](#designs-and-evidence)

## Model guides

“Runnable release” means the image, model, app and installation instructions
are available. The runnable dense-model releases supply ready-to-load FPGA images.
Each guide states the functional checks and timing, security and proof limits.
Availability does not guarantee every workload or independently attest a
loaded device. No Tang version has complete vendor-DDR timing or
physical-security certification.

- [stories260K / Tang Mega guide](evidence/stories260k-fit14/README.md) covers the
  fixed-weight FPGA pilot, board results, the power-up theorem and the public ACL2 checks.
- **[SimpleStories-V2-5M / Tang Mega guide](demos/simplestories-v2-5m/README.md):** hardware
  configurations, board selection, browser and token-client workflows, measured
  prompt/decode speeds, source, proofs and reproduction instructions.
- **[TLM26 MoE / Tang Mega guide](demos/tlm26-moe/README.md):** the pretrained
  top-2-of-8 model, Tang build and provisioning, board validation, expert-routing
  simulation and outstanding whole-image timing checks.
- **[Qwen3-1.7B / AWS F2 guide](demos/qwen3-1.7b/README.md):** the billion-parameter
  hardware result, measured prompt/decode speeds, frozen-model boundary,
  installation, browser app, hardware sources and numerical reference.
- **[Qwen3-8B / four-die encrypted card](research/reusable-die/hbm-qwen-w4/protected/README.md)** covers the complete
  decoder RTL, the HBM model, the token interface, fault tests and benchmark replay.
- **[Amazon Ergo / eight-die encrypted inference card](research/reusable-die/ergo-card/README.md)** (design release)
  covers the eight-die RTL, encrypted ring and planned HBM. The [die guide](research/reusable-die/moe-die-ergo-r3/README.md)
  gives the decode estimates, simulation evidence and replay instructions.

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

The F-AWIC designs check externally stored weights before use. The FPGA designs
check data against fixed digests. The four-die Qwen3-8B card verifies each page
against a fixed digest as well as a per-die authentication key. Its [trust assumptions](research/reusable-die/hbm-qwen-w4/protected/CONTROLS.md)
include correct installation of the approved digest banks and device keys.

Internal multiplication is not an exposed general-purpose service. Attention
uses internally produced queries and probabilities, and sends its results to
later model operations. Fixed hardware, not host software, manages the
intermediate memory layout. This avoids exposing a direct matrix-multiplication
interface; it does not establish that every physical or indirect attack is
impossible.

The practical standard concerns **low residual training capacity even against
an adversary with physical possession**. Demonstrating the restricted
architecture is not the same as certifying that standard. External memory,
test/debug/scan paths and any future inter-chip links require their own
assessment. The Qwen FPGA experiments also have AWS management and diagnostic
facilities outside the token interface. Our inference-only assessment excludes the cloud platform.

The [SimpleStories training-capacity analysis](demos/simplestories-v2-5m/TRAINING-CAPACITY.md#kv-protected-greedy-design) examines how much useful training computation someone could obtain through tokens, external memory or access to internal arithmetic. The [detailed inference-only assessment](demos/simplestories-v2-5m/INFERENCE-ONLY.md) explains these
distinctions using the Tang Mega designs. Its [formal-verification report](demos/simplestories-v2-5m/FORMAL-STATUS.md)
covers source-bound control, authentication, state-ownership and numerical
results for its named configurations. [Qwen3-1.7B has separate component
results](demos/qwen3-1.7b/FORMAL-STATUS.md), whose complete development solver
bundle is not supplied.
Work to extend the [existing SimpleStories ACL2 proofs](demos/simplestories-v2-5m/FORMAL-STATUS.md#acl2-results) to a whole-machine theorem is in progress.
Whole-machine refinement remains open for the Qwen designs discussed here.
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
On an S-AWIC, authorities can also withdraw approval for old weights and authorize a signed
replacement, supporting patches and fine-tunes within the fixed architecture.

The deployment host installs the replacement. The chip verifies its signatures
and weights, then obtains permission for that exact model. Withholding renewal
stops inference with the old weights by the current approval deadline.

Remote revocation requires a fresh challenge for each authorization. The
demonstration's [nonce freshness boundary](demos/simplestories-v2-5m/variants/home-authorization/HARDWARE.md#nonce-freshness)
explains its volatile repeat check and the outstanding physical entropy assumption.

<a href="docs/figures/s-awic-home-authorization.svg#gh-light-mode-only"><img src="docs/figures/s-awic-home-authorization.svg#gh-light-mode-only" alt="Optional S-AWIC feature: home base authorizes the exact model and fresh chip nonce; the deployment host relays messages, and current permission enables fixed inference circuitry." width="800"></a>
<a href="docs/figures/s-awic-home-authorization-dark.svg#gh-dark-mode-only"><img src="docs/figures/s-awic-home-authorization-dark.svg#gh-dark-mode-only" alt="Optional S-AWIC feature: home base authorizes the exact model and fresh chip nonce; the deployment host relays messages, and current permission enables fixed inference circuitry." width="800"></a>

The [SimpleStories periodic-reauthorization demonstration](demos/simplestories-v2-5m/variants/home-authorization/README.md)
implements these separate admission and permission checks. Replacement starts a
fresh session through the documented host installation workflow; the chip does
not install remote updates itself.

The [physical replacement record](demos/simplestories-v2-5m/variants/home-authorization/VALIDATION.md#physical-model-replacement)
checks revocation, a signed synthetic replacement and withdrawn-model rejection
for its identified image. The complete replacement test for the selected
repaired controller remains open; its completed approval, renewal and
revocation tests are recorded separately.

## Run a demonstration

For the Tang Mega, follow [its installation guide](demos/simplestories-v2-5m/README.md#run-the-web-demonstration).
The prebuilt configurations, model, tokenizer and browser app are included;
running them requires neither hardware compilation nor a paid FPGA design
license. Installing the model erases flash, so preserve the factory backup
first. The tested host workflow uses Apple Silicon macOS.

To run Qwen3-1.7B on AWS F2, follow the [installation guide](demos/qwen3-1.7b/INSTALL.md).
Load the publicly available tested FPGA image, reconstruct the fixed model
from the pinned upstream checkpoint, and build the included host client.
The prebuilt image runs without FPGA compilation. You provide your own AWS account
and rental. The browser app can run on your Mac and connect to the F2 host
over SSH. Hardware sources, build instructions and numerical-reference tools
are also included.

The [SimpleStories S-AWIC board trial on F2](evidence/simplestories-combined-sawic-f2/README.md) exercised signed admission, renewal and inference on the card. The [11-case simulation](demos/simplestories-v2-5m/variants/combined-security-simulation/README.md) checks model replacement, replay and expiry with modeled private services.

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
**GPT 5.6 Sol, GPT 6 Astra, GPT 6.1 Sol, GPT 6.2 Astra, Claude Opus 5.5, Claude Fable 5.1,
and Claude Fable 5.2** developed the model datapaths, controllers, integration, verification and
host tools, and documentation under the project owner's direction.

Hardware is primarily SystemVerilog/Verilog; numerical references and tests
use Python and C++; host software uses Python and C++; implementation flows
use Tcl and constraints. This attribution excludes the FPGA silicon, boards,
vendor IP and tools, pretrained models, and third-party libraries. It is an
engineering experiment with human oversight, not a controlled comparison of
AI and human engineering ability.
The custom implementation builds on established algorithms and hardware
techniques; [design references and prior work](docs/REFERENCES.md) distinguish
those antecedents from directly reused components.

## Technical documentation and licenses

Start with the guide for [SimpleStories on Tang Mega](demos/simplestories-v2-5m/README.md), [TLM26 MoE on Tang Mega](demos/tlm26-moe/README.md), [Qwen3-1.7B on AWS F2](demos/qwen3-1.7b/README.md), [Qwen3-8B on four dies with HBM](research/reusable-die/hbm-qwen-w4/protected/README.md), or [Ergo on an eight-die encrypted inference card](research/reusable-die/ergo-card/README.md). Each guide links to its implementation and evidence.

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
In an FPGA test, the mapped circuit runs on a physical board. For multi-die designs, the table identifies which tests exercised a die and which exercised a full card.

| Model | Run and install | Hardware | Evidence and reproduction |
| --- | --- | --- | --- |
| stories260K / Tang Mega | [Board-tested pilot guide](evidence/stories260k-fit14/README.md) | [Fit and timing report](evidence/stories260k-fit14/board-timing.json) | [Board validation](evidence/stories260k-fit14/README.md#what-the-physical-board-did), [formal scope](evidence/stories260k-fit14/README.md#what-was-proved), [public checks](evidence/stories260k-fit14/README.md#checks-you-can-run) |
| stories260K temperature 1 / Tang Mega | [Source RTL proof](evidence/stories260k-fit03-rtl/README.md), [netlist proof](evidence/stories260k-fit03/README.md) | [Fit and timing report](evidence/stories260k-fit03/board/qualified.json) | [UART capture](evidence/stories260k-fit03/board/wire.json), [formal scope](evidence/stories260k-fit03/README.md#what-acl2-proved), [public replay](evidence/stories260k-fit03/README.md#check-the-acl2-proof) |
| SimpleStories-V2-5M / Tang Mega | [Guide](demos/simplestories-v2-5m/README.md), [installation](demos/simplestories-v2-5m/PROGRAMMING.md) | [Hardware](demos/simplestories-v2-5m/HARDWARE.md) | [Validation](demos/simplestories-v2-5m/VALIDATION.md), [formal scope](demos/simplestories-v2-5m/FORMAL-STATUS.md), [reproduction](demos/simplestories-v2-5m/REPRODUCE.md) |
| Qwen3-1.7B / AWS F2 | [Guide](demos/qwen3-1.7b/README.md), [installation](demos/qwen3-1.7b/INSTALL.md) | [Hardware](demos/qwen3-1.7b/HARDWARE.md) | [Validation](demos/qwen3-1.7b/VALIDATION.md), [formal scope](demos/qwen3-1.7b/FORMAL-STATUS.md), [reproduction](demos/qwen3-1.7b/REPRODUCE.md) |
| TLM26 MoE / Tang Mega | [Guide](demos/tlm26-moe/README.md), [installation](demos/tlm26-moe/prebuilt/overlap-r2-50mhz/README.md) | [Hardware and timing](demos/tlm26-moe/README.md#tang-build-and-provisioning) | [Validation](demos/tlm26-moe/VALIDATION.md), [formal scope](demos/tlm26-moe/FORMAL-STATUS.md), [reproduction](demos/tlm26-moe/REPRODUCE.md) |
| Qwen3-8B / four-die card (RTL simulation) | [Rebuild and replay](research/reusable-die/hbm-qwen-w4/protected/REPRODUCE.md) | [Card RTL](research/reusable-die/hbm-qwen-w4/protected/rtl/q533_card.sv) · [Die RTL](research/reusable-die/hbm-qwen-w4/protected/rtl/q533_die.sv) | [Two dependent tokens and a seeded full-context step](research/reusable-die/hbm-qwen-w4/protected/RESULTS.md) · [Fault checks](research/reusable-die/hbm-qwen-w4/protected/CONTROLS.md) |
| Amazon Ergo / eight-die card (RTL simulation) | [Replay the die and card simulations](research/reusable-die/moe-die-ergo-r3/REPLAY.md) | [Card RTL](research/reusable-die/ergo-card/rtl/ergo_card.sv), [die architecture](research/reusable-die/moe-die-ergo-r3/DESIGN.md) | [Eight-die simulation results](research/reusable-die/ergo-card/README.md#what-has-been-exercised), [64-layer single-die results](research/reusable-die/moe-die-ergo-r3/README.md#simulation-and-speed) |

The linked validation reports identify the circuit and workload behind each measurement. Where available, the formal-status pages list the supplied proofs, their assumptions and open obligations.

The [SimpleStories K/V record proof](evidence/simplestories-kv-record/README.md) states the 18-write
typed-endpoint theorem for the checked baseline and gives one command to
reconstruct its RTL inputs and regenerate its proof sources.

The [protected SimpleStories prompt-378 replay](evidence/simplestories-protected-prompt378-uart/README.md) compares four generated positions and two repeated after CLEAR against an independent fixed-point reference. It includes the sampled digital UART replies from the four-bank simulation.

The [SimpleStories shared-cipher simulation](evidence/simplestories-combined-shared-kv/README.md) replays eight signed-command cases with one AES-SIV engine serving two model domains. The recorded results cover signed model replacement, cross-model K/V rejection and CLEAR recovery.

The [SimpleStories first-value witnesses](evidence/simplestories-first-v-witnesses/README.md) check the first typed V record for four ordinary STEP executions of the held-input behavioral probe. The separate [numerical range theorem](evidence/simplestories-first-v-profile/README.md) covers the reference prerequisites for all 4,019 legal token IDs. The general RTL value equation remains open.

[Design references and prior work](docs/REFERENCES.md) credit the algorithms, arithmetic library and hardware antecedents.

Project-owned code, documentation and the photograph are Apache-2.0; the
packaged SimpleStories model assets use the upstream MIT declaration.
See [LICENSE](LICENSE), [NOTICE](NOTICE), [LICENSING.md](LICENSING.md) and
[third-party notices](THIRD-PARTY-NOTICES.md). Qwen's upstream model is Apache-2.0;
its [dependency notices](demos/qwen3-1.7b/NOTICES.md) distinguish project-owned
code from AWS, FPGA-vendor and other third-party components. The
[8B dependency notices](demos/qwen3-8b/NOTICES.md) identify its corresponding
sources. The [TLM26 notices](demos/tlm26-moe/NOTICES.md) identify its upstream MIT declaration, board dependencies and SHA-256 source. The project license
does not replace those components' terms.
