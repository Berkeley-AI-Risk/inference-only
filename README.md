# Inference-only hardware demonstrations and research

Could a chip run approved language models while sharply limiting the computation
that someone in physical possession of it could repurpose for training? We
investigate two chip architectures proposed in [Section 4.3 of
*The Feasibility of a Hardwired Pause of Frontier AI Training*](https://hardwired-pause.ai/paper).

- **Authenticated-Weight Inference-Only Chips (AWICs)** fix the model architecture and inference circuitry in hardware and authenticate weights loaded from memory under a hardware-enforced approval policy.
- **Hardwired-Weight Inference-Only Chips (HWICs)** encode both the model architecture and its weights directly in the circuit.

Within the AWIC family, **Fixed-Commitment AWICs (F-AWICs)** accept weights
matching a model commitment fixed in hardware. **Signed-Update AWICs (S-AWICs)**
permit new model commitments authorized by signatures from designated
signing authorities.

The single-FPGA AWIC demonstrations run three pretrained models.
SimpleStories-V2-5M and the TLM26 mixture-of-experts model run on a Sipeed
Tang Mega 138K board. SimpleStories-V2-5M and Qwen3-1.7B run on Amazon EC2 F2 FPGA
instances. The host supplies tokens and requests the next one. The circuit
chooses tensor addresses, schedules the arithmetic and checks weights fetched
from external memory. The [preliminary HWIC research](#experimental-hwic-research)
implements SimpleStories with fixed weights in RTL. A separate Tang Mega pilot runs
stories260K with its weights fixed in on-chip ROM. For the greedy design
(fit14), ACL2 establishes inference-only theorems for both the source RTL
and the synthesized netlist. Lean 4 also establishes the fitted-netlist
guarantee on the checked circuit equations exported from ACL2.
ACL2 also establishes inference-only theorems for both the source RTL and the
synthesized netlist of the temperature-one design (fit03).
[Greedy proofs](#formal-verification-of-the-inference-only-design) ·
[Temperature-one proofs](#formal-verification-with-temperature-one-sampling)

Beyond single FPGAs, we are designing **encrypted multi-die cards** that split Qwen3-8B across
identical dies: eight dies with eight memory banks each, or sixteen dies with four banks each.
The dies encrypt weight pages in external memory, data sent between dies, and attention-cache
records stored off-die. In simulation, both cards produced the same two successive tokens as the
reference. One eight-bank die and one four-bank die each passed functional tests across two AWS F2
FPGAs. Each die read a trained embedding row sealed under the published demonstration key and
rejected a damaged copy. Anyone can load these FPGA images on AWS and rerun the tests.
[Card guide](research/qwen3-8b-cards/README.md) · [Details below](#qwen3-8b-on-multi-die-encrypted-cards)

A separate [four-die Qwen3-8B prototype](#qwen3-8b-on-four-dies-with-high-bandwidth-memory)
tests how much faster the same arithmetic can run with high-bandwidth memory (HBM).
At 4,096 attention positions, the optimized design took **32.9% fewer core clocks** for four
consecutive layers in simulation. It matched the numerical reference bit for bit.

We are extending the die design to Qwen3-32B, split by layers over four cards. In simulation with the real
Qwen3-32B weights, the first card matched the reference after each of its first 15 layers on all eight dies,
and one 32B die passed functional tests across two AWS F2 FPGAs using test seeds rather than weights; the
token rate has not been measured yet. [Qwen3-32B status](research/qwen3-32b-cards/README.md)

We also designed an eight-die card for **Amazon Ergo**, a mixture-of-experts model with
**1.1 trillion parameters in total and 55 billion active per token**. The eight dies work together
to generate one user's next token. [Amazon’s model card](https://huggingface.co/Amazon-FMR/Ergo#model-details) ·
[Ergo card design and simulation results](#ergo-on-an-eight-die-encrypted-inference-card)

The [FPGA measurements](#the-demonstrated-designs-and-measurements) give
host-observed generation rates. The [architecture and evidence map](docs/ARCHITECTURE.md)
connects each implementation to its source, tests and proof obligations.
For new work on the four-bank greedy SimpleStories F-AWIC, use the
**reset-guarded design**. The 25 MHz Tang Mega image matched all 256 outputs
in the common speed benchmark. Its source, bitstream and UART frames are
available. [Run the guarded image](demos/simplestories-v2-5m/prebuilt/kv-protected-reset-guarded/README.md) · [Reset guard and board evidence](evidence/simplestories-tang-reset-guard/README.md)
The [SimpleStories residual training analysis](demos/simplestories-v2-5m/TRAINING-CAPACITY.md#kv-protected-greedy-design)
focuses on the original board-tested F-AWIC that authenticates its model weights and
its external cache of attention keys and values (K/V). It asks what useful
training computation someone could obtain through ordinary tokens, access to
external memory, or access to internal arithmetic. The physical-owner bound
remains open.

<a href="docs/figures/ic-taxonomy.svg?v=179d8d2b038c#gh-light-mode-only"><img src="docs/figures/ic-taxonomy.svg?v=179d8d2b038c#gh-light-mode-only" alt="AI chips branch to inference-only chips on the left and training-capable chips on the right. Inference-only chips include AWICs, HWICs, and other possible designs. AWICs branch to F-AWICs and S-AWICs." width="680"></a>
<a href="docs/figures/ic-taxonomy-dark.svg?v=0177e969c59c#gh-dark-mode-only"><img src="docs/figures/ic-taxonomy-dark.svg?v=0177e969c59c#gh-dark-mode-only" alt="AI chips branch to inference-only chips on the left and training-capable chips on the right. Inference-only chips include AWICs, HWICs, and other possible designs. AWICs branch to F-AWICs and S-AWICs." width="680"></a>

*The branches describe what the hardware is designed to support. How much
computation an inference-only design can still contribute to training is a
separate question measured by its [residual training factor](demos/simplestories-v2-5m/TRAINING-CAPACITY.md#kv-protected-greedy-design).*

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

## The demonstrated designs and measurements

Protected K/V means the chip verifies external cached keys and values before attention uses them.

In the benchmark tables, cached tokens/s measures single-stream generation
between token replies on the local control host. “Inference core” is the
configured decoder clock of the benchmarked FPGA image. Cached tokens/s/MHz divides the unrounded board rate by that
core clock in MHz. [Benchmark protocol](docs/benchmarks/FPGA-SPEED-BENCHMARK.md) · [Full results](benchmarks/fpga-speed/results.json)

### stories260K on Tang Mega 138K

The stories260K RTL implements a **hardwired-weight inference-only chip (HWIC)**.
On the Tang Mega FPGA, all 260,032 trained weights reside in on-chip read-only
memory. The host can append a token, request the next token or clear the sequence.
The temperature-one variant also accepts a public 128-bit seed on an empty tape.

#### Measured generation speed

| Platform | Configuration | K/V cache | Inference core (MHz) | Cached tokens/s | Cached tokens/s/MHz | Release or evidence |
| --- | --- | --- | ---: | ---: | ---: | --- |
| Tang Mega 138K | HWIC, greedy | On-chip block RAM | 26.923 | 6.77 | 0.251 | [Board measurement](evidence/stories260k-fit14/README.md#common-fpga-speed-benchmark) · [Benchmark capture](evidence/stories260k-fit14/board-common-speed.json) |
| Tang Mega 138K | HWIC, seeded sampling (temperature 1) | On-chip block RAM | 26.923 | 6.77 | 0.251 | [Board measurement](evidence/stories260k-fit03/README.md#common-fpga-speed-benchmark) · [Benchmark capture](evidence/stories260k-fit03/board/COMMON-SPEED.json) |

Both greedy one-token trials returned all 128 expected outputs. The host timed the
validated token replies and pooled the 254 cached outputs across both trials.
The first STEP took 118.89 ms and 118.98 ms. Additional board tests covered the
128-token input limit. [Board tests and timing](evidence/stories260k-fit14/README.md#what-the-physical-board-did)

#### Formal verification of the inference-only design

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

#### Formal verification with temperature-one sampling

ACL2 proves two inference-only theorems for the temperature-one
stories260K design. Both compare the implementation to the same seeded
sampling specification.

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
18 sampled tokens. The paired 128-token speed benchmark above was run
on the greedy build. [Exact fit03 netlist](evidence/stories260k-fit03/netlist/stories260k.vg)

<a id="simplestories-v2-5m-on-tang-mega-138k"></a>
<a id="simplestories-v2-5m-on-aws-f2"></a>

<!-- COMMON-FPGA-SPEED:START -->

### SimpleStories-V2-5M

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

The protected greedy row uses reset-guarded image `0e9a1772`. Two trials
started from CLEAR and prompt token 378, then generated 128 tokens each.
[Guarded benchmark](evidence/simplestories-tang-reset-guard/README.md#cached-generation) · [Original greedy image and timing](https://github.com/Berkeley-AI-Risk/inference-only/blob/5f4d209a4452fb40a78dde5d3f845dfbec15e773/demos/simplestories-v2-5m/benchmarks/fpga-speed/captures/protected-common-speed-20261026-r1/FINISHED.json)

The [protected seeded benchmark](evidence/simplestories-tang-protected-seeded-board/README.md#128-output-benchmark) uses image `490a5852`. Both 128-output trials matched the scalar reference. The unverified external-K/V seeded row uses image `d271626a` and its own paired benchmark.

The greedy F2 image matched 1,026 reference tokens across two passes of six prompts. Its cached rate uses UTC reply timestamps from the two 128-output trials. The reset-guarded seeded image matched all 128 reference tokens on both repetitions. Its rate uses monotonic timestamps at each checked reply. [Greedy board capture](evidence/simplestories-combined-sawic-f2/README.md#cached-generation-on-aws-f2) · [Seeded board capture](evidence/simplestories-guarded-seeded-sawic-f2/README.md)

<!-- COMMON-FPGA-SPEED:START -->

### TLM26 (top-2-of-8 MoE) on Tang Mega 138K

| Configuration | K/V cache | Inference core (MHz) | Cached tokens/s | Cached tokens/s/MHz | Release or evidence |
| --- | --- | ---: | ---: | ---: | --- |
| F-AWIC, overlapped schedule | On-chip scratch RAM | 50 | 9.08 | 0.182 | [Runnable release](demos/tlm26-moe/prebuilt/overlap-r2-50mhz/README.md) |
| F-AWIC, protected K/V | Authenticated in external DDR (all five layers) | 50 | 10.71 | 0.214 | [Runnable release](demos/tlm26-moe/prebuilt/five-external-kv-zero-hold-50mhz/README.md) · [Held control](demos/tlm26-moe/prebuilt/five-external-kv-zero-hold-50mhz/README.md#older-held-control) |

<!-- COMMON-FPGA-SPEED:END -->

The [50 MHz overlapped schedule](demos/tlm26-moe/variants/overlap-r2-50mhz/README.md) fetches the next operands while the current product accumulates. The [TLM26 guide](demos/tlm26-moe/README.md) covers the earlier same-clock comparison, reproduction and timing limits.

Both TLM26 rows use validated generation-loop replies. The five-layer release omits the diagnostic first-weight-return hold. Its [matched held control and complete-frame results](demos/tlm26-moe/prebuilt/five-external-kv-zero-hold-50mhz/README.md#older-held-control) are recorded separately.

<!-- COMMON-FPGA-SPEED:START -->

### Qwen3-1.7B on AWS F2

| Configuration | K/V cache | Inference core (MHz) | Cached tokens/s | Cached tokens/s/MHz | Release |
| --- | --- | ---: | ---: | ---: | --- |
| F-AWIC | Unverified external K/V | 100 | 9.01 | 0.0901 | [Runnable release](demos/qwen3-1.7b/INSTALL.md) · public AWS FPGA image |
| F-AWIC, protected K/V | Authenticated external K/V | 100 | 7.19 | 0.0719 | [Board measured](demos/qwen3-1.7b/evidence/protected-common-speed-2026-11-25/capture.json) · private AWS FPGA image |

<!-- COMMON-FPGA-SPEED:END -->

A separate [full-model simulation](demos/qwen3-1.7b/variants/protected-kv-simulation/README.md)
checks authenticated retained K/V and the operands used by the model.

### Qwen3-8B on multi-die encrypted cards

The [Qwen3-8B card guide](research/qwen3-8b-cards/README.md) describes two complete cards at the
register-transfer level (RTL). Both cycle-accurate designs run Qwen3-8B with signed 8-bit projection
weights and greedy token selection. To reduce the time per token, the dies read from separate
memory banks and compute different parts of each layer in parallel. Using identical dies also
gives the design a path to larger models.
The host supplies input token IDs and receives output token IDs.
Edward C. King provided helpful advice about this multi-die approach.

#### Multi-die performance

| Card configuration | First layer (simulated clocks) | Dependent token (simulated clocks) | Simulated tokens/s/MHz | Measured board tokens/s |
| --- | ---: | ---: | ---: | ---: |
| 8 dies × 8 banks per die | 785,443 | 12,482,001 | 0.0801 | Full card unbuilt |
| 16 dies × 4 banks per die | 789,347 | 12,555,371 | 0.0796 | Full card unbuilt |

The first-layer counts start at `STEP` for input token 9707. Both simulations count card management clocks.
For the dependent token, the eight-die card took its first output (token 11) as input and returned
token 358 in 12,482,001 clocks. Dividing one million by that count gives 0.0801 tokens/s/MHz for
this step. The sixteen-die card took the same step in 12,555,371 clocks (0.0796 tokens/s/MHz).
The single-FPGA tables use the configured inference-core clock.
[First-layer timing](research/qwen3-8b-cards/README.md#first-layer-timing) · [Dependent-token run and rerun](research/qwen3-8b-cards/README.md#8x8-full-card-position-1)

<a href="docs/figures/qwen3-8b-cards.svg#gh-light-mode-only"><img src="docs/figures/qwen3-8b-cards.svg#gh-light-mode-only" alt="Two proposed Qwen3-8B cards from one die source: eight dies with eight memory banks each, and sixteen dies with four banks each, joined in a ring by encrypted links. Memory holds sealed weight pages and encrypted K/V records." width="800"></a>
<a href="docs/figures/qwen3-8b-cards-dark.svg#gh-dark-mode-only"><img src="docs/figures/qwen3-8b-cards-dark.svg#gh-dark-mode-only" alt="Two proposed Qwen3-8B cards from one die source: eight dies with eight memory banks each, and sixteen dies with four banks each, joined in a ring by encrypted links. Memory holds sealed weight pages and encrypted K/V records." width="800"></a>

Both cards use the same die source with different die and bank counts. For FPGA testing, the eight-bank die
is split across two FPGAs of an AWS `f2.12xlarge`, and so is the four-bank die.
A complete eight-die card would require 16 FPGAs, and a complete sixteen-die card 32. On AWS, traffic between dies would pass through
the host, so this release has no planned full-card board throughput measurement.

**Design.** Both cards are **F-AWICs with periodic reauthorization**. The Qwen3-8B model commitment is
fixed in hardware. Each die needs a current signed grant to run that model. If any grant expires,
inference stops until permission is renewed. The multi-die S-AWIC (in development) would also allow signatures to authorize
a new model commitment.
Each die holds a share of every layer: a slice of each weight matrix, one of the eight
key/value heads and its part of the attention cache. The dies pass partial results around a ring.
Weights are sealed in memory with AES-256-GCM and are checked against roots built into the die. The
links between dies use AES-256-GCM, with keys from a link-key agreement the dies run at every bind.
The attention cache leaves the die only as authenticated, encrypted records. CLEAR, reset, loss of
permission and any detected fault wipe the die's keys and working state.
A version of the die that reads its model's dimensions from an approved model description, so one
die design can serve other dense transformer models of similar size, is in progress. In simulation, it
reproduces the card's first-layer Qwen3-8B result and matches the reference on the first layer of
Mistral-7B.

**Results so far**

- In full-card simulation, both cards produced 9707 → 11 → 358. For each step, layers 0–34
  matched the reference bit for bit on every die, the final token matched, and a second run
  reproduced the result bit for bit.
  [Eight-die results](research/qwen3-8b-cards/README.md#8x8-full-card-position-1) · [Sixteen-die results](research/qwen3-8b-cards/README.md#16x4-full-card-position-1)
- In whole-die simulations of both shapes, CLEAR, reset, permit loss and internal fault erased
  the previous session’s state. After a long reset, the test flagged one clock when the next
  session’s key derivation made a register nonzero while binding was still blocked.
  On the eight-die card, replay after CLEAR during a token, a damaged weight
  or a damaged attention record matched the reference at the end of layer 0.
  [Erasure results](research/qwen3-8b-cards/README.md#erasure-on-the-whole-die) · [Recovery checks](research/qwen3-8b-cards/README.md#card-arms-8x8-card)
- The cost of attention grows by 2,448 die clocks per token for each earlier position, measured on the
  K/V unit. Figures at long context are extrapolated from that.
- A ProVerif model of the link-key agreement holds.
- Both FPGA halves of one eight-bank die met their post-route timing constraints. On AWS F2,
  all three replays with the demonstration key matched the native reference traces byte for
  byte. With damaged weights, the die accepted zero words and released no token.
  [Two-FPGA results](research/qwen3-8b-cards/README.md#fpga-the-release-pair-z2sc)
- Both FPGA halves of one four-bank die of the sixteen-die card met their post-route timing
  constraints, and on two F2 FPGAs the die passed the same three replays byte for byte.
  [Four-bank two-FPGA results](research/qwen3-8b-cards/README.md#fpga-the-16x4-die-on-two-fpgas)
- These FPGA images have public load permission, so anyone can load them on an AWS
  `f2.12xlarge` and rerun the three replays with the published host programs. They hold no secret:
  the weights are sealed under a published demonstration key.
  [Load the images and rerun](research/qwen3-8b-cards/README.md#load-the-release-images)

**Scope.** An independent check and the senior architect recorded this release as ready. The card
guide lists every result with its evidence and the known limitations. Neither full card has been
built on hardware: the FPGA tests run one die. Physical attacks and the provisioning of real keys
are out of scope. On the FPGA, the host holds every key.

### Qwen3-8B on four dies with high-bandwidth memory

This research prototype splits every layer across four dies. Each die checks and decrypts
its share of the weights, computes a quarter of the matrix rows and handles eight of the
32 query heads. It can send finished rows to the other dies while it computes later rows.

<a href="research/reusable-die/hbm-qwen-w4/four-die.svg#gh-light-mode-only"><img src="research/reusable-die/hbm-qwen-w4/four-die.svg#gh-light-mode-only" alt="Four dies each share 128 HBM channels between weight projections and attention. The four dies exchange completed rows. Green marks simulated RTL and blue marks modeled operations." width="1180"></a>
<a href="research/reusable-die/hbm-qwen-w4/four-die-dark.svg#gh-dark-mode-only"><img src="research/reusable-die/hbm-qwen-w4/four-die-dark.svg#gh-dark-mode-only" alt="Four dies each share 128 HBM channels between weight projections and attention. The four dies exchange completed rows. Green marks simulated RTL and blue marks modeled operations." width="1180"></a>

#### Four-layer benchmark at 4,096 positions

| Four-die design | Four layers (simulated core clocks) | Projected tokens/s/MHz | Projected tokens/s at 1 GHz | Release or evidence |
| --- | ---: | ---: | ---: | --- |
| Original HBM schedule | 92,624 | 1.15445 | 1,154.45 | [Original log](research/reusable-die/hbm-qwen-w4/evidence/original.log) |
| Optimized HBM schedule | **62,147** | **1.70378** | **1,703.78** | [Optimized log](research/reusable-die/hbm-qwen-w4/evidence/prefix.log) · [All seven schedules](research/reusable-die/hbm-qwen-w4/README.md#results) |

The **47.6% projected throughput gain** compares these two four-die schedules at the same
assumed clock. The simulator runs projection and attention RTL with models of memory service,
inter-die transfers and vector operations. It uses trained W8 weights and a deterministic test
history for the first 4,095 positions. The rates extrapolate to 36 layers and include a separately
timed vocabulary projection. Final output steps are excluded. The physical clock remains unknown.

The complete cards above time a dependent token in management clocks. Their rates and this
four-layer estimate have different workloads and clock boundaries. The four-die experiment also
leaves model admission and control of the internal interfaces to the test harness.
**Inference-only enforcement by a complete four-die card remains unverified.**

[Design and scope](research/reusable-die/hbm-qwen-w4/README.md) · [Reproduce the benchmarks](research/reusable-die/hbm-qwen-w4/REPRODUCE.md) · [Check the logs without weights](research/reusable-die/hbm-qwen-w4/report.py)

### Ergo on an eight-die encrypted inference card

Ergo uses 55 billion of its 1.1 trillion parameters for each token. Each mixture-of-experts layer selects eight of 256 routed experts and also uses one shared expert. The eight dies split the output rows of each matrix multiplication, so all eight contribute to each selected expert. The proposed memory system has four 24 GB HBM3E stacks per die, or 768 GB across the card.

<a href="research/reusable-die/ergo-card/ergo-card.svg#gh-light-mode-only"><img src="research/reusable-die/ergo-card/ergo-card.svg#gh-light-mode-only" alt="Eight Ergo dies share an encrypted ring. Each die has four planned 24 GB HBM3E stacks, for 768 GB across the card." width="1180"></a>
<a href="research/reusable-die/ergo-card/ergo-card-dark.svg#gh-dark-mode-only"><img src="research/reusable-die/ergo-card/ergo-card-dark.svg#gh-dark-mode-only" alt="Eight Ergo dies share an encrypted ring. Each die has four planned 24 GB HBM3E stacks, for 768 GB across the card." width="1180"></a>

#### Estimated single-stream decode speed

| Configuration | Clocks per token at position 0 | Estimated tokens/s/MHz | Estimated tokens/s at 565 MHz | Release or evidence |
| --- | ---: | ---: | ---: | --- |
| 16-bit non-expert weights | 2,186,754 (RTL simulation) | 0.4573 | 258.4 | [Full-depth token and word counts](research/reusable-die/moe-die-ergo-r3/evidence/bf16-word-counts.md) |
| 8-bit non-expert weights | 1,942,970 (derived) | 0.5147 | 290.8 | [Earlier datapath simulation and handshake adjustment](research/reusable-die/moe-die-ergo-r3/README.md#simulation-and-speed) |

The 16-bit run exercised one complete RTL die with seven reference peers across 64 layers. It reused layer 1’s weights for layers 2–63. The token and all 242,207 received link words matched the numerical reference. The 8-bit estimate adds one clock per layer to an earlier datapath run. Tokens/s/MHz equals one million divided by the clocks per token. The 565 MHz clock assumes pre-layout cell delays. Physical card throughput remains unmeasured.

The [card guide](research/reusable-die/ergo-card/README.md) describes the eight instantiated dies and the card tests. The [die guide](research/reusable-die/moe-die-ergo-r3/README.md) gives the counters, timing assumptions and coverage of the controls.

### Model guides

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
- **[Qwen3-8B / encrypted multi-die cards](research/qwen3-8b-cards/README.md)** (design release)
  covers both card configurations, which data the dies encrypt, the simulation and FPGA results,
  and how to load the FPGA images and rerun the FPGA tests.
- **[Qwen3-8B / four-die HBM prototype](research/reusable-die/hbm-qwen-w4/README.md)** covers the faster
  projection and attention RTL, the modeled components and the four-layer benchmark.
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

The F-AWIC implementations authenticate weights read from memory against
cryptographic digests fixed in hardware. The checked on-chip copies, not unchecked later reads
from external memory, supply arithmetic. No signing secret or manufacturer
weight-update command is needed.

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
assessment. The Qwen experiments also have AWS management and diagnostic
facilities outside its token application interface; the whole cloud platform
is not claimed to be inference-only.

The [detailed inference-only assessment](demos/simplestories-v2-5m/INFERENCE-ONLY.md) explains these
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

Start with the guide for [SimpleStories on Tang Mega](demos/simplestories-v2-5m/README.md), [TLM26 MoE on Tang Mega](demos/tlm26-moe/README.md), [Qwen3-1.7B on AWS F2](demos/qwen3-1.7b/README.md), [Qwen3-8B on encrypted multi-die cards](research/qwen3-8b-cards/README.md), [Qwen3-8B on four dies with HBM](research/reusable-die/hbm-qwen-w4/README.md), or [Ergo on an eight-die encrypted inference card](research/reusable-die/ergo-card/README.md). Each guide links to its implementation and evidence.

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
| Qwen3-8B / eight- and sixteen-die cards | [Run the card simulations](research/qwen3-8b-cards/README.md#card-simulation-from-this-folder), [load the FPGA images](research/qwen3-8b-cards/README.md#load-the-release-images) | [One eight-bank die on two FPGAs](research/qwen3-8b-cards/README.md#fpga-the-release-pair-z2sc), [one four-bank die on two FPGAs](research/qwen3-8b-cards/README.md#fpga-the-16x4-die-on-two-fpgas) | Full-card RTL runs matched two successive reference tokens on [eight dies](research/qwen3-8b-cards/README.md#8x8-full-card-position-1) and [sixteen dies](research/qwen3-8b-cards/README.md#16x4-full-card-position-1) |
| Qwen3-8B / four-die HBM prototype | [Rebuild and replay](research/reusable-die/hbm-qwen-w4/REPRODUCE.md) | [Projection RTL](research/reusable-die/hbm-qwen-w4/projection/overlap/hbm_die_stream.sv) · [Attention RTL](research/reusable-die/hbm-qwen-w4/rank/paired/rank_attention.sv) | [Four dependent layers matched bit for bit](research/reusable-die/hbm-qwen-w4/README.md#results) in a combined RTL and software simulation |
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
