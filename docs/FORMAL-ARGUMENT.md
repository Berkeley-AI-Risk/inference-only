# The inference-only argument and its proof dependencies

We want to verify what a host can make an inference-only chip compute through
its public interface. Suppose the host sends a prompt and asks for the next
token. A successful reply should be the token prescribed by the approved
model for that history and its generation settings. We also want to account
for the work inside the chip. Every multiply and private memory access must
serve the model's inference or a specified supporting operation, such as
authenticating stored data. This restriction must hold even if the host
cancels the request and no token comes back.

A whole-device theorem would establish both guarantees for every sequence of
host inputs on one fixed circuit, under explicit assumptions about the
platform. Component proofs establish parts of this claim. Proving them
together on the same hardware execution remains open for the protected
SimpleStories design considered here.

Checking a table of permitted steps leaves a further question. Does the
circuit follow that table on every execution, including when a request
is cancelled? That proof remains open.

The smaller hardwired stories260K designs have [end-to-end digital
proofs](EVIDENCE.md#2-what-does-the-hardware-enforce). Their guarantees
depend on the design, the starting state and which work the theorem observes.
For SimpleStories, see the [successful STEP theorem](../evidence/simplestories-g50-history/README.md)
and [guarded cancellation theorems](../evidence/simplestories-g50-clear/THEOREMS.md).

## The target and its interfaces

The first target is the protected, four-bank SimpleStories-V2-5M circuit with
greedy token selection. We want one top-level theorem that a reviewer can
check in the ACL2 proof assistant. An ACL2 book is a file of definitions and
theorems, with explicit links to the books it uses. The hardware books use
Centaur's SystemVerilog semantics to reason about the registers and signals
in the circuit's register-transfer-level (RTL) description. The numerical
specification states what the fixed model should compute with the chip's
integer arithmetic. [SimpleStories verification objective](../demos/simplestories-v2-5m/FORMAL-STATUS.md#remaining-work)

## How the component proofs fit together

Follow one accepted `STEP` through the chip.

1. **Identify the input.** The controller must associate the request with the
   token history built by accepted commands since the last `CLEAR`.
2. **Compute the model's answer.** Starting with that history, each layer
   must receive the right activations and weights. In attention, the query
   **Q** is compared with keys **K** to determine how to combine values **V**.
   Later layers and the output head must turn that result into the vocabulary
   scores. The greedy selector must choose the prescribed token.
3. **Publish the answer for that request.** The public reply must contain
   the selected token for the same `STEP`. If `CLEAR` cancels the request
   before reply capture, the discarded result must never appear as the answer
   to a later request.

A second obligation applies **throughout** that execution. Each arithmetic
operation and private memory access must have a permitted purpose, operands
and owner, including work that drains after a cancellation. For example, the
model weights must remain fixed during inference, and attention must consume
K/V belonging to the current session. A reported fault must have a cause
allowed by the contract. Those obligations still apply during an execution
that never produces a token.

### Why prove properties of individual hardware components?

One request can pass through a flash reader, queues, a memory controller,
attention and a serial bridge. A test sees one ordering of their events.
A component theorem can cover every ordering admitted by its assumptions.
For instance, when a read is outstanding, the [cancellation theorems](../evidence/simplestories-g50-clear/README.md)
specify the effect of CLEAR under the stated clock and service conditions.
To use such a result for the whole chip, we must also show where those
conditions hold on that chip.

### Which parts are already checked in ACL2?

| Published result | What it supplies to the larger argument |
| --- | --- |
| **Boot words on the protected four-bank design.** Each FIFO store contains its sampled flash bits. After common reset, the loader accepts an in-order prefix of those stores. | This establishes data provenance up to the digital loader handshake. Authentication and DDR persistence have separate obligations. [Boot theorems and replay](../evidence/simplestories-four-bank-boot/README.md) |
| **Arithmetic for the first value vector.** On the fixed-point reference, the required range conditions hold for every one of the 4,019 possible first tokens. | This supplies a numerical premise for proving that the RTL produces the reference V vector at layer 0, position 0. [All-token range theorem](../evidence/simplestories-first-v-profile/README.md) |
| **STEP history.** A successful STEP replays the outstanding positions and commits its winner once. | [The service result](../evidence/simplestories-g50-history/README.md) connects the reply to that request. It leaves correctness of the numerical winner open. |
| **CLEAR during a read.** With the required service, an isolated request retires without delivering a stale operand. | [The cancellation results](../evidence/simplestories-g50-clear/README.md) cover the stated transaction and reset assumptions. |

There is also a [protected four-bank simulation](../evidence/simplestories-protected-prompt378-uart/README.md).
It follows one specified prompt to digital UART output and checks vocabulary
scores. Its record identifies its own simulation target. A finite execution
cannot prove the claim for every legal history.

### What do the component proofs contribute to the ACL2 theorem?

The [CLEAR epoch theorem](../demos/simplestories-v2-5m/formal/kv-clear-epoch/README.md)
covers the actual guard's counter and its behavior at exhaustion. It does
not prove that every attention operand belongs to the authorized history.
The larger theorem must connect data, state and control on one execution.

For proof obligations delegated to Z3 in the ACL2 work, the argument must
state the obligation in ACL2 and record the solver, bridge and trust
assumptions used during book certification. [Smtlink documentation](https://acl2.org/doc/index-seo.php?xkey=SMT____SMTLINK)

## Which results concern other designs?

The [encrypted guard](../demos/simplestories-v2-5m/formal/kv-return/README.md)
has a normal-return proof under its own primitive and memory contracts.
The [seeded image](../demos/simplestories-v2-5m/STOCHASTIC-GENERATION.md)
has board checks for its SETTINGS interface and token replies. The
[combined simulation](../demos/simplestories-v2-5m/variants/combined-security-simulation/README.md)
exercises signed model changes and renewed permission.

The [Qwen address check](../demos/qwen3-1.7b/FORMAL-STATUS.md) concerns a
decoder. The [HWIC checkpoint](../research/hwic/simplestories-2026-10-27/README.md)
has its own implementation and evidence scope.

## Trust boundary and a reproducible starting point

A result applies under its specified digital clock, reset, environment
and memory contracts. Claims about data integrity also need the stated
digest assumptions and intact private state. A theorem for RTL requires
further checks to apply to a routed image or a physical board.

A claim about which operations may occur also leaves separate questions about
eventual completion, observable fault and timing behavior, and how much
training a person with the chip could perform. The residual training analysis
states its own access assumptions and rating. [Residual training methodology](analysis/RESIDUAL-TRAINING-METHODOLOGY.md)

To try an ACL2 proof, certify the first-value range theorem from the published
model image. To run a component proof with Z3 and cvc5, replay the protected K/V CLEAR-epoch
example, which recompiles three models and exercises 26 Z3/cvc5 queries.
[ACL2 replay](../evidence/simplestories-first-v-profile/README.md#reproduce-the-proof) ·
[RTL solver replay](../demos/simplestories-v2-5m/formal/kv-clear-epoch/REPLAY-EXAMPLE.md)
