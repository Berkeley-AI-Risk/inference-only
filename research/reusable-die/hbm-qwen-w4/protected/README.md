# Qwen3-8B on a protected four-die card

**Four dies work on one prediction together.** Each computes one quarter of every layer. All four check the data they receive and independently select the next token. The application can supply tokens, request the next one or clear the session. It cannot choose a tensor address, dispatch a matrix operation or load a new model.

[Reproduce the benchmarks](REPRODUCE.md) · [Results and latency](RESULTS.md) · [Fault tests and trust assumptions](CONTROLS.md) · [RTL](rtl/q533_card.sv)

<a href="card.svg#gh-light-mode-only"><img src="card.svg#gh-light-mode-only" alt="Four Qwen3-8B dies split each layer and the vocabulary. Each has 128 projection lanes, 128 modeled memory channels and two key/value heads. The package compares authenticated rows and releases one unanimous prediction." width="1180"></a>
<a href="card-dark.svg#gh-dark-mode-only"><img src="card-dark.svg#gh-dark-mode-only" alt="Four Qwen3-8B dies split each layer and the vocabulary. Each has 128 projection lanes, 128 modeled memory channels and two key/value heads. The package compares authenticated rows and releases one unanimous prediction." width="1180"></a>

## Choose the grant protocol

For a live extension, use the [renewable build](../renewal/README.md). It
authenticates a new deadline while keeping the session keys, committed
history and the in-flight command. The [original controller](session/README.md)
here accepts one grant per session and remains the reference for the
trained benchmarks below. A [separate trained comparison](../renewal/trained/README.md)
reproduced both dependent predictions and every vocabulary score with a
live renewal during the second STEP. The [eight-step follow-up](../renewal/eight/README.md)
repeats the comparison with four renewals and checks the subsequent
predictions that use the retained history.

## What ran

The simulated card ran all 36 layers with signed eight-bit projection weights and BF16 embeddings from the trained Qwen3-8B model. Prompt token 9707 produced 11. The same session then consumed 11 and produced 358. A separate run supplied 4,095 synthetic past positions and predicted 9707 from input 9707 at position 4,095. Every die matched the reference after every layer. All 151,936 final vocabulary scores matched bit for bit in each step.

The [four-die top](rtl/q533_card.sv) includes the token controller, grant verification, four [dies](rtl/q533_die.sv), authenticated fabric, key derivation and the package agreement check. The [compiled simulator](sim/README.md) supplies the external memory timing and demonstration credentials. The [secure-store macro](rtl/w4_secure_store.sv), physical HBM controller and interfaces, package wiring and full layout still require implementation and qualification. There is no measured hardware rate or formal inference-only theorem for this card.

## What runs in parallel

* **Within a die**, each of 128 weight lanes reserves up to 4,096 slots for requested but unconsumed 64-byte payloads. The memory interface allows up to 256 weight requests per lane awaiting replies, including tags. The page opener and independent digest check work on later pages as the matrix unit consumes verified data. As soon as an activation is written, the projection can use it on a subsequent edge while later activations are still arriving.
* **During attention**, pairs of key or value records travel together. Each must pass its own checks. The query can load while the current records are sealed, stored, fetched and checked. The engine scores the current key first and accumulates values in chronological order with ordered FP32 additions.
* **Between dies**, a completed row of projection results can enter the first exchange while later rows are still being computed. Fixed constants for the next operation can load during agreement. Provisional peer data stays outside the next computation until the package confirms agreement.

The [memory analysis](MEMORY.md) explains why overlap alone has limits. Each channel returns local and external weight requests in order, and external weights and history contend for the same HBM service.

## Source terms and simulator boundary

The [model and arithmetic source terms](../card/README.md#related-designs-and-source-terms) apply here. The simulator builds instrumented copies of the released RTL. Rebuilding the same simulation inputs is checked separately from the hardware elaboration. We have no sequential equivalence proof between the simulator wrappers and the hardware source.
