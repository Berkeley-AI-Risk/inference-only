# Four-die Qwen3-8B reference configurations

See the **[complete protected card](../protected/README.md)** for the current design, performance and reproduction instructions. This directory supplies the model preparation, independent reference, shared components and comparison runs.

**Four RTL dies generated 9707 → 11 → 358** using the trained Qwen3-8B W8 model. All four dies ran concurrently through all 36 layers for each token. The second STEP consumed the actual first prediction. The selected build uses [authenticated history prefetch](prefetch/README.md), [paired Q/K processing and retimed normalization](vector/experimental/README.md), and [a fixed token controller](rtl/q533_service.sv). The circuit runs in RTL simulation with a timing-aware memory model.

<a href="card.svg#gh-light-mode-only"><img src="card.svg#gh-light-mode-only" alt="Four dies split each Qwen3-8B layer. They verify encrypted weights and attention history, exchange authenticated rows and return a token only if all four agree. External memory timing is modeled." width="1180"></a>
<a href="card-dark.svg#gh-dark-mode-only"><img src="card-dark.svg#gh-dark-mode-only" alt="Four dies split each Qwen3-8B layer. They verify encrypted weights and attention history, exchange authenticated rows and return a token only if all four agree. External memory timing is modeled." width="1180"></a>

| Workload | Input → output | Simulated core clocks | Tokens/s/MHz | Projected tokens/s at 1 GHz | Evidence |
| --- | --- | ---: | ---: | ---: | --- |
| First STEP, one-token prompt | 9707 → 11 | 588,455 | 1.69937 | 1,699.37 | [Short run](evidence/r-short.json) |
| Dependent STEP, position 1 | 11 → 358 | 588,559 | 1.69907 | 1,699.07 | [Short run](evidence/r-short.json) |
| Seeded history, position 4,095 | 9707 → 9707 | 886,524 | 1.12800 | 1,128.00 | [Long run](evidence/r-long.json) |

The 1 GHz column is conditional. Several [routed arithmetic slices](vector/timing/README.md) miss that target. The full card has no measured operating frequency. These are individual decode steps, excluding local-store fill, authorization and any long-prompt prefill.

The [four-layer study](../README.md) used modeled operations and extrapolated the work of a partial schedule. Like the table above, the [protected card table](../../../../README.md#multi-die-performance) counts complete simulated decode steps.

[Results and clock accounting](RESULTS.md) · [Trust assumptions and controls](CONTROLS.md) · [Reproduction instructions](REPRODUCE.md) · [Check without weights](REPRODUCE.md#check-the-release-without-weights)

## What was checked

- The independent W8 decoder reproduced [1,302 published numerical boundaries](oracle/README.md) over the first two positions. For each tested STEP, the selected card matched every end-of-layer residual on all four ranks and every one of the 151,936 BF16 vocabulary scores before selection.
- The Prefetch and Retimed prefetch builds matched each other in output bits, core clocks, all per-rank profiles and memory counters. They passed the same [ten full-card rejection and reset tests](evidence/faults.txt). More targeted [service](evidence/service.txt), [transport](transport/README.md), [attention erasure](scrub/README.md) and [banked history](prefetch/tests/README.md) tests exercise behavior difficult to reach at full scale.
- The [export](scripts/export.py) assembles a 54-file SystemVerilog and Verilog design with no numerical software model driving the decoder. The simulation wrapper supplies a [timing-aware external memory service](memory/README.md). The RTL models package latency and carries sealed packets. Physical HBM controllers, PHYs, clock and power distribution, production provisioning, a full layout and board validation remain outside this experiment.

## Service and trust boundary

One session serves one context of up to 4,096 tokens. The only application inputs are APPEND(token), STEP and CLEAR. APPEND queues a prompt token. Appending again consumes the previous pending token through the decoder and suppresses its prediction. STEP consumes the pending token and publishes a single greedy token, which is the default input to the next STEP. When extending a generated conversation, APPEND consumes the previous generated token and queues the supplied token. A missing input, invalid token or opcode, or operation beyond the context bound cannot start an arbitrary calculation. CLEAR is an unconditional abort. Token commands are accepted only at a ready edge.

The target is a fixed-commitment authenticated-weight inference-only chip (F-AWIC) with a time-limited model grant. The immutable configuration includes the trained W8 image identifier and layout identifier, rank, weight-page key for that rank, scale and normalization tables, rotary constants and arithmetic ROMs. An independently provisioned authority authenticates a time-limited session grant for that exact model, layout, card and session. The research build uses deterministic demonstration keys. Anyone can reproduce them. They allow forgery and must be replaced for deployment. Secure private provisioning, a qualified power-on reset, a non-repeating boot epoch and the protected distribution of control within the package are assumptions. Denial of service, side channels and physical extraction of die secrets are outside the functional claim. The port and fault tests do not constitute a proof of inference-only status.

The host, external memories and collective data wires are untrusted. Each die computes its own addresses and packet identities. The host has no operation to install a schedule, change a weight, supply an activation, choose a peer operand, or examine a logit, row sum or partial result. HBM can answer the generated reads and store only encrypted history via the writable interface. A bad page, misaddressed reply, record mismatch, arithmetic fault, revoked permission or token disagreement blocks publication and invalidates the session. Reset and erasure precede readmission. Exact erasure coverage and tested fault cases are tracked separately.

## Computation

All four ranks own contiguous quarters of every projection. Each rank handles eight query heads, two K/V heads and 37,984 vocabulary rows. For each of 36 layers, 128 parallel lanes consume 12 Q/K/V rows, eight O rows, 48 gate/up rows and eight down rows per lane. The vocabulary projection adds 297 rows per lane, with 32 padded scores per rank excluded. There are 230,976 64-byte weight beats per lane. Each 4 KiB page uses AES-256-GCM with model, layout and lane/page identity. Embeddings use a separate page range and the same rank-specific key. A tag beat precedes each four weight pages.

The controller gathers the authenticated embedding, then schedules normalization, input quantization, QKV, Q/K normalization and RoPE, attention, O, residual and normalization, gate/up, SiLU and product, and down. Each gathered down result feeds the next residual. The last one feeds final normalization and vocabulary projection. Attention scores the current key first and accumulates BF16 values in chronological order with ordered FP32 additions. The protected record carries 128 BF16 values. Keys and values have separate identities bound to the session, die, layer, head and position. Collective traffic uses a separate key and binds the sender, recipient and packet ordinal. Each die independently selects the greatest BF16 vocabulary score, preferring the smaller token on a tie. The package publishes only a unanimous result.

Regenerate both light and dark diagrams with `python3 -B figure.py` in this directory.

## Related designs and source terms

The [eight- and sixteen-die designs](../../../qwen3-8b-cards/README.md) use a different memory
system and clock boundary. Their [single-die FPGA tests](../../../qwen3-8b-cards/README.md#fpga-the-release-pair-z2sc)
exercise distinct circuits. Edward C. King provided helpful advice about the multi-die approach.

The card reuses the [projection and attention sources](../README.md#sources-and-licenses),
[Qwen arithmetic](../../../qwen3-8b-cards/rtl/die-source/source/) and
[authenticated transport primitives](../../moe-die-ergo-r3/copied/hardened/).
See the [Qwen notices](../../../../demos/qwen3-8b/NOTICES.md) and
[license scope](../../../../LICENSE-SCOPE.md). The upstream checkpoint, generated model images,
raw tensor traces, local binaries and physical design tools are separate from this source release.
