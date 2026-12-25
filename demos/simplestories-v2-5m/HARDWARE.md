# SimpleStories hardware

[Run a demonstration](README.md) · [Build and image inventory](REPRODUCE.md#configuration-and-build-authority)

The reset-guarded Tang Mega design runs a fixed six-layer model. The board
owns the tape, weights, attention state and next-token selection. The host
tokenizes the prompt, sends commands and displays the replies.

![The reset-guarded circuit checks model pages and cached keys and values before use.](diagrams/inference-machine.svg)

The [encrypted image](ENCRYPTED-MEMORY.md) also encrypts external memory.
The [seeded image](STOCHASTIC-GENERATION.md) accepts a bounded sampling
setting before a prompt. These are separate configurations.

## Fixed workload and numerical contract

| Property | Implemented value |
| --- | --- |
| Model | `SimpleStories/SimpleStories-V2-5M`, 5,354,496 parameters |
| Transformer layers | 6, executed through reused hardware |
| Hidden / feed-forward dimensions | 256 / 682 |
| Query / K/V heads | 4 / 2; 64 coordinates per head |
| Vocabulary | 4,019 IDs; fixed lowercase WordPiece tokenizer |
| Context target | 2,048 input positions; a 2,049-slot tape accommodates the final generated token |
| Numerical format | Project block-floating-point v5: W10/A16/KV16 |
| Decoding in the two greedy configurations | Deterministic greedy argmax |

Weights have signed 10-bit mantissas; activations and cached K/V values use
16-bit mantissas with the prescribed shared exponents and scaling metadata.
Intermediate accumulators are wider. Round-to-nearest-even, exponent selection,
range checks, lookup tables and tie handling belong to the numerical contract.
Changing arithmetic order or normalization is not assumed harmless merely
because the underlying real-valued transformer equation is unchanged.

The verification target is the project's pinned integer reference, not equality
with every output of the original floating-point model. The packaged
[reference model](reference/reference/model.py), quantization
code and asset manifests define the reproducible model conversion.

## System organization and clock boundaries

The [guarded release](prebuilt/kv-protected-reset-guarded/RELEASE.json)
records the 25 MHz inference core and 100 MHz DDR application clock.
The [staging script](../../evidence/simplestories-tang-reset-guard/stage-source.py)
checks the four-bank project and applies two pinned edits, one for reset and
one for placement. The [vendor timing failures](VALIDATION.md) prevent full
timing qualification. A successful board test covers the observed replies.

## Public protocol and token controller

The [UART wrapper](variants/kv-protected/hardware/project/uart_core.sv) selects
217 core clocks per bit, approximately 115,207 baud. Its fixed five-byte
frames carry command/reply information and CRC-8. CRC checks framing integrity,
not adversarial authenticity. There is no public tensor, address, layer/job,
arithmetic-mode, weight-loading or diagnostic-result command.

`APPEND` stores a valid token and advances the tape. `STEP` evaluates positions
not yet covered by the committed prefix, runs final normalization and the
tied vocabulary head, stores the winning token, and returns its ID. It does
not run the vocabulary head after every prompt position. Later `STEP`s reuse the committed K/V prefix.

The [token shell](variants/kv-protected/hardware/project/fpga/token_only_model0_ddr_board1/context2048_token_machine2/rtl/board1_context2048_token_shell.sv)
tracks tape length, replay position and committed prefix. CLEAR invalidates
the tape logically. It does not erase the physical contents of memory.

## Model storage, authentication and K/V memory

The boot path carries weights from flash. Runtime checks bind the pages
copied into private storage to the fixed model. The
[K/V guard](variants/kv-protected/hardware/project/kv_integrity_guard.sv)
tracks the expected contents of committed cache rows. See
[K/V protection](KV-PROTECTION.md) for the check before use and the scope
of the component proofs.

[Measured results](VALIDATION.md) · [Numerical work counts](../../docs/analysis/ARCHITECTURE-DEPENDENT-CAPACITY.md)
· [Fixed-circuit assumptions](INFERENCE-ONLY.md)
