# From one implementation to a fleet total

**The reset-guarded SimpleStories board is unrated.** The public record
supports an inference comparison. It supplies neither a licensed inference
rating nor a physical-owner upper bound on useful training. The separate
toy example below shows what the arithmetic would require if both were
available. No device in that example represents this board.

From the repository root, run the following with Python 3.12 and `patch`.
The checker stages available source files in a temporary directory and
reads saved measurements. It needs no hardware, weights download or network.

```sh
python3 -I -S -B docs/analysis/fleet/check.py
python3 -I -S -B docs/analysis/fleet/test_fleet.py
```

## What is known about the measured configuration?

| Item | Evidence and limit |
| --- | --- |
| Build | [25 MHz Tang Mega release](../../../demos/simplestories-v2-5m/prebuilt/kv-protected-reset-guarded/RELEASE.json), image `0e9a1772…`, model `cad8d015…`. The check binds the bitstream and model bytes, original inputs, [reset change](../../../evidence/simplestories-tang-reset-guard/README.md) and placement recipe. Four vendor files require separate retrieval. This does not repeat synthesis or attest a physical device. |
| Function and approval | Fixed greedy token service with authenticated weights and external plaintext K/V guarded by on-chip digests. A build identity identifies the configuration. No licensing decision, approved policy epoch or physical enforcement follows from a hash. |
| Proof and observations | [Composition obligations](../../FORMAL-ARGUMENT.md#how-the-component-proofs-fit-together) include input history, arithmetic and publication after cancellation. Component proofs and reset tests do not establish all three for this deployed image. UART output, timing, externally observable memory and interrupted work have distinct scopes. |
| Measured service | [Two trials](../../../evidence/simplestories-tang-reset-guard/COMMON.json), last validated STEP at 128 positions, pooled 5.88376 evaluations/s. The [selected FP16 parent](../../../evidence/qwen-h100-2026-10-25/SELECTED-REFERENCES.json) gives 2,951,332.875 evaluations/s under different arithmetic and batching. Their ratio cannot establish a licensed rating. |
| Training under physical possession | [Conditional budgets](../../../demos/simplestories-v2-5m/TRAINING-CAPACITY.md) describe specific access assumptions. A joint bound must address control of operands, result recovery, memory and diagnostic paths, shared resources, physical changes, and the scope of host and interconnect accounting. The FPGA itself is reprogrammable. Both covert and overt contributions remain unresolved. |

The check verifies identities, replays UART timing and reads the GPU archive.
The proof and physical-access judgments in this table require human review.
The plain image, the original protected image and a seeded build cannot
supply the missing evidence for this image.

## Synthetic ledger

The [example](example.json) assigns four unique devices to two operators
and two states. For each scenario a device has a **joint** training bound
in H100-equivalents and a dimensionless residual factor. Multiply each
factor by the corresponding inference capacity in compatible H100-equivalents.
Cross-check the product against the training bound before summing. For
example, Elm has two A devices and one B. Its covert bound is
`2 × 2 × 0.001 + 1 × 5 × 0.0002 = 0.005`. Its capacity-weighted factor
is `0.005 / 9`. An unweighted mean would give a different result.

| Group | Covert | Overt |
| --- | ---: | ---: |
| fleet / All | 0.006 | 0.090 |
| operator / Elm | 0.005 | 0.065 |
| operator / Fir | 0.001 | 0.025 |
| state / North | 0.005 | 0.065 |
| state / South | 0.001 | 0.025 |

Operator and state rows are alternate partitions. Never add them together.
Covert and overt are alternative use scenarios with assumed inputs. Keep
them separate. A null rating makes its affected groups unrated. For example,
removing A's overt bound leaves Elm, North and the fleet unrated for
overt use. Fir and South use only B, so their totals remain available.
Every covert total is unchanged.

Count each physical device once. If a normal schedule and a changed schedule
use the same arithmetic, they need a bound covering the possible combinations
and switching costs. The checker rejects an extra route entry. It cannot
establish that an assumed joint bound really covers the routes, or detect two
identifiers secretly assigned to the same device. Shared hosts and links
must be accounted for once within a stated perimeter. An inspector would
need independent evidence for those premises and for completeness of the
inventory. No threshold is imposed by this example. See [Hardwired Pause
§6.4.4](https://hardwired-pause.ai/paper#sec:quantitative-ledger-estimates-inference-only-accelerators).
