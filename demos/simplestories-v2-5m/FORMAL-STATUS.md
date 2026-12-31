# SimpleStories verification scope

[Guide](README.md) · [Validation](VALIDATION.md) · [Whole-device argument](../../docs/FORMAL-ARGUMENT.md)

## Reset-guarded greedy design

| Result | Boundary |
| --- | --- |
| [Flash and boot FIFO](../../evidence/simplestories-four-bank-boot/README.md) | Sampled bits to words and accepted words to the loader under the listed clock and memory assumptions. |
| [CLEAR epoch](formal/kv-clear-epoch/README.md) | The guard's 64-bit generation counter, held CLEAR and terminal fault at exhaustion. |
| [Cancellation during a read](../../evidence/simplestories-g50-clear/README.md) | An isolated pending read under the stated service assumptions. |
| [Successful STEP](../../evidence/simplestories-g50-history/README.md) | Request and replay history at the serial reply boundary, with the numerical premises stated in the theorem. |
| [First value vector](../../evidence/simplestories-first-v-profile/README.md) | Numerical range in the model reference. Using this for the hardware requires a separate correspondence result. |

The [guarded source recipe](../../evidence/simplestories-tang-reset-guard/README.md#image-and-timing)
applies the reset change in the datapath. The CLEAR epoch proof binds the
[guard](variants/kv-protected/hardware/project/kv_integrity_guard.sv) and
its own dependencies. It leaves the joined path to attention open.

## Encrypted memory

The [normal-return proof](formal/kv-return/README.md) covers the addressed
256-bit committed word returned by the encrypted guard. It assumes the
specified primitive and digital-memory contracts. The sampler and
signed-update systems have separate [board tests](VALIDATION.md) and
[simulation records](variants/combined-security-simulation/README.md).

## Remaining work

The current safety work asks which operations and replies the inference
core permits, including during cancellation. Boot, numerical correctness,
progress and the physical clock crossing require separate evidence.

A whole-device theorem would have to connect the authenticated data to
every arithmetic consumer, the numerical operations to the chosen model
and the model result to the host reply on the same execution. It would
also need to cover cancellation and work without a reply. Physical timing
and configuration require separate evidence.
