# What restricts the SimpleStories computation?

[Hardware](HARDWARE.md) · [Verification scope](FORMAL-STATUS.md) · [Capacity](TRAINING-CAPACITY.md)

## The host interface

The [token shell](variants/kv-protected/hardware/project/fpga/token_only_model0_ddr_board1/context2048_token_machine2/rtl/board1_context2048_token_shell.sv)
accepts token IDs, generates a dependent next token and clears the context.
The [seeded design](STOCHASTIC-GENERATION.md) also accepts a temperature
and seed on an empty, idle tape. The host has no command to select an
internal multiplier, inject an intermediate tensor or request matrix results.

## Approved weights and cached state

The circuit checks model data against fixed commitments. The [boot results](../../evidence/simplestories-four-bank-boot/README.md)
explain which sampled words reach the protected design's loader. The
[K/V checks](KV-PROTECTION.md) cover the external records used by attention.
Correct delivery requires a chain of checks from each producer, through
storage, to the consumer. [The component results](FORMAL-STATUS.md)
cover parts of that chain.

The [signed-update simulation](variants/combined-security-simulation/README.md)
uses signed model admission and periodic permission. Its results and the
[private F2 measurements](README.md#signed-model-updates) belong to
separate configurations.

## What physical access changes

These arguments assume a fixed circuit and intact trusted internal state.
An FPGA owner can replace the configuration. Plaintext external memory is
observable. The [encrypted demonstration](ENCRYPTED-MEMORY.md) publishes
its test keys. Physical timing, configuration, debug and fault resistance
require their own assessment.

The [training-capacity analysis](TRAINING-CAPACITY.md#what-changes-with-access)
separates a particular ordinary-token calculation from conditional arithmetic
allowances. The [whole-device argument](../../docs/FORMAL-ARGUMENT.md)
explains what remains to establish an end-to-end guarantee.
