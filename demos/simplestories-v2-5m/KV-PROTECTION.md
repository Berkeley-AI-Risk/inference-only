# What the K/V check does

[Hardware](HARDWARE.md) · [Formal scope](FORMAL-STATUS.md) · [Measured designs](VALIDATION.md)

During generation, attention uses the keys and values saved for earlier
positions. On the Tang Mega, those records live in the same external DDR
device as the model weights. The host has no token command for reading
or writing a cache address.

## Check before use

The [guard](variants/kv-protected/hardware/project/kv_integrity_guard.sv)
keeps trusted expected digests on the FPGA. A committed record belongs to a
particular context and position. The circuit checks the returned data against
the corresponding commitment before use. Integrity depends on the private
state and the digest assumptions. It does not hide the plaintext stored by
the reset-guarded and protected seeded images.

The [encrypted image](ENCRYPTED-MEMORY.md) adds encryption and a tag check
for K/V. Its demonstration keys are public. Its
[normal-return result](formal/kv-return/README.md) covers the committed word
at the guard boundary under the stated digital-memory and primitive contracts.

## CLEAR and reset

CLEAR starts a fresh logical context. The [epoch result](formal/kv-clear-epoch/README.md)
covers advancement, a held CLEAR and exhaustion of the counter.
The [guarded cancellation result](../../evidence/simplestories-g50-clear/README.md)
covers one isolated outstanding read with timely service.
The [reset guard](../../evidence/simplestories-tang-reset-guard/README.md)
disables the scratch read during datapath reset. These results leave the
complete path from every write through every attention consumption open.

## Measured performance

The [common benchmark](../../docs/benchmarks/FPGA-SPEED-BENCHMARK.md)
uses the exact images in the [input and build table](REPRODUCE.md#configuration-and-build-authority).
It measures cached replies including host overhead. It does not measure
the independent cost of each memory operation.
