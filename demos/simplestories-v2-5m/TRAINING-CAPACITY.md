# Residual training capacity of SimpleStories-V2-5M

This page assesses the board-tested **K/V-protected F-AWIC**. The question
is how much useful training computation someone with the chip can obtain per
unit of inference service. The answer depends on what they can control and
what results they can recover. The chip's physical-owner residual training
factor remains open.

## K/V-protected greedy design

The selected 25 MHz Tang Mega image is the [reset-guarded build](prebuilt/kv-protected-reset-guarded/README.md).
It authenticates weights and keeps on-chip digests for the keys and values
written to external memory. The cache is plaintext. Under fixed-circuit,
trusted-state and hash-resistance assumptions, the guard checks a historical
row and its context before use. The [reset guard](../../evidence/simplestories-tang-reset-guard/README.md)
suppresses a read on reset. The [K/V checks](KV-PROTECTION.md) cover specific
operations. End-to-end delivery from the writer to attention remains open.

The measured image has SHA-256
`0e9a17722a3e9ab1336e27bbe25b576bddbc4a2ca3c507286665a8aa9a76468f`.

### The measured inference comparison

The last STEP in two trials returned token 85 at **128
occupied positions**. Pool the request-to-validated-reply intervals as
`F = 2 / (t₁ + t₂)`. The [growing-context benchmark](../../docs/benchmarks/FPGA-SPEED-BENCHMARK.md)
averages many steps and answers a different question.

<!-- protected-budget:start -->
FP16 parent reference **R = 2,951,332.875 evaluations/s** (rounded).

| Protected greedy image | Final STEP 1 (s) | Final STEP 2 (s) | F (evaluations/s) | T at φ_proxy = 0.001 (ops/s) |
| --- | ---: | ---: | ---: | ---: |
| Reset-guarded `0e9a1772` | 0.169938792 | 0.169980041 | 5.88376 | 1,971,663.81 |
<!-- protected-budget:end -->

[Guarded trial 1](../../evidence/simplestories-tang-reset-guard/wire/around1.json) ·
[Guarded trial 2](../../evidence/simplestories-tang-reset-guard/wire/around2.json)

The [H100 reference](../../docs/benchmarks/H100-BENCHMARK.md) uses the FP16
parent at context 128 with batch 32,768. Its tolerance policy admitted 61
greedy-token differences from eager FP16. The FPGA runs integer arithmetic
on a single feedback-dependent tape. Histories and timing boundaries differ.

For useful training throughput `T`, the illustrative proxy is
`φ_proxy = T × R / (989 × 10¹² × F)`. Using unrounded rates, the last column
gives the budget at equality. A factor below 0.001 requires throughput below
that budget. Neither the useful throughput nor a licensed inference rating
has been established. A physical-owner bound must cover all access paths.
[Rating methodology](../../docs/analysis/RESIDUAL-TRAINING-METHODOLOGY.md)

### What changes with access?

#### Access the operator has

| Access | Consequence for the reset-guarded image |
| --- | --- |
| **Only ordinary tokens, with both dense input matrices and their product explicitly represented on one tape.** | The completed-command wire limit gives at most about **40,145 useful ops/s** for this method, or **0.0000204** as a rounded-up proxy ceiling. This grants correct products and omits inference time. Other computations expressed through prompts need their own analysis. |
| **The operator can read or alter external K/V memory while the circuit remains fixed.** | An altered or stale record must pass the guard's integrity and freshness checks before use. The contents of authentic plaintext records can still be observed. The evidence gives no aggregate training rate for this access. |

#### Hypothetical cases with no known method

We are not assuming that these cases are true. We know of no method that achieves them. They show what would be at stake if the protections failed. They are not estimates of what an owner can do, and not knowing a method does not prove that none exists.

| Hypothetical case | Consequence for the reset-guarded image |
| --- | --- |
| **Suppose every counted dynamic operation in a normal context-128 decode were useful for training.** | Crediting 801,272 operations per decode at the protected board rate would give **4.71 million ops/s**, or **0.00239**. This would need useful operands and results throughout and a restriction to this schedule. The observed decode rate does not show that either is possible. |
| **Suppose the operator could obtain one useful multiply–accumulate internally every 25 core clocks.** | Crediting two operations per MAC would give **2.00 million ops/s**, or **0.001014**. This illustrates how much sustained access would matter. The chip measurements have not demonstrated such access. |

The token calculation grants one 16-bit entry per token. With 2,049 tape
slots the explicit square-matrix method gets at most
`(2/3) × sqrt(2049/3)` operations per entry. Each successful input or output
command needs a reply on the same transmitter. At 25 MHz, 217 clocks per bit,
ten serial bits per byte and five bytes per frame, at most 2,304.15 such
replies fit in a second. The dynamic-operation case uses the published model
work count. The rows describe alternative cases and must not be added.
[Token interface and UART](HARDWARE.md) · [Protected UART source](variants/kv-protected/hardware/project/uart_core.sv) ·
[Model work counts](../../docs/analysis/ARCHITECTURE-DEPENDENT-CAPACITY.md)

The [preliminary G50 multiplier inventory](../../evidence/simplestories-g50-multiplier-inventory/README.md)
counts 102 multiplier instances in this reset-guarded image. Of these, 75
have at least one input tied to a constant. The other 27 include lanes
that share an operand. The wiring alone leaves open which inputs a user
can choose and which results they can recover.

The assessment assumes the FPGA configuration is frozen. A stock FPGA can
be reprogrammed. Rating a fixed die requires evidence about its production
interfaces and physical access.

## Reproduce the comparison

Run `python3 -I -S -B tools/check_protected_capacity.py` here for the measured
intervals and budget. From the repository root, run
`python3 -I -S -B tools/qwen_h100_results.py --check` to check both protected
designs against the [parent references](../../benchmarks/h100/references.json).
