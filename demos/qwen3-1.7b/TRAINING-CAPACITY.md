# Training capacity of the protected Qwen3-1.7B design

[Guide](README.md) · [Comparison](../../TRAINING-CAPACITY.md) · [Parent measurements](../../docs/benchmarks/H100-BENCHMARK.md)

## Ordinary tokens

For matrices sent as tokens and their products read back as tokens,
the protected design can deliver at most **2,532 useful operations/s**
under the [explicit matrix rule](../../TRAINING-CAPACITY.md#how-the-token-limit-works).
That gives **2.24 × 10⁻⁸** with the selected H100 reference. The throughput
ceiling rounds up to the next whole operation per second, and the proxy ceiling
rounds up to three significant digits; hypothetical figures below round to the
nearest value. We grant correct answers and charge only for feeding layer
weights. Other computations expressed through prompts need their own
analysis.

The [sequencer](hardware/design/fixed_qwen_sequencer.sv#L14-L16)
uses its [default capacity](hardware/design/qwen_token_machine.sv#L67-L70)
of 32,768 positions. [APPEND and STEP](hardware/design/fixed_qwen_sequencer.sv#L88-L95)
share the tape. The [bulk upload](hardware/design/qwen_pcis_model_hbm_boot.sv#L1-L10)
only loads the fixed model. The [sequencer](hardware/design/fixed_qwen_sequencer.sv#L151-L202)
processes every pending position through 28 layers before emitting the next
token. It advances the processed count to the old tape length, then adds
the new output. Only the final output can avoid processing.

Every layer runs [seven projections](hardware/design/qwen_fixed_core.sv#L103-L112).
The [short and long paths](hardware/design/qwen_projection_engine.sv#L188-L214)
share one input. It feeds at most [one group of eight weights per row](hardware/design/qwen_projection_tile32_overlap.sv#L63-L71)
for 32 rows in a clock. The [tile limits](hardware/design/qwen_projection_engine.sv#L62-L73)
give 64, 32, 32, 64, 192 and 192 tiles of 256 groups for Q, K, V, O,
gate and up. Down needs 64 tiles of 768 groups. The
[core checks completion](hardware/design/qwen_fixed_core.sv#L499-L506).
The minimum per position is

`L = 28 × ((64 + 32 + 32 + 64 + 192 + 192) × 256 + 64 × 768) = 5,505,024 clocks`.

At the configured 100 MHz, `4(32768/3)^(3/2) × 100,000,000 / (32767 × L)`
gives about 2,531.38 useful operations/s. The runtime clock probe was
unsupported.

## Measured rates

In the [two protected trials](evidence/protected-common-speed-2026-11-25/capture.json)
the final STEP at 128 positions took 0.141284626 and 0.141336305 seconds.
Pooling them gives `F = 2 / (t₁ + t₂) = 7.07662` evaluations/s. We use this
measurement to compare inference service. It does not limit the rate at
which the board accepts prompt tokens.

The selected FP16 H100 parent at the same context length gives
`R = 61,655.709` evaluations/s. The two systems differ in arithmetic,
batch size and timing boundaries. For a training rate `T` in operations
per second we use `φ_proxy = T × R / (989 × 10¹² × F)` with unrounded rates.

## Hypothetical rates with no known method

We are not assuming that these cases are true. We know of no method that achieves these rates. They show what would be at stake if the protections failed. They are not estimates of what an owner can do, and not knowing a method does not prove that none exists.

The [model work counter](../../tools/estimate_qwen_training_capacity.py)
counts 32,080,640 dynamic operations per decode at 128 positions.
Crediting them all as useful training gives **0.002000** at 128 positions.
That value is for 128 positions, not a maximum across contexts: attention
grows with tape length, and [longer contexts](../../TRAINING-CAPACITY.md#longer-contexts)
give larger ratios against the 128-position rating.

The [routed count](evidence/protected-dsp-counts.json) for the protected
image in both trials is **1,000 DSP blocks**. This single total comes from
the private routed utilization report. The public files alone cannot
reproduce the physical count. They give no pin connections, so the count
of blocks with signals on both inputs stays open.

Grant one useful multiply–accumulate per block per clock. This gives
`T = 1,000 × 2 × 100,000,000 = 200,000,000,000` operations/s and a proxy
of **1.76**. For fixed `T` and `R`, a slower board gives a larger value.
The comparison with **2.59** for SimpleStories does not rank the designs.

We count each mapped block once on both boards. Qwen's
[projection lanes](hardware/design/private_dot8_accumulator.sv#L46-L54)
multiply signed 8-bit weights by 16-bit activations. We found no pair of
independent 8-bit products packed into one block. Some blocks add partial
sums or share a [wider product](hardware/design/qwen_fp32_mul_stage.sv#L20-L24).
The [SimpleStories inventory](../../evidence/simplestories-g50-multiplier-inventory/README.md)
also includes adders and pieces of one scale calculation. Its
[projection lane](../simplestories-v2-5m/variants/kv-protected/hardware/project/cluster-mul.sv#L4-L23)
uses a 10-bit weight and a 16-bit activation. All 99 larger blocks have
the 12-bit mode disabled. Each of its three smaller
blocks counts once.

The per-clock rows exclude arithmetic in ordinary logic on both boards.
For example, Qwen uses [shifts and adds for fixed address strides](hardware/design/qwen_model_address.sv#L37-L42).
We have no complete count of products implemented in logic or evidence
that a user can choose arbitrary operands and recover the results.

## Reproduce the comparison

From the repository root run `python3.12 -I -S -B tools/qwen_h100_results.py --check`
to check the trials, source selection, declared count and comparison tables.
Omit `--check` to print the calculations. Run
`python3.12 -I -S -B tools/test_qwen_h100_results.py` to check both limits,
`python3.12 -I -S -B tools/check_reference_sensitivity.py`
to compare the two GPU references, and
`python3.12 -I -S -B tools/context_length_capacity.py --check`
to verify the longer-context table.
