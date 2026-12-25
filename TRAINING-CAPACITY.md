# Residual training capacity across the demonstrations

How much training could an owner get from a device built for inference?
**No demonstrated design has a certified residual training factor.**
This is because the [methodology](docs/analysis/RESIDUAL-TRAINING-METHODOLOGY.md)
for assigning a certified factor to a design is itself research in progress.

The estimates below depend on what the owner can control.

See [how the estimates relate to the hardware and proof results](docs/EVIDENCE.md#4-how-much-training-could-an-owner-recover)
and [how missing bounds affect fleet totals](docs/analysis/fleet/README.md).

## Model assessments

| Demonstration | Detailed assessment | Scope |
| --- | --- | --- |
| SimpleStories-V2-5M on Tang Mega | [K/V-protected F-AWIC](demos/simplestories-v2-5m/TRAINING-CAPACITY.md#kv-protected-greedy-design) | The [token calculation](demos/simplestories-v2-5m/TRAINING-CAPACITY.md#what-changes-with-access) uses the reset-guarded image. |
| Qwen3-1.7B on AWS F2 | [Plain-cache assessment](demos/qwen3-1.7b/TRAINING-CAPACITY.md) | The comparison below uses the [protected board trials](demos/qwen3-1.7b/evidence/protected-common-speed-2026-11-25/capture.json) for a private FPGA image. The linked page assesses the plain-cache design and gives no multiplier counts for the protected one. |

There is no training estimate yet for [Ergo](research/reusable-die/ergo-card/README.md)
or for [TLM26 MoE](demos/tlm26-moe/README.md).

For **stories260K**, the [digital-input theorems](docs/EVIDENCE.md#2-what-does-the-hardware-enforce)
cover every finite history of reset and serial inputs under the stated
assumptions. Starting from a reset, the source designs (greedy and
seeded) follow the fixed program in their serial output and in the order
of the reads, arithmetic operations and writes that the proofs monitor.
From configured power-up, the greedy netlist theorem covers output and
monitored work. The seeded netlist theorem covers serial output only. These digital models do not certify the programmed board or its
physical timing. They say nothing about opened or modified chips, larger
models, or what someone could compute through the permitted token service.

## Method and reference measurements

The [shared methodology](docs/analysis/RESIDUAL-TRAINING-METHODOLOGY.md) defines the access assumptions, workload, operation counts, reference measurement and evidence needed for an assessment. The [architecture-dependent analysis](docs/analysis/ARCHITECTURE-DEPENDENT-CAPACITY.md) explains scheduled work, utilization and context effects, using SimpleStories measurements and a larger-model example.

The [H100 benchmark report](docs/benchmarks/H100-BENCHMARK.md) specifies the software, workloads and acceptance policies for each reference implementation. At 128 input positions, the selected repeated FP16 references are 61,655.709 evaluations/s for Qwen and 2,951,332.875/s for SimpleStories. The compiled references use the stated logit-tolerance policy and retain greedy disagreements; GPU parents differ from the FPGA numerical functions.

## Conditional comparison

The SimpleStories and Qwen3-1.7B images compared here both check stored keys
and values (K/V). Each row compares an assumed training rate with the
inference the board delivers. We measure both in units of one H100 GPU.

`φ_proxy = (T / (989 × 10¹²)) / (F / R)`

`T` is the assumed number of useful training operations per second.
The H100 reference rating is 989 × 10¹² dense 16-bit operations per second
with 32-bit accumulation. `F` is the board’s measured inference rate and
`R` is the H100 rate for the parent model. A value of 0.01 would mean 1% of
an H100’s training arithmetic per H100’s worth of inference. Each value
depends on the access assumed. The rows overlap. Do not add them.

<!-- capacity-comparison-table:start -->
### What ordinary tokens allow

| Access assumption | SimpleStories `φ_proxy` | Qwen3-1.7B `φ_proxy` |
| --- | ---: | ---: |
| Send both matrices as tokens and read their product back as tokens | 0.0000204 | — |

This ceiling covers one method. It assumes correct products and ignores inference time.
It does not bound every computation a prompt could express. We have no corresponding
token rate bound for Qwen’s PCIe interface.

### Rates with no known method

We know of no method that achieves these rates. They show what would be at stake if the protections failed. They are not estimates of what an owner can do, and not knowing a method does not prove that none exists.

| Access assumption | SimpleStories `φ_proxy` | Qwen3-1.7B `φ_proxy` |
| --- | ---: | ---: |
| Use every counted dynamic product in a normal decode for training (each model’s own count) | 0.00239 | 0.00200 |
| Get the chip to accept other weights and use all its scheduled matrix arithmetic for training | 0.0343 | 0.216 |
| One useful multiply–accumulate per clock on each of the 27 blocks with signals on both inputs | 0.685 | — |
| One useful multiply–accumulate per clock on all 102 multiplier blocks | 2.59 | — |

The preliminary SimpleStories inventory counts wiring. Some blocks share inputs,
and 75 have at least one input tied to a constant. Neither count establishes
control of the operands or access to the results. There is no published multiplier
inventory for the protected Qwen image, so we omit its per-clock estimates.
<!-- capacity-comparison-table:end -->

### How the numbers were measured

<!-- capacity-comparison-summary:start -->
**FPGA board timings.** At 128 positions we pool the last STEP from two runs of each K/V-protected image.
SimpleStories on Tang Mega took 0.169938792 and 0.169980041 s (5.88376 evaluations/s).
Qwen3-1.7B on AWS F2 took 0.141284626 and 0.141336305 s (7.07662 evaluations/s).
One decode counts 801,272 dynamic operations for SimpleStories and 32,080,640 for Qwen.
Both counts include attention, feed-forward gate products and normalization squares.
Qwen’s count also includes normalization and projection output rescaling and softmax scaling.
Using the SimpleStories rule, Qwen has 30,109,696 operations per decode.
<!-- capacity-comparison-summary:end -->

[SimpleStories trials](evidence/simplestories-tang-reset-guard/COMMON.json) ·
[Qwen trials](demos/qwen3-1.7b/evidence/protected-common-speed-2026-11-25/capture.json) ·
[SimpleStories multiplier inventory](evidence/simplestories-g50-multiplier-inventory/README.md)

The [ordinary-token calculation](demos/simplestories-v2-5m/TRAINING-CAPACITY.md#what-changes-with-access)
grants one 16-bit entry per token on a single tape. It rounds the ceiling up.
The per-clock rows grant two operations per multiply–accumulate (MAC) at
25 MHz. Neither board measurement establishes a peak inference rating.

### How much does the GPU reference matter?

Keep credited training work per second `T` and the protected FPGA rate
`F` fixed for each design. Substitute the paired H100 rates `R` in
`φ_proxy = T × R / (989 × 10¹² × F)`. The scheduled column gives Qwen versus
SimpleStories and the percentage by which the Qwen value is lower.
The last column repeats the ordinary-token ceiling with each reference.

<!-- reference-sensitivity:start -->
| H100 pair | Qwen eval/s | SimpleStories eval/s | Scheduled dynamic work | SimpleStories explicit tokens |
| --- | ---: | ---: | ---: | ---: |
| Selected compiled graph | 61,655.709 | 2,951,332.875 | 0.002000 vs 0.002391 (16.36%) | 0.0000204 |
| Strict-greedy graph | 55,851.987 | 2,258,270.700 | 0.001812 vs 0.001830 (0.98%) | 0.0000156 |

The percentages use each model’s own count. Qwen includes more kinds of
operation, which narrows the gap. Counting both the SimpleStories way,
Qwen’s value is 21.5% lower with the selected pair and 7.1% lower with the strict pair.
<!-- reference-sensitivity:end -->

The alternative uses graph runs with exact greedy agreement against each
GPU model's own eager reference. The selected compiled runs allow logit
tolerances. The Qwen batch changes from 512 to 2,048. SimpleStories keeps
batch 32,768 and changes the seed from 20261026 to 20261022. These differences
prevent attributing the change to any one condition. Both pairs use FP16 at
context 128. Neither measures a safety advantage from model size.

For scheduled work credited at a fixed number of operations per token,
`T` equals that count times `F`, so the FPGA rate cancels. In the per-clock rows,
`T` is a fixed assumed rate, so a slower board gives a larger value.
[GPU measurements and acceptance policies](docs/benchmarks/H100-BENCHMARK.md)

## Reproduce the calculations

From the repository root, run the following offline checks.

```sh
python3 -I -S -B demos/simplestories-v2-5m/tools/check_protected_capacity.py
python3 -I -S -B tools/architecture_work_counts.py --check
python3 -I -S -B tools/qwen_h100_results.py
python3 -I -S -B tools/qwen_h100_results.py --check
python3 -I -S -B tools/check_reference_sensitivity.py
```

The per-model assessments distinguish measured rates, hypothetical arithmetic allowances and the execution, numerical-equivalence and physical-security evidence still needed for a whole-system bound.
