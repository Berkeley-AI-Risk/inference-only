# Residual training capacity across the demonstrations

Residual training analysis asks how much useful training arithmetic an adversary could obtain per unit of inference service. The estimates here are conditional engineering proxies; none of the demonstrations has a certified residual training factor or a demonstrated general training interface.

See [how the estimates relate to the hardware and proof results](docs/EVIDENCE.md#4-how-much-training-could-an-owner-recover)
and [how missing bounds affect fleet totals](docs/analysis/fleet/README.md).

## Model assessments

| Demonstration | Detailed assessment | Scope |
| --- | --- | --- |
| SimpleStories-V2-5M on Tang Mega | [K/V-protected F-AWIC](demos/simplestories-v2-5m/TRAINING-CAPACITY.md#kv-protected-greedy-design) | Protected-board measurements and conditional training rates under different access assumptions. The [plain-cache baseline](demos/simplestories-v2-5m/TRAINING-CAPACITY.md#access-assumptions-and-arithmetic) and its [registered multiplier calculation](demos/simplestories-v2-5m/analysis/registered-credits/README.md) provide a separate comparison. |
| Qwen3-1.7B on AWS F2 | [Training capacity](demos/qwen3-1.7b/TRAINING-CAPACITY.md) | Mapped arithmetic inventory, workload-dependent counts and measured H100 parent-model references. |
| Qwen3-8B on AWS F2 | [Conditional arithmetic accounting](demos/qwen3-8b/TRAINING-CAPACITY.md) | Released arithmetic inventory and workload counts; the 8B H100 reference, useful access and certified residual factor remain unestablished. |
| Qwen3-8B on four dies (protected W4) | [22 measures and conditional work counts](research/reusable-die/hbm-qwen-w4/assessment/README.md) | RTL simulation of a seeded 4,096-position step. Useful training access, sustained service and a matched reference remain unestablished. |

The [TLM26 MoE Tang demonstration](demos/tlm26-moe/README.md) has separate board evidence; no residual-training assessment is supplied for that circuit.

## Method and reference measurements

The [shared methodology](docs/analysis/RESIDUAL-TRAINING-METHODOLOGY.md) defines the access assumptions, workload, operation counts, reference measurement and evidence needed for an assessment. The [architecture-dependent analysis](docs/analysis/ARCHITECTURE-DEPENDENT-CAPACITY.md) explains scheduled work, utilization and context effects, using SimpleStories measurements and a larger-model example.

The [H100 benchmark report](docs/benchmarks/H100-BENCHMARK.md) specifies the software, workloads and acceptance policies for each reference implementation. At 128 input positions, the selected repeated FP16 references are 61,655.709 evaluations/s for Qwen and 2,951,332.875/s for SimpleStories. The compiled references use the stated logit-tolerance policy and retain greedy disagreements; GPU parents differ from the FPGA numerical functions.

## Conditional comparison

The comparison table below uses the **plain-cache SimpleStories baseline** and the released Qwen3-1.7B circuit. The protected SimpleStories calculation uses its own board measurements. These alternative access assumptions overlap and must not be added. They grant useful access that has not been demonstrated, and use identified single FPGA steps rather than licensed peak ratings.

<!-- capacity-comparison-table:start -->
| Hypothetical access and schedule | Qwen `phi_proxy` | SimpleStories `phi_proxy` |
| --- | ---: | ---: |
| Named dynamic work on the same decode schedule | 0.002 | 0.0024 |
| Useful MAC every cycle from all named runtime/square units | 0.24 | 0.29 |
| Useful MAC every cycle from all functional multipliers | 0.97 | 1.4 |
| Chosen accepted weights make all counted matrix work useful | 0.22 | 0.034 |
<!-- capacity-comparison-table:end -->

<!-- capacity-comparison-summary:start -->
With the selected shared references, Qwen's named scheduled-work proxy is
about **16% lower** and its hypothetical every-cycle runtime-unit proxy
is about **19% lower** than SimpleStories'. These are conditional calculations,
not demonstrated training capabilities or certified residual training factors.
The GPU parent models and FPGA numerical functions differ.
<!-- capacity-comparison-summary:end -->

Both current assessments use the selected shared-method references. The older
SimpleStories campaign is retained as an explicitly identified sensitivity, not
a second current reference. Displayed proxies are rounded;
[the calculation record](evidence/qwen-h100-2026-10-25/computed-results.json) retains full precision.

### How much does the GPU reference matter?

Keep credited training work per second `T` and the plain-cache FPGA rate
`F` fixed for each design. Substitute the paired H100 rates `R` in
`φ_proxy = T × R / (989 × 10¹² × F)`. Each comparison gives Qwen versus
SimpleStories, followed by the percentage by which the Qwen proxy is lower.
Percentages use the unrounded values.

<!-- reference-sensitivity:start -->
| H100 pair | Qwen eval/s | SimpleStories eval/s | Scheduled work | Every-cycle runtime units |
| --- | ---: | ---: | ---: | ---: |
| Selected compiled graph | 61,655.709 | 2,951,332.875 | 0.002000 vs 0.002391 (16.36%) | 0.235071 vs 0.288571 (18.54%) |
| Strict-greedy graph | 55,851.987 | 2,258,270.700 | 0.001812 vs 0.001830 (0.98%) | 0.212943 vs 0.220806 (3.56%) |
<!-- reference-sensitivity:end -->

The alternative uses graph runs with exact greedy agreement against each
GPU model's own eager reference. The selected compiled runs allow logit
tolerances. The Qwen batch changes from 512 to 2,048. SimpleStories keeps
batch 32,768 and changes the seed from 20261026 to 20261022. These differences
prevent attributing the change to any one condition. Both pairs use FP16 at
context 128. Neither measures a safety advantage from model size.

For scheduled work credited at a fixed number of operations per token,
`T` equals that count times `F`, so the FPGA rate cancels. The every-cycle
assumption gives a separate hypothetical rate independent of `F`.
[GPU measurements and acceptance policies](docs/benchmarks/H100-BENCHMARK.md)

## Reproduce the calculations

Run these commands from the repository root; they require no hardware or network:

```sh
python3 -I -S -B demos/simplestories-v2-5m/tools/estimate_training_capacity.py --check
python3 -I -S -B tools/architecture_work_counts.py --check
python3 -I -S -B tools/qwen_h100_results.py --check
python3 -I -S -B tools/check_reference_sensitivity.py
```

The per-model assessments distinguish measured rates, hypothetical arithmetic allowances and the execution, numerical-equivalence and physical-security evidence still needed for a whole-system bound.
