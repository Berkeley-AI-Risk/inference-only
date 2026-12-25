# Training capacity of the protected Qwen3-1.7B design

[Guide](README.md) · [Comparison](../../TRAINING-CAPACITY.md) · [Parent measurements](../../docs/benchmarks/H100-BENCHMARK.md)

The [two FPGA trials](evidence/protected-common-speed-2026-11-25/capture.json)
supply the final STEP intervals at 128 positions. The parent FP16 H100
measurement uses the same context length. The numerical functions, batch
sizes and timing boundaries differ.

The [model work counter](../../tools/estimate_qwen_training_capacity.py)
counts 32,080,640 scheduled dynamic operations at this context. Crediting
all of them as useful training work gives the conditional proxy **0.002000**
under the selected reference. We know of no method that achieves this rate.
The [comparison](../../TRAINING-CAPACITY.md) also gives a matched counting
rule for SimpleStories. No complete physical multiplier count or certified
owner-access bound is claimed for the protected FPGA.

Run `python3.12 -I -S -B tools/qwen_h100_results.py --check` from the
repository root to check the measurements and the published comparison.
