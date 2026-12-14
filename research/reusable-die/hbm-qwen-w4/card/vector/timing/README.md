# Vector path timing

These experiments time selected register paths using routed standard cells. The clock target is 1,000 ps. Reported hold slack is the least register-to-register value. The local period is the target minus signed setup slack. The equivalent local frequency is the reciprocal of that period. All are typical-corner results for individual layouts.

## Measured paths

**The original mean and square-root path is the slowest of these samples at 2,946.30 ps.** Retiming that path and replacing the ordered accumulator shifts the limit among these samples to the 1,913.82 ps alternative accumulator. The activation lane is the only sample to meet the 1 ns target, and only with its alternative rounding logic. All seven routes finished with zero router violations and positive minimum register hold slack.

| Block | Setup slack (ps) | Hold slack (ps) | Period (ps) | Local MHz | Routed area (µm²) |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Ordered RMS sum](results/ordered/receipt.json) | [−1,277.38](results/ordered/extracted-all.rpt) | [+57.63](results/ordered/extracted-hold.rpt) | 2,277.38 | 439.10 | 869 |
| [Alternative sum](results/ordered_fast/receipt.json) | [−913.82](results/ordered_fast/extracted-all.rpt) | [+71.62](results/ordered_fast/extracted-hold.rpt) | 1,913.82 | 522.52 | 654 |
| [Mean and inverse RMS](results/mean/receipt.json) | [−1,946.30](results/mean/extracted-all.rpt) | [+47.48](results/mean/extracted-hold.rpt) | 2,946.30 | 339.41 | 420 |
| [Retimed mean and inverse RMS](results/mean_fast/receipt.json) | [−371.66](results/mean_fast/extracted-all.rpt) | [+37.96](results/mean_fast/extracted-hold.rpt) | 1,371.66 | 729.04 | 467 |
| [Row scaler](results/scale/receipt.json) | [−477.08](results/scale/extracted-all.rpt) | [+26.65](results/scale/extracted-hold.rpt) | 1,477.08 | 677.01 | 1,015 |
| [Activation quantizer](results/quant/receipt.json) | [−3.02](results/quant/extracted-all.rpt) | [+39.80](results/quant/extracted-hold.rpt) | 1,003.02 | 996.99 | 717 |
| [Alternative quantizer](results/quant_fast/receipt.json) | [+34.97](results/quant_fast/extracted-all.rpt) | [+39.46](results/quant_fast/extracted-hold.rpt) | 965.03 | 1,036.24 | 732 |

The original RMS recurrence's longest path runs from the high exponent bit of the first square to bit 28 of the running sum. The [total-to-total feedback](results/ordered/extracted-feedback.rpt) alone needs 2,269.40 ps. The alternative reduces the period by 15.96% and routed cell area by 24.74%. Its [worst feedback path](results/ordered_fast/extracted-feedback.rpt) runs from bit 29 to bit 4 of the running sum. The source and destination register names and the corresponding net aliases are recorded in each receipt.

The original mean stage's longest path starts at the running sum's bit 21 and ends at the divider significand register's bit 14. Its global-route estimate was 3,013.02 ps. The [register placement experiment](../experimental/README.md#optional-rms-register-placement) uses the existing final SUM and MEAN clocks. The timing wrapper models that last SUM clock explicitly in the retimed case. The worst path then runs from the saved mean's bit 26 to the saved square-root argument's bit 28. Retiming lowers the strict single-cycle period by 53.44% with 47 µm² more routed cell area. The paired Q/K option by itself retains the original mean path.

In the row scaler the slowest stage converts the signed projection sum to FP32. The path starts at bit 3 of the integer sum and ends at bit 28 of the recoded sum register before the first multiplication.

The original quantizer's critical path runs from bit 2 of the final unsigned quotient to bit 14 of the signed activation code. Moving part of the rounding correction earlier saves 37.99 ps for 15 µm² of additional routed cell area per isolated lane. The limiting path then starts at denominator bit 0 of the last division stage and ends at code bit 7. This 34.97 ps local setup margin could disappear with replicated lanes or in another corner.

## Scope of each layout

- [Ordered sum](ordered.sv) retains the complete eight-term update, including offset, exponent checks, scalar fallback and running sum feedback. The square store's output is modeled by 256 registers. This leaves SRAM access time and address decoding outside the layout. The [optional sum](../experimental/q533_ordered8_fast.sv) has a constant-zero sign bit on its nonnegative domain. The feedback check therefore follows 31 stored sum bits in the alternative and 32 in the original.
- [Mean and inverse RMS](mean.sv) captures a 32-bit total and a shape flag. It uses the norm unit's FP32 multiplication by 1/128 or 1/4,096 and addition of epsilon, followed by its actual iterative square root and reciprocal. The input register and completion states are local to this wrapper. Every path is checked as single-cycle, including paths on which a stable input could have more time under the controller's schedule.
- [Row scaling](scale.sv) keeps one of eight six-stage paths, with a registered signed 40-bit sum, two FP32 factors, BF16 conversion and error checking.
- [Activation quantization](quant.sv) keeps one of 32 exact lanes, with registered BF16 input and FP32 factor, exponent alignment, integer division, halfway correction, rounding and saturation. The [alternative](../experimental/stage.py) moves the correction shift one stage earlier.

These boundaries exclude ROMs, complete memory paths, the wider controller and remaining vector logic, effects of replicating units, and die-wide routing. The local clocks do not establish card timing or throughput. Timing alone does not establish which paths a legal input sensitizes.

## Physical assumptions

Yosys 0.68+post `c12172f` and ABC map to the [five ASAP7 RVT typical libraries](../../../integrated/timing/lib.sha256) at 0.7 V and 25 °C. The native ARM64 macOS OpenROAD build reports `bazel-nostamp`. The [recorded source revision](https://github.com/The-OpenROAD-Project/OpenROAD/commit/ae79420adaddb0ebfaea4442fe315903ed765564) and executable SHA-256 `d010ec6ca311ba976e31c6786d34daeebb7da5c620a786f31690f5d384cbe23f` match the [projection and memory timing study](../../physical/README.md). The script pins the executable to distinguish exact replay from a new build.

The [placement and routing flow](../../../integrated/timing/layout.tcl) uses a 40% initial utilization, 0.55 placement density, clock-tree synthesis, up to two setup-repair passes, M2–M7 signal routing and M4–M7 clocks. The propagated clock has no added uncertainty. Input and output delays are zero, input drivers are BUFx2 and each output sees 1 fF. There are no false-path exceptions. The conditions omit variation, supply drop, package loading, clock jitter and temperature gradients. The legacy top name `av_lane` permits reuse of the existing flow.

Yosys reports an out-of-range alignment slice while reading the generic HardFloat adder's default three-bit significand. The FP32 adder uses a 24-bit significand with a five-bit alignment count. OpenSTA also warns about output-to-output timing arcs in the library's full and half adders. None of the mapped slices uses those cells. The optional artifact check verifies that absence.

OpenRCX extracts the detailed routes. A [second OpenROAD process](readback.tcl) loads the routed database and SPEF, checks that any unannotated outputs have no sinks, and repeats timing. The [collector](collect.py) requires zero terminal routing violations, empty setup-constraint diagnostics and byte-identical original and readback setup, feedback and hold reports. The local readback extends the integrated flow to check unused input ports as well as cell outputs. The eight square sign inputs of the alternative sum have no sinks. The activation lane assumes a positive scale and leaves its sign input unused. Only the ordered sums have a separate feedback path group of interest. The other blocks select all mapped ordinary registers as the secondary group. Published text strips trailing whitespace and blank lines at the end. Each receipt records the original file digests separately. Large route databases and parasitics stay in run storage.

## Reproduce

From `card/vector`, set `PUBLIC` to the [repository root](../README.md#checks-and-reproduction) and new absolute scratch paths. The first command checks source digests, path endpoints, slacks and retained file hashes with Python 3.9 or later. With the original raw run directory, add `--artifacts "$ROUTE"` to check its file digests and readbacks.

```sh
python3 -B timing/verify.py "$PUBLIC"
```

To rerun synthesis and layout, install the specified Yosys, ABC and OpenROAD versions, `sha256sum` and `shasum`. The [platform script](../../../integrated/timing/fetch_platform.sh) retrieves the pinned technology files. Each layout uses one thread.

```sh
export OPENROAD=/absolute/path/to/openroad
sh ../../integrated/timing/fetch_platform.sh "$SCRATCH/platform"
python3 -B experimental/stage.py "$SCRATCH/alternate" "$PUBLIC"
python3 -B experimental/retime.py "$SCRATCH/retimed"
sh timing/run.sh "$PUBLIC" "$SCRATCH/platform" "$SCRATCH/mean_fast" mean \
    --alternate "$SCRATCH/retimed"
for block in ordered mean scale quant; do
    sh timing/run.sh "$PUBLIC" "$SCRATCH/platform" "$SCRATCH/$block" "$block"
done
for block in ordered quant; do
    sh timing/run.sh "$PUBLIC" "$SCRATCH/platform" "$SCRATCH/${block}_fast" "$block" \
        --alternate "$SCRATCH/alternate"
done
```

Log hashes include paths and run-specific details. Use the path reports and source hashes to compare fresh runs. Preliminary emulated layouts are excluded.
