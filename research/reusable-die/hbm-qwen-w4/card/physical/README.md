# Projection controller and memory adapter timing

The [mapping script](map.py) builds register-bounded slices of [q533_projection](../rtl/q533_projection.sv) and [q533_hbm](../memory/q533_hbm.sv). These tests examine local critical paths. Die-wide clock distribution, full bus loads, SRAM access, all arithmetic and encryption pipelines and the physical HBM interface are outside these layouts. In particular, a positive local slack cannot establish an operating frequency for the complete die.

## Measured timing

All three isolated layouts finished detailed routing with zero router violations. Reported slacks are in ps at a 1,000 ps target. Positive values meet the stated check. The feedback columns select different internal state in the two kinds of slice.

| Extracted slice | Worst register setup | Internal feedback setup | Minimum register hold | Routed cell area (µm²) |
| --- | ---: | ---: | ---: | ---: |
| [Projection control](results/project/receipt.json) | [+361.89](results/project/extracted-all.rpt) | [+366.76](results/project/extracted-feedback.rpt) | [+39.71](results/project/extracted-hold.rpt) | 321 |
| [Original adapter](results/adapter/receipt.json) | [−919.48](results/adapter/extracted-all.rpt) | [+276.86](results/adapter/extracted-feedback.rpt) | [+36.69](results/adapter/extracted-hold.rpt) | 315 |
| [Static-window adapter](results/window/receipt.json) | [+184.49](results/window/extracted-all.rpt) | [+429.60](results/window/extracted-feedback.rpt) | [+34.41](results/window/extracted-hold.rpt) | 289 |

The projection controller's worst path starts at the registered availability of lane 108 and ends at the high bit of the row ordinal. The worst internal feedback path to that same bit starts at segment bit 2.

**The unrestricted baseline result needs qualification.** It starts at bit 27 of a 32-bit request address, higher than any address used by the card, and ends at the register sampling the local-store decision. A full integration could eliminate this path. As a separate sensitivity check, [the address report](address.tcl) starts at the low 18 address bits used by the 230,976 ordinary weight beats, with the same local-store decision as its endpoint. It still measures a [33.51 ps setup miss](results/adapter/extracted-address.rpt) on the original design. The [candidate has 185.43 ps of margin](results/window/extracted-address.rpt) on the same path group. Its worst overall path starts at bit 13 and ends at representative response-valid bit 7. No false-path exceptions were applied. Static timing alone does not show which transitions are sensitized in a valid inference.

## Timing boundaries

- **Projection.** Keep the fixed 36-layer and vocabulary program, per-segment counters, row outputs, the complete activation prefix guard and 128-way reductions of availability, row validity and errors. The [slice](project.in) launches the lane inputs and activation controls from flops. Each lane contributes a representative destination flop gated by the real consume signal. The 192 × 1,024-bit activation SRAM and the internals of each streaming lane, including its MAC and GCM opener, are beyond this boundary. The feedback report selects paths between program and prefix counters.
- **Adapter.** Keep the full control logic of one weight lane, the shared K/V guard, 256-slot FIFO cursors and identity comparisons, the sticky alarm, a 128-way error reduction and 128 response-valid endpoints. The [slice](adapter.in) replaces the two identity SRAM outputs with registered sources. For the other 127 lanes, registered errors feed the reduction and registered valid inputs exercise response gating. Unobserved payload buses are removed. The externally timed address range is 19,678,976 beats on the read-only side, exactly as on the card. The feedback report selects the two guards' read and write pointers.
- Each boundary assumes the standard-cell register's clock-to-Q and setup/hold arcs. There is **no** time allowance for a preceding combinational SRAM read or trailing computation by a consumer. Each slice has its own local loads. The register-to-register maximum and minimum reports include the wrapper flops. The 32-bit scan inputs only keep the launch flops independently observable over time. They do not model application data movement.

## A faster resident-weight decoder

The original adapter uses a general remainder calculation to find the 1,308 resident ciphertext beats at the beginning of each 5,888-beat layer. The [candidate](window.py) compares each incoming address against all 36 fixed half-open ranges in parallel. It changes neither the timing protocol nor which words are requested. The same full-width RTL tests ran with both decoders using WEIGHT_BEATS=19678976.

[The SAT check](window-check.txt) proves that the two predicates agree over all 32-bit unsigned addresses for the card geometry. The second SAT run intentionally changes the upper endpoint to inclusive. Its counterexample is address 189,724, the first nonresident beat of layer 32. The two correct adapters produced byte-identical traffic counters and elapsed clocks, including all error controls. The proof covers only the residency predicate. The broader card remains outside its scope.

To use the candidate, generate it with `python3 -B window.py "$NEW"` and replace the baseline adapter source in the build list with `$NEW/q533_hbm.sv`. Do not compile both definitions. The candidate SHA-256 is `324a38df9d3ec8f68d6aeab1998cc78e0cb955c4d258c28f8a675572e2cd9336`. It introduces no new ports or state. The [memory limits](../memory/README.md#capacity-and-workload-limits) still apply. Any clock benefit depends on the rest of the integrated die.

## Physical assumptions and reproduction

Yosys 0.68+post c12172f and ABC map at a 1,000 ps target to the five pinned ASAP7 RVT typical Liberty files. The native ARM64 OpenROAD build (bazel-nostamp, [source revision](https://github.com/The-OpenROAD-Project/OpenROAD/commit/ae79420adaddb0ebfaea4442fe315903ed765564), executable SHA-256 `d010ec6ca311ba976e31c6786d34daeebb7da5c620a786f31690f5d384cbe23f`) performs placement, timing repair, clock insertion, detailed routing and RC extraction. The [existing layout flow](../../integrated/timing/layout.tcl) uses a 40% initial utilization, 0.55 placement density, M2–M7 signals, M4–M7 clocks, zero added uncertainty, BUFx2 inputs and 1 fF output loads at 0.7 V and 25 °C. All data port delays are zero. The legacy top name av_lane is retained so the same flow can run without changing the physical constraints. OpenSTA warns about arcs between output pins in the adder library. None of the mapped slices instantiates those adder cells. The reported slacks exclude OCV, rail drop, package and thermal effects.

To verify the retained source digests, report endpoints and slack values with Python alone, run `python3 -B verify.py "$PUBLIC"`. With the original route archive, add `--artifacts "$ROUTE"` where ROUTE contains the three block directories. This verifies the raw database, layout log, SPEF, mapped netlist and fresh-process readback reports against the receipts.

From this directory use the same ARM64 macOS executable, the absolute path to this checkout as `PUBLIC` and new output directories under SCRATCH. The predicate and replay check needs Verilator 5.050 and a C++17 compiler. The timing job uses the pinned libraries, Yosys, ABC, OpenROAD, Python and sha256sum. For each block, [the collector](collect.py) verifies that a fresh process reading the routed database and SPEF reproduces the setup, feedback and hold reports byte for byte. A separate readback produces the supplementary low-address report. The receipts include SHA-256 and byte counts for large files kept outside Git.

```sh
export OPENROAD=/absolute/path/to/openroad
sh check_window.sh "$SCRATCH/window-check"
sh ../../integrated/timing/fetch_platform.sh "$SCRATCH/platform"
sh run.sh "$PUBLIC" "$SCRATCH/platform" "$SCRATCH/route"
```

The script pins the exact executable for direct replay. Other OpenROAD builds can yield different placements and paths. A preliminary emulated Linux route was stopped before completion to switch to native execution. Its partial reports are excluded from the measurements.
