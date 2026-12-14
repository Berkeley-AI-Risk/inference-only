# History prefetch control after the memory read

The question for this timing slice is whether a selected data word can invalidate the current transfer and inhibit the next read in one 1,000 ps cycle. The measurement starts at flip-flops representing the registered bank outputs in [q533_history.sv](../q533_history.sv). It ends at local control and data registers. It excludes memory array access and the full die interconnect.

## Extracted timing

The routed slice met the 1 ns target at the typical corner. The smallest setup margin was **94.56 ps**, from the current-key selector to a bank output register. The predicted margin depends on the control fanout assumed here.

| Measured group | Launch → capture | Slack (ps) |
| --- | --- | ---: |
| [All registers, setup](results/extracted-all.rpt) | current → returned bank 1 bit 26 | +94.56 |
| [Controller feedback](results/extracted-feedback.rpt) | send_values → current | +193.90 |
| [Data through parity to transfer](results/extracted-transfer.rpt) | bank 4 bit 11 → passed | +415.29 |
| [Data through parity to next row](results/extracted-row.rpt) | bank 4 bit 11 → row bit 6 | +384.90 |
| [Data through parity to bank enable](results/extracted-bank.rpt) | bank 4 bit 11 → bank 0 parity | +286.49 |
| [Registered peer flag to transfer](results/extracted-peers.rpt) | peer 248 → passed | +478.78 |
| [All registers, hold](results/extracted-hold.rpt) | sample bit 244 → bank 7 bit 13 | +38.32 |

All seven reports matched a fresh process reading the routed database and extracted SPEF byte for byte. Route DRC and missing-constraint reports were empty. [Readback](results/readback.log) found 106 unannotated clock-tree outputs, each checked to have no sink, and zero partially annotated drivers. The [mapped transfer checks](results/transfer-check.txt) passed 69,672 vectors.

[The receipt](results/receipt.json) records the register names and every report hash. Each setup row gives the worst path in its own group. The hold row gives the minimum-delay check over all registers, including the wrapper.

## Circuit boundary

[The generator](stage.py) checks the SHA-256 of the history RTL and copies its bank selection, half masks, parity expression, ready checks, transfer, fetch, address and LAUNCH/SEND transitions into a [timing wrapper](read_boundary.in). Eight banks each contribute a stored parity bit and a 32-bit data word. Four selected words pass through the actual 32-bit parity and stored-bit comparison logic. Each comparison feeds a 64-way mismatch reduction alongside 63 independently registered error flags. The next reduction combines all four masked results. The 252 proxy flags stand in for parity checks on the remaining words. Each arrives directly from a flop, so that group shows only the reduction and control delays.

The transfer report ends at a wrapper flop sampling the grant. A second group traces data to the 11 row flops. A third traces data to the eight stored-parity flops of the next read. These last endpoints exercise bank enables through the fetch decision without a same-bit data feedback shortcut. The feedback group covers the row, current-key and key/value selector flops. The wrapper also conditionally captures 128 payload bits on transfer. A 32-bit scan bus feeds input flops to keep the pin count practical. The scan bus and this payload sink are measurement fixtures.

A [mapped logic check](check_transfer.py) evaluates the transfer cone with the pinned Liberty Boolean functions. It exercises all eight combinations of current-key selection, key/value phase and position parity in SEND at row zero with both consumers ready. For each combination it tries an all-clear case, every individual data or stored-parity flip, each proxy flag alone, and 8,192 pseudorandom bank states. This checks selected combinational behavior. It does not establish sequential equivalence or security.

The complete history memory holds 8 × 2,048 × 2,112 bits per die, or 4,325,376 bytes including parity. Its arrays, read access times, write paths and erase sweep are excluded. The clock-to-Q and setup/hold delays here are standard-cell register arcs. This slice omits 63 of every 64 data words, their mux loads, placement spread and actual memory-port loads. Full-width select and enable fanout, the attention consumer, authenticated record openers and other controller phases remain outside the measurement. A positive local margin cannot establish the card clock or throughput.

## Reproduction

The [shared layout flow](../../../integrated/timing/layout.tcl) uses the legacy top name `av_lane`, 40% initial utilization, 0.55 placement density, M2–M7 signal and M4–M7 clock routing, propagated clock, BUFx2 input drivers, zero port delays, 1 fF output loads and no added uncertainty. [Extra reports](paths.tcl) use the same constraints. The five pinned ASAP7 RVT typical libraries model 0.7 V at 25 °C. The run excludes corner variation, IR drop and thermal effects. OpenSTA warns about output-to-output arcs in adder cells that the mapped design does not use.

From this directory, check the retained source bindings and compact reports using Python 3. Optionally pass `--artifacts /path/to/original/route` to check the original routed database, SPEF, mapped logic and logs, compare all seven readbacks, and verify the empty route and constraint reports.

```sh
python3 -B collect.py
```

To reproduce placement, extraction and an independent process reading the saved ODB and SPEF, use Yosys 0.68+post c12172f with ABC, Python 3, sha256sum, and the native ARM64 macOS OpenROAD executable from [ae79420a](https://github.com/The-OpenROAD-Project/OpenROAD/commit/ae79420adaddb0ebfaea4442fe315903ed765564). [The runner](run.sh) checks the executable SHA-256 and creates a fresh output directory. The library and technology manifests pin all physical inputs. Use a fresh scratch path, with an existing verified platform directory or the fetch command below.

```sh
export OPENROAD=/absolute/path/to/openroad
sh ../../../integrated/timing/fetch_platform.sh "$SCRATCH/platform"
sh run.sh "$SCRATCH/platform" "$SCRATCH/route"
python3 -B collect.py --results "$SCRATCH/route/results" --artifacts "$SCRATCH/route"
```

Compare the generated paths and slacks to the [receipt](results/receipt.json). Logs and archives may include paths and timestamps. Their recorded hashes identify the original files.
