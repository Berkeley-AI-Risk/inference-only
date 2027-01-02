# Reproduce Qwen3-1.7B checks

[Guide](README.md) · [Validation](VALIDATION.md) · [Hardware](HARDWARE.md)

## Check the records offline

From the repository root with Python 3.12, run

```sh
python3.12 -I -S -B tools/check_qwen_package.py
python3.12 -I -S -B tools/check_qwen_measurements.py
python3.12 -I -S -B tools/check_qwen_disclosures.py
python3.12 -I -S -B tools/fpga_speed_benchmark.py --check
```

These checks read local records and raw replies without executing the saved
host binary, running a model or contacting AWS.

To compare the recorded replies of the [board tests](evidence/protected-board-tests-2027-01-02/README.md) with the
reference, run

```sh
python3.12 -I -S -B demos/qwen3-1.7b/evidence/protected-board-tests-2027-01-02/check.py
```

To repeat them on an FPGA, follow the [install guide](INSTALL.md).

## Source selection check

```sh
python3.12 -I -S -B demos/qwen3-1.7b/tools/check_configuration.py
python3.12 -I -S -B demos/qwen3-1.7b/variants/protected-kv-simulation/full-machine/replay.py check-sources
```

The first command checks the board inputs and the selected build list.
The second checks the simulation inputs. The two select different
[protected readers](HARDWARE.md#two-protected-readers).

## Regenerate numerical outputs

For a fresh software comparison, first [prepare the fixed model](INSTALL.md)
and follow the [numerical reference](reference/README.md). A separate
[simulation guide](variants/protected-kv-simulation/README.md) covers
the short regression and the eighteen-STEP full-machine run.
