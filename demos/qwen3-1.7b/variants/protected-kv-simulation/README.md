# Qwen3 1.7B protected K/V simulation

The [protected machine](rtl/qwen_protected_machine.sv) uses trusted on-chip
roots and authenticated, retained K/V leaves. The [board design](../../HARDWARE.md) uses a different protected reader.

## Measured scheduling result

The selected reader pairs a V follow-up with an admitted K prefetch and sends it
through the same authentication and retained-data path. A matched eighteen-STEP
full-model simulation used **9.2% fewer core cycles**, with all outputs and tensor
values unchanged:

| Timed interval | Baseline core cycles | Selected reader core cycles |
| --- | ---: | ---: |
| First STEP | 13,023,330 | 11,813,058 |
| Remaining 17 STEPs | 224,717,440 | 204,142,816 |
| All 18 STEPs | 237,740,770 | 215,955,874 |

Both readers check K/V before use. The baseline is the reader in the board design.

The [full-model receipt](references/matched-prefetch-long18-20261111.json) records
18 matching outputs, 9,126 tensor boundaries, 27,581,184 BF16 comparisons, 504 K/V
commits and two CLEAR acknowledgments. The timed interval excludes initialization,
initial CLEAR/APPEND and final CLEAR. These are simulated cycles, not an FPGA
speed measurement. [Full-machine details and reproduction](full-machine/README.md)

The [component comparison](references/paired-prefetch-20261111.json) covers
contexts 2, 16, 17 and 33 with two KV heads and two deterministic transport
profiles. Its 23 simulator jobs include 18 numerical jobs, two five-case fault
runs and three later-group fault/CLEAR runs. The [portable prefetch package](prefetch/README.md)
reproduces the baseline, intermediate and selected schedules. These finite cases
do not qualify arbitrary stalls, near-capacity occupancy or physical HBM timing.

## Run the short offline regression

From a clean repository checkout with Python 3.12, Verilator and a C++17 compiler:

```sh
python3.12 -I -S -B demos/qwen3-1.7b/variants/protected-kv-simulation/run.py --output /tmp/qwen17-kv-results
```

Use a new output directory. The command elaborates the protected machine,
compiles the store-to-attention fixture and runs five cases. It uses one
compile worker and one simulator thread. It needs no model weights, downloads
or cloud access. The runner checks the terminal record and observed operands.

The fixture publishes deterministic K/V through the actual writer, checks the
external bytes and independent SHA-256 commitments, then connects the actual
store reader to the public `qwen_attention_pair`. The software oracle observes
the valid/ready edges; it never substitutes attention operands.

The five cases cover an honest read, changed stored K or V before the
read, a change after capture, and CLEAR with a delayed return. A failed
check must block the affected operand. The retained copy supplies the
attention operand after a successful check.

For separate build and execution, use `--build-only` and then
`--exec protected` with the same output directory.
`--verify-logs PROTECTED_LOG` checks the resulting transcript.
Check the child exit status separately.

## Source and interface scope

[SOURCE-INPUTS.json](SOURCE-INPUTS.json) pins the arithmetic, model
authentication, HardFloat and transport inputs, and the simulation sources.
The protected store and its reader are selected at compile time.

The root owner enforces ordered publication and session epochs. The writer
authenticates the old page before editing, waits for external write completion,
then publishes its new root. The reader verifies a retained manifest and leaf
before releasing those retained bytes. External K/V remains plaintext. Raw
memory ports are private physical-integration contracts, not host memory or hash
services. Correct abort, visibility and quiescence acknowledgments remain duties
of the physical adapter; merely elaborating the machine does not validate them.

## Eighteen-token full-machine numerical replay

The [matched replay result](references/matched-prefetch-long18-20261111.json)
checks the selected reader against the [baseline execution](references/portable-long18-20261110.json).
All 94 other compiler inputs, the model, numerical oracle, harness and simulated
clock/transport settings agree. Positions 15, 16 and 17 each have all 28 K/V
publications, crossing the sixteen-position page boundary. Both simulator
executions exited zero without a guard stop or error. Their host runtimes are
recorded separately from simulated STEP cycles.

The [portable full-machine replay](full-machine/README.md) gives clean-checkout
capture, preparation, build and execution commands. Obtain the model separately
through [model preparation](../../INSTALL.md#prepare-the-fixed-model), regenerate
every expected tensor independently, and produce your own terminal and
verification receipts. The [reference constants](references/long18.json) bind
the model, ROMs, command tape and original numerical record; the independent
fixtures monitor RTL results and never drive numerical operands.

This is finite local simulation, not a full-context correctness theorem or a
board measurement. The short command above needs neither a model nor the larger
replay's compute budget.

## Cost and remaining qualification

The short runner records actual elapsed process times and binary identities.
Those intervals are not AWS charges. At production geometry, the root array
declares 28 × 2,048 × 256 bits, or 1,835,008 bytes, before metadata and physical
mapping. Authentication retains additional leaf/manifest storage and SHA work.
These source capacities are not a measured FPGA area or power result.

The [protected board measurement](../../VALIDATION.md) is separate.
Simulation does not establish physical timing or reset behavior. Read
[the dependency notices](NOTICES.md) before redistribution.
