# Reproduce the protected four-die Qwen3-8B benchmarks

Work in `research/reusable-die/hbm-qwen-w4/protected` in a normal checkout. The [RTL export](rtl/sources.sha256) is complete in this directory. The replay also uses public arithmetic references, transport helpers and the fixed W8 input format from this checkout. No device, private repository, cloud service or secret is needed.

## Check the release without weights

Run with Python 3.10 or newer. This verifies the 67 source hashes, installation binding, recorded reference comparisons, fault outcomes, transfer totals and clock accounting. It also stages the simulator inputs and checks them against the recorded build. This is an offline consistency check. It does not rerun a prediction.

```sh
set -eu
python3 -I -S -B check_release.py
python3 -I -S -B tests/test_release.py
python3 -B limits.py sim/q533_hbm.hpp
b=$(mktemp -d /tmp/qwen-check.XXXXXXXX)
sh sim/build.sh "$b" --stage-only
python3 -B sim/check_staged.py "$b"
```

For a separate elaboration of the hardware source with `SYNTHESIS` defined, use Python 3.12 and pyslang 12.2.0. The script checks ports, key handling, history guards, packet engines and the digest bank selected by each instance.

```sh
python3 -B elaborate.py
```

To exercise the memory and inter-die controllers without model weights, use Verilator 5.050, make, a C++17 compiler and OpenSSL 3 via pkg-config. Start with the same `b` as above.

```sh
sh tests/probes.sh "$b/probes"
```

The probes compare the outputs with the [history](evidence/history.txt), [peer](evidence/peer.txt) and [memory](evidence/stream.txt) records. See [controls](CONTROLS.md) for coverage and assumptions.

## Run all four dies

1. Follow the [environment setup](../REPRODUCE.md#environment) and [W8 export instructions](../REPRODUCE.md#reconstruct-the-w8-model) to obtain `model.bin`. The source model requires separate downloads. Its W8 SHA-256 must be `611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df`. Use the [independent oracle](../card/oracle/prepare.py) via the [reference preparation steps](../card/REPRODUCE.md#prepare-and-check-the-inputs) to regenerate the short and seeded vocabulary and layer reference hashes if desired.
2. Return here. Follow [Start with the approved demonstration image](inputs/README.md#start-with-the-approved-demonstration-image) to create the base `IMAGE` directory from that W8 file. Stop after creating the base image. The replay builds the protected image, both grants, the history checkpoint and commitments in its own scratch directory.
3. Use a little-endian Unix host with the tools above. Use Python with NumPy 1.26.4 and cryptography 46.0.7. Allow at least 25 GiB of fresh scratch beyond the source model and base image, 32 GiB of RAM and several hours. Use absolute paths without spaces. Keep images, generated banks, native traces and binaries outside Git.

```sh
set -eu
export IMAGE
export PYTHON=${PYTHON:-python3}
export JOBS=3 THREADS=4
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
work=$(mktemp -d /tmp/qwen-replay.XXXXXXXX)
export SCRATCH="$work/run"
sh replay.sh
```

[replay.sh](replay.sh) checks the installation, builds [both simulator targets](sim/README.md), runs the probes and fault tests, and checks the complete short and seeded runs. The two digest mismatch tests require their simulator processes to exit with an error before prediction. The harness checks that outcome. Successful benchmark runs end with `PASS short` and `PASS long` in their respective error streams.

## Interpreting a fresh run

The checker reads `short.log` and `long.log`, compares every rank's layer outputs and the complete vocabulary against the independent [oracle](../card/oracle/), and accounts for every STEP clock. It writes compact records in `$SCRATCH/receipts`. It compares their numeric contents, including all counter values and trace times, to this release. Binary and raw log hashes identify particular runs and can differ with build directories, host timing and simulator versions.

The [model inputs](inputs/README.md) and [simulator](sim/README.md) have separate instructions for partial rebuilds. [RESULTS.md](RESULTS.md) describes what the clock rates and latency figures mean.
