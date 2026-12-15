# Reproducing the four-layer Qwen3-8B benchmark

For the 36-layer card, use the [complete card instructions](protected/REPRODUCE.md). Both experiments use the same four-shard model export.

Use a normal checkout of this public repository. The build reads [released arithmetic and ROMs](../../qwen3-8b-cards/) and [reference code](../../../demos/qwen3-1.7b/reference/) from the same checkout. It requires no other Git history, board, cloud instance, physical design kit or secret. Put generated data outside the checkout. Start in `research/reusable-die/hbm-qwen-w4` and keep the same shell for the following commands.

## Check the recorded results

With Python 3.10 or newer, run the following without installing any packages or downloading weights.

```sh
python3 -I -S -B report.py
```

This checks [evidence digests](evidence/sha256.json), coverage, the four residual hashes per run, timing, transfer counters, the negative-control receipts and both original head records. It recomputes the seven rate estimates. Expect 62,147 clocks and 1,703.78 projected tokens/s at 1 GHz for `prefix`. This step reads archived logs. The steps below regenerate the data and run the hardware simulations.

## Environment

Use a little-endian 64-bit machine, a C++17 compiler, make, Verilator **5.050**, OpenSSL 3 development files, pkg-config, Icarus Verilog with `vvp` and Python. The C++ harness reads Verilator-generated signals, so changing Verilator versions can affect compilation. The original run used Apple Silicon, Python 3.10, NumPy 1.26.4 and cryptography 46.0.7. The model exporter also supports a separate Python 3.12 environment. Use paths without spaces for the checkout and build.

Allow 24 GiB of RAM for compilation, about 1–2 GiB per active simulation and at least 8 GiB of scratch for builds, traces and the 805 MiB generated fixture. Allow another 45 GB or more if reconstructing both model images and downloading the upstream checkpoint. The scripts refuse to replace previous run outputs.

```sh
set -eu
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export ROOT="$(cd ../../.. && pwd)"
export WORK="$(mktemp -d /tmp/qwen-hbm.XXXXXXXX)"
export BUILD="$WORK/build"
echo "$WORK"
python3.12 -m venv "$WORK/venv"
. "$WORK/venv/bin/activate"
python -m pip install -r requirements.txt
verilator --version
pkg-config --modversion libcrypto
```

## Reconstruct the W8 model

If you already have the four-shard image, set `MODEL` to its absolute path and skip the commands in this section. The expected SHA-256 is `611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df`. The filename alone does not identify the layout.

Otherwise, use the [pinned export](../../../demos/qwen3-8b/README.md#prepare-the-fixed-model) and the [four-shard layout tool](../../qwen3-8b-cards/tools/layout/parallel_model_layout.py). The download reads Qwen/Qwen3-8B revision `b968826d9c46dd6066d109eabc6255188de91218`. The exporter verifies the upstream files against the [source lock](../../../demos/qwen3-8b/model/source-lock.json). Only this preparation step needs the upstream checkpoint and PyTorch.

```sh
python3.12 -m venv "$WORK/export-env"
"$WORK/export-env/bin/python" -m pip install -r "$ROOT/demos/qwen3-8b/model/requirements.txt"
"$WORK/export-env/bin/python" "$ROOT/demos/qwen3-8b/tools/prepare_model.py" \
    --source "$WORK/upstream" --download --output "$WORK/original" --threads 4
cp -R "$ROOT/research/qwen3-8b-cards/tools/layout" "$WORK/layout"
ln -s "$WORK/original/model.bin" "$WORK/layout/inputs/model-export/model.bin"
python -B "$WORK/layout/parallel_model_layout.py" --workers 4 --output "$WORK/four-shard"
cmp "$WORK/four-shard/layout.json" "$ROOT/research/qwen3-8b-cards/inputs/card-layout/layout.json"
export MODEL="$WORK/four-shard/model.bin"
```

The first image has SHA-256 `a1e8a91912dfa79fb602601e256a4a07da64c57dda146529c08886532d42f833`. Repacking reorganizes the row tiles. The generator checks the four-shard image and the public layout before reading the weights.

## Build and generate inputs

```sh
BUILD_JOBS=2 sh build.sh "$BUILD"
python -B fixture.py --public "$ROOT" --model "$MODEL" --out "$BUILD/fixture"
```

[build.sh](build.sh) compiles the [authenticated lane](projection/hbm_stream_lane.sv) once and uses Verilator's generated wrapper for all 128 instances. [specialize.py](projection/specialize.py) checks the parameter list before substituting that wrapper in either projection top. The [baseline](projection/hbm_die_stream.sv) and [guarded](projection/overlap/hbm_die_stream.sv) tops are alternative definitions of the same module. Select one at a time with `N_LANES=128` and `REAL_GCM=1`. [rank/build.py](rank/build.py) checks all [shared file digests](rank/attention.sha256) and builds three attention variants. The [simulation builder](sim/build.py) generates each harness in its own directory under the build. Keep the work directory in place while running. The ROM path is compiled into each rank.

The [fixture generator](fixture.py) unpacks the trained projections, supplies an independent numerical reference and encrypts per-lane weight pages under deterministic demonstration keys. Every replay checks [199 input hashes](evidence/fixture-hashes.json), including all keys and encrypted weights via the digests of the four memory images. The Git package contains only the hashes and generation code for those images.

## Run the simulations

```sh
python -B replay.py "$BUILD" --jobs 1
python -B sim/check.py "$BUILD" "$BUILD/fixture" > "$WORK/controls.log"
cat "$WORK/controls.log"
python -B head.py "$BUILD" "$MODEL"
```

Run all seven schedules once with the first command. Increase `--jobs` if memory and CPU capacity permit. To run only the fastest case, substitute `python -B replay.py "$BUILD" --cases prefix` for that command. To resume after interruption, name only the remaining cases and preserve partial outputs separately. The full sweep runs several long CPU simulations. A completed layer prints to its own log before the next layer starts.

| Case | Attention build | Distinguishing feature |
| --- | --- | --- |
| `original` | single | 256-position credit, full receiver barriers |
| `dual` | dual | Two-score exponential pass and streamed attention handoff |
| `paired` | paired | Current key first, paired positions, 512-position credit, local ciphertext prefix |
| `control` | paired | K/V bank separation and open-row protection, burst limit 32 |
| `early` | paired | Per-row transmission, overlapping feed-forward products |
| `vector` | paired | Ordered scans and quantization during writes |
| `prefix` | paired | Guarded activation reads before the last write |

Each run creates a log and CSV in `$BUILD/results`. The [launcher](replay.py) checks the full output against the corresponding [native logs](evidence/). For `original` it omits only the extra diagnostic lines starting with `handoff`, added after the first recording. The first two cases generate empty CSV files. The other five must reproduce every CSV row. No binary hash from the original computer is required.

The [directed checks](sim/check.py) test the activation guard with 1,284 writes, 3,834 stalls, ten malformed commands and two intentional logic errors. They also require each overlap case to detect corrupted ciphertext and a flipped packet bit. See the [expected diagnostics](evidence/controls.log).

The [separate head check](head.py) drives the same 151,936 trained vocabulary rows with the first layer's input codes to reproduce service timing without a full forward pass. It independently checks all integer dot products and padding, and compares each rank's counts to [both original measurements](evidence/head.json). Expect 33,827 clocks on each die, including 19,008 MAC clocks, 14,816 verified-data wait clocks and three control clocks. This is the maximum across dies. It is measured from GO through completion after activation preload. This test does not predict a token from a layer-0 activation.

## Reading the traces

- Numeric CSV rows give layer, die, first key request, final key consumption, first and final value consumption, attention completion and four peak credit counts for K0, K1, V0, V1.
- `arb` rows give die, contested weight and K/V grants, longest contested weight run, reorder count, maximum bypass count and row misses.
- `link` rows give layer, receiving segment, first send, final arrival, end of collection and scan, packet count, sends during producer phases, sends during MAC work, active send clocks and scan clocks.
- `load` rows give layer, segment, first write, first consumption, exclusive end of projection, write clocks and write clocks concurrent with a MAC on at least one die. Segments 0–3 are QKV, attention output, gate/up and down projection.

Count elapsed clocks by adding gather, vector, load, projection and attention intervals. The `mac` and `starved` counters each count any die and can overlap when ranks finish at different times. See the [rate formula and timing boundaries](README.md#from-clocks-to-tokens).
