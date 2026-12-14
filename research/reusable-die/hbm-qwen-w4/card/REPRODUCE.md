# Reproduce the four-die Qwen3-8B card

Use one checkout of this repository. Start in `research/reusable-die/hbm-qwen-w4/card`.
All relative paths below refer to this directory. The [results](RESULTS.md) distinguish
seven full-card simulation runs from the physical timing studies of individual blocks.

## Check the release without weights

Use Python 3.10 or newer and the standard `patch` utility. This check runs offline.

```sh
python3 -I -S -B scripts/check_release.py
```

The [checker](scripts/check_release.py) regenerates four RTL source manifests,
checks the seven run records against the independent reference hashes, rebuilds
the results tables and checks the fault summaries and timing reports for eleven routed blocks.
Nine deliberately malformed records test the checker. Expect **588,559** core
clocks for the dependent step and **886,524** for the seeded full-context step
of the retimed design. This checks the evidence already in the checkout.
The following sections compile and run the design to obtain fresh evidence.

## Prepare a full simulation

Use absolute paths without spaces. Set `MODEL` to the four-shard W8 `model.bin`.
Its SHA-256 must be `611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df`.
To generate it from the pinned upstream checkpoint, follow the
[environment](../REPRODUCE.md#environment) and
[W8 export instructions](../REPRODUCE.md#reconstruct-the-w8-model)
in the parent directory, then return here with the environment active.
That step requires separate downloads and about 45 GB of storage.
Keep model data, generated ROMs, ciphertext, histories, raw traces and builds outside Git.

Use a little-endian machine, Verilator 5.050, patch, C++17, make, pkg-config and
OpenSSL 3 development files. The recorded simulation used Python 3.10 with
NumPy 1.26.4 and cryptography 46.0.7. The linked setup uses Python 3.12 with the
same [pinned packages](../requirements.txt). The separate RTL elaboration uses
pyslang 12.2.0 on Python 3.12. The timing flows have additional prerequisites.
Allow at least 25 GiB of scratch beyond the model files and 32 GiB of RAM for
the build. Simulations take hours on the development host.

## Prepare and check the inputs

```sh
set -eu
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export PUBLIC="$(cd ../../../.. && pwd)"
: "${MODEL:?Set MODEL to the absolute path of the four-shard W8 model.bin}"
export JOBS=3
X=$(mktemp -d /tmp/q533.XXXXXXXX)
export X
python3 -B scripts/image.py "$PUBLIC" "$MODEL" "$X/image"
cmp evidence/image.json "$X/image/manifest.json"
python3 -B oracle/prepare.py "$PUBLIC" "$MODEL" "$X/image/keys.hex" "$X/ref"
cmp oracle/short.json "$X/ref/short.json"
cmp oracle/long.json "$X/ref/long.json"
cp "$PUBLIC/research/qwen3-8b-cards/inputs/c65-reference/runtime-on16/softmax-exp2.hex" "$X/image/"
c++ -O2 -std=c++17 transport/grant.cpp $(pkg-config --cflags --libs libcrypto) -o "$X/grant"
"$X/grant" "$X/short.bin" 2 1
"$X/grant" "$X/long.bin" 1 1
```

The image script checks the published image and layout hashes. It transposes the packed weights into per-rank 128-lane streams, pads the vocabulary tails, seals each page, and emits rank-specific scales and shared constants. The profile has been measured with immutable ROMs and a local ciphertext store. The [memory model](memory/README.md) schedules the initial fill before serving any token. The harness uses the same immutable callback for the resident bytes to avoid duplicating their storage in host memory. The release's deterministic provisioning material is for simulation only.

## Elaborate ordinary RTL

```sh
python3.12 -m venv "$X/lint-env"
"$X/lint-env/bin/python" -m pip install pyslang==12.2.0
python3 -B scripts/export.py "$PUBLIC" "$X/raw-p" --gate --legacy
python3 -B scripts/export.py "$PUBLIC" "$X/raw-w" --gate --legacy --stripes 4 --openers 27
python3 -B scripts/export.py "$PUBLIC" "$X/raw-f" --gate --stripes 4 --openers 27 --prefetch --window --dual-qk
python3 -B scripts/export.py "$PUBLIC" "$X/raw-r" --gate --stripes 4 --openers 27 --prefetch --window --dual-qk --retime
for version in p w f r; do
    "$X/lint-env/bin/python" -B scripts/elaborate.py "$X/raw-$version"
    (cd "$X/raw-$version" && shasum -a 256 -c sources.sha256)
done
```

The generated sources.f enumerates the ordinary RTL under q533_card. The image directory supplies the .hex initializers. The export gives two incompatible public arithmetic interfaces distinct names. The only writable weight storage is the external simulation fixture. The RTL exposes a read port. The [variant script](scripts/variants.py) selects the same controls for RTL export and simulation. The [input hashes](scripts/public.sha256) and [vector source hashes](vector/release.sha256) pin the imported files. The [staging script](scripts/build.py) adapts the public projection sources. The new lane removes the alternate checker, supports request backpressure and sweeps its verification buffer.

The two historical builds use the original erasure behavior. The **f** and **r** designs use the hardened controller, cache and erasure changes. Only **r** registers two intermediate normalization results. Its raw manifest differs from **f** only at q533_norm.sv. The gated builds clock attention during erasure and active attention work. Apply trusted POR changes with the core clock low, satisfy setup and hold, and allow at least one qualified reset edge. A physical implementation requires a qualified clock-gating cell.

## Build the simulation

Use separate fresh build directories for the three library sets. The two early variants use the same libraries. Both hardened builds include the [scrub changes](scrub/README.md), [paired vector path](vector/experimental/README.md), [resident decoder](physical/README.md) and [layer prefetch](prefetch/README.md).

```sh
python3 -B scripts/build.py "$PUBLIC" "$X/legacy" stage lane att rec vec --legacy
python3 -B scripts/build.py "$PUBLIC" "$X/final" stage lane att rec vec --dual-qk
python3 -B scripts/build.py "$PUBLIC" "$X/retimed" stage lane att rec vec --dual-qk --retime
sh sim/service.sh "$X/final" > "$X/service.log" 2>&1
grep '^PASS' "$X/service.log" > "$X/service.txt"
cmp evidence/service.txt "$X/service.txt"
python3 -B scripts/card.py "$X/legacy" --name p --threads 4 --gate
python3 -B scripts/card.py "$X/legacy" --name w --threads 4 --gate --stripes 4 --openers 27
python3 -B scripts/card.py "$X/final" --name f --threads 4 --gate --stripes 4 --openers 27 --window --prefetch --profile
python3 -B scripts/card.py "$X/retimed" --name r --threads 4 --gate --stripes 4 --openers 27 --window --prefetch --profile
```

The simulator builds the lane, rank attention, vector engine and authenticated record as separate Verilator libraries. It instantiates the generated port wrappers on the same clock in one four-die design. Verilator reports width warnings and conservative UNOPTFLAT warnings through opaque DPI wrappers. The raw export contains neither these wrappers nor the test observers. The compiled wrappers and the raw export are separate builds. Elaboration and the simulation checks do not prove sequential equivalence. The historical compiler run accepted an attention register declared below its first use. The staged version moves that declaration above the reference for strict elaborators.

## Run the benchmarks

```sh
run_card() {
    version=$1
    trial=$2
    tree=legacy
    if [ "$version" = f ]; then tree=final; fi
    if [ "$version" = r ]; then tree=retimed; fi
    binary="$X/$tree/$version/obj/Vq533_card"
    base="$X/$version-$trial"
    (cd "$X/image" && "$binary" "$trial" "$X/$trial.bin" "$X/ref") \
        > "$base.log" 2> "$base.err"
    python3 -B scripts/receipt.py collect "$version" "$trial" "$base" "$X/raw-$version" "$binary" > "$base.json"
}
run_card p short
run_card w short
run_card w long
run_card f short
run_card f long
run_card r short
run_card r long
python3 -B scripts/receipt.py verify --complete "$X"/[pwfr]-*.json
python3 -B scripts/test_receipt.py
python3 -B scripts/report.py --source "$X"
python3 -B scripts/negative.py "$X/f-short.log" short > "$X/negative.txt"
cmp evidence/negative.txt "$X/negative.txt"
sh sim/faults.sh "$X/final/f/obj/Vq533_card" "$X/image" "$X/short.bin" "$X/ref" "$X/faults" > "$X/faults.txt"
cmp evidence/faults.txt "$X/faults.txt"
sh sim/faults.sh "$X/retimed/r/obj/Vq533_card" "$X/image" "$X/short.bin" "$X/ref" "$X/r-faults" > "$X/r-faults.txt"
cmp evidence/faults.txt "$X/r-faults.txt"
```

The simulator observes the residuals at completion of each residual-normalization command. Each hardened build observes all BF16 head scores before the rank winner is selected and partitions the cycles on each rank. These observers do not drive computation. Keep native stdout private, as it contains intermediate tensors. The [checker](scripts/check.py) converts little-endian BF16 words to SHA-256 commitments, checks the end of each layer against the independent decoder and compares intermediate residuals across the four dies. It reports the first mismatching step, rank and layer. To inspect a running simulation use `python3 -B scripts/check.py short LOG --partial` or the corresponding long command. No reference values drive the network, projections or attention.

The [receipt checker](scripts/receipt.py) verifies the complete package schedule on rank zero, phase coverage, all four traffic counters, per-token rate calculations, feedback, residual comparisons, and the hardened variants' vocabulary hashes and equality of their per-rank profiles and event clocks. The native binary and stderr hashes are provenance only. Build paths, thread interleaving and CPU times can change hashes across replications. Compare the parsed fields. Even with the same inputs, logging order across ranks is not a numerical result.

Only the long test sets the internal service position counter from the testbench, after admission and APPEND. This sets up a 4,096-position workload with [seeded history](oracle/README.md). The top has no position command. A 32-bit permission lifetime includes idle and stalled clocks. Reaching the final position from an empty context under one maximum grant would require an average below 1,048,576 clocks per token including all intervening work. The seeded run alone cannot establish that.

The measured interval begins at STEP acceptance and ends when the token becomes valid. It excludes initial fill, erasure, authorization, the first APPEND, and the later edge accepting the held result. The second STEP consumes the actual first prediction. Reproduction of the memory, arithmetic, scheduling, reset, transport and physical experiments is documented in the corresponding subdirectories.

### How the recorded runs were built

The **p** and **w** trials use the legacy controls, including the pre-hardening reset behavior. The **f** benchmarks include a score observer added before vector-library compilation. Its initial top and the later corrected fault harness used the same raw design and identical SystemVerilog inputs. Two fixes to the C++ fault driver changed only the negative tests. The first now gives a page time to arrive and bounds detection after its last beat. The second counts an accepted K/V write before trying in-flight loss of permission. Neither branch runs during a numerical benchmark.

The **r** trials reused the identical lane, attention and record libraries after verifying identical staged source directories, then built a fresh vector library and linked the top again. The commands above rebuild everything for independence. Monitor prints are confined to the simulator. The retiming changes are the only logic differences between the two hardened raw exports. The [fault log digests](evidence/fault-logs.json) identify the distinct **f** fault binary and the shared **r** performance and fault binary. Build paths and tool versions can change executable hashes. Compare the functional results when rebuilding.

## Component checks

- [Memory adapter, embedding and HBM schedule](memory/README.md#reproduction)
- [Independent decoder and sealed history test](oracle/README.md#reproduction)
- [Grants and encrypted records](transport/README.md#reproduction) and [striped exchanges](transport/striped/README.md#replay-and-integration)
- [Attention erasure](scrub/README.md) and [history prefetch](prefetch/tests/README.md)
- [Vector arithmetic](vector/README.md#checks-and-reproduction) and [paired Q/K processing](vector/experimental/README.md#reproduce)
- [Projection and memory timing](physical/README.md), [arithmetic timing](vector/timing/README.md) and [history timing](prefetch/timing/README.md)

Use `PUBLIC` as set above and give each component a fresh scratch directory. Set `IMAGE="$X/image"` and `SCRATCH="$(mktemp -d /tmp/card-check.XXXXXXXX)"` before the independent history check.
The compact timing records include report hashes and the paths used to assess slack.
Rebuilding the routes requires the tools and platform files specified in each timing guide.
The hash of a local executable identifies the original tool build. Record a different
build and its results separately.
