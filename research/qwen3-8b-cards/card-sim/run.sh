#!/usr/bin/env bash
# Build and run the encrypted card simulation from this folder alone (demonstration key only).
#
# usage: card-sim/run.sh MODE [--shape 8x8|16x4] --model MODEL --metadata METADATA --sealed SEALED --out OUT
#                        [--jobs N] [--make-args FILE]
#   MODE      --preflight   check every input and the reference manifest, build nothing
#             --layer0-stop build, then one STEP stopped after layer 0 on every die (about 20 min)
#             --full        build, then the signed boot and two dependent tokens 9707 -> 11 -> 358 (16-24 h)
#   SHAPE     8x8 (default): eight dies of eight banks; 16x4: sixteen dies of four banks, the same die
#             source compiled with -DQWEN_CARD_RANKS=16 -DQWEN_CARD_BANKS=4. Both read the same model,
#             metadata and sealed image. The 16x4 card builds from rtl/card-16x4/ when the package has
#             one, else from rtl/card/; --full needs its 16 local winners (attention/final-head-16.json).
#   MODEL     the card image model.bin from tools/layout (sha256 611c8b86...19df)
#   METADATA  metadata-padded.bin from demo-key/tools/make_metadata.py (sha256 7d415237...0bae)
#   SEALED    the folder written by demo-key/tools/seal_demo_image.py (weights.bin, roots-tags.bin,
#             sealed.json, demo-key.bin). The key must be the published demonstration key.
#   OUT       a new folder for the build, the input links and the results
#   N         parallel compile jobs (default 8); FILE: extra make arguments, one per line
#             (or the file named by CARD_MAKE_ARGS_FILE)
# Needs bash, Python 3.10+ with the packages in requirements.txt, a C++17 compiler, make, and
# Verilator 5.050 (`verilator` on PATH or VERILATOR_ROOT). The build needs about 19 GB of memory.
set -euo pipefail

here=$(cd "$(dirname "$0")/.." && pwd)
mode=${1:-}
shift || true
model= metadata= sealed= out= jobs=8 makeargs= shape=8x8
while [ $# -gt 0 ]; do
    case $1 in
        --shape) shape=$2; shift 2 ;;
        --model) model=$2; shift 2 ;;
        --metadata) metadata=$2; shift 2 ;;
        --sealed) sealed=$2; shift 2 ;;
        --out) out=$2; shift 2 ;;
        --jobs) jobs=$2; shift 2 ;;
        --make-args) makeargs=$2; shift 2 ;;
        *) echo "unknown argument $1" >&2; exit 2 ;;
    esac
done
case $mode in --preflight|--layer0-stop|--full) ;; *) sed -n '2,22p' "$0"; exit 2 ;; esac
[ -n "$makeargs" ] || makeargs=${CARD_MAKE_ARGS_FILE:-}
card="$here/rtl/card" cardbase="$here/rtl/card-base"
case $shape in
    8x8) ranks=8 shapeflags=() ;;
    16x4) ranks=16 shapeflags=(--ranks 16 --banks 4 --shape-defines)
          if [ -d "$here/rtl/card-16x4" ]; then card="$here/rtl/card-16x4" cardbase="$here/rtl/card-16x4-base"; fi
          if [ "$mode" = --full ] && [ ! -f "$card/integrated/attention/final-head-16.json" ]; then
              echo "the 16x4 --full run needs $card/integrated/attention/final-head-16.json" >&2; exit 2; fi ;;
    *) echo "unknown shape $shape (8x8 or 16x4)" >&2; exit 2 ;;
esac
for v in model metadata sealed out; do
    [ -n "${!v}" ] || { echo "missing --$v" >&2; exit 2; }
done
[ ! -e "$out" ] || { echo "OUT exists: $out" >&2; exit 2; }

MODEL_SHA=611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df
METADATA_SHA=7d415237a4201bf518faa59860d8780c3cb07b0f71ce94c822f9cbff886a0bae
DEMO_KEY_SHA=eabeae51f07fe5f1adfa0ffaf2e68c76df71ec7368b5dce04efa4a535883482b

hash() { python3 -c 'import hashlib,sys
h=hashlib.sha256()
with open(sys.argv[1],"rb") as f:
    for c in iter(lambda: f.read(1<<22), b""): h.update(c)
print(h.hexdigest())' "$1"; }
need() { [ "$(hash "$1")" = "$2" ] || { echo "INPUT_MISMATCH $3 $1" >&2; exit 1; }; echo "INPUT_OK $3"; }

python3 -c 'import sys; assert sys.version_info >= (3, 10)' || { echo "Python 3.10+ needed" >&2; exit 1; }
python3 -c 'import numpy, cryptography' || { echo "pip install -r requirements.txt" >&2; exit 1; }
need "$model" $MODEL_SHA model.bin
need "$metadata" $METADATA_SHA metadata-padded.bin
need "$sealed/demo-key.bin" $DEMO_KEY_SHA demo-key.bin
for f in weights.bin roots-tags.bin sealed.json; do [ -f "$sealed/$f" ] || { echo "missing $sealed/$f" >&2; exit 1; }; done

abs() { python3 -c 'import os,sys; print(os.path.abspath(sys.argv[1]))' "$1"; }
mkdir -p "$out"
out=$(abs "$out")
# The reference root: this folder's inputs, plus links to the two large reader-made files.
root="$out/root"
mkdir -p "$root/inputs/card-layout"
ln -s "$here/inputs/c65-reference" "$root/inputs/c65-reference"
ln -s "$here/inputs/c65-fixtures" "$root/inputs/c65-fixtures"
ln -s "$here/inputs/card-layout/layout.json" "$root/inputs/card-layout/layout.json"
ln -s "$(abs "$model")" "$root/inputs/card-layout/model.bin"
ln -s "$(abs "$metadata")" "$root/inputs/card-layout/metadata-padded.bin"
# The sealed image as the card opens it: card-key.bin is the demonstration key.
mkdir "$out/sealed"
for f in weights.bin roots-tags.bin sealed.json demo-key.bin; do ln -s "$(abs "$sealed/$f")" "$out/sealed/$f"; done
ln -s demo-key.bin "$out/sealed/card-key.bin"

(cd "$card/integrated/kv" && python3 -B -c 'import sys; from pathlib import Path
from check_residual import trained_inputs
trained_inputs(Path(sys.argv[1]))
print("REFERENCE_OK manifest, model, metadata, root ROM, layout, dense oracle, embedding rows")' "$root")
if [ "$mode" = --preflight ]; then
    echo "PREFLIGHT_OK shape $shape $out"
    exit 0
fi

if [ -n "${VERILATOR_ROOT:-}" ]; then verilator="$VERILATOR_ROOT/bin/verilator"; else verilator=$(command -v verilator); fi
version=$("$verilator" --version | awk '{print $2}')
[ "$version" = 5.050 ] || echo "WARNING: Verilator $version, the reference used 5.050" >&2
build="$out/build"
python3 -B "$card/tools/build_clocked.py" prepare "$card" "$cardbase" "$build" --confidential ${shapeflags[@]+"${shapeflags[@]}"}
args=()
while IFS= read -r line; do args+=("$line"); done < "$build/verilator-args.txt"
extra=()
if [ -n "$makeargs" ]; then while IFS= read -r line; do [ -n "$line" ] && extra+=("$line"); done < "$makeargs"; fi
t0=$(date +%s)
(cd "$build/rtl" && "$verilator" "${args[@]}") > "$build/verilate.log" 2>&1 || { tail -40 "$build/verilate.log"; echo VERILATE_FAILED; exit 1; }
t1=$(date +%s)
(cd "$build/obj" && make -f Vqwen_clocked_serving_group.mk -j "$jobs" ${extra[@]+"${extra[@]}"}) > "$build/build.log" 2>&1 || { tail -40 "$build/build.log"; echo COMPILE_FAILED; exit 1; }
t2=$(date +%s)
(cd "$build/obj" && rm -f ./*.o ./*.d ./*.gch)
python3 -B "$card/tools/build_clocked.py" receipt "$build" > "$build/binary.sha256"
echo "BUILD_OK binary $(cat "$build/binary.sha256") verilate_seconds $((t1-t0)) compile_seconds $((t2-t1))"

stop=()
[ "$mode" = --layer0-stop ] && stop=(--layer0-stop)
python3 -u -B "$card/integrated/die/memory/run_group.py" --serving --clocked --sealed "$out/sealed" --ranks "$ranks" \
    ${stop[@]+"${stop[@]}"} "$root" "$build/obj/Vqwen_clocked_serving_group" "$out/wire" "$build/rtl" \
    > "$out/runner.log" 2>&1 || { tail -25 "$out/runner.log"; echo RUN_FAILED; exit 1; }
python3 -c 'import hashlib,sys
from pathlib import Path
w=Path(sys.argv[1])
names=sorted("./"+p.relative_to(w).as_posix() for p in w.rglob("*") if p.is_file() and p.name!="result.json")
for n in names:  # byte order, as `find . -type f ! -name result.json | LC_ALL=C sort | xargs sha256sum`
    print(hashlib.sha256((w/n).read_bytes()).hexdigest()+"  "+n)' "$out/wire" > "$out/wire.sha256"
grep -E '^(LAYER0_STOP|TOKEN)' "$out/runner.log" > "$out/result-lines.txt"
echo "RUN_OK $(tr '\n' ' ' < "$out/result-lines.txt")wire.sha256 $(hash "$out/wire.sha256")"
