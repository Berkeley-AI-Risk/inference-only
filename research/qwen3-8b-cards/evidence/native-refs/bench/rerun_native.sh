#!/usr/bin/env bash
# rerun_native.sh <8x8|16x4> <fixture_dir> <out_dir> [plain_model_bin]
#
# Rerun the native (unsplit) die replays that produced the reference pin traces in
# evidence/native-refs/addon-k3/refs-labelled/ (8x8) and evidence/16x4/native-refs/refs-labelled/ (16x4),
# and compare the new traces with them byte for byte.
#
# For each shape it runs the 49-edge control replay and the trained replay (clean and damaged page),
# with the shipped harness and the die source in rtl/die-source/ (plus rtl/die-source-16x4/ for 16x4).
#
# fixture_dir holds the sealed demonstration fixture from the guide's Reproduce steps 1-2:
#   weights.bin, roots-tags.bin and demo-key.bin ({work}/out/sealed/).
# plain_model_bin (or PLAIN) is the plaintext model.bin ({work}/out/layout/model.bin); default <fixture_dir>/model.bin.
# out_dir must be outside the card folder and must not exist yet (nothing is written inside the package).
#
# Needs: bash, python3, Verilator 5.050 (other versions are reported, not refused), a C++ compiler,
# gzip, and sha256sum or shasum. One Verilator build at a time with -j 1 (JOBS to change it). Peak memory,
# build and simulation summed over the process tree, in the independent replay: about 6.0 GB (8x8) and
# 3.5 GB (16x4); the 8x8 build alone peaked at about 6.3 GB in the reference runs. A test rerun from this
# folder took about 11 minutes (8x8) and 6 minutes (16x4) on one core.
set -euo pipefail

usage() { echo "usage: $0 <8x8|16x4> <fixture_dir> <out_dir> [plain_model_bin]" >&2; exit 2; }
[ $# -eq 3 ] || [ $# -eq 4 ] || usage
SHAPE=$1
BENCH=$(cd "$(dirname "$0")" && pwd)
CARD=$(cd "$BENCH/../../.." && pwd)
FIX=$(cd "$2" && pwd)
PLAIN=${4:-${PLAIN:-$FIX/model.bin}}
JOBS=${JOBS:-1}

sha() { if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64; else shasum -a 256 "$1" | cut -c1-64; fi; }
need() { [ "$(sha "$1")" = "$2" ] || { echo "FIXTURE_MISMATCH $1 (want $2)" >&2; exit 3; }; }

case "$SHAPE" in
  8x8)  H=$BENCH/harness-8x8;  REFS=$CARD/evidence/native-refs/addon-k3/refs-labelled ;;
  16x4) H=$BENCH/harness-16x4; REFS=$CARD/evidence/16x4/native-refs/refs-labelled ;;
  *) usage ;;
esac

# The output folder: new, and not inside the card folder.
case "$3" in /*) OUT=$3 ;; *) OUT=$PWD/$3 ;; esac
[ ! -e "$OUT" ] || { echo "REFUSED: $OUT already exists" >&2; exit 2; }
case "$OUT/" in "$CARD"/*) echo "REFUSED: $OUT is inside the card folder" >&2; exit 2 ;; esac

# The kit's own files, then the fixture.
( cd "$BENCH" && while read -r want f; do [ "$(sha "$f")" = "$want" ] || { echo "BENCH_SUM_MISMATCH $f" >&2; exit 1; }; done < SHA256SUMS )
need "$FIX/demo-key.bin"   eabeae51f07fe5f1adfa0ffaf2e68c76df71ec7368b5dce04efa4a535883482b
need "$FIX/weights.bin"    b824b5b1ce2346052c3cb0b67607ecc944c5684a8879fd54a0c0a183d7c0f5ce
need "$FIX/roots-tags.bin" 3ec6754f16460d8847344d513e88defa2c07e77a74f6e042964b8a695958a8ba
need "$PLAIN"              611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df
command -v verilator >/dev/null || { echo "verilator not on PATH" >&2; exit 2; }
VV=$(verilator --version | awk '{print $2}')
[ "$VV" = 5.050 ] || echo "NOTE: Verilator $VV; the references were made with 5.050" >&2

mkdir -p "$OUT/run" "$OUT/tree"
SRC=$CARD/rtl/die-source/source
for f in root-block-digests.hex silu-bf16.hex softmax-exp2.hex exp_neg_q30.memh; do ln -s "$SRC/$f" "$OUT/run/$f"; done
args=(--jobs "$JOBS")
if [ "$SHAPE" = 8x8 ]; then
  cp "$BENCH/ports-8x8.json" "$OUT/run/core.json"            # card_rank's port list: the bench's pins and their order
  args+=(--original-sv "$CARD/rtl/die-source")
else
  ln -s "$SRC" "$OUT/tree/source"
  ln -s "$CARD/rtl/die-source-16x4/card_rank_shape.sv" "$OUT/tree/card_rank_shape.sv"
  args+=(--original-sv "$OUT/tree" --rank-sv card_rank_shape.sv --pinmap "$BENCH/pinmap-16x4.json"
         --define QWEN_CARD_RANKS=16 --define QWEN_CARD_BANKS=4)
fi
export RANK_PLAINTEXT=$PLAIN RANK_CIPHERTEXT=$FIX/weights.bin RANK_TAGGED_ROOTS=$FIX/roots-tags.bin
export RANK_LAB_KEY=$FIX/demo-key.bin     # the harness's name for the key file; here the public demonstration key
export BUILD_LOCK=$OUT/build.lock PYTHONDONTWRITEBYTECODE=1
{ echo "SHAPE $SHAPE verilator $VV jobs $JOBS"; date -u +START=%FT%TZ; } > "$OUT/SETUP.txt"

for w in 49 trained; do
  extra=(); [ "$w" = trained ] && extra=(--trained)
  echo "== native $w ($(date -u +%TZ))"
  ( cd "$H" && python3 -I -B run_pin_replay.py "$OUT/run" "${args[@]}" ${extra[@]+"${extra[@]}"} ) > "$OUT/native-$w.out" 2>&1 \
    || { tail -20 "$OUT/native-$w.out"; echo "NATIVE_REPLAY FAIL $SHAPE $w" >&2; exit 1; }
  grep -E "^(PASS|LINK|TRAINED|BOUNDARY)" "$OUT/native-$w.out" || true
  rm -rf "$OUT/run/native-obj" "$OUT/run/native-trained-obj"
done
date -u +END=%FT%TZ >> "$OUT/SETUP.txt"

fail=0
for t in native-pins.hex native-trained-pins.hex native-trained-damaged-pins.hex; do
  got=$(sha "$OUT/run/$t")
  want=$(gzip -dc "$REFS/$t.gz" > "$OUT/ref-$t" && sha "$OUT/ref-$t"; rm -f "$OUT/ref-$t")
  if [ "$got" = "$want" ]; then echo "SAME $t $got"; else echo "DIFFERENT $t got $got reference $want"; fail=1; fi
done | tee "$OUT/COMPARE.txt"
grep -q DIFFERENT "$OUT/COMPARE.txt" && fail=1
if [ $fail -eq 0 ]; then echo "NATIVE_REPLAY PASS $SHAPE"; else echo "NATIVE_REPLAY FAIL $SHAPE"; exit 1; fi
