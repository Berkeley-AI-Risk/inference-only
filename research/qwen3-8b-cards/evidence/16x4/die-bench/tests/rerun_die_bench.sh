#!/usr/bin/env bash
# rerun_die_bench.sh <out_dir>
#
# Rerun the 16x4 die bench (P13) from this package and compare its traces with results/*/traces.sha256.
# It does what build_run.sh (the script as run, kept unchanged) did, without zsh and without writing
# inside the package:
#   1. lays out the source tree in <out_dir>/work: rtl/die-source/source and rtl/die-source/card, plus
#      rtl/die-source-16x4/card_rank_shape.sv and this folder's die_bench.sv;
#   2. builds it with Verilator 5.050 (-DQWEN_CARD_RANKS=16 -DQWEN_CARD_BANKS=4, +define+K3 +define+LKA_TEST);
#   3. runs the 49-edge fixture (+full) and the CLEAR fixture, each in <out_dir>/run-<name>;
#   4. compares sw-pins.txt and full-pins.hex with the hashes in results/run-<name>/traces.sha256 and writes
#      the verdict lines to <out_dir>/COMPARE.txt.
# <out_dir> must be outside the card folder and must not exist yet. Needs bash, Verilator 5.050, a C++
# compiler, and sha256sum or shasum. The build takes about 4 GB of memory with JOBS=4 (the default), and the
# traces need about 1.2 GB of disk.
set -euo pipefail
[ $# -eq 1 ] || { echo "usage: $0 <out_dir>" >&2; exit 2; }
H=$(cd "$(dirname "$0")" && pwd)
CARD=$(cd "$H/../../../.." && pwd)
case "$1" in /*) OUT=$1 ;; *) OUT=$PWD/$1 ;; esac
[ ! -e "$OUT" ] || { echo "REFUSED: $OUT already exists" >&2; exit 2; }
case "$OUT/" in "$CARD"/*) echo "REFUSED: $OUT is inside the card folder" >&2; exit 2 ;; esac
sha() { if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64; else shasum -a 256 "$1" | cut -c1-64; fi; }
command -v verilator >/dev/null || { echo "verilator not on PATH" >&2; exit 2; }
VV=$(verilator --version | awk '{print $2}')
[ "$VV" = 5.050 ] || echo "NOTE: Verilator $VV; the results were made with 5.050" >&2

W=$OUT/work
mkdir -p "$W"
cp -R "$CARD/rtl/die-source/source" "$W/source"
cp -R "$CARD/rtl/die-source/card" "$W/card"
cp "$CARD/rtl/die-source-16x4/card_rank_shape.sv" "$W/"
cp "$H/die_bench.sv" "$W/"
chmod -R u+w "$W"
srcs=()
while IFS= read -r f || [ -n "$f" ]; do [ -n "$f" ] && srcs+=("$f"); done < "$W/source/sources.f"
echo "== build ($(date -u +%TZ), Verilator $VV)"
( cd "$W/source" && verilator --binary --timing --preproc-token-limit 400000 -Wno-fatal --top-module cut_pin_tb \
    --x-initial 0 --x-assign 0 --Mdir ../obj -j "${JOBS:-4}" -I. +define+K3 +define+LKA_TEST \
    -DQWEN_CARD_RANKS=16 -DQWEN_CARD_BANKS=4 "${srcs[@]}" ../card_rank_shape.sv ../die_bench.sv ) > "$W/build.log" 2>&1 \
  || { tail -20 "$W/build.log"; echo "DIE_BENCH FAIL build" >&2; exit 1; }

fail=0
go() {
  local name=$1; shift
  local R=$OUT/run-$name
  mkdir -p "$R"
  for f in exp_neg_q30.memh root-block-digests.hex silu-bf16.hex softmax-exp2.hex; do ln -s "$W/source/$f" "$R/$f"; done
  echo "== run $name ($(date -u +%TZ))"
  ( cd "$R" && "$W/obj/Vcut_pin_tb" "$@" > run.log 2>&1 ) || true
  grep -E "PASS|FAIL|Fatal|Error|WIPED|REFUSED" "$R/run.log" | head -12 || true
  while read -r want file _; do
    if [ -f "$R/$file" ] && [ "$(sha "$R/$file")" = "$want" ]; then echo "SAME run-$name/$file $want"
    else echo "DIFFERENT run-$name/$file (reference $want)"; fi | tee -a "$OUT/COMPARE.txt"
  done < "$H/../results/run-$name/traces.sha256"
}
go 49 +fx="$H/fixture-16x4-49.hex" +full
go clear +fx="$H/fixture-16x4-clear.hex" +clear
rm -rf "$W/obj"
if grep -q DIFFERENT "$OUT/COMPARE.txt"; then fail=1; fi
if [ $fail -eq 0 ]; then echo "DIE_BENCH PASS 16x4"; else echo "DIE_BENCH FAIL 16x4"; exit 1; fi
