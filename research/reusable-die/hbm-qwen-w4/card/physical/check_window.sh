#!/bin/sh
# Generate and verify the latency-preserving HBM decoder alternative.
set -eu
mkdir "$1"
out=$(cd "$1" && pwd)
cd "$(dirname "$0")"
python3 -B window.py "$out/window" > "$out/proof.log"
grep 'SAT proof finished' "$out/proof.log"
grep '^[ ]*\\addr ' "$out/proof.log"
for shape in baseline window; do
    sv="$PWD/../memory/q533_hbm.sv"
    if test "$shape" = window; then sv="$out/window/q533_hbm.sv"; fi
    verilator --cc --exe --build -j "${JOBS:-2}" --Mdir "$out/$shape-build" --top-module q533_hbm \
        -GWEIGHT_BEATS=19678976 "$sv" "$PWD/../memory/tb_hbm.cpp" -CFLAGS '-std=c++17' \
        > "$out/$shape-build.log" 2>&1
    "$out/$shape-build/Vq533_hbm" > "$out/$shape-run.log"
done
cmp "$out/baseline-run.log" "$out/window-run.log"
cat "$out/window-run.log"
