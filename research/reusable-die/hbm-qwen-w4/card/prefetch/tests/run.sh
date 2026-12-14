#!/bin/sh
set -eu
cd "$(dirname "$0")"
scratch=$(mktemp -d "${1:?provide an existing scratch directory}/bench.XXXXXX")
scratch=$(cd "$scratch" && pwd)
for n in 27 1; do
    verilator --cc --exe --build -j 1 --top-module observe -GOPENERS="$n" \
        --Mdir "$scratch/$n" "$PWD/../q533_history.sv" "$PWD/stubs.sv" \
        "$PWD/observe.sv" "$PWD/check.cpp" -CFLAGS '-std=c++17' >"$scratch/build-$n.log"
    printf 'OPENERS=%s ' "$n"
    "$scratch/$n/Vobserve"
done
