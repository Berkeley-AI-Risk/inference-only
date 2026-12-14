#!/bin/sh
# Set OPENROAD to the recorded ARM64 OpenROAD executable.
# Usage: sh run.sh PUBLIC_TREE PINNED_PLATFORM NEW_SCRATCH
set -eu
pub=$(cd "$1" && pwd)
platform=$(cd "$2" && pwd)
mkdir "$3"
work=$(cd "$3" && pwd)
cd "$(dirname "$0")"
flow=$(cd ../../integrated/timing && pwd)
export FLOW="$flow" LIBERTY_DIR="$platform/lib" TECH="$platform/tech" OMP_NUM_THREADS=1
test "$(shasum -a 256 "$OPENROAD" | cut -d' ' -f1)" = d010ec6ca311ba976e31c6786d34daeebb7da5c620a786f31690f5d384cbe23f
here=$PWD
for block in project adapter window; do
    out="$work/$block"
    python3 -B map.py "$pub" "$platform" "$out" "$block"
    (
        cd "$out"
        "$OPENROAD" -threads 1 -no_init -exit "$flow/layout.tcl" > layout.log 2>&1
        "$OPENROAD" -threads 1 -no_init -exit "$flow/readback.tcl" > readback.log 2>&1
        if test "$block" != project; then
            "$OPENROAD" -threads 1 -no_init -exit "$here/address.tcl" > address.log 2>&1
        fi
    )
    python3 -B collect.py "$out" "$out" "$work/results/$block"
done
