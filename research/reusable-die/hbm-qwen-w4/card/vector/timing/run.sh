#!/bin/sh
# Rebuild one TT comparison in a new absolute directory using a single thread.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
flow=$(cd "$here/../../../integrated/timing" && pwd)
public=${1:?public checkout}
platform=${2:?absolute platform folder with tech and lib}
out=${3:?new absolute scratch directory}
slice=${4:?ordered, scale, mean or quant}
shift 4
export LIBERTY_DIR="$platform/lib" TECH="$platform/tech" OMP_NUM_THREADS=1
test "$(shasum -a 256 "$OPENROAD" | cut -d' ' -f1)" = d010ec6ca311ba976e31c6786d34daeebb7da5c620a786f31690f5d384cbe23f
python3 -B "$here/map.py" "$public" "$platform" "$out" "$slice" "$@"
cd "$out"
"$OPENROAD" -threads 1 -no_init -exit "$flow/layout.tcl" > layout.log 2>&1
"$OPENROAD" -threads 1 -no_init -exit "$here/readback.tcl" > readback.log 2>&1
python3 -B "$here/collect.py" "$out" "$out" "$out/reports"
