#!/bin/sh
set -eu
if test "$#" != 2; then
    echo "Usage: OPENROAD=/absolute/path/to/openroad sh run.sh PLATFORM NEW_OUTPUT" >&2
    exit 1
fi
: "${OPENROAD:?Set OPENROAD to the pinned native executable}"
case "$OPENROAD" in /*) ;; *) echo "Use an absolute path to OpenROAD" >&2; exit 1;; esac
test "$(sha256sum "$OPENROAD" | cut -d' ' -f1)" = d010ec6ca311ba976e31c6786d34daeebb7da5c620a786f31690f5d384cbe23f
here=$(cd "$(dirname "$0")" && pwd)
platform=$(cd "$1" && pwd)
export TECH="$platform/tech" LIBERTY_DIR="$platform/lib" OMP_NUM_THREADS=1
python3 -B "$here/stage.py" "$platform" "$2"
cd "$2"
python3 -B "$here/check_transfer.py" "$platform" . > transfer-check.txt
"$OPENROAD" -threads 1 -no_init -exit "$PWD/flow/layout.tcl" > layout.log 2>&1
"$OPENROAD" -threads 1 -no_init -exit "$PWD/flow/readback.tcl" > readback.log 2>&1
python3 -B "$here/collect.py" --collect "$PWD" --results "$PWD/results"
