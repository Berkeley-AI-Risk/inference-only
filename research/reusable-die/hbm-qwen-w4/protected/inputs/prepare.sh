#!/bin/sh
# Generate public simulation fixtures only.
set -eu
umask 077
if [ "$#" -ne 2 ]; then
    echo 'usage: sh inputs/prepare.sh IMAGE EMPTY_SCRATCH_DIRECTORY' >&2
    exit 2
fi
image=$1
b=$2
here=$(cd "$(dirname "$0")" && pwd)
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
PYTHON=${PYTHON:-python3}
"$PYTHON" -B "$here/image.py" "$image" "$b"
"${CXX:-c++}" -O2 -std=c++17 "$here/grants.cpp" -I"$here/../../card/transport" \
    $(pkg-config --cflags --libs libcrypto) -o "$b/grants"
(cd "$b" && ./grants)
"$PYTHON" -B "$here/checkpoint.py" "$image" "$b"
"$PYTHON" -B "$here/check.py" "$b"
