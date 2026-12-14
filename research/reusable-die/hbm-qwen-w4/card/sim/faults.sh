#!/bin/sh
# Use the same four-die executable as the numerical benchmark.
set -eu
if [ "$#" -ne 5 ]; then
    echo "usage: sh faults.sh BINARY IMAGE_DIR SHORT_GRANT REF_DIR NEW_LOG_DIR" >&2
    exit 2
fi
bin=$1
image=$2
grant=$3
ref=$4
logs=$5
mkdir "$logs"
cd "$image"
for control in duplicate revoke clear por bad-grant bad-page bad-address bad-weight bad-kv stale-kv; do
    if ! "$bin" "$control" "$grant" "$ref" >"$logs/$control.log" 2>"$logs/$control.err"; then
        tail -5 "$logs/$control.err" >&2
        exit 1
    fi
    if grep -q '^TOKEN ' "$logs/$control.log"; then exit 1; fi
    grep "^PASS $control" "$logs/$control.err"
done
