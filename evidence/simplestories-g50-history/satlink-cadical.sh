#!/bin/sh
# SATLINK checks the normalized LRAT proof inside ACL2.
set -u
raw="$1.raw.lrat"
case "$G50_PRESET" in
    --plain|--unsat) ;;
    *) exit 1 ;;
esac
"$G50_CADICAL" -q "$G50_PRESET" --lrat --no-binary "$1" "$raw"
status=$?
if test "$status" -eq 20; then
    "$G50_PYTHON" -I -S -B ./normalize-lrat.py "$raw" "$1.lrat" || exit 1
fi
exit "$status"
