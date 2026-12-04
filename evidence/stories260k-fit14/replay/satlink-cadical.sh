#!/bin/sh
# ACL2 rechecks the LRAT proof before accepting each UNSAT result.
set -u
test "$(cadical --version)" = "3.0.0" || exit 1
cnf=$1
raw="$cnf.raw.lrat"
cadical -q --plain --lrat --no-binary "$cnf" "$raw"
status=$?
if test "$status" -eq 20; then
    python3 normalize-lrat.py "$raw" "$cnf.lrat" || exit 1
fi
exit "$status"
