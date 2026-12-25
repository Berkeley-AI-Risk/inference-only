#!/bin/sh
# Test of control_result.sh: only a control that fails its own check may count.   sh sim/test_control_result.sh
HERE=$(cd "$(dirname "$0")" && pwd); . "$HERE/control_result.sh"
D=$(mktemp -d "${TMPDIR:-/tmp}/control.XXXXXX") || exit 1; trap 'rm -rf "$D"' EXIT; bad=0; n=0
printf 'demo | CHECK FAIL: the right one\ndemo-two | first text\ndemo-two | second text\n' > "$D/table"
t() {   # t NAME WANT(yes|no) TEXT COMMAND...: does the command's failure count as the control NAME?
  name=$1; want=$2; text=$3; shift 3; x=0; { "$@" > "$D/log" 2>&1 || x=$?; } 2>/dev/null
  if control_listed "$D/log" $x "$name" "$D/table"; then got=yes; else got=no; fi
  n=$((n + 1)); [ $got = $want ] && r=PASS || { r=FAIL; bad=1; }
  printf '%-58s %s\n' "$text: $got" $r
}
t demo yes "fails its own check" sh -c 'echo "CHECK FAIL: the right one"; exit 1'
t demo no "passes" sh -c 'echo "CHECK FAIL: the right one"; exit 0'
t demo no "fails another check" sh -c 'echo "CHECK FAIL: some other one"; exit 1'
t demo no "missing program" "$D/no-such-program"
t demo no "file that can't be run" "$D/table"
t demo no "build error" sh -c 'echo "%Error: syntax error"; exit 1'
t demo no "Python error after the text" sh -c 'echo "CHECK FAIL: the right one"; echo "Traceback (most recent call last):"; exit 1'
t demo no "killed after the text" sh -c 'echo "CHECK FAIL: the right one"; kill -9 $$'
t demo-two yes "two texts, both there" sh -c 'echo "first text"; echo "second text"; exit 2'
t demo-two no "two texts, one missing" sh -c 'echo "first text"; exit 2'
t unknown no "a control that isn't in the table" sh -c 'echo "CHECK FAIL: the right one"; exit 1'
[ $bad = 0 ] && echo "PASS: $n cases" || { echo "FAIL"; exit 1; }
