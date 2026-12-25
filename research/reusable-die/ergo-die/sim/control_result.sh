# Read by the test runners with ". control_result.sh". A control is a deliberately broken copy, or a test that has to fail.
# It counts only if it fails its own check. A missing program, a failed build, a crash or a script error also ends with
# an error, and must not pass for the expected failure.
#
# control_right LOG STATUS TEXT...: true if the exit status is an ordinary failure (1 to 125; 126 and 127 mean that the
# program didn't start, higher values that it was killed), the log holds every TEXT, and no Python traceback.
control_right() {
  cr_log=$1; cr_x=$2; shift 2
  case "$cr_x" in ""|*[!0-9]*) return 1 ;; esac
  [ "$cr_x" -ge 1 ] && [ "$cr_x" -le 125 ] && [ $# -ge 1 ] && [ -r "$cr_log" ] || return 1
  if grep -q "^Traceback (most recent call last)" "$cr_log"; then return 1; fi
  for cr_t in "$@"; do [ -n "$cr_t" ] && grep -qF -- "$cr_t" "$cr_log" || return 1; done
}
# control_listed LOG STATUS NAME TABLE: the same with the texts that TABLE gives for NAME, one "NAME | TEXT" on a line.
# A control without a line in the table is never right.
control_listed() {
  cl_t=$(awk -v n="$3 | " 'index($0, n) == 1 {print substr($0, length(n) + 1)}' "$4")
  [ -n "$cl_t" ] || return 1
  while IFS= read -r cl_l; do control_right "$1" "$2" "$cl_l" || return 1; done <<END
$cl_t
END
}
