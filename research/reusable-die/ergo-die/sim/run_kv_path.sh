#!/bin/sh
# The attention cache test: sh sim/run_kv_path.sh BUILD_DIR RESULTS_DIR
# Eight lanes, a window of 16, a context of 64, two users, with real encryption, history check and attention.
# It makes the vectors (golden/kv_path_vectors.py, needs NumPy), builds sim/tb_kv_path.cpp twice with
# sim/build_kv_path.sh (the die's path, and a changed copy: its history check always says yes, it
# accepts a repeated random draw, and a reset clears its count of key setups) and runs the cases below.
# Every line of RESULTS_DIR/SUMMARY.txt must end in PASS. A CONTROL line passes when the changed copy fails its case,
# and fails it in the named check.
set -e
HERE=$(cd "$(dirname "$0")" && pwd); . "$HERE/control_result.sh"; [ $# = 2 ] || { echo "usage: sh sim/run_kv_path.sh BUILD_DIR RESULTS_DIR"; exit 2; }
mkdir -p "$1" "$2"; B=$(cd "$1" && pwd); O=$(cd "$2" && pwd); PY=${PY:-python3}; S="$O/SUMMARY.txt"; : > "$S"
for s in 1 2; do "$PY" -B "$HERE/../golden/kv_path_vectors.py" "$B/v$s.bin" --steps 69 --users 2 --join 5 --ctx 64 --seed $s > "$O/vectors$s.log"; done
sh "$HERE/build_kv_path.sh" "$B/die" > "$O/build.log" 2>&1 || { cat "$O/build.log"; exit 1; }
sh "$HERE/build_kv_path.sh" "$B/changed" nohistory+redraw+epochreset > "$O/build-changed.log" 2>&1 || { cat "$O/build-changed.log"; exit 1; }
bad=0
run() {   # run BUILD OPTIONS...: exit status in $x, log name in $n
  b=$1; shift; n="$b$(echo "$*" | tr -d ' ' | tr -c 'a-zA-Z0-9_\n' '-')"
  x=0; (cd "$B/$b" && ./Vkv_path_test_top "$B/v1.bin" --old "$B/v2.bin" "$@") > "$O/$n.log" 2>&1 || x=$?
}
say() { [ $r = PASS ] || bad=1; printf '%-96s %s\n' "$1" $r >> "$S"; }
t() {   # t BUILD TEXT OPTIONS...: the case must pass
  build=$1; text=$2; shift 2; run "$build" "$@"
  if [ $x = 0 ] && grep -q "^KVPATH .* PASS" "$O/$n.log"; then r=PASS; else r=FAIL; fi; say "$text ($*)"
}
c() {   # c BUILD TEXT CHECK OPTIONS...: the case must fail, in the named check. A build or run error isn't a result
  build=$1; text=$2; why=$3; shift 3; run "$build" "$@"
  if control_right "$O/$n.log" $x "CHECK FAILED: $why" "KVPATH "; then r=PASS; else r=FAIL; fi; say "$text ($*)"
}
t die "honest decode, 69 steps, two users"
for i in 0 1 2 3; do
  t die "changed K row refused" --neg tamper_k --at 20 --trial $i
  t die "changed V row refused" --neg tamper_v --at 20 --trial $i
  t die "two rows exchanged, refused" --neg swap_pos --at 20 --trial $i
  t die "changed row sealed again with the correct key, refused" --neg reseal_bad --at 20 --trial $i
  t die "unchanged row sealed again, accepted" --neg reseal_same --at 20 --trial $i
  t die "two sessions, then reset, same seed: another key, old record doesn't open" --neg wipe_then_reset --at 20 --trial $i
  c changed "CONTROL, key count cleared by the reset: two sessions, then reset" "the key after the reset isn't session 1's key" --neg wipe_then_reset --at 20 --trial $i
  t die "power cycle, same seed: old row with a valid tag refused" --neg power_old_row --at 20 --trial $i
  c changed "CONTROL, no history check: resealed row" "the step with the changed row does not complete" --neg reseal_bad --at 20 --trial $i
  c changed "CONTROL, no history check: old row" "the step that reads the old row does not complete" --neg power_old_row --at 20 --trial $i
done
t die "row of an earlier session refused" --neg stale_gen --at 20
t die "power cycle, same seed: next session decodes" --neg power_no_change --at 20
t die "power cycle, same seed: going on with all the old rows refused" --neg power_resume --at 20
t die "one session, then reset, same seed: fault before the keys are ready" --neg reset_same_seed --at 20
t die "reset, new seed: next session decodes" --neg reset_new_seed --at 20
c changed "CONTROL, repeated draw not refused: reset, same seed" "the die doesn't use a key made from a repeated draw" --neg reset_same_seed --at 20
t changed "changed copy, honest decode"
cat "$S"; [ $bad = 0 ] && echo "ATTENTION CACHE: PASS" || { echo "ATTENTION CACHE: FAIL"; exit 1; }
