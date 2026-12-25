#!/bin/sh
# Start-up with a full-size root table: does a die built with default settings start?
#   sh sim/run_start.sh BUILD_ROOT RESULTS_DIR
# sim/start_ring.sv: eight real ergo_controls on one ring, default settings, synthetic tables of 141,312 entries
# (138 blocks, 4.5 MB: a 64-layer Ergo die). Board and lease authority in sim/tb_start_ring.cpp.
# The mutant short_deadline (deadline 2^21, build check taken out) is a control: its sessions must end without a start.
# First the build check on PIN_RUN_AT (lint only), then the simulations. STEPS=check runs the first part alone.
# Environment: JOBS (default 2), CXX (default c++), OPT_FAST (default -O2), PY.
# Eight simulations of up to 5.2 million clocks are run, one after the other.
set -e
HERE=$(cd "$(dirname "$0")" && pwd); B=$1; OUT=$2; PY=${PY:-python3}
mkdir -p "$B" "$OUT"; B=$(cd "$B" && pwd); OUT=$(cd "$OUT" && pwd); SUM="$OUT/SUMMARY.txt"; : > "$SUM"
FULL=141312
row() { printf '%-74s %s\n' "$1" "$2" | tee -a "$SUM"; }
{ date -u; verilator --version; ${CXX:-c++} --version | head -1; } > "$OUT/versions.txt"
(cd "$HERE/.." && shasum -a 256 rtl/ergo_controls.sv sim/start_ring.sv sim/tb_start_ring.cpp sim/gen_start_table.py sim/run_start.sh \
   sim/ergo_live_authority_sim.sv) > "$OUT/source-hashes.txt"
CTL=$(sed -n 's/^CTL="\(.*\)"$/\1/p' "$HERE/build_controls.sh")
W="-Wno-fatal -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC -Wno-UNOPTFLAT -Wno-PINCONNECTEMPTY -Wno-PINMISSING -Wno-UNUSEDSIGNAL -Wno-DECLFILENAME -Wno-MULTIDRIVEN -Wno-SYNCASYNCNET -Wno-CMPCONST"
src() {   # src DIR: the sources (the paths of the tree may have spaces)
  mkdir -p "$1/src"
  cp "$HERE"/../copied/hardened/*.sv "$HERE"/../copied/hardened/*.svh "$HERE"/../rtl/*.sv "$HERE"/../rtl/*.svh "$HERE/ergo_live_authority_sim.sv" \
     "$HERE/start_ring.sv" "$HERE/tb_start_ring.cpp" "$1/src/"
  "$PY" -B "$HERE/patch_gather_lane.py" "$1/src" > /dev/null
}
FILES=""; for f in $CTL; do FILES="$FILES src/$f"; done

# ---- the build check: a deadline that cannot cover the build's own table is refused ----
src "$B/check"
lint() {  # lint NAME EXPECT(accepted|refused) ARGS...
  n=$1; e=$2; shift 2; g=accepted
  (cd "$B/check" && verilator --lint-only $W -Isrc $FILES --top-module ergo_controls -GLINK_EMULATION=1 -GLINK_POSITION=0 "$@") > "$OUT/check.log" 2>&1 || g=refused
  why=$(sed -n 's/.*USERFATAL: [^ ]* //p' "$OUT/check.log" | head -1)
  if [ $g = refused ] && ! grep -q "ergo_pin_run_at_too_small_for_root_pages" "$OUT/check.log"; then g="failed for another reason"; fi
  row "check: $n" "expected $e, got $g $([ "$g" = "$e" ] && echo OK || echo UNEXPECTED)"
  if [ -n "$why" ]; then echo "    $why" | tee -a "$SUM"; fi
}
lint "defaults, $FULL entries (64 layers)" accepted -GROOT_PAGES=$FULL
lint "2^21, $FULL entries" refused -GROOT_PAGES=$FULL "-GPIN_RUN_AT=64'd2097152"
MIN=$(sed -n 's/.*at least \([0-9]*\).*/\1/p' "$OUT/check.log" | head -1)
lint "$MIN, $FULL entries" accepted -GROOT_PAGES=$FULL "-GPIN_RUN_AT=64'd$MIN"
lint "$((MIN - 1)), $FULL entries" refused -GROOT_PAGES=$FULL "-GPIN_RUN_AT=64'd$((MIN - 1))"
lint "$MIN, one block more ($((FULL + 1024)) entries)" refused -GROOT_PAGES=$((FULL + 1024)) "-GPIN_RUN_AT=64'd$MIN"
# the largest table the default deadline takes, and one block more
lo=138; hi=400
while [ $((hi - lo)) -gt 1 ]; do
  m=$(( (lo + hi) / 2 ))
  if (cd "$B/check" && verilator --lint-only $W -Isrc $FILES --top-module ergo_controls -GLINK_EMULATION=1 -GLINK_POSITION=0 -GROOT_PAGES=$((m * 1024))) > /dev/null 2>&1
  then lo=$m; else hi=$m; fi
done
lint "defaults, the largest table ($lo blocks, $((lo * 1024)) entries)" accepted -GROOT_PAGES=$((lo * 1024))
lint "defaults, one block more ($hi blocks)" refused -GROOT_PAGES=$((hi * 1024))
lint "bench 655,360 with a two-layer table (6,144 entries)" accepted -GROOT_PAGES=6144 "-GPIN_RUN_AT=64'd655360"
lint "bench 655,360 with $FULL entries" refused -GROOT_PAGES=$FULL "-GPIN_RUN_AT=64'd655360"
rm -f "$OUT/check.log"
if grep -q UNEXPECTED "$SUM"; then echo "build check failed"; exit 1; fi
[ "${STEPS:-all}" != check ] || exit 0

# ---- simulations ----
build() {  # build NAME PAGES0 PAGESN [verilator args]
  n=$1; p0=$2; pn=$3; shift 3
  (cd "$B/$n" && "$PY" -B "$HERE/gen_start_table.py" $p0 0 && "$PY" -B "$HERE/gen_start_table.py" $pn N &&
   verilator --cc --exe -O3 --x-assign fast --x-initial fast $W -Isrc --top-module start_ring -Mdir obj -GPAGES0=$p0 -GPAGESN=$pn "$@" \
     $FILES src/ergo_live_authority_sim.sv src/start_ring.sv ../src/tb_start_ring.cpp -CFLAGS "-O2 -std=c++17") > "$OUT/build-$n.log" 2>&1
  (cd "$B/$n/obj" && make -f Vstart_ring.mk -j ${JOBS:-2} ${CXX:+CXX=$CXX LINK=$CXX} ${MKARGS:-} OPT_FAST="${OPT_FAST:--O2}" OPT_SLOW=-O0) >> "$OUT/build-$n.log" 2>&1
}
sim() {    # sim BUILD LOG TEXT ARGS...
  b=$1; l=$2; x=$3; shift 3
  if (cd "$B/$b" && ./obj/Vstart_ring "$@") > "$OUT/$l.log" 2>&1; then g="as expected OK"; else g="UNEXPECTED"; fi
  row "sim: $x" "$g"
}
src "$B/short"
"$PY" -B - "$B/short/src/ergo_controls.sv" <<'PY'
import sys
s = open(sys.argv[1]).read()
for a, b in (("parameter longint PIN_RUN_AT       = 64'd4194304", "parameter longint PIN_RUN_AT       = 64'd2097152"),
             ("if (PIN_RUN_AT < PIN_RUN_MIN) begin: bad_run_clock", "if (1'b0) begin: bad_run_clock")):
    assert s.count(a) == 1, a
    s = s.replace(a, b)
open(sys.argv[1], "w").write(s)
PY
src "$B/full"; src "$B/mixed"; src "$B/floor"
build short $FULL $FULL
build full $FULL $FULL
build mixed $FULL 8
build floor $FULL $FULL "-DSTART_PIN_RUN_AT=64'd$MIN"
sim short short-deadline "control: mutant short_deadline: every session ends without a start" --expect end --run-on 1000000
sim full full-default "default settings: run_enable at PIN_RUN_AT + 2, link bound after the key" --expect start
sim full full-early "the same, link bound during the table" --expect start --bind early
sim full full-tag-last "the same, authority answers 1,000 clocks before the deadline" --expect start --tag-at 4193304
sim full full-tag-late "control: authority answers after the deadline: ends" --expect end --tag-at 4194305 --run-on 200000
sim full full-slow-feed "control: the board sends the table at half the hash rate: ends" --expect end --feed 74 --run-on 200000
sim mixed mixed "die 0 full table, the others 8 entries and bound 2.6 million clocks earlier" --expect start
sim floor floor "deadline $MIN (the check's minimum), wipe reported as late as allowed" --expect start --erase-at 16382
if grep -q UNEXPECTED "$SUM"; then exit 1; fi
