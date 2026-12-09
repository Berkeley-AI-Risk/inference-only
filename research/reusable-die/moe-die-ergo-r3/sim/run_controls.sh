#!/bin/sh
# Build and run every controls test of revision 2 (worker the design team), controls included.
#   sh run_controls.sh BUILD_ROOT RESULTS_DIR
# BUILD_ROOT: an empty folder outside the repo (paths without spaces). RESULTS_DIR: where the logs and SUMMARY.txt go.
# About 30 minutes on the main Studio under load; single-threaded runs, builds with JOBS (default 4) threads.
set -e
HERE=$(cd "$(dirname "$0")" && pwd); B=$1; OUT=$2
mkdir -p "$B" "$OUT"; OUT=$(cd "$OUT" && pwd)
BC="$HERE/build_controls.sh"
SUM="$OUT/SUMMARY.txt"; : > "$SUM"
# rec NAME EXPECT(pass|fail) LOG CMD...: run a test, record whether its result is the expected one
rec() {
  n=$1; e=$2; l=$3; shift 3
  if "$@" > "$OUT/$l" 2>&1; then r=pass; else r=fail; fi
  if [ "$r" = "$e" ]; then ok=OK; else ok=UNEXPECTED; fi
  printf '%-44s expected %-4s got %-4s %s\n' "$n" "$e" "$r" "$ok" >> "$SUM"
}
{ date -u; uname -mrs; verilator --version; yosys -V 2>/dev/null || true; python3 --version; } > "$OUT/versions.txt" 2>&1
(cd "$HERE/.." && shasum -a 256 rtl/ergo_controls.sv rtl/ergo_page_open.sv rtl/ergo_page_open.diff rtl/ergo_stream_lane_open.sv \
   sim/build_controls.sh sim/run_controls.sh sim/tb_controls_lane.cpp sim/tb_controls_ring.cpp sim/tb_open_equiv.cpp \
   sim/open_equiv_top.sv sim/controls_ring.sv sim/gen_controls_vectors.py sim/check_no_weight_write.py \
   rtl/ergo_die.sv rtl/ergo_stream_lane.sv rtl/ergo_attention.sv) > "$OUT/sources.sha256"
(cd "$HERE/../copied/hardened" && shasum -a 256 -c ../hardened-SHA256SUMS) > "$OUT/hardened-copies-check.txt" 2>&1

# lint
sh "$BC" "$B/lint" lint > "$OUT/lint.txt" 2>&1
cp "$B/lint/lint-controls.log" "$B/lint/lint-lane.log" "$OUT/"

# (a) the opener at 1,024 beats is the hardened opener, clock for clock
for v in 1 0; do
  sh "$BC" "$B/equiv$v" equiv$v > /dev/null
  rec "equiv: ergo_page_open(1024) = hardened, VB=$v" pass equiv$v.log sh -c "cd '$B/equiv$v' && ./Vopen_equiv_top"
done
# controls (revision 3): a wrong iterative key expansion, or START_H not waiting for it, must break the equivalence
for m in xrot xnowait; do
  sh "$BC" "$B/m-$m" equiv1 $m > /dev/null
  rec "CONTROL equiv mutant $m (VB=1)" fail ctl-equiv1-$m.log sh -c "cd '$B/m-$m' && ./Vopen_equiv_top"
done
# (a) pages with a wrong tag, MODEL, LAYOUT, page number or payload never reach a MAC (both opener arms)
for v in 1 0; do
  sh "$BC" "$B/lane$v" lane$v > /dev/null
  L="$B/lane$v/Vergo_stream_lane_open"
  rec "lane VB=$v honest stream + ring sweep" pass lane$v-honest.log $L --wipe
  for t in tag model layout page payload; do
    for p in 0 14; do
      rec "lane VB=$v tamper $t page $p" pass lane$v-$t-p$p.log $L --tamper $t --page $p --expect-fault --quiet
    done
  done
  for r in 1.0 0.5859; do rec "lane VB=$v stream rate $r" pass lane$v-stream-r$r.log $L --layout stream --pages 200 --rate $r --quiet; done
done
# sensitivity: receive queue of 64 beats (credit-bound at latency 120)
RXQ=64 sh "$BC" "$B/lane1-q64" lane1 > /dev/null
rec "lane VB=1 RXQ=64 stream rate 0.5859" pass lane1-q64-stream.log "$B/lane1-q64/Vergo_stream_lane_open" --layout stream --pages 200 --quiet
# control: release before the tag check -> the tampered page reaches the MAC
sh "$BC" "$B/m-early" lane1 early_release > /dev/null
for t in tag model layout; do
  rec "CONTROL lane mutant early_release, $t" fail ctl-early-$t.log "$B/m-early/Vergo_stream_lane_open" --tamper $t --page 14 --expect-fault --quiet
done

# (b) no token without admission, weight key, link and operating permission; DENY, lane fault, die fault
sh "$BC" "$B/ring" ring > /dev/null
rec "ring: E1-E4 over S0-S4 (8 dies)" pass ring.log sh -c "cd '$B/ring' && ./Vcontrols_ring"
for m in egress_open run_admit_only key_no_admit dp_permit_rune dp_permit_nolink dp_permit_late dp_permit_zero; do
  sh "$BC" "$B/m-$m" ring $m > /dev/null
  rec "CONTROL ring mutant $m" fail ctl-ring-$m.log sh -c "cd '$B/m-$m' && ./Vcontrols_ring"
done

# (c) no write path from the datapath to memory, and one write bus (K/V records) fenced to [KV_LO, KV_HI)
rec "no-write structural check" pass nowrite.log python3 -B "$HERE/check_no_weight_write.py" "$HERE/../rtl"
for m in write_port data_addr second_bus kv_unfenced kv_fence_port; do
  rec "CONTROL no-write mutant $m" fail ctl-nowrite-$m.log python3 -B "$HERE/check_no_weight_write.py" "$HERE/../rtl" --mutant $m
done
date -u >> "$OUT/versions.txt"
echo "$(grep -c ' OK$' "$SUM") of $(wc -l < "$SUM" | tr -d ' ') results as expected" >> "$SUM"
cat "$SUM"

if grep -q UNEXPECTED "$SUM"; then exit 1; fi
