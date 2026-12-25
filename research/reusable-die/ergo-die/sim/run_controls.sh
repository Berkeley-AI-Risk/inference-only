#!/bin/sh
# Build and run every controls test, negative controls included, and the hardening tests: token pairs, lease, rate limiter, fault counter.
#   sh run_controls.sh BUILD_ROOT RESULTS_DIR
# BUILD_ROOT: an empty folder outside the repo (paths without spaces). RESULTS_DIR: where the logs and SUMMARY.txt go.
# The route-independent link flits row takes about 45 minutes.
# The whole run takes hours: it makes more than 60 builds (its start and end
# times are in versions.txt). Single-threaded runs, builds with JOBS (default 4) threads.
set -e
HERE=$(cd "$(dirname "$0")" && pwd); B=$1; OUT=$2
mkdir -p "$B" "$OUT"; OUT=$(cd "$OUT" && pwd)
BC="$HERE/build_controls.sh"
SUM="$OUT/SUMMARY.txt"; : > "$SUM"
. "$HERE/control_result.sh"
# rec NAME EXPECT(pass|fail) LOG CMD...: run a test, record whether its result is the expected one. A control (fail) also
# has to fail its own check: the text for its log in control-reasons.txt. Any other error is recorded as "error".
rec() {
  n=$1; e=$2; l=$3; shift 3; x=0
  "$@" > "$OUT/$l" 2>&1 || x=$?
  if [ $x = 0 ]; then r=pass; else r=fail; fi
  if [ "$e$r" = failfail ] && ! control_listed "$OUT/$l" $x "${l%.log}" "$HERE/control-reasons.txt"; then r=error; fi
  if [ "$r" = "$e" ]; then ok=OK; else ok=UNEXPECTED; fi
  printf '%-44s expected %-4s got %-5s %s\n' "$n" "$e" "$r" "$ok" >> "$SUM"
}
{ date -u; uname -mrs; verilator --version; yosys -V 2>/dev/null || true; python3 --version; } > "$OUT/versions.txt" 2>&1
(cd "$HERE/.." && shasum -a 256 rtl/ergo_controls.sv rtl/ergo_wkey_kdf.sv sim/wkey_kdf.py sim/build_wkey_kdf.sh \
   sim/wkey_kdf_unit_top.sv sim/tb_wkey_kdf.cpp rtl/ergo_page_open.sv rtl/ergo_page_open.diff rtl/ergo_stream_lane_open.sv \
   sim/build_controls.sh sim/run_controls.sh sim/control_result.sh sim/control-reasons.txt sim/tb_controls_lane.cpp sim/tb_controls_ring.cpp sim/tb_open_equiv.cpp \
   sim/open_equiv_top.sv sim/controls_ring.sv sim/gen_controls_vectors.py sim/check_no_weight_write.py \
   sim/check_route_timing.py sim/tb_hide.cpp sim/hide_routes.py sim/build_hide.sh \
   sim/hide_lane_mac_model.sv sim/token_shapes.py sim/sched_rom.py sim/build_link.sh \
   sim/link_ring.sv sim/tb_link_ring.cpp rtl/ergo_gather_seq.sv \
   rtl/link_share_bind_ov.sv rtl/link_bind_hash.sv \
   rtl/ergo_die.sv rtl/ergo_stream_lane.sv rtl/ergo_attention.sv \
   rtl/ergo_kv_digest.sv rtl/ergo_kv_ao_guard.sv rtl/ergo_kv_path.sv rtl/ergo_vec.sv rtl/ergo_die_dp.sv sim/tb_kv_response.sv sim/kv_classes.py \
   sim/build_kv_path.sh sim/tb_kv_path.cpp sim/kv_prefill.vlt sim/kv_digest_model.h sim/tb_kv_row_check.sv sim/tb_kv_length.sv golden/kv_path_vectors.py \
   rtl/ergo_fault_counter.sv rtl/ergo_die_top.sv sim/ergo_live_authority_sim.sv sim/tb_ctl_harden.cpp sim/tb_fault_counter.cpp \
   sim/ctl_harden.vlt sim/ctl_frames.vlt sim/pin_model.h sim/check_fault_line.py sim/build_entropy_share.sh sim/tb_entropy_share.cpp sim/sweep_entropy_share.sh) > "$OUT/sources.sha256"
(cd "$HERE/../copied/hardened" && shasum -a 256 -c ../hardened-SHA256SUMS) > "$OUT/hardened-copies-check.txt" 2>&1

# lint
sh "$BC" "$B/lint" lint > "$OUT/lint.txt" 2>&1
cp "$B/lint/lint-controls.log" "$B/lint/lint-lane.log" "$OUT/"

# the actual consumer and run deadline, including a stalled full-length schedule.
RB=$(cd "$B" && pwd)/response
verilator --cc --main --exe --timing --top-module tb_kv_response --Mdir "$RB" \
    "$HERE/../rtl/ergo_kv_digest.sv" "$HERE/../rtl/ergo_kv_ao_guard.sv" "$HERE/tb_kv_response.sv" > "$OUT/response-build.log" 2>&1
make -j"${JOBS:-2}" -C "$RB" CURDIR="$RB" -f Vtb_kv_response.mk >> "$OUT/response-build.log" 2>&1
rec "K/V response and deadlines" pass response.log "$RB/Vtb_kv_response"
test "$r" = pass

# the datapath and link status classes through the actual fault counter.
CB=$(cd "$B" && pwd)/classes
mkdir -p "$CB"
python3 -B "$HERE/kv_classes.py" > "$CB/tb_kv_classes.sv"
verilator --cc --main --exe --timing --top-module tb_kv_classes --Mdir "$CB" \
    "$HERE/../rtl/ergo_fault_counter.sv" "$CB/tb_kv_classes.sv" > "$OUT/classes-build.log" 2>&1
make -j"${JOBS:-2}" -C "$CB" CURDIR="$CB" -f Vtb_kv_classes.mk >> "$OUT/classes-build.log" 2>&1
rec "K/V class counts" pass classes.log "$CB/Vtb_kv_classes"
test "$r" = pass

# full-width ordinary row parity and an honest prefilled prefix.
PB=$(cd "$B" && pwd)/history
mkdir "$PB"
sed -n '/^module ergo_kv_attn_guard #/,$p' "$HERE/../rtl/ergo_kv_digest.sv" > "$PB/length.sv"
iverilog -g2012 -s tb_kv_length -o "$PB/length.vvp" "$PB/length.sv" "$HERE/tb_kv_length.sv"
rec "K/V R14 length load and hold" pass length.log vvp "$PB/length.vvp"
test "$r" = pass
sed -n '/^module ergo_kv_row_check #/,$p' "$HERE/../rtl/ergo_kv_path.sv" > "$PB/rows.sv"
iverilog -g2012 -s tb_kv_row_check -o "$PB/rows.vvp" "$PB/rows.sv" "$HERE/tb_kv_row_check.sv"
rec "K/V newest rows" pass rows.log vvp "$PB/rows.vvp"
test "$r" = pass
python3 -B "$HERE/../golden/kv_path_vectors.py" "$PB/path.bin" --ap 4 --win 16 --steps 69 --ctx 64 --users 2 --join 5
PREFILL=1 HIER=1 JOBS=${JOBS:-2} sh "$HERE/build_kv_path.sh" "$PB/path" > "$OUT/prefill-build.log" 2>&1
(cd "$PB/path" && ./Vkv_path_test_top "$PB/path.bin" --prefill 30) > "$OUT/prefill.log" 2>&1
printf '%-44s expected pass got pass OK\n' "K/V reference prefill" >> "$SUM"

# (a) the opener at 1,024 beats is the hardened opener, clock for clock
for v in 1 0; do
  sh "$BC" "$B/equiv$v" equiv$v > /dev/null
  rec "equiv: ergo_page_open(1024) = hardened, VB=$v" pass equiv$v.log sh -c "cd '$B/equiv$v' && ./Vopen_equiv_top"
done
# controls: a wrong iterative key expansion, or START_H not waiting for it, must break the equivalence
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
for m in egress_open run_admit_only key_no_admit kdf_bypass dp_permit_rune dp_permit_nolink dp_permit_late dp_permit_zero; do
  sh "$BC" "$B/m-$m" ring $m > /dev/null
  rec "CONTROL ring mutant $m" fail ctl-ring-$m.log sh -c "cd '$B/m-$m' && ./Vcontrols_ring"
done
# the status pins from end_q and the public session clock (X2, X4); each mutant also runs on
# harden pins below
for m in pin_run_early end_no_fault end_no_hold pin_old_fault; do
  sh "$BC" "$B/m-$m" ring $m > /dev/null      # built outside rec: a stale mutant stops the run
  rec "CONTROL ring mutant $m" fail ctl-ring-$m.log sh -c "cd '$B/m-$m' && ./Vcontrols_ring"
  rm -rf "$B/m-$m"
done

# the weight-key KDF unit: KAT against OpenSSL, the admit_digest fold, key separation, gating and wipes, at
# four digest-table sizes; controls: the master key broadcast (kdf_bypass), the master copy kept (no_wipe), the salt left
# out of the KDF (no_salt) and the fold not holding its ROM index under a stall (fold_stall: fails at B >= 2, so 3 of 4)
rec "wkey KDF unit (4 geometries)" pass wkey-kdf-unit.log sh "$HERE/build_wkey_kdf.sh" "$B/wkey-kdf"
for d in "$B"/wkey-kdf/g*; do cp "$d/run.log" "$OUT/wkey-kdf-$(basename "$d").log"; done
for m in kdf_bypass no_wipe no_salt fold_stall no_build; do
  rec "CONTROL wkey KDF unit mutant $m" fail ctl-wkey-kdf-$m.log sh "$HERE/build_wkey_kdf.sh" "$B/wkey-kdf-$m" $m
done

# a build whose start deadline cannot cover its own root table is refused (with its own controls). The
# simulation of a full-size table, about an hour, is run_start.sh without STEPS=check.
rec "start deadline covers the root table" pass start-check.log env STEPS=check sh "$HERE/run_start.sh" "$B/start" "$OUT/start-check"

# ---------------- token pairs, lease, limiter, fault counter ----------------
# hm MUTANT TEST [VAR=VALUE ...]: build the hardening bench with one mutant, run one test (it must fail), drop the build
hm() {
  mu=$1; te=$2; shift 2
  sh "$BC" "$B/hm-$mu" harden $mu > /dev/null
  rec "CONTROL harden mutant $mu ($te)" fail ctl-harden-$mu.log sh -c "cd '$B/hm-$mu' && env STOP_ON_FAIL=1 $* ./Vcontrols_ring $te"
  rm -rf "$B/hm-$mu"
}
# the fault counter alone (power cycles, tearing, forgiveness, limits, a corrupt word, every flop flipped)
sh "$BC" "$B/fcunit" fcunit > /dev/null
for m in open tear queue timeout forgive "limit d" "limit l" corrupt "corrupt down" "corrupt copy" upset; do
  rec "fault counter unit: $m" pass "fcunit-$(echo "$m" | tr -d ' ').log" sh -c "cd '$B/fcunit' && ./Vergo_fault_counter $m"
done
# fc_nv_nocheck is run on the two flips that only the power-on check catches ("corrupt" alone raises L past its
# limit, which stops the die without the check, so that flip cannot show the check is needed)
for m in fc_no_arm:tear "fc_nv_nocheck:corrupt down" "fc_nv_nocheck:corrupt copy" fc_open_early:open \
         fc_hit_ignores:queue fc_hitc_open:queue fc_no_timeout:timeout fc_unclean_d:tear; do
  mu=${m%%:*}; te=${m##*:}; tl=$(echo "$te" | tr ' ' '-')
  [ -d "$B/fcunit-$mu" ] || sh "$BC" "$B/fcunit-$mu" fcunit $mu > /dev/null
  rec "CONTROL fault counter unit mutant $mu ($te)" fail ctl-fcunit-$mu-$tl.log sh -c "cd '$B/fcunit-$mu' && ./Vergo_fault_counter $te"
done
# the eight-die ring with small limits; the bench is die 0's lease authority (OpenSSL)
sh "$BC" "$B/harden" harden > /dev/null
for te in lease timing limit fc fcl upset evade stuckhit ltod rupset clock pins onesided numclass entfold; do
  rec "harden: $te" pass harden-$te.log sh -c "cd '$B/harden' && ./Vcontrols_ring $te"
done
# faults during a slow write (20,000 clocks), with and without an upset of
# the write-busy flag; the on-die reference's limit binding (TOKEN_MIN_TICKS 4 ticks of 64 clocks > TMIN)
NVW=20000 sh "$BC" "$B/harden-nvw" harden > /dev/null
for te in stuckhit0 stuckhit pins entfold; do      # entfold: the restart waits for the slow record
  rec "harden: $te (cell write 20,000 clocks)" pass harden-nvw-$te.log sh -c "cd '$B/harden-nvw' && ./Vcontrols_ring $te"
done
rm -rf "$B/harden-nvw"
TTICKS=4 sh "$BC" "$B/harden-tick" harden > /dev/null
rec "harden: clock (TOKEN_MIN_TICKS 4)" pass harden-tick-clock.log sh -c "cd '$B/harden-tick' && ./Vcontrols_ring clock"
rm -rf "$B/harden-tick"
cp "$B/harden/upset-targets.txt" "$OUT/" 2>/dev/null || true
# the die-link frames read both rails of the run pair (a single inverted rail closes them)
sh "$BC" "$B/frames" frames > /dev/null
rec "frames: each run rail inverted for one clock closes the frames" pass harden-frames.log sh -c "cd '$B/frames' && ./Vcontrols_ring frames"
rm -rf "$B/frames"
sh "$BC" "$B/fm-frames_true_rail" frames frames_true_rail > /dev/null
rec "CONTROL frames mutant frames_true_rail (frames)" fail ctl-frames-frames_true_rail.log sh -c "cd '$B/fm-frames_true_rail' && env STOP_ON_FAIL=1 ./Vcontrols_ring frames"
rm -rf "$B/fm-frames_true_rail"
TMIN=1000000 LT=1048576 LC=1099511627776 sh "$BC" "$B/harden-slow" harden > /dev/null
rec "harden: restart (TMIN 1,000,000 clocks)" pass harden-restart.log sh -c "cd '$B/harden-slow' && ./Vcontrols_ring restart"
rm -rf "$B/harden-slow"
for mu in run_f_from_t dp_f_from_t eg_ignore_f; do hm $mu upset STATES=Q0; done
hm adm_f_from_a upset STATES=Q8
hm limiter_one_counter upset STATES=Q2
hm twin_off upset STATES=REV
for mu in lease_any_tag lease_one_compare lease_no_expire lease_fixed_e lease_no_bind; do hm $mu lease; done
hm limiter_off limit
for mu in fc_no_count fc_no_stop fc_no_backoff fc_no_arm fault_line_partial; do hm $mu fc; done
( export TMIN=1000000 LT=1048576 LC=1099511627776; hm limiter_flush_clear restart )
# one mutant per rule
hm live_unreg evade
# (with the pin model Y1 off, so that R1b, the check meant for this mutant, is the one that fails;
# with Y1 on it fails earlier, at PIN_ERASE_AT, where its pin ignores the end of the session)
hm fault_out_comb evade PIN_MODEL=0
hm clk_mon_off clock
( export TTICKS=4; hm tick_limiter_off clock )
hm lease_board_clock lease
hm expiry_no_hold pins
hm num_as_d numclass                 # numeric range errors as class D
hm num_one_cone numclass             # side B's cone without num_fault
for mu in end_no_expiry end_no_ready end_no_erase sc_reads_die; do hm $mu pins; done
# End-of-session register
for mu in pin_run_early end_no_fault end_no_hold pin_old_fault; do hm $mu pins; done
for mu in zeroize_a_only link_mask_a kv_key_a sess_a; do hm $mu onesided; done
# the link entropy unit's fault ends the session, is counted once, and the unit restarts with a
# fresh start-up and a new seed label only after the count, with the pair closed and the record written
# (ent_keep_seed_gen with E3 off, so that E4, the GEN-after-SEED monitor, is the check that fails)
for mu in ent_no_end ent_keep_seed ent_same_label ent_restart_early ent_restart_unrec; do hm $mu entfold; done
# Scenarios C, D and U and the monitor E9
for mu in ent_restart_open ent_seen_open_only ent_no_mask ent_no_restart ent_restart_single; do hm $mu entfold; done
hm ent_seen_backoff entfold ENT_E2=0   # class D, once (E11) for an entropy fault that rises during a back-off
hm ent_seen_no_fd entfold              # C2 (live low in F_HITC): restarted before the count (E2; with ENT_E2=0, E11)
hm ent_keep_seed_gen entfold ENT_STATE=0
# the die top's ports: one fault line, the lease port, both rails at every consumer (text check of rtl/ergo_die_top.sv)
rec "die top: one fault line (structural)" pass fault-line.log python3 -B "$HERE/check_fault_line.py" "$HERE/../rtl"
for m in lane_port detail_port wide_fault single_rail_go single_rail_seq single_rail_permit prot_status_port cause_port comb_pins; do
  rec "CONTROL fault line mutant $m" fail ctl-fault-line-$m.log python3 -B "$HERE/check_fault_line.py" "$HERE/../rtl" --mutant $m
done

# (c) no write path from the datapath to memory, and one write bus (K/V records) fenced to [KV_LO, KV_HI)
rec "no-write structural check" pass nowrite.log python3 -B "$HERE/check_no_weight_write.py" "$HERE/../rtl"
for m in write_port data_addr second_bus kv_unfenced kv_unfenced_b kv_token_decoy kv_fence_port; do   # kv_unfenced_b, kv_token_decoy: the token form
  rec "CONTROL no-write mutant $m" fail ctl-nowrite-$m.log python3 -B "$HERE/check_no_weight_write.py" "$HERE/../rtl" --mutant $m
done
rec "route-independent link flits" pass route-timing.log python3 -B "$HERE/check_route_timing.py" "$B/route-timing"; test "$r" = pass
# one entropy unit for the link and the lease: every word to exactly one user, once; no user
# waits for more than one command of the other; each user's clear reaches only its own command
sh "$HERE/build_entropy_share.sh" "$B/eshare" > /dev/null
rec "entropy share: seeds 1-50, three modes" pass eshare-sweep.log sh "$HERE/sweep_entropy_share.sh" "$B/eshare/Vergo_entropy_share" 50
for m in done_both ready_both word_both busy_no_clear busy_no_done no_drop unit_clear_b done_in_clear b_done_in_clear a_first; do
  sh "$HERE/build_entropy_share.sh" "$B/eshare-$m" $m > /dev/null     # built outside rec: a stale mutant stops the run
  rec "CONTROL entropy share mutant $m" fail ctl-eshare-$m.log sh "$HERE/sweep_entropy_share.sh" "$B/eshare-$m/Vergo_entropy_share" 50
done
date -u >> "$OUT/versions.txt"
echo "$(grep -c ' OK$' "$SUM") of $(wc -l < "$SUM" | tr -d ' ') results as expected" >> "$SUM"
cat "$SUM"
! grep -q ' UNEXPECTED$' "$SUM"
