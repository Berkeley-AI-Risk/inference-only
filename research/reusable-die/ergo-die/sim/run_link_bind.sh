#!/bin/sh
# Run the tests of the share binding into a NEW output folder.
#   [P=2] [JOBS=2] [OVL=1] [U16=0] sh run_link_bind.sh BUILD_ROOT OUT
# OVL (default 1): the binding's check during the exchange (link_share_bind_ov.sv, the die's default) in every BIND = 1
# build; OVL=0 runs the matrix on the serial check (link_share_bind.sv). With OVL=1 the run adds ring1s (LU = 1, the
# serial check: the control that shows its cost) and the mutant cap_short. U16=1 adds the die's 16 units: ring16
# (timing, pos, and the relay, oneword and commit detection cases) and ring16s (timing with the serial check).
# All ring builds here have one link unit per die (LU = 1) except ring2 (LU = 2), which the unit-tag test needs. The
# die's 16 units are built and timed separately.
# Builds (build_link.sh): hash (RPC 3 and, as a control, RPC 1), code, sgen, unit, lint, ring1 (BIND = 1), ring0 (BIND = 0),
# stub1, ring2 (LU = 2, BIND = 1), then the mutants, each from a copy of its unmutated build.
# Runs:
#   hash       the sponge against the Python model (gaps, tight, badlast); the C++ model against the Python model
#   sgen       link_session_gen against a model, and that {generation, order} never falls
#   code       ergo_gather_seq with the binding: honest, sweep (altered data, commitment copies), upset (coded state)
#   unit       the sequencer's unit tests (BIND = 0)
#   ring1      every scenario with the binding on; the five detection scenarios (relay, commit, token,
#              stale, oneword) in mode detect, relay and oneword also with the commit barrier
#   ring0      timing and pos (the clock table without the binding); relay, stale and oneword in mode control: WITHOUT the
#              binding the same corruptions go undetected (the reason for the binding)
#   ring2      pos, utag, relay and oneword detect (words spread over two data units and the commit unit)
#   mutants    each against the test that must catch it (expected FAIL), and bind_nocheck / chain_notoken also in
#              mode control (expected PASS: the corruption goes undetected in that build, as the mode asserts)
# OUT gets one log per run, SUMMARY.txt (expected against observed), sources.sha256 and versions.txt.
set -u
HERE=$(cd "$(dirname "$0")" && pwd); BR=$1; O=$2; P=${P:-2}; J=${JOBS:-2}; OVL=${OVL:-1}; U16=${U16:-0}; export OVL
PY=${PY:-python3}
[ -e "$O/SUMMARY.txt" ] && { echo "$O already holds a run: give a new folder"; exit 2; }
mkdir -p "$BR" "$O"
date -u +%Y-%m-%dT%H:%M:%SZ > "$O/started-utc.txt"
{ verilator --version; c++ --version | head -1; uname -srm; "$PY" --version; } > "$O/versions.txt" 2>&1
(cd "$HERE/.." && shasum -a 256 rtl/link_bind_hash.sv rtl/link_share_bind.sv rtl/link_session_gen.sv rtl/ergo_gather_seq.sv rtl/ergo_controls.sv rtl/ergo_fault_counter.sv sim/ergo_live_authority_sim.sv \
   rtl/ergo_die_top.sv rtl/ergo_die.sv rtl/ergo_die_dp.sv rtl/ergo_head_reduce.sv sim/ergo_peer_stub.sv sim/link_ring.sv sim/die_top_ring3.sv \
   sim/controls_ring.sv sim/tb_link_ring.cpp sim/tb_gather_code.cpp sim/tb_gather_seq.cpp sim/tb_link_bind_hash.cpp sim/link_bind_hash_top.sv \
   sim/link_bind_model.py sim/link_bind_model.h sim/link_tamper.vlt sim/gather_code.vlt sim/build_link.sh sim/run_link_bind.sh sim/control_result.sh sim/control-reasons.txt sim/build_top3.sh sim/patch_gather_lane.py \
   $( [ -f "$HERE/../rtl/link_share_bind_ov.sv" ] && echo rtl/link_share_bind_ov.sv ) \
   $( [ -f "$HERE/../rtl/gated_lane/gather_lane.sv" ] && echo rtl/gated_lane/gather_lane.sv ) \
   copied/hardened/gather_rank.sv copied/hardened/gather_lane.sv copied/hardened/qwen_peer_gcm_frame.sv) > "$O/sources.sha256"
(cd "$HERE/../copied/hardened" && shasum -a 256 -c ../hardened-SHA256SUMS 2>&1 | awk '/OK$/ {ok++} !/OK$/ {bad++; print} END {printf "%d OK, %d not OK\n", ok, bad}') > "$O/hardened-copies-check.txt"
. "$HERE/control_result.sh"
wait_slot() { while [ "$(jobs -r | wc -l)" -ge "$P" ]; do sleep 2; done; }
# ---- builds ----
JOBS=$J sh "$HERE/build_link.sh" "$BR/hash" hash > "$O/build-hash.txt" 2>&1
RPC=1 JOBS=$J sh "$HERE/build_link.sh" "$BR/hash-rpc1" hash > "$O/build-hash-rpc1.txt" 2>&1
JOBS=$J sh "$HERE/build_link.sh" "$BR/code" code > "$O/build-code.txt" 2>&1
JOBS=$J sh "$HERE/build_link.sh" "$BR/sgen" sgen > "$O/build-sgen.txt" 2>&1
JOBS=$J sh "$HERE/build_link.sh" "$BR/unit" unit > "$O/build-unit.txt" 2>&1
sh "$HERE/build_link.sh" "$BR/lint" lint > "$O/lint.txt" 2>&1
cp "$BR"/lint/lint-*.log "$O/" 2>/dev/null
BIND=1 JOBS=$J sh "$HERE/build_link.sh" "$BR/ring1" ring > "$O/build-ring1.txt" 2>&1
BIND=0 JOBS=$J sh "$HERE/build_link.sh" "$BR/ring0" ring > "$O/build-ring0.txt" 2>&1
BIND=1 JOBS=$J sh "$HERE/build_link.sh" "$BR/stub1" stub > "$O/build-stub1.txt" 2>&1
BIND=1 LU=2 JOBS=$J sh "$HERE/build_link.sh" "$BR/ring2" ring > "$O/build-ring2.txt" 2>&1
EXTRA=""
if [ "$OVL" = 1 ]; then
  OVL=0 BIND=1 JOBS=$J sh "$HERE/build_link.sh" "$BR/ring1s" ring > "$O/build-ring1s.txt" 2>&1; EXTRA="$EXTRA ring1s/Vlink_ring"
fi
if [ "$U16" = 1 ]; then
  BIND=1 LU=16 JOBS=$J sh "$HERE/build_link.sh" "$BR/ring16" ring > "$O/build-ring16.txt" 2>&1
  OVL=0 BIND=1 LU=16 JOBS=$J sh "$HERE/build_link.sh" "$BR/ring16s" ring > "$O/build-ring16s.txt" 2>&1
  EXTRA="$EXTRA ring16/Vlink_ring ring16s/Vlink_ring"
fi
for b in sgen/Vlink_session_gen hash/Vlink_bind_hash_top hash-rpc1/Vlink_bind_hash_top code/Vergo_gather_seq unit/Vergo_gather_seq ring1/Vlink_ring ring0/Vlink_ring stub1/Vlink_ring ring2/Vlink_ring $EXTRA; do
  [ -x "$BR/$b" ] || { echo "build failed: $b (see $O/build-*.txt)"; exit 1; }
done
# rtl/gated_lane/gather_lane.sv is exactly what patch_gather_lane.py makes, and ergo_controls refuses the
# plain lane (control: the same lint with the gated lane elaborates)
"$PY" -B "$HERE/patch_gather_lane.py" --check > "$O/gated_lane-check.log" 2>&1; echo "exit $?" >> "$O/gated_lane-check.log"
( mkdir -p "$BR/gated_lane" && cd "$BR/gated_lane" && cp "$BR"/ring1/src/*.sv "$BR"/ring1/src/*.svh . 2>/dev/null
  CTLF="qwen_card_shape.sv qwen_aes256_math.sv qwen_gcm_math.sv qwen_zeroize.sv qwen_peer_gcm_frame.sv lka_sha256.sv lka_hmac.sv lka_x25519.sv link_entropy_source.sv link_entropy_die.sv link_identity.sv ergo_mlkem_keccak1600.sv ergo_mlkem_ntt.sv ergo_mlkem1024_seq.sv ergo_lka2_eph.sv ergo_link_pqc.sv kv_entropy_source.sv kv_record_key.sv awic_root_block_verifier.sv awic_root_digest_rom.sv qwen_sha256_pipeline.sv qwen_rank_revocation.sv ergo_wkey_kdf.sv gather_lane.sv gather_rank.sv ergo_fault_counter.sv ergo_controls.sv"
  cp "$HERE/../rtl/gated_lane/gather_lane.sv" gather_lane.sv
  verilator --lint-only -Wno-fatal -I. $CTLF --top-module ergo_controls -GLINK_EMULATION=1 -GLINK_POSITION=0 > "$O/gated_lane-elab-gated.log" 2>&1
  echo "exit $?" >> "$O/gated_lane-elab-gated.log"
  cp "$HERE/../copied/hardened/gather_lane.sv" gather_lane.sv
  verilator --lint-only -Wno-fatal -I. $CTLF --top-module ergo_controls -GLINK_EMULATION=1 -GLINK_POSITION=0 > "$O/gated_lane-elab-plain.log" 2>&1
  echo "exit $?" >> "$O/gated_lane-elab-plain.log" )
{ if grep -q '^exit 0$' "$O/gated_lane-check.log" && grep -q '^exit 0$' "$O/gated_lane-elab-gated.log" && ! grep -q 'ergo_gated_lane_required' "$O/gated_lane-elab-gated.log" \
     && grep -q 'ergo_gated_lane_required' "$O/gated_lane-elab-plain.log" && ! grep -q '^exit 0$' "$O/gated_lane-elab-plain.log"; then echo "gated_lane: PASS (released lane = patch; plain lane refused; gated lane elaborates)"
  else echo "gated_lane: FAIL"; fi; } > "$O/gated_lane.txt"
"$PY" -B "$HERE/link_bind_model.py" --selftest > "$O/model-selftest.log" 2>&1; echo "exit $?" >> "$O/model-selftest.log"
"$PY" -B "$HERE/link_bind_model.py" --kat 2000 7 > "$BR/kat.txt"
"$PY" -B "$HERE/link_bind_model.py" --bindkat 300 9 > "$BR/bindkat.txt"
: > "$O/expect.txt"
run() { # name expected dir binary args...
  N=$1; E=$2; D=$3; shift 3
  echo "$N $E $D/$1" >> "$O/expect.txt"
  wait_slot
  (cd "$D" && "$@" > "$O/$N.log" 2>&1; echo "exit $?" >> "$O/$N.log") &
}
run hash-gaps           PASS "$BR/hash" ./Vlink_bind_hash_top "$BR/kat.txt" 1 gaps
run hash-tight          PASS "$BR/hash" ./Vlink_bind_hash_top "$BR/kat.txt" 2 tight
run hash-badlast        PASS "$BR/hash" ./Vlink_bind_hash_top "$BR/kat.txt" 3 badlast
run hash-cpp-model      PASS "$BR/hash" ./Vlink_bind_hash_top "$BR/kat.txt" 1 model "$BR/bindkat.txt"
run control-hash-rpc1-tight FAIL "$BR/hash-rpc1" ./Vlink_bind_hash_top "$BR/kat.txt" 2 tight
run sgen                PASS "$BR/sgen" ./Vlink_session_gen 2000000 1
run code-honest         PASS "$BR/code" ./Vergo_gather_seq honest 2000 1
run code-sweep          PASS "$BR/code" ./Vergo_gather_seq sweep 3000 2
run code-upset          PASS "$BR/code" ./Vergo_gather_seq upset 0 3
run unit-seq-s3         PASS "$BR/unit" ./Vergo_gather_seq 100000 3
run unit-seq-s4         PASS "$BR/unit" ./Vergo_gather_seq 100000 4
run unit-seq-leaky      PASS "$BR/unit" ./Vergo_gather_seq 100000 5 leaky
# the ring scenarios with the binding
run ring1-timing        PASS "$BR/ring1" ./Vlink_ring timing 1 0
run ring1-pos           PASS "$BR/ring1" ./Vlink_ring pos 11 0
run ring1-pos-barrier   PASS "$BR/ring1" ./Vlink_ring pos 12 1
run ring1-never         PASS "$BR/ring1" ./Vlink_ring never 13 0
run ring1-revoke        PASS "$BR/ring1" ./Vlink_ring revoke 14 0
run ring1-flip          PASS "$BR/ring1" ./Vlink_ring flip 15 0
run ring1-flip-barrier  PASS "$BR/ring1" ./Vlink_ring flip 16 1
run ring1-repeat        PASS "$BR/ring1" ./Vlink_ring repeat 17 0
run ring1-mismatch      PASS "$BR/ring1" ./Vlink_ring mismatch 18 0
run ring1-cut           PASS "$BR/ring1" ./Vlink_ring cut 19 0
run ring1-replay        PASS "$BR/ring1" ./Vlink_ring replay 20 0
run ring1-replay-barrier PASS "$BR/ring1" ./Vlink_ring replay 22 1
run stub1-ring          PASS "$BR/stub1" ./Vlink_ring stub 21 0
# the detection tests
run ring1-relay         PASS "$BR/ring1" ./Vlink_ring relay 31 0 detect
run ring1-relay-barrier PASS "$BR/ring1" ./Vlink_ring relay 41 1 detect
run ring1-commit        PASS "$BR/ring1" ./Vlink_ring commit 32 0 detect
run ring1-token         PASS "$BR/ring1" ./Vlink_ring token 33 0 detect
run ring1-stale         PASS "$BR/ring1" ./Vlink_ring stale 34 0 detect
run ring1-oneword       PASS "$BR/ring1" ./Vlink_ring oneword 35 0 detect
run ring1-oneword-barrier PASS "$BR/ring1" ./Vlink_ring oneword 45 1 detect
# The relay forgery with a recomputed commitment, with one upset of the verdict,
# the padding (LU > 1 only: skipped at LU = 1), the read-bound registers, and the scratch after done
run ring1-forge         PASS "$BR/ring1" ./Vlink_ring forge 51 0 detect
run ring1-forgeseu      PASS "$BR/ring1" ./Vlink_ring forgeseu 51 0 detect
run ring1-forge-barrier PASS "$BR/ring1" ./Vlink_ring forge 52 1 detect
run ring1-parseu        PASS "$BR/ring1" ./Vlink_ring parseu 61 0 detect
run ring1-scrseu        PASS "$BR/ring1" ./Vlink_ring scrseu 62 0 detect
run control-ring1-parseu-control FAIL "$BR/ring1" ./Vlink_ring parseu 61 0 control
run control-ring1-scrseu-control FAIL "$BR/ring1" ./Vlink_ring scrseu 62 0 control
# the base design (no binding): the table of the base, and the same corruptions undetected
run ring0-timing        PASS "$BR/ring0" ./Vlink_ring timing 1 0
run ring0-pos           PASS "$BR/ring0" ./Vlink_ring pos 11 0
run ring0-relay-undetected   PASS "$BR/ring0" ./Vlink_ring relay 31 0 control
run ring0-stale-undetected   PASS "$BR/ring0" ./Vlink_ring stale 34 0 control
run ring0-oneword-undetected PASS "$BR/ring0" ./Vlink_ring oneword 35 0 control
run control-ring0-relay-detect FAIL "$BR/ring0" ./Vlink_ring relay 31 0 detect
# two data units and the commit unit
run ring2-pos           PASS "$BR/ring2" ./Vlink_ring pos 11 0
run ring2-utag          PASS "$BR/ring2" ./Vlink_ring utag 15 0
run ring2-relay         PASS "$BR/ring2" ./Vlink_ring relay 31 0 detect
run ring2-oneword       PASS "$BR/ring2" ./Vlink_ring oneword 35 0 detect
run ring2-pad           PASS "$BR/ring2" ./Vlink_ring pad 63 0 detect
run ring2-forgeseu      PASS "$BR/ring2" ./Vlink_ring forgeseu 51 0 detect
if [ "$OVL" = 1 ]; then   # the serial check: the control that shows its cost (same scenario and seed as ring1-timing)
  run control-ring1s-timing PASS "$BR/ring1s" ./Vlink_ring timing 1 0
  run control-ring1s-relay  PASS "$BR/ring1s" ./Vlink_ring relay 31 0 detect
fi
if [ "$U16" = 1 ]; then   # the die's 16 units
  run u16-timing          PASS "$BR/ring16" ./Vlink_ring timing 1 0
  run u16-pos             PASS "$BR/ring16" ./Vlink_ring pos 11 0
  run u16-relay           PASS "$BR/ring16" ./Vlink_ring relay 31 0 detect
  run u16-oneword         PASS "$BR/ring16" ./Vlink_ring oneword 35 0 detect
  run u16-commit          PASS "$BR/ring16" ./Vlink_ring commit 32 0 detect
  run u16-forge           PASS "$BR/ring16" ./Vlink_ring forge 51 0 detect
  run u16-forgeseu        PASS "$BR/ring16" ./Vlink_ring forgeseu 51 0 detect
  run u16-pad             PASS "$BR/ring16" ./Vlink_ring pad 63 0 detect
  run u16-parseu          PASS "$BR/ring16" ./Vlink_ring parseu 61 0 detect
  run u16-scrseu          PASS "$BR/ring16" ./Vlink_ring scrseu 62 0 detect
  run control-u16s-timing PASS "$BR/ring16s" ./Vlink_ring timing 1 0
fi
# ---- mutants ----
rm -rf "$BR/sgen-gen_nostep"; cp -Rp "$BR/sgen" "$BR/sgen-gen_nostep"
JOBS=$J sh "$HERE/build_link.sh" "$BR/sgen-gen_nostep" sgen gen_nostep > "$O/build-sgen-gen_nostep.txt" 2>&1
run mutant-sgen-gen_nostep FAIL "$BR/sgen-gen_nostep" ./Vlink_session_gen 2000000 1
for M in bind_nocheck code_nocheck; do
  rm -rf "$BR/code-$M"; cp -Rp "$BR/code" "$BR/code-$M"      # -p: keep the objects' times, or make may not rebuild
  JOBS=$J sh "$HERE/build_link.sh" "$BR/code-$M" code $M > "$O/build-code-$M.txt" 2>&1
done
run mutant-code-bind_nocheck-sweep FAIL "$BR/code-bind_nocheck" ./Vergo_gather_seq sweep 3000 2
run mutant-code-code_nocheck-upset FAIL "$BR/code-code_nocheck" ./Vergo_gather_seq upset 0 3
for M in no_refuse early_done no_clear read_unmasked state_unmasked no_timeout; do
  rm -rf "$BR/unit-$M"; cp -Rp "$BR/unit" "$BR/unit-$M"
  JOBS=$J sh "$HERE/build_link.sh" "$BR/unit-$M" unit $M > "$O/build-unit-$M.txt" 2>&1
  A=""; [ $M = state_unmasked ] && A=leaky
  run mutant-unit-$M FAIL "$BR/unit-$M" ./Vergo_gather_seq 100000 3 $A
done
# ring mutants: mring_runs MUTANT BASE_BUILD then, per run, five words: scenario seed barrier mode(or -) expected
mring_runs() {
  M=$1; BASE=$2; shift 2
  wait
  rm -rf "$BR/$BASE-$M"; cp -Rp "$BR/$BASE" "$BR/$BASE-$M"
  LUV=1; [ "$BASE" = ring2 ] && LUV=2; [ "$BASE" = ring16 ] && LUV=16
  BIND=1 LU=$LUV JOBS=$J sh "$HERE/build_link.sh" "$BR/$BASE-$M" ring $M > "$O/build-$BASE-$M.txt" 2>&1
  while [ $# -ge 5 ]; do
    SC=$1; SEED=$2; BAR=$3; MODE=$4; EXP=$5; shift 5
    if [ "$MODE" = - ]; then run "mutant-$BASE-$M-$SC" "$EXP" "$BR/$BASE-$M" ./Vlink_ring "$SC" "$SEED" "$BAR"
    else run "mutant-$BASE-$M-$SC-$MODE" "$EXP" "$BR/$BASE-$M" ./Vlink_ring "$SC" "$SEED" "$BAR" "$MODE"; fi
  done
}
mring_runs bind_nocheck ring1  relay 31 0 detect FAIL  relay 31 0 control PASS  commit 32 0 detect FAIL  commit 32 0 control PASS \
                               stale 34 0 detect FAIL  stale 34 0 control PASS  oneword 35 0 detect FAIL  oneword 35 0 control PASS \
                               token 33 0 detect FAIL  token 33 0 control PASS  forge 51 0 detect FAIL  forge 51 0 control PASS
# the controls of the two-rail verdict (one rail lets the upset forgery through, at 1 and 16 units;
# without the upset one rail still catches it), the fill hashed as received, the padding check, the coded read
# bounds and the read fold
mring_runs verdict_one_rail ring1 forgeseu 51 0 detect FAIL  forge 51 0 detect PASS
mring_runs fill_unhashed ring1 oneword 35 0 detect FAIL
mring_runs par_one_rail ring1  parseu 61 0 detect FAIL  parseu 61 0 control PASS
mring_runs fold_nocheck ring1  scrseu 62 0 detect FAIL  scrseu 62 0 control PASS
mring_runs pad_nocheck ring2   pad 63 0 detect FAIL  pad 63 0 control PASS
[ "$U16" = 1 ] && mring_runs verdict_one_rail ring16 forgeseu 51 0 detect FAIL
# (chain_notoken in mode control: every die finishes with the other token and no fault, as the mode asserts, but the
# bench's own transcript check T still differs from its model, so the run fails; the first record expected PASS)
mring_runs chain_notoken ring1 token 33 0 detect FAIL  token 33 0 control FAIL  pos 11 0 - FAIL
mring_runs no_commit_first ring1  pos 11 0 - FAIL
mring_runs early_done ring1    timing 1 0 - FAIL
[ "$OVL" = 1 ] && mring_runs cap_short ring1 timing 1 0 - FAIL
mring_runs no_refuse ring1     repeat 1 0 - FAIL
# the lane's tx_data gate and its checks (sim/patch_gather_lane.py); each control must stop the run
mring_runs kdf_offer ring1     timing 1 0 - FAIL
mring_runs tx_ungated ring1    timing 1 0 - FAIL
mring_runs link_data_ungated ring1 timing 1 0 - FAIL
mring_runs no_clear ring1      timing 1 0 - FAIL
mring_runs read_unmasked ring1 timing 1 0 - FAIL
mring_runs no_timeout ring1    cut 1 0 - FAIL
mring_runs no_timeout_b ring1  replay 1 0 - FAIL
mring_runs no_tag_fault ring2  utag 15 0 - FAIL
wait
# ---- summary ----
{ BAD=0
  while read -r N E BIN; do
    L="$O/$N.log"
    if grep -q 'PASS: 0 ' "$L" 2>/dev/null && grep -q '^exit 0$' "$L"; then G=PASS
    elif [ "$E" = PASS ] || control_listed "$L" "$(sed -n 's/^exit //p' "$L" | tail -1)" "$N" "$HERE/control-reasons.txt"; then G=FAIL
    else G=ERROR; fi      # expected to fail, but not by its own check (control-reasons.txt)
    case "$N" in   # a mutant whose binary equals the unmutated one was not built: never "as expected"
      mutant-*) D=$(dirname "$BIN"); D=${D%/.}; U=$(echo "$D" | sed 's/-[a-z_]*$//'); cmp -s "$BIN" "$U/$(basename "$BIN")" && G=NOTBUILT ;;
    esac
    [ "$G" = "$E" ] || BAD=$((BAD + 1))
    printf '%-40s expected %-4s observed %-8s %s\n' "$N" "$E" "$G" "$(grep -E 'check\(s\) failed' "$L" 2>/dev/null | tail -1 | cut -c1-200)"
  done < "$O/expect.txt"
  grep -q PASS "$O/gated_lane.txt" || BAD=$((BAD + 1)); cat "$O/gated_lane.txt"
  echo "$(wc -l < "$O/expect.txt" | tr -d ' ') runs and the gated_lane check, $BAD not as expected"
} > "$O/SUMMARY.txt"
date -u +%Y-%m-%dT%H:%M:%SZ > "$O/finished-utc.txt"
tail -1 "$O/SUMMARY.txt"
grep -q " 0 not as expected$" "$O/SUMMARY.txt"
