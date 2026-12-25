#!/bin/sh
# Build the controls tests.
#   sh build_controls.sh BUILD_DIR TARGET [MUTANT]
# TARGET: lane1 | lane0 (ergo_stream_lane_open, VERIFY_BUFFER 1 or 0), equiv1 | equiv0 (ergo_page_open at 1,024 beats
#         against the hardened opener), ring (eight ergo_controls on one board ring), lint (verilator --lint-only -Wall).
# MUTANT (controls that must make a test fail; applied to the build's copy of the source only, never to rtl/):
#   early_release   lane: a page's words are released as they leave the opener, before the tag check
#   egress_open     ring: token_valid = tok_in_valid (no egress gate)
#   run_admit_only  ring: run_enable = live && admitted (no key, link, fault or flush condition)
#   key_no_admit    ring: the weight-key gate does not wait for admission (nor for admit_digest)
#   kdf_bypass      ring: the openers get the provisioned master key itself, not the derived key (E3 must catch)
#   dp_permit_rune  ring: dp_permit = run_enable (with the same clock's fault term: a loop in the die top; P4)
#   dp_permit_nolink ring: dp_permit without linked (P2)
#   dp_permit_late  ring: dp_permit = run_enable_nf one clock late (P3, P2)
#   dp_permit_zero  ring: dp_permit = run_enable_nf || zeroize (P1)
#   xrot            equiv: the iterative key expansion leaves out RotWord in the even round keys
#   xnowait         equiv: START_H does not wait for the iterative key expansion to end
# TARGET harden (controls_ring with ctl_harden.vlt and tb_ctl_harden.cpp;
# parameters from the environment: TMIN LT LC FCL FCD FCFREE FCBASE FCSHIFT) and fcunit (ergo_fault_counter alone,
# tb_fault_counter.cpp). The ring mutants above are the same faults written on the token pairs (both rails).
# One mutant per gate, and the test that must fail:
#   run_f_from_t        upset: the run pair's false rail is the inverse of its true rail (no second source)
#   dp_f_from_t         upset: the same for the datapath permit pair
#   eg_ignore_f         upset: the token egress reads only the true rail
#   adm_f_from_a        upset: the admitted pair's false rail comes from side A (the witness is not used)
#   limiter_one_counter upset (STATES=Q2): the rate limiter's side B reads side A's counter
#   twin_off            upset (STATES=REV): side B reads side A's revocation latch and the twins are not compared
#   limiter_off         limit: no rate limit
#   limiter_flush_clear restart: a flush opens the rate limiter
#   lease_any_tag       lease: every tag is taken
#   lease_one_compare   lease: the second compare copies the first (L11)
#   lease_no_expire     lease: the token budget is not counted down (L7)
#   lease_fixed_e       lease: the session's secret is a constant, so the challenge repeats (L3, replay)
#   lease_no_bind       lease: admit_digest is left out of the lease key (L1 fails against the bench's OpenSSL value)
#   fc_no_count         fc: class D events are not counted
#   fc_no_stop          fc: no permanent stop
#   fc_no_backoff       fc: no back-off
#   fc_no_arm           fc, fcunit: `armed` is never written, so an unclean end is not counted
#   fc_nv_nocheck       fcunit: the stored word is not checked at power-on
#   fc_open_early       fcunit: the allow pair opens before the arm write is acknowledged
#   fault_line_partial  fc: the one fault line leaves out the counter's back-off and stop (end_q
#                       set by die_error only, without back_soon; caught by the pin model Y1 in the back-off)
# One mutant per rule of the controls:
#   live_unreg          evade: the live pin used unregistered
#   fc_hit_ignores      fcunit queue: faults during and after the count's write are not counted
#   fc_hitc_open        fcunit queue: `want` falling before the record is written ends the wait
#   fc_no_timeout       fcunit timeout: a write that never ends is not a fault
#   fc_unclean_d        fcunit tear: an unclean end counts in D
#   clk_mon_off         clock: no clock monitor
#   tick_limiter_off    clock (TTICKS=4): the limiter counts board clocks only
#   lease_board_clock   lease: the lease's clock budget counts board clocks
#   fault_out_comb      evade: fault_out from the combinational terms (in place
#                       of end_q; run with PIN_MODEL=0 so that R1b, the check meant for it, is the one that fails)
#   expiry_no_hold      pins: a lease that ran out does not end the live session
#   zeroize_a_only, link_mask_a, kv_key_a, sess_a   onesided: wipe, link mask, K/V key, lane session from side A
#                       only
# End-of-session register (end_q and the public session clock sc_q drive the three status pins), one mutant per property,
# each run on the ring (X2/X4) and on harden pins (Y1 and the pins test):
#   pin_run_early       run_enable_q without the session-clock term: it rises before clock PIN_RUN_AT + 2
#   end_no_fault        a revocation error (die_error, die_error_b) does not set end_q
#   end_no_hold         end_q does not hold itself: it clears without rst_n while live stays high
#   pin_old_fault       fault_out from a separate register, which ignores an expiry and
#                       the PIN_RUN_AT / PIN_ERASE_AT checks
# The link entropy unit (its fault ends the session and the unit restarts after the count, with
# the counter's pair closed and the record written), each run on harden entfold:
#   ent_no_end          the unit's fault is not a term of the fault cones or of class D (end_q never sees it)
#   ent_keep_seed       the restart leaves `seeded` set in the lanes (build copy of link_entropy_source.sv only; the
#                       lane is then usable without a fresh SEED: E3)
#   ent_keep_seed_gen   ent_keep_seed, and the lease sends its SEED as a GEN while the unit shows seeded, so after the
#                       restart a word drawn with K = 0 is published before any SEED (run with ENT_STATE=0: E4)
#   ent_same_label      no restart count in the emulation seed labels: the new epoch repeats the last one's words (E6)
#   ent_restart_early   the restart as soon as the fault is counted (with the pair open: E2)
#   ent_restart_unrec   the restart does not wait for the fault record's write (F_HIT, F_HITC: E2)
#   ent_restart_open    the restart does not wait for the pair to close (in F_DEAD, scenario D: E2)
#   ent_seen_open_only  the fault is taken only while the pair is open (a rise counted in F_HITC is
#                       counted again when the pair reopens, scenario C: E1)
#   ent_no_mask         the unit's class D term is not masked once taken (counted again in F_HITC: E2)
#   ent_no_restart      no restart (the pair reopens on the faulted unit: E9)
#   ent_restart_single  the unit's reset from ent_restart_q alone (one upset restarts a healthy unit, scenario U: E10)
#   ent_seen_backoff    the fault is also taken during a back-off, where the counter does not count it: the unit
#                       restarts and the fault is never counted (scenario E; run with ENT_E2=0 so that E11, class D
#                       once, is the check that fails)
#   ent_seen_no_fd      the fault is taken without the counter's class D input:
#                       in C2 (live low in F_HITC) it is taken without a count, and the unit restarts with the fault
#                       never counted (E2; with ENT_E2=0, E11)
# PIN_RUN_AT and PIN_ERASE_AT of the ring and harden builds: PRA (default 720896 = 11 x 65536, just above the
# benches' longest bring-up, about 643,000 clocks from live to linked in the first session after reset, with the
# link's power-on self-test) and PEA (default 16384, as the die: the sweeps end at about clock 8,400 here).
# Sources are copied into BUILD_DIR/src (make cannot take paths with spaces). OpenSSL from Homebrew.
set -e
HERE=$(cd "$(dirname "$0")" && pwd); B=$1; T=$2; M=${3:-}
HF="$HERE/../copied/hardened"; R="$HERE/../rtl"
OSSL=${OSSL:-$(brew --prefix openssl@3 2>/dev/null || echo /usr)}
# Demo identities for the lane test (NOT Ergo's: those come from the sealing tool).
MODEL_HEX=3f1c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19d0
LAYOUT_HEX=e7127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0e
mkdir -p "$B/src"
cp "$HF"/*.sv "$HF"/*.svh "$R/ergo_controls.sv" "$R/ergo_fault_counter.sv" "$HERE/ergo_live_authority_sim.sv" "$R/ergo_wkey_kdf.sv" "$R"/ergo_mlkem*.sv "$R/ergo_lka2_eph.sv" "$R/ergo_link_pqc.sv" "$R/ergo_link_cast_kat.svh" "$R/ergo_page_open.sv" "$R/ergo_stream_lane_open.sv" "$R/ergo_lane_mac.sv" \
   "$HERE/open_equiv_top.sv" "$HERE/controls_ring.sv" "$HERE"/tb_controls_*.cpp "$HERE/tb_open_equiv.cpp" \
   "$HERE/tb_ctl_harden.cpp" "$HERE/tb_fault_counter.cpp" "$HERE/ctl_harden.vlt" "$HERE/pin_model.h" "$B/src/"
# With a slow emulated cell (NVW > 16) the erase cannot be due before ZEROIZE_CLOCKS + 4 x NV_TIMEOUT + 1,024
# (ergo_controls' check): PEA is then the next multiple of 65,536 above that, and PRA is PEA + 655,360: the
# die may erase as late as PEA and still needs about 637,000 clocks to link (ergo_controls' check on PIN_RUN_AT).
NVW_P=${NVW:-16}; PEA_MIN=$(( 8194 + 4 * (4 * NVW_P + 16) + 1024 ))
if [ "$PEA_MIN" -le 16384 ]; then PEA=${PEA:-16384}; PRA=${PRA:-720896}
else PEA=${PEA:-$(( (PEA_MIN / 65536 + 1) * 65536 ))}; PRA_MIN=$(( PEA + 655360 )); PRA=${PRA:-$PRA_MIN}; fi
mut() {   # mut FILE OLD NEW: replace exactly one occurrence, else stop
  python3 -B - "$B/src/$1" "$2" "$3" <<'PY'
import sys
p, a, b = sys.argv[1:4]; s = open(p).read()
if s.count(a) != 1: sys.exit("mutant: %d matches for %r in %s" % (s.count(a), a, p))
open(p, "w").write(s.replace(a, b))
PY
}
python3 -B "$HERE/patch_gather_lane.py" "$B/src" > /dev/null   # the lane with gated outputs (a patched copy; copied/hardened/ unchanged)
case "$M" in
  "") ;;
  frames_true_rail) mut ergo_controls.sv "gx_en_q <= rst_n && run_enable && !run_enable_n;" "gx_en_q <= rst_n && run_enable;" ;;
  early_release) mut ergo_stream_lane_open.sv "released <= released + (page_done ? PAGE_BEATS : 0)" "released <= released + (plain_valid ? 1 : 0)"
                 mut ergo_stream_lane_open.sv "assign beat_avail = !fault && (released != consumed);" "assign beat_avail = (released != consumed);" ;;
  # (written on both rails of the token pairs of ergo_ctl_gates)
  egress_open)   mut ergo_controls.sv "assign token_valid = eg_t && !eg_f && tok_in_valid;" "assign token_valid = tok_in_valid;" ;;
  run_admit_only) mut ergo_controls.sv "(* keep *) wire run_true  = pin && live_a && !fault_a && !flush_a && adm_a && keyed_a && linked_a && lease_a;" "(* keep *) wire run_true  = pin && live_a && adm_a;"
                 mut ergo_controls.sv "(* keep *) wire run_false = !(pin && live_b && !fault_b && !flush_b && adm_b && keyed_b && linked_b && lease_b);" "(* keep *) wire run_false = !(pin && live_b && adm_b);" ;;
  dp_permit_rune) mut ergo_controls.sv "    assign dp_t = dp_true;" "    assign dp_t = run_true;"
                 mut ergo_controls.sv "    assign dp_f = dp_false;" "    assign dp_f = run_false;" ;;
  dp_permit_nolink) mut ergo_controls.sv "(* keep *) wire dp_true   = pin && live_a && !flush_a && adm_a && keyed_a && linked_a && lease_a;" "(* keep *) wire dp_true   = pin && live_a && !flush_a && adm_a && keyed_a && lease_a;"
                 mut ergo_controls.sv "(* keep *) wire dp_false  = !(pin && live_b && !flush_b && adm_b && keyed_b && linked_b && lease_b);" "(* keep *) wire dp_false  = !(pin && live_b && !flush_b && adm_b && keyed_b && lease_b);" ;;
  dp_permit_late) mut ergo_controls.sv "    assign dp_t = dp_true;" "    logic dpq_t, dpq_f; always_ff @(posedge clk) begin dpq_t <= dp_true; dpq_f <= dp_false; end assign dp_t = dpq_t;"
                 mut ergo_controls.sv "    assign dp_f = dp_false;" "    assign dp_f = dpq_f;" ;;
  dp_permit_zero) mut ergo_controls.sv "    assign dp_permit = dp_t;" "    assign dp_permit = dp_t || zeroize;"
                 mut ergo_controls.sv "    assign dp_permit_n = dp_f;" "    assign dp_permit_n = dp_f && !zeroize;" ;;
  key_no_admit)  mut ergo_controls.sv ".erased(erased && admp_t), .erased_b(erased_b && !admp_f), .admitted(admp_t && !admp_f && ad_valid)," ".erased(erased), .erased_b(erased_b), .admitted(1'b1)," ;;
  # one mutant per gate
  run_f_from_t)  mut ergo_controls.sv "    assign run_f = run_false;" "    assign run_f = !run_t;" ;;
  dp_f_from_t)   mut ergo_controls.sv "    assign dp_f = dp_false;" "    assign dp_f = !dp_t;" ;;
  eg_ignore_f)   mut ergo_controls.sv "assign token_valid = eg_t && !eg_f && tok_in_valid;" "assign token_valid = eg_t && tok_in_valid;"
                 mut ergo_controls.sv "assign token_out = tok_in & {18{eg_t}} & {18{!eg_f}} & {18{tok_in_valid}};" "assign token_out = tok_in & {18{eg_t}} & {18{tok_in_valid}};" ;;
  adm_f_from_a)  mut ergo_controls.sv "    assign adm_f = !adm_b;" "    assign adm_f = !adm_a;" ;;
  limiter_one_counter) mut ergo_controls.sv "    wire rl_b = rel_q == RMIN && tel_q == TMINT;" "    wire rl_b = rl_a;" ;;
  limiter_off)   mut ergo_controls.sv "    wire rl_a = rrem_q == '0 && trem_q == '0;" "    wire rl_a = 1'b1;"
                 mut ergo_controls.sv "    wire rl_b = rel_q == RMIN && tel_q == TMINT;" "    wire rl_b = 1'b1;" ;;
  limiter_flush_clear) mut ergo_controls.sv "        if (!rst_n || rl_bad || token_taken) begin rrem_q <= RMIN; rel_q <= '0; end" "        if (flush_b) begin rrem_q <= '0; rel_q <= RMIN; end else if (!rst_n || rl_bad || token_taken) begin rrem_q <= RMIN; rel_q <= '0; end" ;;
  twin_off)      mut ergo_controls.sv "(* keep *) wire live_q_b = rst_n && live_eb && permit_b;" "(* keep *) wire live_q_b = rst_n && live_eb && permit;"
                 mut ergo_controls.sv "wire flush_request_b = !live_eb || !permit_b || (|failed_sticky_b);" "wire flush_request_b = !live_eb || !permit || (|failed_sticky_b);"
                 mut ergo_controls.sv "(* keep *) wire twin_bad = permit != permit_b || revoked != revoked_b;" "(* keep *) wire twin_bad = 1'b0;" ;;
  lease_any_tag) mut ergo_controls.sv "(* keep *) wire ok_1 = tag == exp_q && exp_q != '0;" "(* keep *) wire ok_1 = 1'b1;"
                 mut ergo_controls.sv "(* keep *) wire ok_2 = (~tag) == exp_qn && exp_qn != '1;" "(* keep *) wire ok_2 = 1'b1;" ;;
  lease_one_compare) mut ergo_controls.sv "(* keep *) wire ok_2 = (~tag) == exp_qn && exp_qn != '1;" "(* keep *) wire ok_2 = ok_1;" ;;
  lease_no_expire) mut ergo_controls.sv "        v = {1'b0, cur} - (TW+1)'(dec && cur != '0) + (grant ? {1'b0, LT} : '0);" "        v = {1'b0, cur} + (grant ? {1'b0, LT} : '0);" ;;
  lease_fixed_e) mut ergo_controls.sv "else begin e_q <= ent_word; x_sel_q <= 1'b0;" "else begin e_q <= 256'd42; x_sel_q <= 1'b0;" ;;
  lease_no_bind) mut ergo_controls.sv "            default: hm_word = admit_digest;" "            default: hm_word = '0;" ;;
  fc_no_count)   mut ergo_fault_counter.sv "                        if (fault_d && d_q != 8'hFF) begin d_q <= d_q + 8'd1; d_qn <= d_qn - 8'd1; end" "" ;;
  fc_no_stop)    mut ergo_fault_counter.sv "    wire over = int'(l_q) >= L_LIMIT || int'(d_q) >= D_LIMIT;" "    wire over = 1'b0;" ;;
  fc_no_backoff) mut ergo_fault_counter.sv "        if (total <= FREE_FAULTS) return '0;" "        if (total <= 510) return '0;" ;;
  fc_no_arm)     mut ergo_fault_counter.sv "    assign w_armed = state_q == F_ARM;" "    assign w_armed = 1'b0;" ;;
  fc_nv_nocheck) mut ergo_fault_counter.sv "    wire nv_ok = nv_rd_valid && nv_rd_data[2*NVW-1:NVW] == ~nv_rd_data[NVW-1:0];" "    wire nv_ok = nv_rd_valid;" ;;
  fc_open_early) mut ergo_fault_counter.sv "                F_ARM: if (wr_busy_q && nv_wr_done) begin                  // F3: both sides written by the ack" "                F_ARM: begin" ;;
  fault_line_partial) mut ergo_controls.sv "    always_ff @(posedge clk) end_q <= rst_n && (fc_back_soon || (live && (end_q || end_set)));" "    always_ff @(posedge clk) end_q <= rst_n && (live && (end_q || end_set));"
                 mut ergo_controls.sv "    wire end_set = die_error || die_error_b || fc_stopped || fc_self_fault || xh_a_q" "    wire end_set = die_error || xh_a_q" ;;
  kdf_bypass)    mut ergo_controls.sv ".wkey_master(wkey), .wkey_salt, .lane_key_valid, .lane_key, .keyed" ".wkey_master(wkey), .wkey_salt, .lane_key_valid, .lane_key(lane_key_kdf), .keyed"
                 mut ergo_controls.sv "    assign lane_session_n = sess_n;" "    logic [255:0] lane_key_kdf; assign lane_key = lane_key_valid ? wkey : '0; assign lane_session_n = sess_n;" ;;
  # one mutant per rule, and the test that must fail
  live_unreg)    mut ergo_controls.sv "    wire live_ra = live_sa_q[1], live_rb = live_sb_q[1];" "    wire live_ra = live, live_rb = live;" ;;
  fc_hit_ignores) mut ergo_fault_counter.sv "            if (recording && (rise_l || rise_d)) begin" "            if (1'b0) begin" ;;
  fc_hitc_open)  mut ergo_fault_counter.sv "                F_HIT: if (!want) begin tok_q <= 8'h00; state_q <= F_HITC; end" "                F_HIT: if (!want) begin tok_q <= 8'h00; state_q <= F_BACK; goal_q <= '0; rem_q <= '0; el_q <= '0; end" ;;
  fc_no_timeout) mut ergo_fault_counter.sv "    wire wr_late = wr_busy_q && wto_q == 32'd0;" "    wire wr_late = 1'b0;" ;;
  fc_unclean_d)  mut ergo_fault_counter.sv "    parameter bit UNCLEAN_L         = 1 " "    parameter bit UNCLEAN_L         = 0 "
                 mut ergo_controls.sv "    parameter bit FC_UNCLEAN_L         = 1," "    parameter bit FC_UNCLEAN_L         = 0," ;;
  clk_mon_off)   mut ergo_controls.sv "    assign clk_bad = cbad_q || !cbad_qn;" "    assign clk_bad = 1'b0;" ;;
  tick_limiter_off) mut ergo_controls.sv "    wire rl_a = rrem_q == '0 && trem_q == '0;" "    wire rl_a = rrem_q == '0;"
                 mut ergo_controls.sv "    wire rl_b = rel_q == RMIN && tel_q == TMINT;" "    wire rl_b = rel_q == RMIN;" ;;
  lease_board_clock) mut ergo_controls.sv "            bclk_q  <= clk_next(bclk_q, take && ok_1, leased_a && ro_tick);" "            bclk_q  <= clk_next(bclk_q, take && ok_1, leased_a);"
                 mut ergo_controls.sv "            bclk_qn <= ~clk_next(bclk_b, take && ok_2, leased_b && ro_tick);" "            bclk_qn <= ~clk_next(bclk_b, take && ok_2, leased_b);" ;;
  fault_out_comb) mut ergo_controls.sv "    assign fault_out = end_q;" "    assign fault_out = die_error || die_error_b || fc_stopped || fc_backoff;" ;;
  # numeric range errors counted as class D, not class L
  num_as_d) mut ergo_controls.sv "    wire fault_terms_d = lka_fault || adm_error ||" "    wire fault_terms_d = num_fault || lka_fault || adm_error ||"
            mut ergo_controls.sv "                      (rst_n && live_ra && live_rb && num_fault);" "                      1'b0;" ;;
  # numeric errors left out of side B's fault cone; each cause of end_q left out; sc_q reading a die signal
  num_one_cone) mut ergo_controls.sv "die_fault || num_fault || (|g_fault) || pair_fault_b ||" "die_fault || (|g_fault) || pair_fault_b ||" ;;
  end_no_expiry) mut ergo_controls.sv "fc_stopped || fc_self_fault || xh_a_q || xh_b_q || not_ready_at_t" "fc_stopped || fc_self_fault || not_ready_at_t" ;;
  end_no_ready)  mut ergo_controls.sv "xh_a_q || xh_b_q || not_ready_at_t || not_erased_at_e;" "xh_a_q || xh_b_q || not_erased_at_e;" ;;
  end_no_erase)  mut ergo_controls.sv "xh_a_q || xh_b_q || not_ready_at_t || not_erased_at_e;" "xh_a_q || xh_b_q || not_ready_at_t;" ;;
  sc_reads_die)  mut ergo_controls.sv "        if (!rst_n || !live) sc_q <= '0;" "        if (!rst_n || !live || die_error) sc_q <= '0;" ;;
  pin_run_early) mut ergo_controls.sv "rep_q <= rst_n && live && (sc_q > SC_W'(PIN_RUN_AT)) && !end_q;" "rep_q <= rst_n && live && !end_q;" ;;
  end_no_fault)  mut ergo_controls.sv "    wire end_set = die_error || die_error_b || fc_stopped" "    wire end_set = fc_stopped" ;;
  end_no_hold)   mut ergo_controls.sv "end_q <= rst_n && (fc_back_soon || (live && (end_q || end_set)));" "end_q <= rst_n && (fc_back_soon || (live && end_set));" ;;
  pin_old_fault) mut ergo_controls.sv "    assign fault_out = end_q;" "    (* keep = \"true\", dont_touch = \"true\" *) logic fo_old_q;
    always_ff @(posedge clk) fo_old_q <= rst_n && (fc_back_soon || (live && (fo_old_q || die_error || die_error_b || fc_stopped || fc_self_fault)));
    assign fault_out = fo_old_q;" ;;
  expiry_no_hold) mut ergo_controls.sv "    (* keep *) wire live_ea = live_ra && fc_allow_a && !lp_expired_a && !xh_a_q;" "    (* keep *) wire live_ea = live_ra && fc_allow_a && !lp_expired_a;"
                 mut ergo_controls.sv "    (* keep *) wire live_eb = live_rb && fc_allow_b && !lp_expired_b && !xh_b_q;" "    (* keep *) wire live_eb = live_rb && fc_allow_b && !lp_expired_b;"
                 mut ergo_controls.sv "&& !xh_a_q && !xh_b_q)," ")," ;;
  ent_no_end)    mut ergo_controls.sv "    wire ent_unit_fault = es_fault;" "    wire ent_unit_fault = 1'b0;" ;;
  ent_keep_seed) mut link_entropy_source.sv "last_sample <= 0; have_last <= 0; seeded_q <= 0; fault_q <= 0; h_n <= 0; stall <= 0;" "last_sample <= 0; have_last <= 0; fault_q <= 0; h_n <= 0; stall <= 0;" ;;
  ent_keep_seed_gen) mut link_entropy_source.sv "last_sample <= 0; have_last <= 0; seeded_q <= 0; fault_q <= 0; h_n <= 0; stall <= 0;" "last_sample <= 0; have_last <= 0; fault_q <= 0; h_n <= 0; stall <= 0;"
                 mut ergo_controls.sv ".b_valid(lp_ent_valid), .b_gen(lp_ent_gen)," ".b_valid(lp_ent_valid), .b_gen(lp_ent_gen || ent_seeded)," ;;
  ent_same_label) mut ergo_controls.sv ".a_label(link_entropy_label ^ ent_ep_label)," ".a_label(link_entropy_label),"
                 mut ergo_controls.sv "2d4da ^ ent_ep_label)," "2d4da)," ;;
  ent_restart_early) mut ergo_controls.sv "ent_seen_q && !fc_allow_a && !fc_rec_pending && !ent_ep_full;" "ent_seen_q && !ent_ep_full;" ;;
  ent_restart_unrec) mut ergo_controls.sv "ent_seen_q && !fc_allow_a && !fc_rec_pending && !ent_ep_full;" "ent_seen_q && !fc_allow_a && !ent_ep_full;" ;;
  ent_restart_open) mut ergo_controls.sv "ent_seen_q && !fc_allow_a && !fc_rec_pending && !ent_ep_full;" "ent_seen_q && !fc_rec_pending && !ent_ep_full;" ;;
  ent_seen_open_only) mut ergo_controls.sv "(es_fault && fc_fault_d && (fc_allow_a || fc_rec_pending))" "(es_fault && fc_fault_d && fc_allow_a)" ;;
  ent_no_mask) mut ergo_controls.sv "(ent_unit_fault && !ent_seen_q)" "ent_unit_fault" ;;
  ent_no_restart) mut ergo_controls.sv "wire ent_restart_d = rst_n &&" "wire ent_restart_d = 1'b0 &&" ;;
  ent_restart_single) mut ergo_controls.sv "wire ent_restart = ent_restart_q && ent_restart_b_q;" "wire ent_restart = ent_restart_q;" ;;
  ent_seen_no_fd) mut ergo_controls.sv "(es_fault && fc_fault_d && (fc_allow_a || fc_rec_pending))" "(es_fault && (fc_allow_a || fc_rec_pending))" ;;
  ent_seen_backoff) mut ergo_controls.sv "(es_fault && fc_fault_d && (fc_allow_a || fc_rec_pending))" "(es_fault && (fc_allow_a || fc_rec_pending || fc_backoff))" ;;
  zeroize_a_only) mut ergo_controls.sv "    assign zeroize = wipe_any;" "    assign zeroize = flush;" ;;
  link_mask_a)   mut ergo_controls.sv "    wire allowed = live && live_q && !fault && live_q_b && !fault_b;" "    wire allowed = live_q && !fault;" ;;
  kv_key_a)      mut ergo_controls.sv "    assign kv_key_valid = kdf_key_valid && live_q && !flush && live_q_b && !flush_b;" "    assign kv_key_valid = kdf_key_valid && live_q && !flush;" ;;
  sess_a)        mut ergo_controls.sv "    (* keep *) wire sess_n = rst_n && !port_session_end && !port_session_end_b;" "    (* keep *) wire sess_n = rst_n && !port_session_end;" ;;
  xrot)          mut ergo_page_open.sv "(subword({xw[23:0],xw[31:24]}) ^ {xrc,24'd0})" "(subword(xw[31:0]) ^ {xrc,24'd0})" ;;
  xnowait)       mut ergo_page_open.sv "START_H: if(xk==0) begin" "START_H: begin" ;;
  *) echo "unknown mutant $M"; exit 2 ;;
esac
CTL="qwen_card_shape.sv qwen_aes256_math.sv qwen_gcm_math.sv qwen_zeroize.sv qwen_peer_gcm_frame.sv lka_sha256.sv lka_hmac.sv lka_x25519.sv link_entropy_source.sv link_entropy_die.sv link_identity.sv ergo_mlkem_keccak1600.sv ergo_mlkem_ntt.sv ergo_mlkem1024_seq.sv ergo_lka2_eph.sv ergo_link_pqc.sv kv_entropy_source.sv kv_record_key.sv awic_root_block_verifier.sv awic_root_digest_rom.sv qwen_sha256_pipeline.sv qwen_rank_revocation.sv ergo_wkey_kdf.sv gather_lane.sv gather_rank.sv ergo_fault_counter.sv ergo_controls.sv"
LANE="qwen_aes256_math.sv qwen_gcm_math.sv qwen_zeroize.sv ergo_page_open.sv ergo_lane_mac.sv ergo_stream_lane_open.sv"
VFLAGS="-O3 --x-assign fast --x-initial fast -Wno-fatal -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC -Wno-UNOPTFLAT -Wno-PINCONNECTEMPTY -Wno-UNUSEDSIGNAL -Wno-DECLFILENAME -Wno-MULTIDRIVEN -Wno-SYNCASYNCNET"
LDF="-L$OSSL/lib -lcrypto"
cd "$B"
case "$T" in
  lane1|lane0)
    VB=${T#lane}; S=""; for f in $LANE; do S="$S src/$f"; done
    verilator --cc --exe --build -j ${JOBS:-4} $VFLAGS -Isrc -GVERIFY_BUFFER=$VB -GBUF_BEATS=256 -GRXQ=${RXQ:-128} -GPAGE_BEATS=${PB:-68} \
      -GMODEL="256'h$MODEL_HEX" -GLAYOUT="256'h$LAYOUT_HEX" --top-module ergo_stream_lane_open -Mdir . $S src/tb_controls_lane.cpp \
      -CFLAGS "-O2 -std=c++17 -I$OSSL/include -DVERIFY_BUFFER_DEF=$VB -DRXQ_DEF=${RXQ:-128} -DPAGE_DEF=${PB:-68} -DMODEL_HEX=\\\"$MODEL_HEX\\\" -DLAYOUT_HEX=\\\"$LAYOUT_HEX\\\"" \
      -LDFLAGS "$LDF" > build.log 2>&1 || { grep -m30 -iE "error" build.log; exit 1; } ;;
  equiv1|equiv0)
    PV=${T#equiv}; S=""; for f in qwen_aes256_math.sv qwen_gcm_math.sv qwen_weight_page_open.sv ergo_page_open.sv open_equiv_top.sv; do S="$S src/$f"; done
    verilator --cc --exe --build -j ${JOBS:-4} $VFLAGS -Isrc -GPRIVATE_VERIFY_BUFFER=$PV --top-module open_equiv_top -Mdir . $S src/tb_open_equiv.cpp \
      -CFLAGS "-O2 -std=c++17 -I$OSSL/include -DPVB_DEF=$PV" -LDFLAGS "$LDF" > build.log 2>&1 || { grep -m30 -iE "error" build.log; exit 1; } ;;
  ring)
    S=""; for f in $CTL ergo_live_authority_sim.sv controls_ring.sv; do S="$S src/$f"; done
    python3 -B "$HERE/gen_controls_vectors.py" src
    # the key the openers must get (ergo_controls' default MODEL / LAYOUT, the test digest table and tag,
    # the demo salt 5a17..5a17 the bench offers with the master key)
    LK=$(python3 -B "$HERE/wkey_kdf.py" derive a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebf \
         611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df 47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a \
         src/test-root-digests.hex 2b6e1f1f9a0fd1a3b3f84b8a2e5f0c6d9c4e7a1b2c3d4e5f60718293a4b5c6d7 8 4 5a175a175a175a175a175a175a175a175a175a175a175a175a175a175a175a17 | cut -d' ' -f2)
    echo "$LK" > lane-key.txt
    verilator --cc --exe --build -j ${JOBS:-4} $VFLAGS -Isrc --top-module controls_ring -Mdir . -GPIN_RUN_AT=$PRA -GPIN_ERASE_AT=$PEA $S src/tb_controls_ring.cpp \
      -CFLAGS "-O1 -std=c++17 -DLANE_KEY_HEX=\\\"$LK\\\" -DPIN_RUN_DEF=${PRA}LL -DPIN_ERASE_DEF=${PEA}LL" > build.log 2>&1 || { grep -m30 -iE "error" build.log; exit 1; } ;;
  harden|frames)
    # the same ring, small limits, the bench as die 0's lease authority (OpenSSL), flops and rails
    # reachable through ctl_harden.vlt
    S=""; for f in $CTL ergo_live_authority_sim.sv controls_ring.sv; do S="$S src/$f"; done
    python3 -B "$HERE/gen_controls_vectors.py" src
    AD=$(python3 -B "$HERE/wkey_kdf.py" derive a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebf \
         611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df 47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a \
         src/test-root-digests.hex 2b6e1f1f9a0fd1a3b3f84b8a2e5f0c6d9c4e7a1b2c3d4e5f60718293a4b5c6d7 8 4 5a175a175a175a175a175a175a175a175a175a175a175a175a175a175a175a17 | cut -d' ' -f1)
    TMIN=${TMIN:-64}; LT=${LT:-40}; LC=${LC:-131072}; FCL=${FCL:-3}; FCD=${FCD:-12}; FCFREE=${FCFREE:-2}; FCBASE=${FCBASE:-10}; FCSHIFT=${FCSHIFT:-2}
    XV=""; [ "$T" = frames ] && { cp "$HERE/ctl_frames.vlt" src/; XV=src/ctl_frames.vlt; }   # gx_en_q readable
    # NVW (the emulated cell's write clocks), TTICKS (TOKEN_MIN_TICKS; -1 = TMIN / 64), UNCLEAN (1 = an
    # unclean end counts in L)
    NVW=${NVW:-16}; TTICKS=${TTICKS:--1}; UNCLEAN=${UNCLEAN:-1}
    TT_G=""; [ "$TTICKS" != "-1" ] && TT_G="-GTOKEN_MIN_TICKS=$TTICKS"
    RO_G=""; [ "${RO:--1}" != "-1" ] && RO_G="-GRO_SEL=$RO"     # RO=0: the ASIC oscillator macro's model
    verilator --cc --exe --build -j ${JOBS:-4} $VFLAGS --vpi -Isrc -GTMIN=$TMIN -GLT=$LT -GLC=$LC -GFC_L_LIMIT=$FCL -GFC_D_LIMIT=$FCD \
      -GFC_FREE_FAULTS=$FCFREE -GFC_BACKOFF_BASE_LOG2=$FCBASE -GFC_BACKOFF_MAX_SHIFT=$FCSHIFT --top-module controls_ring -Mdir . \
      -GFC_NV_WRITE_CLOCKS=$NVW $TT_G $RO_G -GFC_UNCLEAN_L=$UNCLEAN -GPIN_RUN_AT=$PRA -GPIN_ERASE_AT=$PEA \
      src/ctl_harden.vlt $XV $S src/tb_ctl_harden.cpp \
      -CFLAGS "-O1 -std=c++17 -I$OSSL/include -DADMIT_HEX=\\\"$AD\\\" -DTMIN_DEF=${TMIN}LL -DLT_DEF=${LT}LL -DLC_DEF=${LC}LL -DFC_L_DEF=$FCL -DFC_D_DEF=$FCD -DFC_FREE_DEF=$FCFREE -DFC_BASE_DEF=$FCBASE -DFC_SHIFT_DEF=$FCSHIFT -DNVW_DEF=$NVW -DTTICKS_DEF=${TTICKS}LL -DUNCLEAN_DEF=$UNCLEAN -DPIN_RUN_DEF=${PRA}LL -DPIN_ERASE_DEF=${PEA}LL" \
      -LDFLAGS "$LDF" > build.log 2>&1 || { grep -m30 -iE "error" build.log; exit 1; } ;;
  fcunit)
    verilator --cc --exe --build -j ${JOBS:-4} $VFLAGS --vpi -Isrc -GL_LIMIT=3 -GD_LIMIT=5 -GFREE_FAULTS=1 -GBACKOFF_BASE_LOG2=4 \
      -GBACKOFF_MAX_SHIFT=2 -GFORGIVE_TOKENS=8 -GNV_WRITE_CLOCKS=6 --top-module ergo_fault_counter -Mdir . src/ctl_harden.vlt \
      src/ergo_fault_counter.sv src/tb_fault_counter.cpp -CFLAGS "-O1 -std=c++17" > build.log 2>&1 || { grep -m30 -iE "error" build.log; exit 1; } ;;
  lint)
    S=""; for f in $CTL; do S="$S src/$f"; done
    verilator --lint-only -Wall -Isrc $S --top-module ergo_controls -GLINK_EMULATION=1 -GLINK_POSITION=0 > lint-controls.log 2>&1 || true
    S=""; for f in $LANE; do S="$S src/$f"; done
    verilator --lint-only -Wall -Isrc $S --top-module ergo_stream_lane_open > lint-lane.log 2>&1 || true
    for l in lint-controls.log lint-lane.log; do
      echo "$l: $(grep -c '^%Error' $l | tr -d ' ') error lines (incl. the warning-count exit), $(grep -c '^%Warning' $l | tr -d ' ') warnings, $(grep '^%Warning' $l | grep -c 'src/ergo_' | tr -d ' ') in ergo_* files"
      grep '^%Warning' $l | grep 'src/ergo_' || true
    done ;;
  *) echo "unknown target $T"; exit 2 ;;
esac
echo "built $T${M:+ (mutant $M)} in $B"
