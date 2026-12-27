#!/bin/sh
# Build the K/V path test:
#   sh build_kv_path.sh BUILD_DIR [MUTANT[+MUTANT...]]
# DUT sim/kv_path_test_top.sv (rtl/ergo_kv_path.sv with its openers, sealer, key context and the real
# rtl/ergo_attention.sv), testbench sim/tb_kv_path.cpp, assertions on (--assert).
# Environment (defaults): NL=8 lanes, AP=4 positions per clock, ACH=2 heads computed, WIN=16, SLOTS=2, CTX_MAX=64
#   (MAXCTX = CTX_MAX), KV_LO=4096, JOBS=4, COPT=-O1 (the generated "slow" files, constructors and the symbol
#   table, are compiled at -O0: at -O1 the symbol table alone took over 7 minutes and 4 GB), HIER=0 (1 = hierarchical Verilation of the three attention
#   blocks). Two layers: layer 0 sliding, layer 1 global. KV_HI is computed from the layout
#   the testbench uses (regions in order layer, user, kind from KV_LO; 5 beats per row; ceil(WIN/NL) rows on the
#   sliding layer, ceil(CTX_MAX/NL) on the global one), so the window is exactly the K/V regions.
# PREFILL=1: the bench may start at a later position with records made by sim/kv_record_model.h (--prefill N):
#   sim/kv_prefill.vlt makes the sealer's next_position counters writable from C++. The RTL is the same.
# MUTANT (a control; applied to the build's copies of the RTL only, never to rtl/):
#   noring   the writer uses the position itself as the record index on a sliding layer (no ring): a write leaves
#            its region. KV-ASSERT-1 and the memory model's region check must fire.
#   nofence  both fence checks always pass: with a forced base (test case `fence`) a write leaves the K/V window.
#            KV-ASSERT-2 and the memory model's window check must fire.
#   nowatchdog the writer's time-out is removed: test cases wr_stall and ack_never must then not fault.
#   noregion   the per-region bound is removed: test case region must then not fault.
#   perbeat    the writer's wait is bounded per beat, not per record: test case drip must
#              then not fault.
# duplicated decisions (the writer and the row release decide twice, rail a and rail b; the base a region was announced with):
#   The five mutants above change BOTH rails (a mutant of one rail only makes the rails disagree, which faults).
#   With nofence alone the forced answer of test case `fence` stays inside the window, because the answer is first
#   compared with the announced base; it is shown by test case `fence_both` (announce and answer carry the same wrong
#   base), where KV-ASSERT-2 and the memory model's window check must fire. nowatchdog also removes the bound of the
#   wait for a region's announce: test case noann must then not fault.
# writer_a and writer_b (ergo_kv_write_ok_next, with ergo_kv_write_pos_next inside) test the record and
#   the beat again for the next tokens and addresses. noring, noregion, nofence, nobase, and the ties and removed
#   checks of inject below, change those tests as well as the path's own, which still drive the writer's state, the
#   write bus and the faults. Changed in one place only, the writer would stop instead of showing the control.
#   Since the digest's run deadline and the region bounds were added, some cases named above no longer show their mutant:
#   with noring the path faults at step 16 and writes nothing wrong. With nowatchdog, wr_stall and ack_never still fault,
#   but only at that deadline (about 4,650 clocks instead of 1,050 at WR_TIMEOUT 1024), and so does drip with perbeat.
#   noann still shows nowatchdog.
#   nobase     the answered write base is not compared with the announced one (both rails): test case `fence` with
#              --fence-base 0xffb (the record of row 1 then starts at KV_LO) must write outside its region;
#              KV-ASSERT-3 and the memory model's region check must fire.
#   epochreset the count of key setups goes back to zero at a reset (rule G1): test case wipe_then_reset must then
#              find the first session's key again.
#   redraw     a random draw that repeats the last one isn't refused (rule G2, ergo_kv_record.sv): test case
#              reset_same_seed must then report keys that are ready.
#   nohistory  the history check always says yes (both copies of both decisions in ergo_kv_digest.sv): test cases
#              reseal_bad and power_old_row must then not fault. sim/run_kv_path.sh runs them.
#   inject     TEST-ONLY FAULT INJECTION. The copy gets five registers that the bench writes through the simulator
#              (public_flat_rw; found by name, sim/tb_kv_path.cpp --tie, --off, --neg inj, --neg rail). While all are
#              zero the copy behaves as rtl/. One build then serves every control of the pairs:
#                inj_tie  one rail tied to yes: bit 0 chk_a, 1 chk_b (the record's verdict), 2 bt_a, 3 bt_b (each
#                         beat's), 4 c_cond, 5 c_cond_b (the release join). Test case erase_req only: bit 6, the
#                         attention unit's completion count B starts from A's wipe request; bit 7,
#                         count A starts from B's request
#                inj_off  a check removed on both rails: bit 0 the base match (as nobase), 1 the check of a later
#                         announce against the recorded base, 2 the own-capacity bounds of a record and of a beat in
#                         the announced region, 3 "every kept lane released", 4 the faults on a disagreement of the
#                         release rails (tokens, join, a lane's two verdicts)
#                inj_sel  one stuck wire or flipped register, with inj_lane and inj_val: 4 row_ready of lane inj_lane
#                         stuck low, 5 stuck high, 6 that lane's row_valid stuck high as the path sees it, 7 its
#                         row_rel_n stuck low, 8 its row_label_ok stuck high; 9 the position that lane's opener is
#                         told to expect is wrong (both label verdicts then say no), 10 = 9 and 8 together (a wrong
#                         label and the first verdict stuck at yes); 20 w_addr <= inj_val, 21 w_addr_n <= ~inj_val,
#                         22 both; 24 go_a <= yes; 26 the writer's state goes from W_BASE to W_BODY; 30 the wipe
#                         request of the attention unit's history A is missing, 31 that of history B (case erase_req)
# WR_TIMEOUT (default 1024): the writer's time-out in clocks for this test build (the die's default is 65,536).
# VFLAGS: extra Verilator options. With JOBS=1 Verilator writes the whole model as one C++ file, which took the
#   compiler over 12 minutes and 5.9 GB here; VFLAGS="--output-groups 12" splits it (the model is the same).
# The build stops if Verilator reports a USERFATAL (a parameter check), which -Wno-fatal would let through.
# Sources are copied into BUILD_DIR/src (make cannot take paths with spaces). OpenSSL from Homebrew.
set -e
HERE=$(cd "$(dirname "$0")" && pwd); B=$1; M=${2:-}
HF="$HERE/../copied/hardened"; R="$HERE/../rtl"
OSSL=${OSSL:-$(brew --prefix openssl@3 2>/dev/null || echo /usr)}
NL=${NL:-8}; AP=${AP:-4}; ACH=${ACH:-2}; WIN=${WIN:-16}; SLOTS=${SLOTS:-2}; CTX_MAX=${CTX_MAX:-64}; KV_LO=${KV_LO:-4096}
KV_HI=$((KV_LO + SLOTS * 2 * 5 * ((WIN + NL - 1) / NL + (CTX_MAX + NL - 1) / NL)))
HFV="HardFloat_primitives.v HardFloat_rawFN.v fNToRecFN.v recFNToFN.v recFNToRecFN.v addRecFN.v mulRecFN.v divSqrtRecFN_small.v HardFloat_specialize.v isSigNaNRecFN.v qwen_fp32_add_stage.sv qwen_fp32_mul_stage.sv qwen_exp_negative.sv qwen_zeroize.sv qwen_aes256_math.sv qwen_gcm_math.sv kv_aes256_pipe.sv kv_entropy_source.sv kv_record_key.sv"
mkdir -p "$B/src"
for f in $HFV HardFloat_consts.vi HardFloat_localFuncs.vi HardFloat_specialize.vi softmax-exp2.hex; do cp "$HF/$f" "$B/src/"; done
cp "$HF/softmax-exp2.hex" "$B/"
cp "$R/ergo_kv_digest.sv" "$R/ergo_kv_record.sv" "$R/ergo_kv_path.sv" "$R/ergo_attention.sv" "$HERE/kv_path_test_top.sv" "$HERE/tb_kv_path.cpp" "$HERE/attn_hier.vlt" "$HERE/kv_record_model.h" "$HERE/kv_digest_model.h" "$HERE/kv_prefill.vlt" "$B/src/"
mut() {   # mut FILE OLD NEW: replace exactly one occurrence, else stop
  python3 -B - "$B/src/$1" "$2" "$3" <<'PY'
import sys
p, a, b = sys.argv[1:4]; s = open(p).read()
if s.count(a) != 1: sys.exit("mutant: %d matches for %r in %s" % (s.count(a), a, p))
open(p, "w").write(s.replace(a, b))
PY
}
for m in $(echo "$M" | tr '+' ' '); do
case "$m" in
  noring) mut ergo_kv_path.sv "wire [20:0] w_j = job_glob ? {1'b0, w_pos} : ({1'b0, w_pos} & WINM);" "wire [20:0] w_j = {1'b0, w_pos};"
          mut ergo_kv_path.sv "wire [20:0] w_j_b = w_glob_b ? {1'b0, s_cmd_position} : ({1'b0, s_cmd_position} & WINM);" "wire [20:0] w_j_b = {1'b0, s_cmd_position};"
          mut ergo_kv_path.sv "wire [20:0] j_a={1'b0,w_pos} & (job_glob ? '1 : MASK);" "wire [20:0] j_a={1'b0,w_pos};"
          mut ergo_kv_path.sv "wire [20:0] j_b={1'b0,s_cmd_position} & (w_glob_b ? '1 : MASK);" "wire [20:0] j_b={1'b0,s_cmd_position};" ;;
  nowatchdog) mut ergo_kv_path.sv "wire w_stall_bad = on && (w_wait || w_pre) && !w_done && w_wd == WDW'(WR_TIMEOUT - 1);" "wire w_stall_bad = 1'b0;" ;;
  perbeat) mut ergo_kv_path.sv "wire w_done = s_ack_valid && s_ack_ready;" "wire w_done = (s_ack_valid && s_ack_ready) || (kv_wr_valid && kv_wr_ready);" ;;
  noregion) mut ergo_kv_path.sv "wire rec_in_region = 33'(32'(w_j >> LW) * 32'd5) + 33'd5 <= 33'(w_cap);" "wire rec_in_region = 1'b1;"
            mut ergo_kv_path.sv "wire rec_in_region_b = !(33'(32'(w_j_b >> LW) * 32'd5) + 33'd5 > 33'(w_cap_b));" "wire rec_in_region_b = 1'b1;"
            mut ergo_kv_path.sv "off_a+33'd5 <= 33'(w_cap) &&" "1'b1 &&"
            mut ergo_kv_path.sv "off_b+33'd5 <= 33'(cap_b) &&" "1'b1 &&" ;;
  epochreset) mut ergo_kv_record.sv "        aon_epoch <= epoch_d;" "        aon_epoch <= rst_n ? epoch_d : 32'd0;"
              mut ergo_kv_record.sv "        aon_epoch_n <= epoch_n_d;" "        aon_epoch_n <= rst_n ? epoch_n_d : 32'hffffffff;" ;;
  redraw) mut ergo_kv_record.sv "wire kcv_verdict_bad=need_kcv ? (kcv_have && kcv_new==aon_kcv) :" "wire kcv_verdict_bad=need_kcv ? 1'b0 :" ;;
  nofence) mut ergo_kv_path.sv "wire rec_in_fence = w_rec >= 33'(KV_LO) && w_rec + 33'd5 <= 33'(KV_HI);" "wire rec_in_fence = 1'b1;"
           mut ergo_kv_path.sv "wire beat_in_fence = w_beat_addr >= KV_LO && w_beat_addr < KV_HI;" "wire beat_in_fence = 1'b1;"
           mut ergo_kv_path.sv "wire rec_in_fence_b = !(w_rec_b < 33'(KV_LO) || w_rec_b + 33'd5 > 33'(KV_HI));" "wire rec_in_fence_b = 1'b1;"
           mut ergo_kv_path.sv "wire beat_in_fence_b = !(w_beat_addr_b < KV_LO || w_beat_addr_b >= KV_HI);" "wire beat_in_fence_b = 1'b1;"
           mut ergo_kv_path.sv "rec_a >= 33'(KV_LO) && rec_a+33'd5 <= 33'(KV_HI) &&" "1'b1 &&"
           mut ergo_kv_path.sv "rec_b >= 33'(KV_LO) && rec_b+33'd5 <= 33'(KV_HI) &&" "1'b1 &&"
           mut ergo_kv_path.sv "beat_a >= KV_LO && beat_a < KV_HI &&" "1'b1 &&"
           mut ergo_kv_path.sv "beat_b >= KV_LO && beat_b < KV_HI &&" "1'b1 &&" ;;
  nohistory) mut ergo_kv_digest.sv "assign s1 = INV ? ~|(a_calc ^ a_stored) : a_calc == a_stored;" "assign s1 = 1'b1;"
             mut ergo_kv_digest.sv "assign s2 = INV ? ~|(b_calc_n ^ b_stored_n) : b_calc_n == b_stored_n;" "assign s2 = 1'b1;" ;;
  nobase) mut ergo_kv_path.sv "wire base_ok = w_annv_a && w_base == w_ann;" "wire base_ok = w_annv_a;"
          mut ergo_kv_path.sv "wire base_ok_b = w_annv_b && !(w_base_b != w_ann_b);" "wire base_ok_b = w_annv_b;"
          mut ergo_kv_path.sv "w_annv_a && w_base == w_ann &&" "w_annv_a &&"
          mut ergo_kv_path.sv "w_annv_b && w_base_n == w_ann_n &&" "w_annv_b &&" ;;
  inject) mut ergo_kv_path.sv "    wire on = live && !halt;
    // a yes of rail a and a yes of rail b. Every other value of a token is a no.
" "    wire on = live && !halt;
    // a yes of rail a and a yes of rail b. Every other value of a token is a no.
    // MUTANT inject (test only): written by the bench through the simulator, sampled here once per clock
    logic [7:0] inj_sel /*verilator public_flat_rw*/; logic [6:0] inj_lane /*verilator public_flat_rw*/; logic [31:0] inj_val /*verilator public_flat_rw*/;
    logic [7:0] inj_tie /*verilator public_flat_rw*/; logic [7:0] inj_off /*verilator public_flat_rw*/;
    logic [7:0] inj_q, inj_tq, inj_oq; logic [6:0] inj_lq; logic [31:0] inj_vq;
    always_ff @(posedge clk) begin inj_q <= inj_sel; inj_lq <= inj_lane; inj_vq <= inj_val; inj_tq <= inj_tie; inj_oq <= inj_off; end
    wire [N_LANES-1:0] inj_l1 = N_LANES'(1) << inj_lq;
"
          # ties: one rail says yes
          mut ergo_kv_path.sv "wire [7:0] chk_a = (rec_in_fence" "wire [7:0] chk_a = (inj_tq[0] || rec_in_fence"
          mut ergo_kv_path.sv "wire [7:0] chk_b = (rec_in_fence_b" "wire [7:0] chk_b = (inj_tq[1] || rec_in_fence_b"
          mut ergo_kv_path.sv "wire [7:0] bt_a = (w_ok_a == YES_A" "wire [7:0] bt_a = (inj_tq[2] || w_ok_a == YES_A"
          mut ergo_kv_path.sv "wire [7:0] bt_b = (w_ok_b == YES_B" "wire [7:0] bt_b = (inj_tq[3] || w_ok_b == YES_B"
          # the same four verdicts inside both writers
          mut ergo_kv_path.sv "    parameter logic [7:0] TOKEN_A=8'ha5, TOKEN_B=8'h3c
) (
" "    parameter logic [7:0] TOKEN_A=8'ha5, TOKEN_B=8'h3c
) (
    input logic [7:0] inj_tq, inj_oq,
"
          mut ergo_kv_path.sv "    parameter logic [2:0] CHECK=2,
    localparam int LW=\$clog2(N_LANES)
) (
" "    parameter logic [2:0] CHECK=2,
    localparam int LW=\$clog2(N_LANES)
) (
    input logic [7:0] inj_tq, inj_oq,
"
          mut ergo_kv_path.sv "writer_a (" "writer_a (.inj_tq, .inj_oq,"
          mut ergo_kv_path.sv "writer_b (" "writer_b (.inj_tq, .inj_oq,"
          mut ergo_kv_path.sv "assign check_a=match_job" "assign check_a=inj_tq[0] || match_job"
          mut ergo_kv_path.sv "assign check_b=match_job" "assign check_b=inj_tq[1] || match_job"
          mut ergo_kv_path.sv "wire first_ok=w_ok_a == TOKEN_A" "wire first_ok=inj_tq[2] || w_ok_a == TOKEN_A"
          mut ergo_kv_path.sv "wire second_ok=w_ok_b == TOKEN_B" "wire second_ok=inj_tq[3] || w_ok_b == TOKEN_B"
          # the release join: each rail is one instance of ergo_kv_go_next, so the tie is put on its outputs. A tied rail
          # asks for a yes token in every clock its token is not already yes, as the tied condition did inside the join
          mut ergo_kv_path.sv "(* keep *) wire c_cond, c_cond_b;" "wire inj_ca, inj_cb; (* keep *) wire c_cond = inj_tq[4] || inj_ca; (* keep *) wire c_cond_b = inj_tq[5] || inj_cb;"
          mut ergo_kv_path.sv ".go_q(go_a), .cond(c_cond), .go_d(go_a_d)" ".go_q(go_a), .cond(inj_ca), .go_d(inj_ga)"
          mut ergo_kv_path.sv ".go_q(go_b), .cond(c_cond_b), .go_d(go_b_d)" ".go_q(go_b), .cond(inj_cb), .go_d(inj_gb)"
          # checks removed (both rails)
          mut ergo_kv_path.sv "wire base_ok = w_annv_a && w_base == w_ann;" "wire base_ok = w_annv_a && (inj_oq[0] || w_base == w_ann);"
          mut ergo_kv_path.sv "wire base_ok_b = w_annv_b && !(w_base_b != w_ann_b);" "wire base_ok_b = w_annv_b && (inj_oq[0] || !(w_base_b != w_ann_b));"
          mut ergo_kv_path.sv "wire ann_bad = reg_take &&" "wire ann_bad = !inj_oq[1] && reg_take &&"
          mut ergo_kv_path.sv "wire rec_in_cap = " "wire rec_in_cap = inj_oq[2] || "
          mut ergo_kv_path.sv "wire rec_in_cap_b = " "wire rec_in_cap_b = inj_oq[2] || "
          mut ergo_kv_path.sv "wire beat_in_reg = " "wire beat_in_reg = inj_oq[2] || "
          mut ergo_kv_path.sv "wire beat_in_reg_b = " "wire beat_in_reg_b = inj_oq[2] || "
          mut ergo_kv_path.sv "w_annv_a && w_base == w_ann &&" "w_annv_a && (inj_oq[0] || w_base == w_ann) &&"
          mut ergo_kv_path.sv "w_annv_b && w_base_n == w_ann_n &&" "w_annv_b && (inj_oq[0] || w_base_n == w_ann_n) &&"
          mut ergo_kv_path.sv "off_a+33'd5 <= 33'(job_glob ? FULL : SHORT);" "(inj_oq[2] || off_a+33'd5 <= 33'(job_glob ? FULL : SHORT));"
          mut ergo_kv_path.sv "off_b+33'd5 <= 33'(w_glob_b ? FULL : SHORT);" "(inj_oq[2] || off_b+33'd5 <= 33'(w_glob_b ? FULL : SHORT));"
          mut ergo_kv_path.sv "beat_a >= w_ann && beat_a-w_ann < (job_glob ? FULL : SHORT);" "(inj_oq[2] || (beat_a >= w_ann && beat_a-w_ann < (job_glob ? FULL : SHORT)));"
          mut ergo_kv_path.sv "beat_b >= ann_b && beat_b-ann_b < (w_glob_b ? FULL : SHORT) &&" "(inj_oq[2] || (beat_b >= ann_b && beat_b-ann_b < (w_glob_b ? FULL : SHORT))) &&"
          mut ergo_kv_path.sv "wire rel_all_a = " "wire rel_all_a = inj_oq[3] || "
          mut ergo_kv_path.sv "wire rel_all_b = " "wire rel_all_b = inj_oq[3] || "
          mut ergo_kv_path.sv "wire go_bad = on &&" "wire go_bad = !inj_oq[4] && on &&"
          mut ergo_kv_path.sv "wire join_bad = on &&" "wire join_bad = !inj_oq[4] && on &&"
          mut ergo_kv_path.sv "wire rdy_bad = on &&" "wire rdy_bad = !inj_oq[4] && on &&"
          # stuck wires between the path and one opener
          mut ergo_kv_path.sv "assign or_ready = c_xfer ? c_keep : '0;" "assign or_ready = ((c_xfer ? c_keep : '0) & ~(inj_q == 8'd4 ? inj_l1 : '0)) | (inj_q == 8'd5 ? inj_l1 : '0);"
          mut ergo_kv_path.sv ".row_valid(or_valid[l])," ".row_valid(or_valid_raw[l]),"
          mut ergo_kv_path.sv ".row_label_ok(lab_ok[l]), .row_rel_n(or_rel_n[l])," ".row_label_ok(lab_ok_raw[l]), .row_rel_n(or_rel_n_raw[l]),"
          mut ergo_kv_path.sv "    logic [N_LANES-1:0] or_rel_n;  " "    logic [N_LANES-1:0] or_valid_raw, lab_ok_raw, or_rel_n_raw;
    assign or_valid = or_valid_raw | (inj_q == 8'd6 ? inj_l1 : '0);
    assign lab_ok = lab_ok_raw | (inj_q == 8'd8 || inj_q == 8'd10 ? inj_l1 : '0);
    logic [N_LANES-1:0] or_rel_n;
    assign or_rel_n = or_rel_n_raw & ~(inj_q == 8'd7 ? inj_l1 : '0);
    logic [N_LANES-1:0] unused_inj_pad;  "
          # one lane's expected position wrong (codes 9 and 10): both label verdicts of that lane then say no
          mut ergo_kv_path.sv ".exp_position(c_info[22*l +: 20])," ".exp_position(c_info[22*l +: 20] ^ 20'((inj_q == 8'd9 || inj_q == 8'd10) && inj_lq == 7'(l))),"
          # flipped registers. The two addresses have a process of their own, so the condition on is written out
          mut ergo_kv_path.sv "        w_addr <= addr_d; w_lane <= lane_d;" "        w_addr <= on && (inj_q == 8'd20 || inj_q == 8'd22) ? inj_vq : addr_d; w_lane <= lane_d;"
          mut ergo_kv_path.sv "        w_addr_n <= addr_n_d; w_lane_n <= lane_n_d;" "        w_addr_n <= on && (inj_q == 8'd21 || inj_q == 8'd22) ? ~inj_vq : addr_n_d; w_lane_n <= lane_n_d;"
          mut ergo_kv_path.sv "            if (qk_take) begin xq[36*xq_w[1:0] +: 36]" "            if (inj_q == 8'd26 && wst == W_BASE) wst <= W_BODY;
            if (qk_take) begin xq[36*xq_w[1:0] +: 36]"
          # the next tokens: a tied rail (above), and code 24 (go_a is one flop per bit: its next value is yes)
          mut ergo_kv_path.sv "wire [7:0] go_a_d, go_b_d;" "wire [7:0] inj_ga, inj_gb; wire [7:0] go_a_d = ((inj_tq[4] && !go_y_a) || (on && inj_q == 8'd24)) ? YES_A : inj_ga; wire [7:0] go_b_d = (inj_tq[5] && !go_y_b) ? YES_B : inj_gb;"
          # the attention unit's two wipe requests (codes 30 and 31), and a count started from the other history's request
          # (tie bit 6: count B from A's request, bit 7: count A from B's).
          # inj_writes counts the store writes of the sweep
          mut ergo_kv_path.sv ".SWEEP_BUDGET(SWEEP_BUDGET)) attn (" ".SWEEP_BUDGET(SWEEP_BUDGET)) attn (.inj_req({inj_tq[7:6], inj_q == 8'd31, inj_q == 8'd30}),"
          mut ergo_attention.sv "    output logic                  ctl_bad,
" "    output logic                  ctl_bad,
    input  logic [3:0]            inj_req,
"
          mut ergo_attention.sv ") store_sweep (" ") store_sweep (.inj_req,"
          mut ergo_attention.sv "    input logic clk, rst_n, clear, abort_a, abort_b,
" "    input logic clk, rst_n, clear, abort_a, abort_b,
    input logic [3:0] inj_req,
"
          mut ergo_attention.sv "    wire wipe_a, wipe_b;
" "    wire wipe_a, inj_wb; wire wipe_b = inj_req[2] ? wipe_a : inj_wb;
    logic [31:0] inj_writes /*verilator public_flat_rw*/;
    always_ff @(posedge clk) if (sweep_write) inj_writes <= inj_writes + 1;
"
          mut ergo_attention.sv "wire start_a=!rst_n || (wipe_a && !wiping_a);" "wire start_a=!rst_n || (inj_req[3] ? wipe_b && !wiping_b : wipe_a && !wiping_a);"
          mut ergo_attention.sv ".wipe(wipe_a), .wiping(wiping_a)" ".wipe(wipe_a), .inj_lost(inj_req[0]), .wiping(wiping_a)"
          mut ergo_attention.sv ".wipe(wipe_b), .wiping(wiping_b)" ".wipe(inj_wb), .inj_lost(inj_req[1]), .wiping(wiping_b)"
          mut ergo_attention.sv "    output logic wipe, wiping
" "    input logic inj_lost,
    output logic wipe, wiping
"
          mut ergo_attention.sv "assign wipe = !rst_n ||" "assign wipe = !inj_lost && (!rst_n ||"
          mut ergo_attention.sv "|| phase == SCRUB;" "|| phase == SCRUB);" ;;
  *) echo "unknown mutant $m"; exit 2 ;;
esac
done
S=""; for f in $HFV ergo_kv_record.sv ergo_kv_digest.sv ergo_attention.sv ergo_kv_path.sv kv_path_test_top.sv; do S="$S src/$f"; done
X=""; ROM="-GEXP_ROM_FILE=\"src/softmax-exp2.hex\""
[ "${HIER:-0}" = 1 ] && { X="--hierarchical src/attn_hier.vlt"; ROM=""; }
PF=""; [ "${PREFILL:-0}" = 1 ] && { X="$X src/kv_prefill.vlt"; PF="-DPREFILL_BACKDOOR"; }
cd "$B"
verilator --cc --exe --build -j ${JOBS:-4} -O3 -fno-inline --assert --x-assign fast --x-initial fast -Wno-fatal -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC \
  -Wno-UNOPTFLAT -Wno-PINCONNECTEMPTY -Wno-PINMISSING -Wno-UNUSEDSIGNAL -Wno-UNUSEDPARAM -Wno-DECLFILENAME -Wno-GENUNNAMED -Wno-MULTIDRIVEN \
  -Wno-HIERBLOCK -Wno-UNSIGNED -Wno-WIDTHCONCAT -Wno-SYNCASYNCNET $X ${VFLAGS:-} -Isrc \
  -GN_LANES=$NL -GAP=$AP -GACH=$ACH -GWIN=$WIN -GSLOTS=$SLOTS -GLAYERS=2 -GCTX_MAX=$CTX_MAX -GMAXCTX=$CTX_MAX -GKV_LO=$KV_LO -GKV_HI=$KV_HI -GWR_TIMEOUT=${WR_TIMEOUT:-1024} $ROM \
  --top-module kv_path_test_top -Mdir . $S src/tb_kv_path.cpp \
  -MAKEFLAGS "OPT_FAST=${COPT:--O1} OPT_SLOW=-O0 OPT_GLOBAL=-O1" \
  -CFLAGS "-std=c++17 -I$OSSL/include -DNL=$NL -DAPD=$AP -DACH=$ACH -DWIN=$WIN -DNSLOTS=$SLOTS -DCTXMAX=$CTX_MAX -DKVLO=${KV_LO}u -DKVHI=${KV_HI}u -DWRTO=${WR_TIMEOUT:-1024} $PF" \
  -LDFLAGS "-L$OSSL/lib -lcrypto" > build.log 2>&1 || { grep -m30 -iE "error" build.log; tail -5 build.log; exit 1; }
if grep -q "USERFATAL" build.log; then grep -A2 "USERFATAL" build.log | head -8; echo "parameter check failed"; exit 1; fi
echo "built $B/Vkv_path_test_top${M:+ (mutant $M)}: $NL lanes, P $AP, $ACH heads, WIN $WIN, $SLOTS slots, CTX_MAX $CTX_MAX, K/V window [$KV_LO, $KV_HI)"
