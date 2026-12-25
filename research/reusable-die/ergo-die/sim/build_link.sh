#!/bin/sh
# Build the die-link tests.
#   sh build_link.sh BUILD_DIR TARGET [MUTANT]
# TARGET: ring   eight (ergo_controls + ergo_gather_seq) on one board ring (link_ring.sv, tb_link_ring.cpp)
#         stub   the same ring with dies 1..7 replaced by ergo_peer_stub (STUB_MASK 0xFE; STUB_MASK=.. to change)
#         unit   ergo_gather_seq alone against a model of its endpoint (tb_gather_seq.cpp): the refusal rule
#         head   ergo_head_reduce alone (tb_head_reduce.cpp)
#         hash   the share binding's sponge against sim/link_bind_model.py (tb_link_bind_hash.cpp; RPC)
#         sgen   link_session_gen alone (tb_link_session_gen.cpp; GW = 6 so that the top value is reached)
#         code   ergo_gather_seq with the share binding against a model of its endpoint, for the directed single-upset
#                test of the coded state and phase registers (tb_gather_code.cpp, gather_code.vlt)
#         lint   verilator --lint-only -Wall on ergo_gather_seq, ergo_head_reduce and ergo_peer_stub
# MUTANT (controls that must make a test fail; applied to the build's copy of the source only, never to rtl/):
#   no_refuse     ergo_gather_seq: a repeated or out-of-order request is accepted
#   early_done    ergo_gather_seq: done and the result state after six phases instead of seven
#   no_clear      ergo_gather_seq: no clear between two collectives
#   read_unmasked ergo_gather_seq: rd_data is not zeroed outside the result state
#   state_unmasked ergo_gather_seq: the read masks keep the word count but not the result state (only
#                 the unit test's leaky endpoint model can show it)
#   rail_onlyt    ergo_gather_rail: the run pair uses run_enable alone (on = t); the unit test's rail mode must fail
#   rail_nobad    ergo_gather_rail: a rail mismatch never sets bad; the unit test's rail mode must fail
#   no_timeout    ergo_gather_seq: no collective time-out (the unbounded build; no_timeout_b is the same mutation
#                 under a second name, for a second scenario)
#   bind_nocheck  link_share_bind and link_share_bind_ov: a root that differs from a commitment copy, or two copies
#                 that differ, are accepted (the control build of the detection tests; run them in mode
#                 control)
#   chain_notoken link_share_bind and link_share_bind_ov: the position's token is not folded into the transcript (the
#                 control of the `token` detection test and of the bench's transcript check T)
#   cap_short     ergo_gather_seq, OVERLAP: each read window reads only its first group (half the halves are never
#                 hashed; the control of the binding's count of leaves and of the early-end check)
#   no_commit_first ergo_gather_seq: the data units' flits are not held until the commitments of phase 0 are exchanged
#                 (the control of the bench's check C)
#   code_nocheck  ergo_gather_seq: the state and phase copies are not compared and an unknown state code is not a
#                 fault (the control of the directed upset test, target code)
#   gen_nostep    link_session_gen: the generation does not step when the die's requests go back (target sgen)
#   verdict_one_rail link_share_bind_ov: side B of the verdict is side A (one rail; the
#                 control of the SEU forge test)
#   fill_unhashed link_share_bind_ov: lane 1's words past the count are hashed as zero, not as received (the
#                 control of oneword case 1 with OVERLAP)
#   pad_nocheck   link_share_bind_ov: a padding slot read in a window is not checked to be zero (control of `pad`)
#   par_one_rail  ergo_gather_seq: the complemented copies of the word count, half, words per unit and used units are
#                 not compared (control of `parseu`)
#   fold_nocheck  ergo_gather_seq, OVERLAP: the result state shows a row without comparing its fold (control of
#                 `scrseu`)
#   no_tag_fault  ergo_controls: a received unit tag that names no unit does not fault the die (the link then stalls
#                 until the time-out; the control of the `utag` scenario's "at once" check, LU=2 BIND=1)
# The unit build has COL_TIMEOUT = 3000 (the bench's model never needs more than a few hundred clocks); the ring
# builds have the module's default (65,536).
# Sources are copied into BUILD_DIR/src (make cannot take paths with spaces). JOBS default 4.
# LU (environment, default 1): link units per die for the ring and stub builds (ergo_controls LINK_UNITS); LU > 1
# needs every die to be a full endpoint (target ring).
# BIND (environment, default 0): 1 builds the ring and stub targets with the share binding
# (link_ring BIND: ergo_controls LINK_BIND, ergo_gather_seq BIND), as the die top does.
# OVL (environment, default 1): with BIND, 1 checks during the exchange (link_share_bind_ov, as the die top does) and
# 0 after it (link_share_bind: the serial check, the control that shows its cost). Targets ring, stub and code.
# The ring and stub builds take sim/link_tamper.vlt and --vpi: the bench can write a lane's scratch (the detection
# tests of the share binding play one compromised die that way). The design's sources are not changed by it.
set -e
HERE=$(cd "$(dirname "$0")" && pwd); B=$1; T=$2; M=${3:-}
HF="$HERE/../copied/hardened"; R="$HERE/../rtl"
PY=${PY:-python3}
mkdir -p "$B/src"
cp "$HF"/*.sv "$HF"/*.svh "$R/ergo_controls.sv" "$R/ergo_fault_counter.sv" "$HERE/ergo_live_authority_sim.sv" "$R/ergo_wkey_kdf.sv" "$R"/ergo_mlkem*.sv "$R/ergo_lka2_eph.sv" "$R/ergo_link_pqc.sv" "$R/ergo_link_cast_kat.svh" "$R/ergo_gather_seq.sv" "$R/link_bind_hash.sv" "$R/link_share_bind.sv" "$R/link_share_bind_ov.sv" "$HERE/ergo_peer_stub.sv" "$HERE/link_ring.sv" \
   "$HERE/tb_link_ring.cpp" "$B/src/"
for f in ergo_head_reduce.sv link_session_gen.sv; do [ -f "$R/$f" ] && cp "$R/$f" "$B/src/"; done
for f in tb_gather_seq.cpp tb_head_reduce.cpp gather_seq_unit.sv link_bind_hash_top.sv tb_link_bind_hash.cpp link_bind_model.py link_bind_model.h link_tamper.vlt tb_gather_code.cpp gather_code.vlt tb_link_session_gen.cpp; do [ -f "$HERE/$f" ] && cp "$HERE/$f" "$B/src/"; done
mut() {   # mut FILE OLD NEW: replace exactly one occurrence, else stop
  "$PY" -B - "$B/src/$1" "$2" "$3" <<'PY'
import sys
p, a, b = sys.argv[1:4]; s = open(p).read()
if s.count(a) != 1: sys.exit("mutant: %d matches for %r in %s" % (s.count(a), a, p))
open(p, "w").write(s.replace(a, b))
PY
}
# the lane's tx_data gated on the key schedule, with its simulation checks (a patched copy of the
# hardened gather_lane.sv; copied/hardened/ is not changed). The mutants kdf_offer and tx_ungated are its controls.
case "$M" in kdf_offer|tx_ungated) GLM=$M ;; *) GLM= ;; esac
"$PY" -B "$HERE/patch_gather_lane.py" "$B/src" $GLM > /dev/null
case "$M" in
  "") ;;
  kdf_offer|tx_ungated) ;;
  link_data_ungated) mut ergo_controls.sv "assign g_tx_data[d] = g_tx_valid[d] ? u_tx_data[sel][d] : '0;" "assign g_tx_data[d] = u_tx_data[sel][d];" ;;
  no_refuse)     mut ergo_gather_seq.sv "if (req_bad) begin failed <= 1'b1; nx = S_IDLE; end" "if (1'b0) begin failed <= 1'b1; nx = S_IDLE; end" ;;
  early_done)    mut ergo_gather_seq.sv "localparam int LAST_PH = CARD_RANKS - 2;" "localparam int LAST_PH = CARD_RANKS - 3;" ;;
  no_clear)      mut ergo_gather_seq.sv "nx = state == S_HOLD ? S_CLEAR : S_LOAD;" "nx = S_LOAD;" ;;
  read_unmasked) mut ergo_gather_seq.sv "rd_data <= state == S_HOLD && !rd_end && rd_v ? rd_unit_data[rd_sel] : '0;" "rd_data <= rd_unit_data[rd_sel];" ;;
  state_unmasked) mut ergo_gather_seq.sv "rd_v <= state == S_HOLD && !rd_end && {1'b0, rd_idx} < words_q;" "rd_v <= {1'b0, rd_idx} < words_q;"
                 mut ergo_gather_seq.sv "rd_data <= state == S_HOLD && !rd_end && rd_v ? rd_unit_data[rd_sel] : '0;" "rd_data <= rd_v ? rd_unit_data[rd_sel] : '0;" ;;
  rail_onlyt)    mut ergo_gather_seq.sv "    assign on = t && !f;" "    assign on = t;" ;;
  rail_nobad)    mut ergo_gather_seq.sv "        else if (t == f) bad <= 1'b1;" "        else bad <= 1'b0;" ;;
  no_timeout|no_timeout_b) mut ergo_gather_seq.sv "wire wd_expired = COL_TIMEOUT != 0 && busy && wd_q == WDW'(COL_TIMEOUT);" "wire wd_expired = 1'b0;" ;;
  bind_nocheck)  mut link_share_bind.sv "wire root_ok = r_done && !r_own && s2_v && r_dig == s2_ca && s2_ca == s2_cb;" "wire root_ok = r_done && !r_own && s2_v;"
                 mut link_share_bind_ov.sv "assign root_ok[s] = rr_done[s] && rr_ver[s] && rr_dig[s] == rr_ca[s] && rr_cceq[s];" "assign root_ok[s] = rr_done[s] && rr_ver[s];"
                 mut link_share_bind_ov.sv "assign root_okb[s] = rr_done[s] && rr_ver[s] && ~|(rr_dig[s] ^ rr_cb[s]) && !rr_ccne[s];" "assign root_okb[s] = rr_done[s] && rr_ver[s];" ;;
  verdict_one_rail) mut link_share_bind_ov.sv "assign root_okb[s] = rr_done[s] && rr_ver[s] && ~|(rr_dig[s] ^ rr_cb[s]) && !rr_ccne[s];" "assign root_okb[s] = root_ok[s];" ;;
  fill_unhashed) mut link_share_bind_ov.sv "            w = bk[l][br[l]][int'(k) - 1];" "            if (l == 0 || 8'(half_q) + k - 8'd1 < words_q) w = bk[l][br[l]][int'(k) - 1];" ;;
  pad_nocheck)   mut link_share_bind_ov.sv "                if (cap_pad_bad) bad <= 1'b1;" "" ;;
  par_one_rail)  mut ergo_gather_seq.sv "|| (phase_q ^ phase_n) != '1 || par_bad;" "|| (phase_q ^ phase_n) != '1;" ;;
  fold_nocheck)  mut ergo_gather_seq.sv "if (BIND && OVERLAP && state == S_HOLD && !rd_end && (rd_v || rd_v_b) && fold_bad) begin" "if (1'b0) begin" ;;
  chain_notoken) mut link_share_bind.sv "fold_need <= col_newpos; fold_run <= 1'b0;" "fold_need <= 1'b0; fold_run <= 1'b0;"
                 mut link_share_bind_ov.sv "fold_need <= col_newpos; fold_run <= 1'b0;" "fold_need <= 1'b0; fold_run <= 1'b0;" ;;
  cap_short)     mut ergo_gather_seq.sv "cap_ngrp = p == '0 ? 2'd3 : int'(p) == CARD_RANKS / 2 - 1 ? 2'd1 : 2'd2;" "cap_ngrp = 2'd1;" ;;
  no_commit_first) mut ergo_gather_seq.sv "cf_hold[u] = COMMIT_FIRST && u < UNITS && !cf_open_q;" "cf_hold[u] = 1'b0;" ;;
  gen_nostep)    mut link_session_gen.sv "assign generation = back && !top ? gen_q + 1'b1 : gen_q;" "assign generation = gen_q;" ;;
  no_tag_fault)  mut ergo_controls.sv "if (linked && !linking && link_rx_valid[d] && int'(link_rx_unit[d]) >= NU) g_fault[d] = 1'b1;" "" ;;
  code_nocheck)  mut ergo_gather_seq.sv "wire code_bad = !state_legal || (8'(state) ^ state_n) != 8'hFF || (phase_q ^ phase_n) != '1 || par_bad;" "wire code_bad = 1'b0;" ;;
  *) echo "unknown mutant $M"; exit 2 ;;
esac
CTL="qwen_card_shape.sv qwen_aes256_math.sv qwen_gcm_math.sv qwen_zeroize.sv qwen_peer_gcm_frame.sv lka_sha256.sv lka_hmac.sv lka_x25519.sv link_entropy_source.sv link_entropy_die.sv link_identity.sv ergo_mlkem_keccak1600.sv ergo_mlkem_ntt.sv ergo_mlkem1024_seq.sv ergo_lka2_eph.sv ergo_link_pqc.sv kv_entropy_source.sv kv_record_key.sv awic_root_block_verifier.sv awic_root_digest_rom.sv qwen_sha256_pipeline.sv qwen_rank_revocation.sv ergo_wkey_kdf.sv gather_lane.sv gather_rank.sv ergo_controls.sv ergo_fault_counter.sv link_bind_hash.sv link_share_bind.sv link_share_bind_ov.sv ergo_gather_seq.sv"
VFLAGS="-O3 --x-assign fast --x-initial fast -Wno-fatal -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC -Wno-UNOPTFLAT -Wno-PINCONNECTEMPTY -Wno-UNUSEDSIGNAL -Wno-DECLFILENAME -Wno-MULTIDRIVEN -Wno-SYNCASYNCNET"
cd "$B"
case "$T" in
  ring|stub)
    MASK=0; [ "$T" = stub ] && MASK=${STUB_MASK:-254}
    S=""; for f in $CTL ergo_live_authority_sim.sv ergo_peer_stub.sv link_ring.sv; do S="$S src/$f"; done
    "$PY" -B "$HERE/gen_controls_vectors.py" src > /dev/null
    verilator --cc --exe --build -j ${JOBS:-4} $VFLAGS --vpi -Isrc --top-module link_ring -GSTUB_MASK="8'd$MASK" -GLU=${LU:-1} -GBIND=${BIND:-0} -GOVL=${OVL:-1} -GFC_FREE=${FC_FREE:-255} -Mdir . src/link_tamper.vlt $S src/tb_link_ring.cpp \
      -CFLAGS "-O1 -std=c++17 -DSTUB_MASK_DEF=$MASK -DLU_DEF=${LU:-1} -DBIND_DEF=${BIND:-0} -DOVL_DEF=${OVL:-1}" > build.log 2>&1 || { grep -m30 -iE "error" build.log; exit 1; } ;;
  hash)
    verilator --cc --exe --build -j ${JOBS:-4} $VFLAGS -Isrc --top-module link_bind_hash_top -GRPC=${RPC:-3} -Mdir . src/link_bind_hash.sv src/link_bind_hash_top.sv src/tb_link_bind_hash.cpp \
      -CFLAGS "-O1 -std=c++17" > build.log 2>&1 || { grep -m30 -iE "error" build.log; exit 1; } ;;
  sgen)
    verilator --cc --exe --build -j ${JOBS:-4} $VFLAGS -Isrc --top-module link_session_gen -GGW=6 -Mdir . src/link_session_gen.sv src/tb_link_session_gen.cpp \
      -CFLAGS "-O1 -std=c++17 -DGW_DEF=6" > build.log 2>&1 || { grep -m30 -iE "error" build.log; exit 1; } ;;
  code)
    verilator --cc --exe --build -j ${JOBS:-4} $VFLAGS -Isrc --top-module ergo_gather_seq -GCOL_TIMEOUT=3000 -GBIND=1 -GOVERLAP=${OVL:-1} -Mdir . src/gather_code.vlt src/qwen_card_shape.sv src/link_bind_hash.sv src/link_share_bind.sv src/link_share_bind_ov.sv src/ergo_gather_seq.sv src/tb_gather_code.cpp \
      -CFLAGS "-O1 -std=c++17 -DOVL_DEF=${OVL:-1}" > build.log 2>&1 || { grep -m30 -iE "error" build.log; exit 1; } ;;
  unit)
    verilator --cc --exe --build -j ${JOBS:-4} $VFLAGS -Isrc --top-module ergo_gather_seq -GCOL_TIMEOUT=3000 -GBIND=0 -Mdir . src/qwen_card_shape.sv src/link_bind_hash.sv src/link_share_bind.sv src/link_share_bind_ov.sv src/ergo_gather_seq.sv src/tb_gather_seq.cpp \
      -CFLAGS "-O1 -std=c++17 -DCOL_TIMEOUT_DEF=3000" > build.log 2>&1 || { grep -m30 -iE "error" build.log; exit 1; } ;;
  head)
    verilator --cc --exe --build -j ${JOBS:-4} $VFLAGS -Isrc --top-module ergo_head_reduce -Mdir . src/ergo_head_reduce.sv src/tb_head_reduce.cpp \
      -CFLAGS "-O1 -std=c++17" > build.log 2>&1 || { grep -m30 -iE "error" build.log; exit 1; } ;;
  lint)
    verilator --lint-only -Wall -Isrc src/qwen_card_shape.sv src/link_bind_hash.sv src/link_share_bind.sv src/link_share_bind_ov.sv src/ergo_gather_seq.sv --top-module ergo_gather_seq -GBIND=0 > lint-gather-seq.log 2>&1 || true
    verilator --lint-only -Wall -Isrc src/qwen_card_shape.sv src/link_bind_hash.sv src/link_share_bind.sv src/link_share_bind_ov.sv src/ergo_gather_seq.sv --top-module ergo_gather_seq -GBIND=1 > lint-gather-seq-bind.log 2>&1 || true
    verilator --lint-only -Wall -Isrc src/qwen_card_shape.sv src/link_bind_hash.sv src/link_share_bind.sv src/link_share_bind_ov.sv src/ergo_gather_seq.sv --top-module ergo_gather_seq -GBIND=1 -GOVERLAP=0 > lint-gather-seq-bind-serial.log 2>&1 || true
    verilator --lint-only -Wall -Isrc src/qwen_card_shape.sv src/link_bind_hash.sv src/link_share_bind.sv src/link_share_bind_ov.sv src/ergo_gather_seq.sv --top-module ergo_gather_seq -GBIND=1 -GUNITS=16 > lint-gather-seq-bind-u16.log 2>&1 || true
    [ -f src/ergo_head_reduce.sv ] && { verilator --lint-only -Wall -Isrc src/ergo_head_reduce.sv --top-module ergo_head_reduce > lint-head-reduce.log 2>&1 || true; }
    S=""; for f in $CTL ergo_live_authority_sim.sv ergo_peer_stub.sv; do S="$S src/$f"; done
    verilator --lint-only -Wall -Isrc $S --top-module ergo_peer_stub -GLINK_POSITION=0 > lint-peer-stub.log 2>&1 || true
    verilator --lint-only -Wall -Isrc $S --top-module ergo_peer_stub -GLINK_POSITION=0 -GLINK_BIND=1 > lint-peer-stub-bind.log 2>&1 || true
    [ -f src/link_session_gen.sv ] && { verilator --lint-only -Wall -Isrc src/link_session_gen.sv --top-module link_session_gen > lint-session-gen.log 2>&1 || true; }
    for l in lint-*.log; do
      echo "$l: $(grep -c '^%Warning' $l | tr -d ' ') warnings, $(grep '^%Warning' $l | grep -c -E 'src/(ergo_(gather_seq|head_reduce|peer_stub)|link_(bind_hash|share_bind|share_bind_ov|session_gen))' | tr -d ' ') in the link files, $(grep -c '^%Error:' $l | tr -d ' ') error lines"
      grep -A3 '^%Warning' $l | grep -A3 -E 'src/(ergo_(gather_seq|head_reduce|peer_stub)|link_(bind_hash|share_bind|session_gen))' || true
    done ;;
  *) echo "unknown target $T"; exit 2 ;;
esac
echo "built $T${M:+ (mutant $M)} in $B"
