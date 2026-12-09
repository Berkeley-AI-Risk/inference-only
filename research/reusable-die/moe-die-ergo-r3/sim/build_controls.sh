#!/bin/sh
# Build the controls tests of revision 2 (worker the design team).
#   sh build_controls.sh BUILD_DIR TARGET [MUTANT]
# TARGET: lane1 | lane0 (ergo_stream_lane_open, VERIFY_BUFFER 1 or 0), equiv1 | equiv0 (ergo_page_open at 1,024 beats
#         against the hardened opener), ring (eight ergo_controls on one board ring), lint (verilator --lint-only -Wall).
# MUTANT (controls that must make a test fail; applied to the build's copy of the source only, never to rtl/):
#   early_release   lane: a page's words are released as they leave the opener, before the tag check
#   egress_open     ring: token_valid = tok_in_valid (no egress gate)
#   run_admit_only  ring: run_enable = live && admitted (no key, link, fault or flush condition)
#   key_no_admit    ring: the weight-key gate does not wait for admission
#   dp_permit_rune  ring: dp_permit = run_enable (the same-clock fault term back: the die top's loop; P4)
#   dp_permit_nolink ring: dp_permit without linked (P2)
#   dp_permit_late  ring: dp_permit = run_enable_nf one clock late (P3, P2)
#   dp_permit_zero  ring: dp_permit = run_enable_nf || zeroize (P1)
#   (dp_permit_live, live && admitted && keyed && linked, was dropped: admission, key and link fall with the flush in
#   the same clock, so in these scenarios it equals dp_permit; controls-5)
#   xrot            equiv: the iterative key expansion (revision 3) leaves out RotWord in the even round keys
#   xnowait         equiv: START_H does not wait for the iterative key expansion (revision 3) to end
# Sources are copied into BUILD_DIR/src (make cannot take paths with spaces). OpenSSL from Homebrew.
set -e
HERE=$(cd "$(dirname "$0")" && pwd); B=$1; T=$2; M=${3:-}
HF="$HERE/../copied/hardened"; R="$HERE/../rtl"
OSSL=${OSSL:-$(brew --prefix openssl@3 2>/dev/null || echo /opt/homebrew/opt/openssl@3)}
# Demo identities for the lane test (NOT Ergo's: those come from the sealing tool).
MODEL_HEX=3f1c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19d0
LAYOUT_HEX=e7127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0e
mkdir -p "$B/src"
cp "$HERE/../../../qwen3-8b-cards/rtl/card/rtl/link_emulation_identity.svh" "$HF"/*.sv "$R/ergo_controls.sv" "$R/ergo_page_open.sv" "$R/ergo_stream_lane_open.sv" "$R/ergo_lane_mac.sv" \
   "$HERE/open_equiv_top.sv" "$HERE/controls_ring.sv" "$HERE"/tb_controls_*.cpp "$HERE/tb_open_equiv.cpp" "$B/src/"
mut() {   # mut FILE OLD NEW: replace exactly one occurrence, else stop
  python3 -B - "$B/src/$1" "$2" "$3" <<'PY'
import sys
p, a, b = sys.argv[1:4]; s = open(p).read()
if s.count(a) != 1: sys.exit("mutant: %d matches for %r in %s" % (s.count(a), a, p))
open(p, "w").write(s.replace(a, b))
PY
}
case "$M" in
  "") ;;
  early_release) mut ergo_stream_lane_open.sv "released <= released + (page_done ? PAGE_BEATS : 0)" "released <= released + (plain_valid ? 1 : 0)"
                 mut ergo_stream_lane_open.sv "assign beat_avail = !fault && (released != consumed);" "assign beat_avail = (released != consumed);" ;;
  egress_open)   mut ergo_controls.sv "assign token_valid = run_enable && tok_in_valid;" "assign token_valid = tok_in_valid;" ;;
  run_admit_only) mut ergo_controls.sv "assign run_enable = allowed && !flush && admitted && keyed && linked;" "assign run_enable = live_q && admitted;" ;;
  dp_permit_rune) mut ergo_controls.sv "assign dp_permit = run_enable_nf;" "assign dp_permit = run_enable;" ;;
  dp_permit_nolink) mut ergo_controls.sv "assign dp_permit = run_enable_nf;" "assign dp_permit = live_q && !flush && admitted && keyed;" ;;
  dp_permit_late) mut ergo_controls.sv "assign dp_permit = run_enable_nf;" "logic dpq; always_ff @(posedge clk) dpq <= run_enable_nf; assign dp_permit = dpq;" ;;
  dp_permit_zero) mut ergo_controls.sv "assign dp_permit = run_enable_nf;" "assign dp_permit = run_enable_nf || zeroize;" ;;
  key_no_admit)  mut ergo_controls.sv ".erased(erased && admitted), .erased_b(erased_b && admitted)," ".erased(erased), .erased_b(erased_b)," ;;
  xrot)          mut ergo_page_open.sv "(subword({xw[23:0],xw[31:24]}) ^ {xrc,24'd0})" "(subword(xw[31:0]) ^ {xrc,24'd0})" ;;
  xnowait)       mut ergo_page_open.sv "START_H: if(xk==0) begin" "START_H: begin" ;;
  *) echo "unknown mutant $M"; exit 2 ;;
esac
CTL="qwen_card_shape.sv qwen_aes256_math.sv qwen_gcm_math.sv qwen_zeroize.sv qwen_peer_gcm_frame.sv lka_sha256.sv lka_hmac.sv lka_x25519.sv link_entropy_source.sv link_entropy_die.sv link_identity.sv link_key_agreement.sv kv_entropy_source.sv kv_record_key.sv awic_root_block_verifier.sv awic_root_digest_rom.sv qwen_sha256_pipeline.sv qwen_rank_revocation.sv qwen_rank_weight_key_gate.sv gather_lane.sv gather_rank.sv ergo_controls.sv"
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
    S=""; for f in $CTL controls_ring.sv; do S="$S src/$f"; done
    python3 -B "$HERE/gen_controls_vectors.py" src
    verilator --cc --exe --build -j ${JOBS:-4} $VFLAGS -Isrc --top-module controls_ring -Mdir . $S src/tb_controls_ring.cpp \
      -CFLAGS "-O1 -std=c++17" > build.log 2>&1 || { grep -m30 -iE "error" build.log; exit 1; } ;;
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
