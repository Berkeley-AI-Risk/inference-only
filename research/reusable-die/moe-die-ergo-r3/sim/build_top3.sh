#!/bin/sh
# Build the end-to-end function test through the real die top and the real die link ( revision 3, worker
# the design team):
#   sh sim/build_top3.sh BUILD_DIR [LAYERS] [verilator -G overrides...]
# Top sim/die_top_ring3.sv: one ergo_die_top (rank REAL, default 0; N_LANES = 128, real GCM page openers) and seven
# sim/ergo_peer_stub.sv on one ring; test bench sim/tb_top3.cpp. As sim/build_func3.sh: the schedule ROM is made
# here from sim/token_shapes.py --layers LAYERS (default 2) --tokens 0 and sim/sched_rom.py; KV_LO / KV_HI come from
# the same run and are also written to BUILD_DIR/fence.txt for the test bench. The admission test roots
# (sim/gen_controls_vectors.py) go to BUILD_DIR/src. -GAP=2 is added unless an override names AP (the attention at
# AP = 16 takes Verilator very long; AP = 2 gives the right result for tokens 0 and 1).
# MODEL and LAYOUT derive from the fixture. Use the image directory and index suffix in REPLAY.md.
# A -G override must name a parameter of die_top_ring3 (it repeats only the ones set here; see its header).
#
# Environment:
#   ERGO_IMAGES        input directory containing the indexed rank image(s)
#   ERGO_INDEX_SUFFIX  index suffix after die{rank}, default .img.idx
#   ERGO_EXPECT        optional preselected model digest, required for comparison to a prior build
#   STEP=identity      stage inputs and generate identity.json without compiling
#   STEP      all (default) | verilate (C++ only) | make (compile an already verilated BUILD_DIR)
#   JOBS      make jobs, default 4          OGROUPS   --output-groups, default 160
#   VFLAGS    default "-fno-inline -fno-dfg" (see build_func3.sh for why)
#   SAVABLE   1 (default): --savable, so tb_top3's --save / --restore can skip the bring-up (about a quarter of a
#             million clocks of LKA1) on later runs of the same build; 0: without
#   SNAP      copy the sources from this folder (an earlier build's src) instead of the working tree
#   OPT_FAST / OPT_SLOW   default -O2 / -O0
#   UNOPTFLAT 1: Verilator warns on circular combinational logic (UNOPTFLAT, in build.log) instead of hiding it
#   MUTANT    a control that a die-top test must catch, applied to BUILD_DIR/src only (never to rtl/), as revision
#             2's build_die_top.sh: go_ungated (ergo_die_top: the core's go without run_enable; caught by
#             tb_top3 --scenario early_token) or rankless (ergo_die: page_base without the bound rank; caught at any
#             rank but 0, -GREAL=3). The name is written to BUILD_DIR/mutant.txt.
# Verilation stops if Verilator reports a USERFATAL (a module's parameter check), which -Wno-fatal would let through.
# The bench object is compiled first, so that an error in it shows in the first minutes.
# After editing only tb_top3.cpp:  cp sim/tb_top3.cpp BUILD_DIR/src/ && STEP=make sh sim/build_top3.sh BUILD_DIR
# Run from BUILD_DIR (the ROM files are read relative to it):
#   cd BUILD_DIR && ./Vdie_top_ring3 IMAGE.img STREAM_DIR IDS.txt $(cat fence.txt) --tokens 2
set -e
HERE=$(cd "$(dirname "$0")" && pwd); B=$1; LAYERS=${2:-2}; [ $# -ge 2 ] && shift 2 || shift 1
PY=${PY:-python3}; : "${LUT:?Set LUT to the generated sigmoid_q32.hex}"
HF="$HERE/../copied/hardened"; R="$HERE/../rtl"; STEP=${STEP:-all}
OSSL=${OSSL:-$(brew --prefix openssl@3 2>/dev/null || echo /usr)}
if [ "${SAVABLE:-1}" = 1 ]; then SAV="--savable"; SAVDEF="-DTB_SAVABLE=1"; else SAV=""; SAVDEF=""; fi
mkdir -p "$B/src"
if [ "$STEP" != make ]; then
  if [ -n "$SNAP" ]; then cp "$SNAP"/* "$B/src/"; else
    cp "$HF"/*.v "$HF"/*.vi "$HF"/*.sv "$HERE/../../../qwen3-8b-cards/rtl/card/rtl/link_emulation_identity.svh" "$R"/*.sv "$R"/*.svh "$HERE/ergo_peer_stub.sv" "$HERE/die_top_ring3.sv" \
       "$HERE/tb_top3.cpp" "$B/src/"
  fi
  cp "$HF/softmax-exp2.hex" "$LUT" "$B/"
  mut() {
    "$PY" -B - "$B/src/$1" "$2" "$3" <<'PY'
import sys
p, a, b = sys.argv[1:4]; s = open(p).read()
if s.count(a) != 1: sys.exit("mutant: %d matches for %r in %s" % (s.count(a), a, p))
open(p, "w").write(s.replace(a, b))
PY
  }
  case "${MUTANT:-}" in
    "") rm -f "$B/mutant.txt" ;;
    go_ungated) mut ergo_die_top.sv ".go(go && run_enable)" ".go(go)" ;;
    rankless)   mut ergo_die.sv ".page_base({link_rank, 7'(l), 22'd0})" ".page_base({3'd0, 7'(l), 22'd0})" ;;
    *) echo "unknown mutant $MUTANT"; exit 2 ;;
  esac
  if [ -n "${MUTANT:-}" ]; then echo "$MUTANT" > "$B/mutant.txt"; fi
  # Record the actual attention parallelism in run.cfg before binding it.
  ap=2
  APARG=-GAP=2
  for arg do
    case "$arg" in
      -GAP=*)
        [ -n "$APARG" ] || { echo "Duplicate AP" >&2; exit 2; }
        ap=${arg#-GAP=}
        APARG=""
        case "$ap" in 0*|''|*[!0-9]*) echo "Expected positive decimal AP" >&2; exit 2 ;; esac ;;
    esac
  done
  "$PY" -B "$HERE/token_shapes.py" --layers "$LAYERS" --tokens 0 --ap "$ap" > "$B/run.cfg"
  "$PY" -B "$HERE/sched_rom.py" "$B/run.cfg" > "$B/sched.hex" 2> "$B/sched.params"
  SW=$(grep -o "SCHED_WORDS=[0-9]*" "$B/sched.params"); LO=$(grep -o "KV_LO=[0-9]*" "$B/sched.params"); HI=$(grep -o "KV_HI=[0-9]*" "$B/sched.params")
  CTX=$(awk '$1 == "ctx_max" {print $2}' "$B/run.cfg")
  PG=$(awk '$1 == "page" {print $2}' "$B/run.cfg")
  [ "$PG" = 68 ] || { echo "layout page $PG: die_top_ring3 builds ergo_die_top at its default PAGE_BEATS (68)"; exit 2; }
  echo "${LO#KV_LO=} ${HI#KV_HI=}" > "$B/fence.txt"
  # Image, rank, schedule and layout agree between the sealer and the compiled RTL.
  : "${ERGO_IMAGES:?Set ERGO_IMAGES to the indexed input directory (see REPLAY.md)}"
  [ "${ERGO_INDEX_SUFFIX:-.img.idx}" = .img.idx ] || { echo "Die bench requires IMAGE.img.idx" >&2; exit 2; }
  rank=0
  for arg do
    case "$arg" in
      -GREAL=*) rank=${arg#-GREAL=} ;;
      -GMODEL*|-GLAYOUT*|-GLAYERS=*|-GKV_LO=*|-GKV_HI=*|-GSCHED_*|-GLUT=*|-GEXP_ROM_FILE=*|-GCTX_MAX=*|-GN_LANES=*|-GDIGEST_FILE=*)
        echo "Cannot override a bound input: $arg" >&2; exit 2 ;;
    esac
  done
  cp "$HERE/ergo_identity.h" "$B/src/"
  grep -q 'verify_ergo_input(' "$B/src/tb_top3.cpp" || { echo "Snapshot predates identity checks" >&2; exit 2; }
  identifiers=$("$PY" -I -S -B "$HERE/ergo_identity.py" --target die --rank "$rank" \
    --images "$ERGO_IMAGES" --layers "$LAYERS" --build "$B" \
    --index-suffix "${ERGO_INDEX_SUFFIX:-.img.idx}" ${ERGO_EXPECT:+--expect "$ERGO_EXPECT"})
  MODEL_HEX=${identifiers%% *}
  LAYOUT_HEX=${identifiers#* }
  "$PY" -B "$HERE/gen_controls_vectors.py" "$B/src" "$MODEL_HEX" > /dev/null
  echo "Ergo fixture MODEL=$MODEL_HEX LAYOUT=$LAYOUT_HEX"
  if [ "$STEP" = identity ]; then exit 0; fi

  HFV="HardFloat_primitives.v HardFloat_rawFN.v fNToRecFN.v recFNToFN.v recFNToRecFN.v addRecFN.v mulRecFN.v divSqrtRecFN_small.v HardFloat_specialize.v isSigNaNRecFN.v qwen_fp32_add_stage.sv qwen_fp32_mul_stage.sv qwen_exp_negative.sv"
  CTL="qwen_card_shape.sv qwen_aes256_math.sv qwen_gcm_math.sv qwen_zeroize.sv qwen_peer_gcm_frame.sv lka_sha256.sv lka_hmac.sv lka_x25519.sv link_entropy_source.sv link_entropy_die.sv link_identity.sv link_key_agreement.sv kv_entropy_source.sv kv_record_key.sv kv_aes256_pipe.sv awic_root_block_verifier.sv awic_root_digest_rom.sv qwen_sha256_pipeline.sv qwen_rank_revocation.sv qwen_rank_weight_key_gate.sv gather_lane.sv gather_rank.sv ergo_controls.sv"
  RTL="ergo_lane_mac.sv ergo_stream_lane.sv ergo_page_open.sv ergo_stream_lane_open.sv ergo_attention.sv ergo_kv_record.sv ergo_kv_path.sv moe_elem.sv moe_vec.sv moe_router.sv ergo_vec_blk.sv ergo_rope.sv ergo_qk_prep.sv ergo_head_reduce.sv ergo_vec.sv ergo_gather_seq.sv ergo_die.sv ergo_die_dp.sv ergo_die_top.sv ergo_peer_stub.sv die_top_ring3.sv"
  SRCS=""; for f in $CTL $HFV $RTL; do SRCS="$SRCS src/$f"; done
  date -u +%Y-%m-%dT%H:%M:%SZ > "$B/verilate-started-utc.txt"
  UOF=-Wno-UNOPTFLAT; [ "${UNOPTFLAT:-0}" = 1 ] && UOF=-Wwarn-UNOPTFLAT
  ( cd "$B" && verilator --cc --exe -O3 ${VFLAGS--fno-inline -fno-dfg} $SAV --x-assign fast --x-initial fast -Wno-fatal -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC \
    $UOF -Wno-PINCONNECTEMPTY -Wno-UNUSEDSIGNAL -Wno-UNUSEDPARAM -Wno-DECLFILENAME -Wno-GENUNNAMED -Wno-VARHIDDEN \
    -Wno-MULTIDRIVEN -Wno-SYNCASYNCNET -Isrc \
    --top-module die_top_ring3 -GN_LANES=128 -GLAYERS=$LAYERS -GCTX_MAX=$CTX -GMAXCTX=4096 -G$SW -G$LO -G$HI \
    -GSCHED_FILE='"sched.hex"' -GEXP_ROM_FILE='"softmax-exp2.hex"' -GLUT='"sigmoid_q32.hex"' \
    -GMODEL="256'h$MODEL_HEX" -GLAYOUT="256'h$LAYOUT_HEX" $APARG "$@" \
    --output-groups ${OGROUPS:-160} \
    -Mdir . $SRCS src/tb_top3.cpp \
    -CFLAGS "-std=c++17 -I$OSSL/include -DMODEL_HEX=\\\"$MODEL_HEX\\\" -DLAYOUT_HEX=\\\"$LAYOUT_HEX\\\" -DPAGE_DEF=$PG $SAVDEF" \
    -LDFLAGS "-L$OSSL/lib -lcrypto" > build.log 2>&1 ) || { grep -E "%Error|error:" -A3 "$B/build.log" | head -60; exit 1; }
  if grep -q "USERFATAL" "$B/build.log"; then grep -A2 "USERFATAL" "$B/build.log" | head -8; echo "parameter check failed"; exit 1; fi
  date -u +%Y-%m-%dT%H:%M:%SZ > "$B/verilate-finished-utc.txt"
  echo "verilated $B ($SW $LO $HI ctx $CTX $APARG $*)"
fi
if [ "$STEP" != verilate ]; then
  cd "$B"
  MK="make -f Vdie_top_ring3.mk OPT_FAST=${OPT_FAST:--O2} OPT_SLOW=${OPT_SLOW:--O0}"
  date -u +%Y-%m-%dT%H:%M:%SZ > make-started-utc.txt
  $MK tb_top3.o > make-tb.log 2>&1 || { grep -E "error" -A3 make-tb.log | head -40; echo "the bench did not compile (make-tb.log)"; exit 1; }
  $MK -j ${JOBS:-4} > make.log 2>&1 || { grep -E "error|\*\*\*" -A3 make.log | head -40; echo "make failed (make.log)"; exit 1; }
  date -u +%Y-%m-%dT%H:%M:%SZ > make-finished-utc.txt
  echo "built $B/Vdie_top_ring3"
fi
