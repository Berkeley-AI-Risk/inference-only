#!/bin/sh
# Build the end-to-end function test through the real die top and the real die link:
#   sh sim/build_top3.sh BUILD_DIR [LAYERS] [verilator -G overrides...]
# Top sim/die_top_ring3.sv: one ergo_die_top (rank REAL, default 0; N_LANES = 128, real GCM page openers) and seven
# sim/ergo_peer_stub.sv on one ring; test bench sim/tb_top3.cpp. The schedule ROM is made
# here from sim/token_shapes.py --layers LAYERS (default 2) --tokens 0 and sim/sched_rom.py; KV_LO / KV_HI come from
# the same run and are also written to BUILD_DIR/fence.txt for the test bench. The admission test roots
# (sim/gen_controls_vectors.py) go to BUILD_DIR/src. -GAP=4 is added unless an override names AP (the attention at
# AP = 16 takes Verilator very long; AP = 4 gives the right result for tokens 0 and 1).
# MODEL is the fixture's model identity (sim/ergo_identity.py over the image, its index, run.cfg, the
# schedule, the fence and the LUTs, ordered and domain-separated); the admission tag (die_top_ring3's TAG and
# ergo_die_top's MODEL_TAG) is MODEL. LAYOUT, the page AAD the RTL is built with: with PPROT=1 (the default) it is
# the page check's layout_id of the schedule, the K/V window, the context limit and the protective switches (the die recomputes
# it from its loaded registers, ergo_layout_bind); with PPROT=0 (no layout binding) it is the fixture's layout
# commitment. The bench checks the fixture's own layout commitment as FIXTURE_LAYOUT_HEX (sim/ergo_identity.h).
# The openers hold lane_key = KDF(wkey; MODEL, LAYOUT, admit_digest, SALT_HEX, build word)
# (rtl/ergo_wkey_kdf.sv); the key the bench seals with is derived here (PPROT=0: sim/wkey_kdf.py over the 8-page test
# table; PPROT=1: sim/seal_image.py's manifest), written to BUILD_DIR/lane-key.txt and passed as LANE_KEY_HEX.
# Use the image directory and index suffix in REPLAY.md.
# A -G override must name a parameter of die_top_ring3 (it repeats only the ones set here; see its header).
#
# Environment:
#   ERGO_IMAGES        input directory containing the indexed rank image(s)
#   ERGO_INDEX_SUFFIX  index suffix after die{rank}, default .img.idx
#   ERGO_EXPECT        optional preselected model digest, required for comparison to a prior build
#   STEP=identity      stage inputs and generate identity.json without compiling
#   STEP      all (default) | verilate (C++ only) | make (compile an already verilated BUILD_DIR)
#   JOBS      make jobs, default 4          OGROUPS   --output-groups, default 160
#   VFLAGS    default "-fno-inline -fno-dfg"
#   PIN_RUN_AT  the start deadline (session clocks) of the real die and of the seven stubs alike. Unset: the
#             die's 655,360 and the stubs' 2,097,152 of die_top_ring3.sv, enough for a two-layer root table. A 64-layer
#             table needs 4194304. The build stops if the deadline cannot cover the die's own table (ergo_controls),
#             and tb_top3 waits for the admission as long as the deadline.
#   SAVABLE   1 (default): --savable, so tb_top3's --save / --restore can skip the bring-up (about a quarter of a
#             million clocks of link bring-up) on later runs of the same build; 0: without
#   SNAP      copy the sources from this folder (an earlier build's src) instead of the working tree
#   OPT_FAST / OPT_SLOW   default -O2 / -O0
#   PROBE     1: also make each lane's `released` (beats released to its MAC) readable (sim/probe_released.vlt), so
#             tb_top3 prints the total at the end and at a fault; no effect on the design
#   UNOPTFLAT 1: Verilator warns on circular combinational logic (UNOPTFLAT, in build.log) instead of hiding it
#   MUTANT    a control that a die-top test must catch, applied to BUILD_DIR/src only (never to rtl/):
#             go_ungated (ergo_die_top: the core's go without run_enable; caught by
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
    cp "$HF"/*.v "$HF"/*.vi "$HF"/*.sv "$HF"/*.svh "$R"/*.sv "$R"/*.svh "$HERE/ergo_live_authority_sim.sv" "$HERE/ergo_peer_stub.sv" "$HERE/die_top_ring3.sv" \
       "$HERE/tb_top3.cpp" "$B/src/"
    "$PY" -B "$HERE/patch_gather_lane.py" "$B/src" > /dev/null   # the lane with gated outputs (a patched copy; copied/hardened/ unchanged)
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
    go_ungated) mut ergo_die_top.sv ".go(go && run_en_i), .go_n(!go || run_enable_n)" ".go(go), .go_n(!go)" ;;   # the core reads both rails (at its point of use)
    # the pin checks' controls (run with --pin-stop: each fails
    # within a few clocks of reset instead of after the bring-up)
    pin_run_early)  mut ergo_controls.sv "rep_q <= rst_n && live && (sc_q > SC_W'(PIN_RUN_AT)) && !end_q;" "rep_q <= rst_n && live && !end_q;" ;;
    pin_wipe_early) mut ergo_controls.sv "zp_q <= !rst_n || !live || (sc_q <= SC_W'(PIN_ERASE_AT)) || end_q;" "zp_q <= !rst_n || !live || end_q;" ;;
    pin_fault_on)   mut ergo_controls.sv "    assign fault_out = end_q;" "    assign fault_out = end_q || !linked;" ;;
    rankless)   mut ergo_die.sv ".page_base({link_rank, 7'(l), 22'd0})" ".page_base({3'd0, 7'(l), 22'd0})" ;;
    *) echo "unknown mutant $MUTANT"; exit 2 ;;
  esac
  if [ -n "${MUTANT:-}" ]; then echo "$MUTANT" > "$B/mutant.txt"; fi
  # Record the actual attention parallelism in run.cfg before binding it.
  ap=4
  APARG=-GAP=4
  for arg do
    case "$arg" in
      -GAP=*)
        [ -n "$APARG" ] || { echo "Duplicate AP" >&2; exit 2; }
        ap=${arg#-GAP=}
        APARG=""
        case "$ap" in 0*|''|*[!0-9]*) echo "Expected positive decimal AP" >&2; exit 2 ;; esac ;;
    esac
  done
  "$PY" -B "$HERE/token_shapes.py" --layers "$LAYERS" --tokens 0 --ctx "${CTX_MAX:-4096}" --ap "$ap" > "$B/run.cfg"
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
      -GMODEL*|-GLAYOUT*|-GLAYERS=*|-GKV_LO=*|-GKV_HI=*|-GSCHED_*|-GLUT=*|-GEXP_ROM_FILE=*|-GCTX_MAX=*|-GMAXCTX=*|-GN_LANES=*|-GDIGEST_FILE=*)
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
  FIXTURE_LAYOUT_HEX=$LAYOUT_HEX
  [ "${PPROT:-1}" = 0 ] || [ "$rank" = "${RANK:-0}" ] || { echo "RANK (${RANK:-0}) and -GREAL ($rank) differ" >&2; exit 2; }
  "$PY" -B "$HERE/gen_controls_vectors.py" "$B/src" "$MODEL_HEX" > /dev/null
  echo "Ergo fixture MODEL=$MODEL_HEX LAYOUT=$LAYOUT_HEX"
  if [ "$STEP" = identity ]; then exit 0; fi
  SALT_HEX=${SALT_HEX:-5a175a175a175a175a175a175a175a175a175a175a175a175a175a175a175a17}   # the image salt; demo value for the test image
  echo "$SALT_HEX" > "$B/salt.txt"
  # build word 7: ROOT_CHECK = 0, LAYOUT_BIND = 0 (the PPROT=0 build below) and LINK_EMULATION = 1 (die_top_ring3
  # builds every die with the emulation identity), as in ergo_die_top's BUILD_WORD. The tag of the test table is
  # MODEL (die_top_ring3's TAG).
  LK=$(python3 -B "$HERE/wkey_kdf.py" derive a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebf $MODEL_HEX $LAYOUT_HEX \
       "$B/src/test-root-digests.hex" $MODEL_HEX 8 4 $SALT_HEX 7 | cut -d' ' -f2)
  [ ${#LK} = 64 ] || { echo "lane key derivation failed"; exit 1; }
  # PPROT=1 (the default): the die as ergo_die_top's defaults build it, with EXPERT_HIDE = HIDE (default
  # 0; 2 is not protective as built). LAYOUT is the digest of the schedule, the K/V window, the context limit and
  # the protective switches (sim/layout_id.py via seal_image.py --layout auto, once the table is known; the die
  # recomputes it from its loaded registers). The real die's
  # root table is derived from IMAGE (env, die RANK's plaintext image, with EVERY expert of the MoE layers:
  # build_image.py --experts all, so that every page of the table exists) by sim/seal_image.py, which also
  # seals the image under the lane key that follows from that table (build word 4: LINK_EMULATION = 1, as
  # die_top_ring3 builds the die): run with --sealed BUILD_DIR/sealed.
  # PPROT=0: the page check, the layout check and the fixed fetch pattern off, and the 8-page test table (a test build).
  GPROT="-GROOT_CHECK=0 -GEXPERT_HIDE=0 -GLAYOUT_BIND=0"; DPROT=""
  if [ "${PPROT:-1}" = 1 ]; then
    [ -n "${IMAGE:-}" ] && [ -f "$IMAGE" ] || { echo "PPROT=1 needs IMAGE=<die image with all experts> (and RANK, default 0)"; exit 2; }
    rm -rf "$B/sealed"
    NEWLEDGER=""; [ -e "$B/wkey-salt-ledger.txt" ] || NEWLEDGER=--new-ledger   # the salt ledger must exist or be created
    # seal_image.py needs the range certificate (sim/range_cert.py check over ranks 0..7): RANGE_CERT=CERT.json;
    # without it, --no-range-cert, which the tool accepts only with the demo master key used here (a test image)
    NORC=--no-range-cert; [ -n "${RANGE_CERT:-}" ] && NORC=""
    python3 -B "$HERE/seal_image.py" "$IMAGE" "$B/sealed" --rank ${RANK:-0} --master a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebf \
      --salt $SALT_HEX --model $MODEL_HEX --layout "auto:$B/sched.hex:${LO#KV_LO=}:${HI#KV_HI=}:$CTX:${HIDE:-0}:1:12288" --tag $MODEL_HEX \
      --roots-per-block ${RPB:-1024} --pad-to-block --build-word 4 --ledger "$B/wkey-salt-ledger.txt" $NEWLEDGER $NORC ${RANGE_CERT:+--range-cert} ${RANGE_CERT:+"$RANGE_CERT"} > "$B/seal.log" 2>&1 || { tail -5 "$B/seal.log"; echo "seal_image.py failed"; exit 1; }
    LK=$(awk '$1 == "lane_key" {print $2}' "$B/sealed/die${RANK:-0}.manifest")
    [ ${#LK} = 64 ] || { echo "no lane key in the manifest"; exit 1; }
    LAYOUT_HEX=$(awk '$1 == "LAYOUT" && length($2) == 64 {print $2}' "$B/sealed/die${RANK:-0}.manifest")
    [ ${#LAYOUT_HEX} = 64 ] || { echo "no LAYOUT in the manifest"; exit 1; }
    RP=$(grep -o "ROOT_PAGES=[0-9]*" "$B/sealed/roots.params" | cut -d= -f2); RS=$(grep -o "ROOT_SPLIT=[0-9]*" "$B/sealed/roots.params" | cut -d= -f2)
    RH=$(grep -o "ROOT_HI_BASE=[0-9]*" "$B/sealed/roots.params" | cut -d= -f2)
    GPROT="-GREAL_ROOT_PAGES=$RP -GREAL_ROOTS_PER_BLOCK=${RPB:-1024} -GREAL_DIGEST_FILE=\"sealed/root-block-digests.hex\" -GROOT_SPLIT=$RS -GROOT_HI_BASE=$RH -GEXPERT_HIDE=${HIDE:-0} ${GPROTX:-}"
    DPROT="-DREAL_ROOTS_FILE=\\\"sealed/roots.hex\\\" -DREAL_RPB=${RPB:-1024}"
    echo "PPROT=1: LAYOUT $LAYOUT_HEX; root table $RP entries (split $RS, high base $RH); $GPROT" > "$B/pPROT.txt"
  else echo "PPROT=0: $GPROT" > "$B/pPROT.txt"; fi
  echo "$LK" > "$B/lane-key.txt"
  PRB=""; PRD=""; if [ "${PROBE:-0}" = 1 ]; then cp "$HERE/probe_released.vlt" "$B/src/"; PRB="src/probe_released.vlt"; PRD="-DTB_PROBE_RELEASED=1"; fi

  HFV="HardFloat_primitives.v HardFloat_rawFN.v fNToRecFN.v recFNToFN.v recFNToRecFN.v addRecFN.v mulRecFN.v divSqrtRecFN_small.v HardFloat_specialize.v isSigNaNRecFN.v qwen_fp32_add_stage.sv qwen_fp32_mul_stage.sv qwen_exp_negative.sv"
  CTL="qwen_card_shape.sv qwen_aes256_math.sv qwen_gcm_math.sv qwen_zeroize.sv qwen_peer_gcm_frame.sv lka_sha256.sv lka_hmac.sv lka_x25519.sv link_entropy_source.sv link_entropy_die.sv link_identity.sv ergo_mlkem_keccak1600.sv ergo_mlkem_ntt.sv ergo_mlkem1024_seq.sv ergo_lka2_eph.sv ergo_link_pqc.sv kv_entropy_source.sv kv_record_key.sv kv_aes256_pipe.sv awic_root_block_verifier.sv awic_root_digest_rom.sv qwen_sha256_pipeline.sv qwen_rank_revocation.sv ergo_wkey_kdf.sv gather_lane.sv gather_rank.sv ergo_controls.sv ergo_fault_counter.sv"
  RTL="ergo_lane_mac.sv ergo_stream_lane.sv ergo_page_open.sv ergo_stream_lane_open.sv ergo_kv_digest.sv ergo_kv_ao_guard.sv ergo_attention.sv ergo_kv_record.sv ergo_kv_path.sv moe_elem.sv moe_vec.sv moe_router.sv ergo_vec_blk.sv ergo_rope.sv ergo_qk_prep.sv ergo_head_reduce.sv ergo_vec.sv link_bind_hash.sv link_share_bind.sv link_share_bind_ov.sv link_session_gen.sv ergo_gather_seq.sv ergo_page_audit.sv ergo_layout_bind.sv ergo_die.sv ergo_die_dp.sv ergo_die_top.sv ergo_peer_stub.sv die_top_ring3.sv ergo_live_authority_sim.sv"
  PINARG=""
  if [ -n "${PIN_RUN_AT:-}" ]; then
    case "$PIN_RUN_AT" in 0*|*[!0-9]*) echo "Expected positive decimal PIN_RUN_AT" >&2; exit 2 ;; esac
    PINARG="-GPIN_RUN_AT=64'd$PIN_RUN_AT -GPEER_PIN_RUN_AT=64'd$PIN_RUN_AT"
  fi
  SRCS=""; for f in $CTL $HFV $RTL; do SRCS="$SRCS src/$f"; done
  date -u +%Y-%m-%dT%H:%M:%SZ > "$B/verilate-started-utc.txt"
  UOF=-Wno-UNOPTFLAT; [ "${UNOPTFLAT:-0}" = 1 ] && UOF=-Wwarn-UNOPTFLAT
  ( cd "$B" && verilator --cc --exe -O3 ${VFLAGS--fno-inline -fno-dfg} $SAV --x-assign fast --x-initial fast -Wno-fatal -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC \
    $UOF -Wno-PINCONNECTEMPTY -Wno-UNUSEDSIGNAL -Wno-UNUSEDPARAM -Wno-DECLFILENAME -Wno-GENUNNAMED -Wno-VARHIDDEN \
    -Wno-MULTIDRIVEN -Wno-SYNCASYNCNET -Isrc \
    --top-module die_top_ring3 -GN_LANES=128 -GLAYERS=$LAYERS -GCTX_MAX=$CTX -GMAXCTX=$CTX -G$SW -G$LO -G$HI \
    -GSCHED_FILE='"sched.hex"' -GEXP_ROM_FILE='"softmax-exp2.hex"' -GLUT='"sigmoid_q32.hex"' \
    -GMODEL="256'h$MODEL_HEX" -GLAYOUT="256'h$LAYOUT_HEX" $GPROT $APARG $PINARG "$@" \
    --output-groups ${OGROUPS:-160} \
    -Mdir . $PRB $SRCS src/tb_top3.cpp \
    -CFLAGS "-std=c++17 -I$OSSL/include -DMODEL_HEX=\\\"$MODEL_HEX\\\" -DLAYOUT_HEX=\\\"$LAYOUT_HEX\\\" -DFIXTURE_LAYOUT_HEX=\\\"$FIXTURE_LAYOUT_HEX\\\" -DPAGE_DEF=$PG $SAVDEF -DLANE_KEY_HEX=\\\"$LK\\\" -DSALT_HEX=\\\"$SALT_HEX\\\" $PRD $DPROT" \
    -LDFLAGS "-L$OSSL/lib -lcrypto" > build.log 2>&1 ) || { grep -E "%Error|error:" -A3 "$B/build.log" | head -60; exit 1; }
  if grep -q "USERFATAL" "$B/build.log"; then grep -A2 "USERFATAL" "$B/build.log" | head -8; echo "parameter check failed"; exit 1; fi
  date -u +%Y-%m-%dT%H:%M:%SZ > "$B/verilate-finished-utc.txt"
  echo "verilated $B ($SW $LO $HI ctx $CTX $APARG $PINARG $*)"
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
