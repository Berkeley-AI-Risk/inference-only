#!/bin/sh
# Build the core-level bench of EXPERT_HIDE: sh sim/build_hide.sh BUILD_DIR [HIDE] [MUTANT]
#   HIDE     0 or 2: ergo_die's EXPERT_HIDE (default 0, the die's default; 2 is not protective as built). "orig": the core of another copy of this
#            folder, named by ORIG, with this folder's bench.
#   MUTANT   controls, applied to the build's copy of rtl/ergo_die.sv only; each must make its test fail:
#     nogap     no fixed gap after a layer's expert regions: the next region starts when the vector path is ready
#     dummymac  one beat (row 1, beat 5) of every region of expert 3 is treated as a chosen expert's beat
#     norail the go pair's mismatch is not a term of the core's fault
#     onlyt ergo_rail_pair uses the true rail alone (on = t)
#     slot0     the consumer gives the sequencer's slot (0) for every expert region, not the route's slot
# Top ergo_die, OPENER = 0 (fold lanes), N_LANES = LANES (default 128), HIDE_GAP as GAP (default: the RTL's). One
# thread (JOBS, default 1). The layout is sim/token_shapes.py --layers LAYERS (default 3) --tokens 0 --lanes LANES;
# run.cfg and sched.hex are written to BUILD_DIR.
#   MAC=model (default)  the lanes' MAC is sim/hide_lane_mac_model.sv, a checksum stand-in with the real MAC's ports and
#                        latency: Verilator writes the real MAC's trees once per lane (1.4 GB of C++ at 128 lanes).
#   MAC=real             rtl/ergo_lane_mac.sv; use with LANES=8 (about 90 MB of C++).
# KEEP=1 keeps the generated C++ and objects; by default only the binary, the logs and src/ are kept.
# OPEN=1: OPENER = 1 and ROOT_CHECK = 1, the page openers and ergo_page_check with the
#   fixed pattern, and the bench's HIDE_OPEN mode (sealed pages, the root table of the layout's weight regions in
#   two runs, ROOTS_PER_BLOCK 1024; sim/tb_hide.cpp). Needs OpenSSL 3 (OSSL). JOBS threads for the C++ (default 1).
# Run: BUILD_DIR/Vergo_die BUILD_DIR/run.cfg BUILD_DIR/sched.hex ROUTES [options] (sim/tb_hide.cpp).
set -e
HERE=$(cd "$(dirname "$0")" && pwd); B=$1; H=${2:-0}; M=${3:-}
PY=${PY:-python3}; LN=${LANES:-128}; LY=${LAYERS:-3}
SRC="$HERE/.."; [ "$H" = orig ] && SRC=${ORIG:?ORIG=path of the untouched tree}
HF="$SRC/copied/hardened"; R="$SRC/rtl"
mkdir -p "$B/src"
cp "$HF"/qwen_aes256_math.sv "$HF"/qwen_gcm_math.sv "$HF"/qwen_zeroize.sv "$HF"/*.svh "$B/src/" 2>/dev/null || true
if [ "${MAC:-model}" = real ]; then cp "$R/ergo_lane_mac.sv" "$B/src/"; else cp "$HERE/hide_lane_mac_model.sv" "$B/src/ergo_lane_mac.sv"; fi
cp "$R/ergo_stream_lane.sv" "$R/ergo_page_open.sv" "$R/ergo_stream_lane_open.sv" "$R/ergo_die.sv" "$B/src/"
# ergo_die names ergo_page_check (rtl/ergo_page_audit.sv) in a generate branch these OPENER = 0 builds do not
# take (Verilator 5.050 builds without the file too; it is listed so that a build with OPENER = 1 finds it). The
# untouched tree (HIDE=orig) has no such file.
PA=""; [ -f "$R/ergo_page_audit.sv" ] && { cp "$R/ergo_page_audit.sv" "$R/../copied/hardened/qwen_sha256_pipeline.sv" "$B/src/"; PA="qwen_sha256_pipeline.sv ergo_page_audit.sv"; }
cp "$HERE/tb_hide.cpp" "$HERE/hide.vlt" "$B/src/"
mut() {   # mut OLD NEW: replace exactly one occurrence in the build's copy of the core, else stop
  "$PY" -B - "$B/src/ergo_die.sv" "$1" "$2" <<'PY'
import sys
p, a, b = sys.argv[1:4]; s = open(p).read()
if s.count(a) != 1: sys.exit("mutant: %d matches for %r" % (s.count(a), a))
open(p, "w").write(s.replace(a, b))
PY
}
case "$M" in
  "") ;;
  nogap)    mut "wire gap_on = 1'b1;" "wire gap_on = 1'b0;" ;;
  dummymac) mut "assign x_dummy = is_exp && !h_match;" "assign x_dummy = is_exp && !h_match && !(t_exp[ci] == 8'd3 && r == 16'd1 && b == 16'd5);" ;;
  slot0)    mut "assign x_slot = is_exp ? hp : t_slot[ci];" "assign x_slot = t_slot[ci];" ;;
  norail)   mut "assign fault = (|lane_fault) || (|lane_bad_weight) || root_fault || go_rail_bad;" "assign fault = (|lane_fault) || (|lane_bad_weight) || root_fault;" ;;
  onlyt)    mut "    assign on = t && !f;" "    assign on = t;" ;;
  *) echo "unknown mutant $M"; exit 2 ;;
esac
"$PY" -B "$HERE/token_shapes.py" --layers "$LY" --tokens 0 --lanes "$LN" > "$B/run.cfg"
"$PY" -B "$HERE/sched_rom.py" "$B/run.cfg" > "$B/sched.hex" 2> "$B/sched.params"
PG=$(awk '$1 == "page" {print $2}' "$B/run.cfg")
G="-GOPENER=0 -GN_LANES=$LN -GPAGE_BEATS=$PG"; D="-DN_LANES=$LN"; LD=""
if [ "${OPEN:-0}" = 1 ]; then
  OSSL=${OSSL:-$(brew --prefix openssl@3 2>/dev/null || echo /usr)}
  K() { awk -v k="$1" '$1 == k && NF == 2 {print $2; exit}' "$B/run.cfg"; }
  NMOE=$(( LY - $(K dense_layers) ))
  # the sequencer steps the expert and expert-const bases at EVERY layer (rtl/ergo_die.sv, eb and ec), so MoE layer
  # L's experts are at ebase + L * estride: the expert run starts at layer dense_layers
  RSPL=$(( ( $(K econst_base) + LY * $(K econst_stride) + PG - 1 ) / PG )); RHI=$(( ( $(K ebase) + $(K dense_layers) * $(K estride) ) / PG )); RPG=$(( RSPL + NMOE * $(K estride) / PG ))
  MH=611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df; LH=5c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b4445464740414243
  G="-GOPENER=1 -GROOT_CHECK=1 -GN_LANES=$LN -GPAGE_BEATS=$PG -GROOT_PAGES=$RPG -GROOTS_PER_BLOCK=1024 -GROOT_SPLIT=$RSPL -GROOT_HI_BASE=$RHI -GMODEL=256'h$MH -GLAYOUT=256'h$LH"
  D="-DN_LANES=$LN -DHIDE_OPEN -DROOT_PAGES_DEF=$RPG -DROOT_SPLIT_DEF=$RSPL -DROOT_HI_BASE_DEF=$RHI -DROOTS_PER_BLOCK_DEF=1024 -DMODEL_HEX=\\\"$MH\\\" -DLAYOUT_HEX=\\\"$LH\\\" -I$OSSL/include"
  LD="-L$OSSL/lib -lcrypto"
  echo "OPEN=1: ROOT_PAGES $RPG ROOT_SPLIT $RSPL ROOT_HI_BASE $RHI" > "$B/open.params"
fi
case "$H" in
  orig) ;;
  0|2) G="$G -GEXPERT_HIDE=$H${GAP:+ -GHIDE_GAP=$GAP}"; D="$D -DHAS_HIDE" ;;
  *) echo "HIDE must be 0, 2 or orig"; exit 2 ;;
esac
grep -q "input  logic go_n," "$B/src/ergo_die.sv" && D="$D -DGO_RAILS"   # the go pair at its point of use
SRCS=""; for f in qwen_aes256_math.sv qwen_gcm_math.sv qwen_zeroize.sv ergo_lane_mac.sv ergo_stream_lane.sv ergo_page_open.sv ergo_stream_lane_open.sv $PA ergo_die.sv; do SRCS="$SRCS src/$f"; done
BUILD="--build"; [ -n "$VONLY" ] && BUILD=""
cd "$B" && verilator --cc --exe $BUILD -j ${JOBS:-1} -O3 -fno-inline -fno-dfg --x-assign fast --x-initial fast -Wno-fatal -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC \
  -Wno-UNOPTFLAT -Wno-PINCONNECTEMPTY -Wno-UNUSEDSIGNAL -Wno-UNUSEDPARAM -Wno-DECLFILENAME -Wno-GENUNNAMED -Wno-VARHIDDEN -Isrc \
  --top-module ergo_die $G --output-split 20000 --output-split-cfuncs 4000 \
  -MAKEFLAGS "OPT_FAST=${OPT_FAST:--O2}" -MAKEFLAGS "OPT_SLOW=-O0" -MAKEFLAGS "OPT_GLOBAL=-O1" \
  -Mdir . src/hide.vlt $SRCS src/tb_hide.cpp -CFLAGS "-std=c++17 -O2 $D" -LDFLAGS "${LD:- }" > build.log 2>&1 || { grep -E "%Error|error:" -A3 build.log | head -40; exit 1; }
if grep -q "USERFATAL" build.log; then grep -A2 "USERFATAL" build.log | head -8; echo "parameter check failed"; exit 1; fi
[ -n "$VONLY" ] && exit 0
[ -n "$KEEP" ] || find . -maxdepth 1 -type f ! -name Vergo_die ! -name build.log ! -name run.cfg ! -name sched.hex ! -name sched.params ! -name open.params -delete
echo "built $B/Vergo_die (EXPERT_HIDE $H${M:+, mutant $M}${GAP:+, HIDE_GAP $GAP}; lanes $LN, layers $LY, page $PG, MAC ${MAC:-model}${OPEN:+, OPEN=$OPEN})"
