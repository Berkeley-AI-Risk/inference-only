#!/bin/sh
# Build sim/tb_page_check.cpp on sim/page_check_top.sv.
#   sh build_page_check.sh BUILD_DIR NL RC SHARE [MUTANT]
# NL lanes (1, 2, 4, 8), RC = ROOT_CHECK (1 = every page against the admitted roots, 0 = the control: tag only),
# SHARE = lanes per SHA-256 pipeline. MUTANT (applied to the build's copy only; each must make a test fail):
#   nocmp     ergo_page_check grants whatever the compare says
#   norelgate ergo_stream_lane_open releases a page on its tag alone although ROOT_CHECK = 1
#   nolock    ergo_page_check keeps writing the table after `admitted`
#   nocount   ergo_page_check trusts a table with a wrong beat count
#   noverdict ergo_page_check counts the table's beats, not the verifier's verdicts (not the die's rule)
set -e
HERE=$(cd "$(dirname "$0")" && pwd); B=$1; NL=$2; RC=$3; SH=$4; M=${5:-}
HF="$HERE/../copied/hardened"; R="$HERE/../rtl"
OSSL=${OSSL:-$(brew --prefix openssl@3 2>/dev/null || echo /usr)}
MODEL_HEX=3f1c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19d0
LAYOUT_HEX=e7127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0e
mkdir -p "$B/src"
SRC="qwen_aes256_math.sv qwen_gcm_math.sv qwen_zeroize.sv qwen_sha256_pipeline.sv"
for f in $SRC; do cp "$HF/$f" "$B/src/"; done
cp "$HF"/*.svh "$R/ergo_page_open.sv" "$R/ergo_lane_mac.sv" "$R/ergo_stream_lane_open.sv" "$R/ergo_page_audit.sv" \
   "$HERE/page_check_top.sv" "$HERE/tb_page_check.cpp" "$B/src/"
mut() {
  python3 -B - "$B/src/$1" "$2" "$3" <<'PY'
import sys
p, a, b = sys.argv[1:4]; s = open(p).read()
if s.count(a) != 1: sys.exit("mutant: %d matches for %r in %s" % (s.count(a), a, p))
open(p, "w").write(s.replace(a, b))
PY
}
case "$M" in
  "") ;;
  nocmp)     mut ergo_page_audit.sv "if (eq_a && eq_now) begin grant" "if (1'b1) begin grant" ;;
  norelgate) mut ergo_stream_lane_open.sv "wire         rel_page = ROOT_CHECK && pages_rel != pages_done && pages_rel != pages_granted;" "wire         rel_page = ROOT_CHECK && pages_rel != pages_done;" ;;
  nolock)    mut ergo_page_audit.sv "wire          load_we = alive && taking && bib < 32'(PAIRS) && blocks_ok < 32'(RB);" "wire          load_we = alive && load_valid;"
             mut ergo_page_audit.sv "wire  [AW-1:0] waddr  = AW'(blocks_ok * 32'(PAIRS) + bib);" "logic [31:0] mut_n = 0; always_ff @(posedge clk) if (load_valid) mut_n <= mut_n + 32'd1; wire [AW-1:0] waddr = AW'(mut_n % 32'(TB));" ;;
  nocount)   mut ergo_page_audit.sv "if (load_cnt == 32'(TB) && blocks_ok == 32'(RB) && bib == '0) table_ok <= 1'b1; else count_bad <= 1'b1;" "table_ok <= 1'b1;"
             mut ergo_page_audit.sv "if (!taking && bib == 32'(PAIRS) && blocks_ok < 32'(RB)) begin blocks_ok <= blocks_ok + 32'd1; bib <= '0; end" "if (1'b1) begin blocks_ok <= blocks_ok + 32'd1; bib <= '0; end" ;;
  noverdict) mut ergo_page_audit.sv "if (load_cnt == 32'(TB) && blocks_ok == 32'(RB) && bib == '0) table_ok <= 1'b1; else count_bad <= 1'b1;" "if (load_cnt == 32'(TB)) table_ok <= 1'b1; else count_bad <= 1'b1;"
             mut ergo_page_audit.sv "wire          load_we = alive && taking && bib < 32'(PAIRS) && blocks_ok < 32'(RB);" "wire          load_we = alive && taking && load_cnt < 32'(TB);"
             mut ergo_page_audit.sv "wire  [AW-1:0] waddr  = AW'(blocks_ok * 32'(PAIRS) + bib);" "wire  [AW-1:0] waddr  = AW'(load_cnt);"
             mut ergo_page_audit.sv "if (bib < 32'(PAIRS) && blocks_ok < 32'(RB)) bib <= bib + 32'd1; else count_bad <= 1'b1;" "if (bib < 32'(PAIRS) && blocks_ok < 32'(RB)) bib <= bib + 32'd1;" ;;
  *) echo "unknown mutant $M"; exit 2 ;;
esac
VFLAGS="-O3 --x-assign fast --x-initial fast -Wno-fatal -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC -Wno-UNOPTFLAT -Wno-PINCONNECTEMPTY -Wno-UNUSEDSIGNAL -Wno-DECLFILENAME -Wno-MULTIDRIVEN -Wno-SYNCASYNCNET"
cd "$B"
S=""; for f in $SRC ergo_page_open.sv ergo_lane_mac.sv ergo_stream_lane_open.sv ergo_page_audit.sv page_check_top.sv; do S="$S src/$f"; done
verilator --cc --exe --build -j ${JOBS:-2} $VFLAGS -Isrc -GNL=$NL -GRC=$RC -GHASH_SHARE=$SH -GPAGE_BEATS=${PB:-68} \
  -GROOT_PAGES=${ROOT_PAGES:-256} -GROOTS_PER_BLOCK=4 -GLANE_SLOTS=${LANE_SLOTS:-16} -GROOT_SPLIT=${ROOT_SPLIT:--1} -GROOT_HI_BASE=${ROOT_HI_BASE:-0} \
  -GMODEL="256'h$MODEL_HEX" -GLAYOUT="256'h$LAYOUT_HEX" --top-module page_check_top -Mdir . $S src/tb_page_check.cpp \
  -CFLAGS "-O2 -std=c++17 -I$OSSL/include -DNL_DEF=$NL -DRC_DEF=$RC -DSHARE_DEF=$SH -DPAGE_DEF=${PB:-68} -DMODEL_HEX=\\\"$MODEL_HEX\\\" -DLAYOUT_HEX=\\\"$LAYOUT_HEX\\\"" \
  -LDFLAGS "-L$OSSL/lib -lcrypto" > build.log 2>&1 || { grep -m30 -iE "error" build.log; exit 1; }
if grep -q "USERFATAL" build.log; then grep -A2 "USERFATAL" build.log | head -8; echo "parameter check failed"; exit 1; fi
echo "built $B/Vpage_check_top (NL=$NL RC=$RC SHARE=$SH mutant=${M:-none})"
