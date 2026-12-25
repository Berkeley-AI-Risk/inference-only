#!/bin/sh
# run_div_ct.sh OUT: build and run tb_div_ct.sv twice: against ergo_div_ct (must PASS) and, as a control,
# with the bare divider in its place (NEGATIVE, must FAIL). Logs and summary.txt in OUT (must not exist).
set -e
HERE=$(cd "$(dirname "$0")" && pwd); OUT=$1
[ ! -e "$OUT" ] || { echo "REFUSED: $OUT exists" >&2; exit 2; }
mkdir -p "$OUT/src"; OUT=$(cd "$OUT" && pwd)
HF="$HERE/../copied/hardened"
for f in HardFloat_primitives.v HardFloat_rawFN.v HardFloat_specialize.v isSigNaNRecFN.v fNToRecFN.v divSqrtRecFN_small.v HardFloat_consts.vi HardFloat_localFuncs.vi HardFloat_specialize.vi; do cp "$HF/$f" "$OUT/src/"; done
# the wrapper module alone, cut from ergo_attention.sv (so the bench builds without the attention unit)
sed -n '/^module ergo_div_ct/,/^endmodule/p' "$HERE/../rtl/ergo_attention.sv" > "$OUT/src/ergo_div_ct.sv"
cp "$HERE/tb_div_ct.sv" "$OUT/src/"
{ echo "verilator: $(verilator --version)"; echo "start: $(date -u +%FT%TZ)"
  (cd "$OUT/src" && shasum -a 256 divSqrtRecFN_small.v ergo_div_ct.sv tb_div_ct.sv); } > "$OUT/summary.txt"
cd "$OUT"
for mode in wrapper negative; do
  D=""; [ $mode = negative ] && D="-DNEGATIVE"
  verilator --binary --timing -Wno-fatal -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC -Wno-UNOPTFLAT $D --top-module tb_div_ct -Isrc \
    --Mdir obj-$mode -j ${JOBS:-4} src/HardFloat_primitives.v src/HardFloat_rawFN.v src/HardFloat_specialize.v src/isSigNaNRecFN.v src/fNToRecFN.v \
    src/divSqrtRecFN_small.v src/ergo_div_ct.sv src/tb_div_ct.sv > build-$mode.log 2>&1 || { tail -30 build-$mode.log; exit 3; }
  ./obj-$mode/Vtb_div_ct > run-$mode.log 2>&1 || true
  { echo "== $mode"; grep -v '^- ' run-$mode.log; } >> summary.txt
  rm -rf obj-$mode
done
echo "end: $(date -u +%FT%TZ)" >> summary.txt
cat summary.txt
grep -q '^PASS' run-wrapper.log && grep -q '^FAIL' run-negative.log
