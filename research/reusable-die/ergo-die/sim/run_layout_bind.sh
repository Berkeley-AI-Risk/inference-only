#!/bin/sh
# ergo_layout_bind against sim/layout_id.py.
#   sh run_layout_bind.sh BUILD_DIR OUT_DIR
# sim/layout_bind_top.sv: the two-layer schedule ROM replayed into the real ergo_token_seq (copied out of
# rtl/ergo_die.sv) and ergo_layout_bind hashing the loaded registers, with LAYOUT from layout_id.py for the
# protective build (ROOT_CHECK 1, EXPERT_HIDE 0, HASH_SHARE 1, ROOT_PAGES 134705, one run, HIDE_GAP 12288, 1,024
# roots per block, VERIFY_BUFFER 1; header ERGO-LAYOUT-v3). Then one thing changed at a time on the die's side while LAYOUT stays: a schedule word, KV_LO,
# KV_HI, CTX_MAX, the word count, each protective switch, a register after loading, the vector path's copy of a
# field; each must end `bad`. CONTROL: a mutant whose compare always passes must end `ok` on a changed ROM (so the
# test fails), a mutant that hashes the ROM instead of the registers must miss the register change, and mutants
# without the vector-copy compare or the ROM-register compare must miss what those catch. A control counts only if its
# bench ran and gave that wrong answer. The script ends with an error if a line is a FAIL.
HERE=$(cd "$(dirname "$0")" && pwd); B=$1; OUT=$2; PY=${PY:-python3}
HF="$HERE/../copied/hardened"; R="$HERE/../rtl"
. "$HERE/control_result.sh"
mkdir -p "$B/src" "$OUT"; : > "$OUT/SUMMARY-layout.txt"
cp "$HF/lka_sha256.sv" "$R/ergo_layout_bind.sv" "$HERE/layout_bind_top.sv" "$HERE/tb_layout_bind.cpp" "$B/src/"
awk '/^module ergo_token_seq/,/^endmodule/' "$R/ergo_die.sv" > "$B/src/ergo_token_seq.sv"
mk() {  # mk OUT OLD NEW: the build's copy of ergo_layout_bind.sv with exactly one replacement, else stop
  $PY -B - "$R/ergo_layout_bind.sv" "$B/src/$1" "$2" "$3" <<'PY' || exit 1
import sys
p, o, a, b = sys.argv[1:5]; s = open(p).read()
if s.count(a) != 1: sys.exit("mutant: %d matches for %r" % (s.count(a), a))
open(o, "w").write(s.replace(a, b))
PY
}
mk ergo_layout_bind_mut.sv "if (s_out == LAYOUT && !bad) ok <= 1'b1; else begin ok <= 1'b0; bad <= 1'b1; end" "ok <= 1'b1;"
mk ergo_layout_bind_novec.sv "wire [43:0] rd_word = {rom_split, vec_split, rb_field, rb_role, rb_data};" "wire [43:0] rd_word = {rom_split, 1'b0, rb_field, rb_role, rb_data};"
mk ergo_layout_bind_norom.sv "wire [43:0] rd_word = {rom_split, vec_split, rb_field, rb_role, rb_data};" "wire [43:0] rd_word = {1'b0, vec_split, rb_field, rb_role, rb_data};"
mk ergo_layout_bind_rom.sv "wire [43:0] rd_word = {rom_split, vec_split, rb_field, rb_role, rb_data};" "wire [43:0] rd_word = rom_word;"
$PY -B "$HERE/token_shapes.py" --layers 2 --tokens 0 > "$B/run.cfg" && $PY -B "$HERE/sched_rom.py" "$B/run.cfg" > "$B/sched.hex" 2> "$B/sched.params"
SW=$(grep -o "SCHED_WORDS=[0-9]*" "$B/sched.params" | cut -d= -f2); LO=$(grep -o "KV_LO=[0-9]*" "$B/sched.params" | cut -d= -f2); HI=$(grep -o "KV_HI=[0-9]*" "$B/sched.params" | cut -d= -f2)
CTX=$(awk '$1 == "ctx_max" {print $2}' "$B/run.cfg")
ID=$($PY -B "$HERE/layout_id.py" "$B/sched.hex" --kv-lo $LO --kv-hi $HI --ctx-max $CTX --root-pages 134705)
echo "schedule $SW words, KV_LO $LO, KV_HI $HI, CTX_MAX $CTX, ROOT_CHECK 1, EXPERT_HIDE 0, HASH_SHARE 1, ROOT_PAGES 134705 (one run), HIDE_GAP 12288, 1024 roots per block, VERIFY_BUFFER 1: LAYOUT $ID" > "$OUT/layout-id.txt"
# the same switches with ROOT_CHECK = 0: the LAYOUT a die built with the check off would need (another key)
echo "the same with ROOT_CHECK 0: LAYOUT $($PY -B "$HERE/layout_id.py" "$B/sched.hex" --kv-lo $LO --kv-hi $HI --ctx-max $CTX --root-pages 134705 --root-check 0)" >> "$OUT/layout-id.txt"
$PY - "$B/sched.hex" "$B/sched-last.hex" "$B/sched-mid.hex" "$B/sched-short.hex" "$B/sched-drop.hex" <<'PY'
import sys
w = [l.strip() for l in open(sys.argv[1]) if l.strip()]
# a bit no register keeps: bit 24 of the first word of field 2 (t_rows, 16 bits)
k = next(i for i, x in enumerate(w) if (int(x, 16) >> 37) & 31 == 2)
d = list(w); d[k] = "%011x" % (int(d[k], 16) ^ (1 << 24)); open(sys.argv[5], "w").write("\n".join(d) + "\n")
print("sched-drop.hex: word %d (field 2) bit 24 flipped" % k)
a = list(w); a[-1] = "%011x" % (int(a[-1], 16) ^ 1); open(sys.argv[2], "w").write("\n".join(a) + "\n")
b = list(w); b[len(b) // 2] = "%011x" % (int(b[len(b) // 2], 16) ^ (1 << 20)); open(sys.argv[3], "w").write("\n".join(b) + "\n")
open(sys.argv[4], "w").write("\n".join(w[:-1]) + "\n")
PY
MID=$((SW / 2))
one() {  # one NAME MODE(ok|bad|poke|vpoke) EXPECT(pass|"fail TEXT") FILE SW [extra -G...] [mut=FILE]
  n=$1; want=$2; e=${3%% *}; t=${3#* }; f=$4; sw=$5; shift 5
  src=ergo_layout_bind.sv; G=""
  for x in "$@"; do case "$x" in mut=*) src=${x#mut=} ;; *) G="$G $x" ;; esac; done
  d="$B/$(printf '%s' "$n" | tr -c 'A-Za-z0-9_.-' '_')"; mkdir -p "$d"
  ( cd "$d" && cp "$B/$f" sched.hex && verilator --cc --exe --build -j 1 -O1 -Wno-fatal -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC -Wno-DECLFILENAME \
      -GSCHED_WORDS=$sw -GKV_LO=$LO -GKV_HI=$HI -GCTX_MAX=$CTX -GLAYOUT="256'h$ID" -GSCHED_FILE='"sched.hex"' -GPOKE_IDX=$MID $G \
      --top-module layout_bind_top -Mdir obj ../src/lka_sha256.sv ../src/$src ../src/ergo_token_seq.sv ../src/layout_bind_top.sv \
      ../src/tb_layout_bind.cpp -CFLAGS "-std=c++17" > build.log 2>&1 || { tail -5 build.log; echo "the build failed"; exit 126; }
    ./obj/Vlayout_bind_top $want ) > "$OUT/layout-$(basename "$d").log" 2>&1; rc=$?
  if [ "$e" = pass ]; then [ $rc -eq 0 ] && v=PASS || v=FAIL; else control_right "$OUT/layout-$(basename "$d").log" $rc "$t" && v=PASS || v=FAIL; fi
  echo "$n | expected: verdict $want (bench exit $e) | got: exit $rc; $(grep -E 'layout bind|two more|after v?poke' "$OUT/layout-$(basename "$d").log" | tr '\n' ' ') | $v" >> "$OUT/SUMMARY-layout.txt"
  rm -rf "$d/obj"
}
one "the die's loaded registers, window, limit and switches are the ones LAYOUT names" ok pass sched.hex $SW
one "one bit of the last schedule word changed" bad pass sched-last.hex $SW
one "one bit of a middle schedule word changed" bad pass sched-mid.hex $SW
one "KV_LO one beat lower" bad pass sched.hex $SW -GKV_LO=$((LO - 1))
one "KV_HI one beat higher" bad pass sched.hex $SW -GKV_HI=$((HI + 1))
one "CTX_MAX doubled" bad pass sched.hex $SW -GCTX_MAX=$((CTX * 2))
one "the ROM one word shorter" bad pass sched-short.hex $((SW - 1))
one "a ROM bit that no register keeps (field 2 word, bit 24): the register reads back the honest value, the ROM-register compare fails" bad pass sched-drop.hex $SW
# a die built with another switch needs another LAYOUT
one "SWITCH a die built with ROOT_CHECK=0, given the image's LAYOUT" bad pass sched.hex $SW -GROOT_CHECK=0
one "SWITCH EXPERT_HIDE=2" bad pass sched.hex $SW -GEXPERT_HIDE=2
one "SWITCH HASH_SHARE=2" bad pass sched.hex $SW -GHASH_SHARE=2
one "SWITCH ROOT_PAGES one more" bad pass sched.hex $SW -GROOT_PAGES=134706
one "SWITCH ROOT_SPLIT=100000, ROOT_HI_BASE=200000 (another table map)" bad pass sched.hex $SW -GROOT_SPLIT=100000 -GROOT_HI_BASE=200000
one "SWITCH HIDE_GAP one less" bad pass sched.hex $SW -GHIDE_GAP=12287
one "SWITCH ROOTS_PER_BLOCK=512" bad pass sched.hex $SW -GROOTS_PER_BLOCK=512
# the openers' quarantine arm (no G2/G4) needs another LAYOUT too
one "SWITCH VERIFY_BUFFER=0" bad pass sched.hex $SW -GVERIFY_BUFFER=0
# The loaded registers, not a second read of the ROM
one "a register changed after loading (ROM word $MID's register, data bit 0): a later pass ends bad" poke pass sched.hex $SW
one "the vector path's copy of field 12 differs from the sequencer's: a later pass ends bad" vpoke pass sched.hex $SW
one "CONTROL mutant (the compare always passes), middle word changed" bad "fail layout bind: verdict ok" sched-mid.hex $SW mut=ergo_layout_bind_mut.sv
one "CONTROL mutant rom (hashes the ROM word, not the loaded register), register changed after loading" poke "fail after poke: still not bad" sched.hex $SW mut=ergo_layout_bind_rom.sv
one "CONTROL mutant novec (no compare of the vector path's copies), the same split load" vpoke "fail after vpoke: still not bad" sched.hex $SW mut=ergo_layout_bind_novec.sv
one "CONTROL mutant norom (no ROM-register compare), the ROM bit no register keeps" bad "fail layout bind: verdict ok" sched-drop.hex $SW mut=ergo_layout_bind_norom.sv
cat "$OUT/SUMMARY-layout.txt"
! grep -q "| FAIL$" "$OUT/SUMMARY-layout.txt"
