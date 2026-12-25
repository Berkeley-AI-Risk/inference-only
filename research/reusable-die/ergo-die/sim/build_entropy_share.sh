#!/bin/sh
# Build the simulation of ergo_entropy_share (one link_entropy_die for the link and the lease):
#   sh build_entropy_share.sh BUILD_DIR [MUTANT]
# Bench sim/tb_entropy_share.cpp; the module is in rtl/ergo_controls.sv; the entropy unit is the hardened copy.
# MUTANT (controls; applied to the build's copy only, never to rtl/):
#   done_both     a done goes to both users (not gated by the owner): a word is delivered twice
#   ready_both    both users see the unit's ready: the user not listened to takes a command it never issued as accepted
#   word_both     the non-owner sees the word too
#   busy_no_clear the owner is not released by clear_a: the cleared unit never gives a done, every user waits (C5)
#   busy_no_done  the owner is not released by a done: the unit is held after its first command (C5)
#   no_drop       clear_b alone does not drop B's command: B gets a done for a command it has dropped (C1)
#   unit_clear_b  the unit is cleared by B's clear too: A's command is lost (C5)
#   done_in_clear a done reaches A in a clock where clear_a is high: a zeroed word (C2)
#   b_done_in_clear a done reaches B in a clock where its clear is high (C6)
#   a_first       when both ask, A always wins: with GAP 1, B waits behind A's commands (C5)
# (The owner hold of the material and label mux during a command matters only for emulation seeding and is not
# observable by this bench's checks; no control for it.)
set -e
HERE=$(cd "$(dirname "$0")" && pwd); B=$1; M=${2:-}
mkdir -p "$B"; B=$(cd "$B" && pwd)
HF="$HERE/../copied/hardened"; R="$HERE/../rtl"
mkdir -p "$B/src"
cp "$HF/link_entropy_die.sv" "$HF/link_entropy_source.sv" "$HF/lka_hmac.sv" "$HF/lka_sha256.sv" "$HF/qwen_card_shape.sv" \
   "$HERE/tb_entropy_share.cpp" "$B/src/"
# the module alone, from ergo_controls.sv (the file holds the whole controls)
python3 -B - "$R/ergo_controls.sv" "$B/src/ergo_entropy_share.sv" <<'PY'
import sys
s = open(sys.argv[1]).read()
i = s.index("module ergo_entropy_share"); j = s.index("endmodule", i) + len("endmodule")
open(sys.argv[2], "w").write(s[i:j] + "\n")
PY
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
  done_both) mut ergo_entropy_share.sv "assign a_done = s_done && busy_q && !own_q && !clear_a;" "assign a_done = s_done && busy_q && !clear_a;"
             mut ergo_entropy_share.sv "assign b_done = s_done && busy_q && own_q && !drop_q && !clr_b;" "assign b_done = s_done && busy_q && !drop_q && !clr_b;" ;;
  ready_both) mut ergo_entropy_share.sv "assign b_ready = !busy_q && sel && s_ready && !clr_b;" "assign b_ready = !busy_q && s_ready && !clr_b;" ;;
  word_both) mut ergo_entropy_share.sv "assign b_word = b_done ? s_word : '0;" "assign b_word = s_word;" ;;
  busy_no_clear) mut ergo_entropy_share.sv "if (!rst_n || clear_a || fault) begin busy_q" "if (!rst_n || fault) begin busy_q" ;;
  busy_no_done) mut ergo_entropy_share.sv "else if (s_done) begin busy_q <= 1'b0; drop_q <= 1'b0; end" "" ;;
  no_drop) mut ergo_entropy_share.sv "else if (clear_b && busy_q && own_q) drop_q <= 1'b1;" "" ;;
  unit_clear_b) mut ergo_entropy_share.sv ".clear(clear_a), .cmd_valid" ".clear(clr_b), .cmd_valid" ;;
  done_in_clear) mut ergo_entropy_share.sv "assign a_done = s_done && busy_q && !own_q && !clear_a;" "assign a_done = s_done && busy_q && !own_q;" ;;
  b_done_in_clear) mut ergo_entropy_share.sv "assign b_done = s_done && busy_q && own_q && !drop_q && !clr_b;" "assign b_done = s_done && busy_q && own_q && !drop_q;" ;;
  a_first) mut ergo_entropy_share.sv "(a_valid && b_valid && !clr_b) ? !own_q : !a_valid;" "!a_valid;" ;;
  *) echo "unknown mutant $M"; exit 2 ;;
esac
cd "$B/src"
verilator --cc --exe --build -j "${JOBS:-2}" -O2 -Wno-fatal -Wno-WIDTH -Wno-UNUSED --top-module ergo_entropy_share \
  qwen_card_shape.sv lka_sha256.sv lka_hmac.sv link_entropy_source.sv link_entropy_die.sv ergo_entropy_share.sv tb_entropy_share.cpp \
  -CFLAGS "-O1 -std=c++17" -o "$B/Vergo_entropy_share" > "$B/build.log" 2>&1
echo "built $B/Vergo_entropy_share${M:+ (mutant $M)}"
