#!/usr/bin/env python3
"""Make the gated lane of the Ergo die: gate the lane's tx_data on the key schedule, and check it in simulation.

    python3 patch_gather_lane.py SRC_DIR [MUTANT]
    python3 patch_gather_lane.py --write     writes rtl/gated_lane/gather_lane.sv (the patched lane, for synthesis flows)
    python3 patch_gather_lane.py --check     checks that rtl/gated_lane/gather_lane.sv is exactly this patch of the
                                             hardened file (exit 1 if not)

Patches SRC_DIR/gather_lane.sv, which must be the exact copy of copied/hardened/gather_lane.sv (its SHA-256 is
checked against copied/hardened-SHA256SUMS). copied/hardened/ itself is never changed: every Ergo build copies the
hardened file and applies this patch to the copy.

Why: gather_lane's frame sealer also derives the session keys (tx_key <= seal_word, rx_key <= seal_word), and the
hardened tx_data muxes seal_word out gated only by tx_valid. tx_valid cannot rise before the keys are ready (T_START
needs `keyed`), so a fault-free lane never sends key material; the patch makes the output itself zero unless a flit is
offered AND kdf == K_READY, so that no single upset of the tx state can put seal_word on the wire during key derivation.

The patch:
  1. tx_data = 0 unless tx_valid && kdf == K_READY (the hardened file: unless tx_valid).
  2. (simulation only, not under SYNTHESIS) every clock, in reset, fault and clear too:
       A. tx_valid high while kdf != K_READY            -> $fatal
       B. tx_data non-zero unless tx_valid && kdf == K_READY -> $fatal
  3. the file begins with `define ERGO_GATED_LANE: ergo_controls refuses to elaborate without it, so a flow that reads the unchanged copied/hardened/gather_lane.sv stops. rtl/gated_lane/gather_lane.sv is the same text, for synthesis flows (--check).
MUTANT (negative controls; each must make a run fail):
  kdf_offer   the lane also offers a flit during the first half of key derivation (tx_valid || kdf in K_TX*): A fires
  tx_ungated  tx_data is seal_word whenever the tx state is not T_HEADER, ungated: B fires
"""
import hashlib, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
SUMS = os.path.join(HERE, "..", "copied", "hardened-SHA256SUMS")

TX_VALID = "    assign tx_valid = live && (tx == T_HEADER || tx == T_BODY);\n"
TX_DATA = "    assign tx_data = !tx_valid ? '0 : tx == T_HEADER ? {outgoing,seal_tag} : seal_word;\n"
END = "endmodule\n"

NEW_TX_DATA = """    // gated output (applied to a copy by sim/patch_gather_lane.py, copied/hardened/gather_lane.sv is unchanged):
    // the sealer also derives the session keys, so seal_word holds key material while kdf != K_READY. tx_data is zero
    // unless a flit is offered and the key schedule is ready.
    wire tx_keys_ready = kdf == K_READY;
    assign tx_data = !(tx_valid && tx_keys_ready) ? '0 : tx == T_HEADER ? {outgoing,seal_tag} : seal_word;
"""
CHECKS = """`ifndef SYNTHESIS
    // Simulation only: checked every clock, in reset, fault and clear too
    always @(posedge clk) begin
        if (tx_valid && kdf != K_READY)
            $fatal(1, "gather_lane: tx_valid while the key schedule is not ready (kdf %h)", kdf);
        if (tx_data != '0 && !(tx_valid && kdf == K_READY))
            $fatal(1, "gather_lane: tx_data not zero while no keyed flit is offered (kdf %h, tx %h)", kdf, tx);
    end
`endif
"""

DEFINE = """// The gated lane (a patched copy of copied/hardened/gather_lane.sv, made by sim/patch_gather_lane.py; do not edit)
`define ERGO_GATED_LANE 1
"""
GATED_LANE = os.path.join(HERE, "..", "rtl", "gated_lane", "gather_lane.sv")
HARDENED = os.path.join(HERE, "..", "copied", "hardened", "gather_lane.sv")

def patched(data, mutant):
    want = None
    for line in open(SUMS):
        h, n = line.split()
        if os.path.basename(n) == "gather_lane.sv":
            want = h
    if want is None or hashlib.sha256(data).hexdigest() != want:
        sys.exit("not the hardened gather_lane.sv (SHA-256 differs from hardened-SHA256SUMS)")
    s = data.decode()
    for t in (TX_VALID, TX_DATA):
        if s.count(t) != 1:
            sys.exit("patch target not found once: " + t.strip())
    if not s.endswith(END):
        sys.exit("gather_lane.sv does not end with endmodule")
    s = s.replace(TX_DATA, NEW_TX_DATA)
    s = DEFINE + s[: -len(END)] + CHECKS + END
    if mutant == "kdf_offer":
        s = s.replace(TX_VALID, "    assign tx_valid = live && (tx == T_HEADER || tx == T_BODY || kdf_tx_half);   // MUTANT kdf_offer\n")
    elif mutant == "tx_ungated":
        a = "    assign tx_data = !(tx_valid && tx_keys_ready) ? '0 : tx == T_HEADER ? {outgoing,seal_tag} : seal_word;\n"
        s = s.replace(a, "    assign tx_data = tx == T_HEADER ? {outgoing,seal_tag} : seal_word;   // MUTANT tx_ungated\n")
    return s

def main():
    if len(sys.argv) == 2 and sys.argv[1] in ("--write", "--check"):
        s = patched(open(HARDENED, "rb").read(), "")
        if sys.argv[1] == "--write":
            os.makedirs(os.path.dirname(GATED_LANE), exist_ok=True)
            open(GATED_LANE, "w").write(s)
            print("wrote %s (sha256 %s)" % (GATED_LANE, hashlib.sha256(s.encode()).hexdigest()))
        else:
            ok = os.path.exists(GATED_LANE) and open(GATED_LANE, "rb").read() == s.encode()
            print("rtl/gated_lane/gather_lane.sv %s the gated form of copied/hardened/gather_lane.sv" % ("IS" if ok else "is NOT"))
            sys.exit(0 if ok else 1)
        return
    if len(sys.argv) not in (2, 3):
        sys.exit(__doc__)
    path = os.path.join(sys.argv[1], "gather_lane.sv")
    mutant = sys.argv[2] if len(sys.argv) == 3 else ""
    if mutant not in ("", "kdf_offer", "tx_ungated"):
        sys.exit("unknown mutant " + mutant)
    s = patched(open(path, "rb").read(), mutant)
    open(path, "w").write(s)
    print("patched %s (gated output%s)" % (path, ", mutant " + mutant if mutant else ""))

main()
