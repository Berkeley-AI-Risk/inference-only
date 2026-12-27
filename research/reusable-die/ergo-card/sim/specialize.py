#!/usr/bin/env python3
"""TEST BUILD ONLY. specialize.py FILE P: in a build copy of ergo_attention.sv, make ergo_attn_av_head a module without a
parameter (P fixed to the value the die uses). Verilator 5.050 did not bind the separately compiled block to the instance
when the module had a parameter (measured: all 8 heads stayed inside the top). No logic changes; the script stops unless
each text occurs exactly once."""
import sys
f, p = sys.argv[1], int(sys.argv[2]); s = open(f).read()
def sub(a, b):
    global s
    if s.count(a) != 1: sys.exit("specialize: %r occurs %d times" % (a, s.count(a)))
    s = s.replace(a, b)
if "localparam int CB_P" in s: print("already specialized"); sys.exit(0)
sub("module ergo_attn_av_head #(parameter int P = 16) (", "module ergo_attn_av_head import cb_av_pkg::*; (")
sub("ergo_attn_av_head #(.P(P)) av (", "if (P != cb_av_pkg::P) $fatal(1, \"specialize: P\");\n            ergo_attn_av_head av (")
s = "package cb_av_pkg; localparam int P = %d; localparam int CB_P = P; endpackage\n" % p + s
open(f, "w").write(s); print("ergo_attn_av_head specialized to P = %d in %s" % (p, f))
