"""Structural check of ergo_die_top's ports.
  python3 check_fault_line.py RTL_DIR [--mutant NAME]
Reads the module header of RTL_DIR/ergo_die_top.sv (text only; no simulation) and checks:
  F1 exactly one output carries fault information, and it is the one-bit `fault_out`;
  F2 none of the internal fault signals is a port (the per-lane lines lane_faults, open_faults, lane_fault_rx; the
     breakdown kv_fault, attn_err, num_err, core_fault, link_fault; permit, revoked, die_error, fault, adm_error;
     and the page check's observation port prot_status and its fields root_table_ok, root_fault, root_cause, hide_fault,
     hide_cause, layout_ok, layout_bad: their fault bits reach fault_out through the die fault);
  F3 no output's name says fault, err, revoked, stopped, backoff, count, status, cause, _bad or _ok, other than
     fault_out (`prot_status` and its fields; see F2);
  F4 the lease port is there: outputs lp_chal_valid, lp_chal, lp_lease_no, lp_ready; inputs lp_valid, lp_tag;
  F5 each consumer of a token pair reads both rails: the core's go and permit and the collective sequencer's
     run_enable are wired with the pair's AND (text match of the three connections; the
     die's own run pair is the internal run_en_i, and the run_enable pin is ergo_controls' run_enable_q). The
     rails are carried to the point of use: the core gets the pair as go/go_n and permit/permit_n,
     the sequencer as run_enable/run_enable_n, and each ANDs the rails itself (ergo_die, ergo_gather_rail);
  F6 the board's run_enable, zeroize and fault_out pins come from ergo_controls'
     session-sticky registers: run_enable <- run_enable_q, zeroize <- zeroize_q, fault_out <- fault_out (a
     sticky register there), and the datapath's wipe is the internal
     wipe_i. (there the three come from one register, end_q, and the public session
     clock sc_q.)
Mutants (controls: each must make the check fail): lane_port (lane_faults is an output again), detail_port
(an output fc_l_count), wide_fault (fault_out is 2 bits), single_rail_go (the core's go reads only the true rail),
single_rail_seq (the sequencer's false rail is the true rail's complement), single_rail_permit (the core's permit
false rail is the true rail's complement),
comb_pins (the run_enable and zeroize pins wired to the die's internal pair and wipe),
prot_status_port (a 16-bit prot_status output), cause_port (an output root_cause).
"""
import re, sys
rtl = sys.argv[1]
mutant = sys.argv[sys.argv.index("--mutant") + 1] if "--mutant" in sys.argv else None
src = open(rtl + "/ergo_die_top.sv").read()
if mutant == "lane_port":
    src = src.replace("    output logic [7:0]  vec_layer\n);", "    output logic [7:0]  vec_layer,\n    output logic [N_LANES-1:0] lane_faults\n);", 1)
elif mutant == "detail_port":
    src = src.replace("    output logic fault_out,", "    output logic fault_out, output logic [7:0] fc_l_count,", 1)
elif mutant == "wide_fault":
    src = src.replace("    output logic fault_out,", "    output logic [1:0] fault_out,", 1)
elif mutant == "prot_status_port":
    src = src.replace("    output logic [7:0]  vec_layer\n);", "    output logic [7:0]  vec_layer,\n    output logic [15:0] prot_status\n);", 1)
elif mutant == "cause_port":
    src = src.replace("    output logic [7:0]  vec_layer\n);", "    output logic [7:0]  vec_layer,\n    output logic [5:0]  root_cause\n);", 1)
elif mutant == "single_rail_go":
    src = src.replace(".go(go && run_en_i), .go_n(!go || run_enable_n)", ".go(go && run_en_i), .go_n(!go || !run_en_i)", 1)
elif mutant == "single_rail_seq":
    src = src.replace(".run_enable(run_en_i), .run_enable_n(run_enable_n)", ".run_enable(run_en_i), .run_enable_n(!run_en_i)", 1)
elif mutant == "single_rail_permit":
    src = src.replace(".permit(dp_permit), .permit_n(dp_permit_n)", ".permit(dp_permit), .permit_n(!dp_permit)", 1)
elif mutant == "comb_pins":
    src = src.replace(".run_enable_q(run_enable), .zeroize_q(zeroize),", ".run_enable_q(), .zeroize_q(), .run_enable_x(run_enable), .zeroize_x(zeroize),", 1)
elif mutant:
    sys.exit("unknown mutant " + mutant)
code = re.sub(r"//[^\n]*", "", src)
m = re.search(r"module\s+ergo_die_top\b.*?\)\s*\(\s*(.*?)\);", code, re.S)
if not m: sys.exit("FAIL: no port list found")
ports = {}          # name -> (direction, width text)
direction, width = None, ""
for item in re.split(r",", m.group(1)):
    item = item.strip()
    if not item: continue
    d = re.match(r"(input|output)\s+(?:logic|wire)?\s*(\[[^\]]*\](?:\s*\[[^\]]*\])*)?\s*(\w+)$", item, re.S)
    if d: direction, width, name = d.group(1), d.group(2) or "", d.group(3)
    else:
        n = re.match(r"(\w+)$", item)
        if not n: sys.exit("FAIL: cannot read port item %r" % item)
        name = n.group(1)
    ports[name] = (direction, width)
outs = [n for n, (d, w) in ports.items() if d == "output"]
fails = []
if ports.get("fault_out") != ("output", ""): fails.append("F1 fault_out is not a one-bit output: %r" % (ports.get("fault_out"),))
old = ("lane_faults open_faults lane_fault_rx kv_fault attn_err num_err core_fault link_fault permit revoked die_error fault adm_error "
       "prot_status root_table_ok root_fault root_cause hide_fault hide_cause layout_ok layout_bad").split()
for n in old:
    if n in ports: fails.append("F2 %s is a port" % n)
for n in outs:
    if n != "fault_out" and re.search(r"fault|err|revok|stopp|backoff|count|status|cause|_bad|_ok$", n): fails.append("F3 output %s carries fault detail" % n)
for n, d in (("lp_chal_valid", "output"), ("lp_chal", "output"), ("lp_lease_no", "output"), ("lp_ready", "output"), ("lp_valid", "input"), ("lp_tag", "input")):
    if ports.get(n, (None,))[0] != d: fails.append("F4 lease port %s (%s) missing" % (n, d))
for text, k in ((".go(go && run_en_i), .go_n(!go || run_enable_n)", 1), (".permit(dp_permit), .permit_n(dp_permit_n)", 1),
                (".run_enable(run_en_i), .run_enable_n(run_enable_n)", 1), (".run_enable(run_en_i)", 2), (".zeroize(wipe_i)", 1),
                (".run_enable_q(run_enable), .zeroize_q(zeroize),", 1), (".fault_out,", 1), (".wipe(wipe_i)", 1)):
    if code.count(text) != k: fails.append("F5 expected %d of %s, found %d" % (k, text, code.count(text)))
print("ergo_die_top: %d ports, %d outputs; fault outputs: %s" % (len(ports), len(outs), [n for n in outs if re.search(r"fault|err", n)]))
for f in fails: print("FAIL:", f)
print("FAIL" if fails else "PASS", "(%d checks failed)" % len(fails))
sys.exit(1 if fails else 0)
