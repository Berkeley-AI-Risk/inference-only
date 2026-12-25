"""The datapath has no write path to memory.

Structural check of the die top and lanes, read from the RTL text:
  W1 ergo_die's memory-side ports are exactly req_valid, req_tag, req_addr (out) and rsp_valid, rsp_tag, rsp_data
     (in): no write command, write data, write enable or byte mask leaves the die toward a pseudo-channel.
  W2 no output port of ergo_die, ergo_stream_lane, ergo_stream_lane_open or ergo_attention has a write-like name.
  W3 in each lane, req_addr is a function of the region walk only (walk_base, the offset, the page geometry): no
     response data, ring word, activation or MAC value reaches an address (data-independent addresses).
  W4 every memory written in those modules is an on-die array (ring, queue, tag store, staging, tables); none is
     driven onto a port.
The top has ONE write bus, the K/V path's, fenced at build time.
  W5 the memory-side outputs of ergo_die_top and of ergo_die_dp are exactly the read requests and the kv_wr_* bus
     (and its acknowledge-ready); no other output of either has a write-like name.
  W6 in ergo_kv_path the bus is driven only under the fence: kv_wr_valid requires beat_in_fence, beat_in_fence is
     the compare of the beat's own address with the parameters KV_LO and KV_HI, the address and data are zero
     without kv_wr_valid, and KV_LO / KV_HI reach the path as parameters through both tops (never a port).
     The beat's permission is a pair of tokens: kv_wr_valid requires w_beat_ok, which must be
     exactly `bt_a == YES_A && bt_b == YES_B`; bt_a must be `(... && beat_in_fence && ...) ? YES_A : NO_A` and bt_b
     `(... && beat_in_fence_b && ...) ? YES_B : NO_B` (each condition a plain conjunction, no ||), beat_in_fence_b the
     same compare written in the other polarity, and the four token constants distinct. Each of the
     four constants must be defined once (a second, decoy definition is refused).
  W3 also follows the registered page counters of the request address (bp_q, gpage, bp_prod) to the walk.
Usage: python3 check_no_weight_write.py RTL_DIR [--mutant write_port|data_addr|second_bus|kv_unfenced|kv_unfenced_b|kv_token_decoy|kv_fence_port]   (exit 0 = PASS)
  The mutants are controls: they edit the text in memory only (never the files) and must make the check FAIL.
    write_port  ergo_die gets a write command and a write-data port toward the pseudo-channels
    data_addr   ergo_stream_lane_open's request address takes bits of the response data
    second_bus  ergo_die_top gets a second write bus
    kv_unfenced the K/V write is issued without the fence term (token form: the fence term leaves both beat tokens)
    kv_unfenced_b  token form only: the fence term leaves rail b's beat token (bt_b); rail a keeps it
    kv_token_decoy token form only: NO_A becomes YES_A, and a dead block holds distinct decoy copies of the constants
    kv_fence_port  the fence's lower bound becomes a port of the top
Exempt by name: ergo_die's d_we, the testbench mirror of the die's own descriptor-table write (an on-die table, not
a memory port).
"""
import re, sys
rtl = sys.argv[1]
mutant = sys.argv[3] if len(sys.argv) > 3 and sys.argv[2] == "--mutant" else None
fails = []
EXEMPT = {("ergo_die", "d_we")}
def src(name):
    return re.sub(r"//[^\n]*|/\*.*?\*/", "", open("%s/%s" % (rtl, name)).read(), flags=re.S)
def ports(text, module):
    m = re.search(r"\bmodule\s+%s\b" % module, text)
    if not m: sys.exit("no module %s" % module)
    s = re.sub(r"^\s*import\s+[\w:*]+\s*;", "", text[m.end():])      # a package import before the parameter list
    if s.lstrip().startswith("#"):                       # skip the parameter list
        i = s.index("("); depth = 0
        for j in range(i, len(s)):
            depth += s[j] == "("; depth -= s[j] == ")"
            if depth == 0: s = s[j + 1:]; break
    i = s.index("("); depth = 0
    for j in range(i, len(s)):
        depth += s[j] == "("; depth -= s[j] == ")"
        if depth == 0: hdr = s[i + 1:j]; break
    hdr = re.sub(r"\[[^\]]*\]", " ", hdr)
    out, dirn = [], None
    for tok in re.findall(r"[A-Za-z_]\w*", hdr):
        if tok in ("input", "output", "inout"): dirn = tok; continue
        if tok in ("logic", "wire", "reg", "signed", "unsigned", "bit", "int"): continue
        if dirn: out.append((dirn, tok))
    return out
WRITE = re.compile(r"(^|_)(wr|write|wdata|we|wen|wstrb|store|cmd_write|mask)(_|$)", re.I)
mods = [("ergo_die.sv", "ergo_die"), ("ergo_stream_lane.sv", "ergo_stream_lane"),
        ("ergo_stream_lane_open.sv", "ergo_stream_lane_open"), ("ergo_attention.sv", "ergo_attention")]
texts = {f: src(f) for f, _ in mods}
def mutate(f, a, b):
    if texts[f].count(a) != 1:   # the mutant doesn't apply: exit 0 so the control shows UNEXPECTED, not a false FAIL
        print("MUTANT NOT APPLIED: %s no longer contains %r" % (f, a)); sys.exit(0)
    texts[f] = texts[f].replace(a, b)
if mutant == "write_port":
    mutate("ergo_die.sv", "output logic [N_LANES*32-1:0]     req_addr,",
           "output logic [N_LANES*32-1:0]     req_addr,\n    output logic [N_LANES-1:0] req_write,\n    output logic [N_LANES*512-1:0] req_wdata,")
elif mutant == "data_addr":
    mutate("ergo_stream_lane_open.sv", ": walk_base + off;", ": walk_base + off + 32'(rsp_data[3:0]);")
elif mutant in ("second_bus", "kv_unfenced", "kv_unfenced_b", "kv_token_decoy", "kv_fence_port"): pass          # applied below, on the die's files
elif mutant: sys.exit("unknown mutant")
if mutant: print("MUTANT %s (control: this run must FAIL)" % mutant)
# W1
die = ports(texts["ergo_die.sv"], "ergo_die")
mem = [(d, n) for d, n in die if n.startswith(("req_", "rsp_"))]
want = {("output", "req_valid"), ("output", "req_tag"), ("output", "req_addr"),
        ("input", "rsp_valid"), ("input", "rsp_tag"), ("input", "rsp_data")}
print("W1 ergo_die pseudo-channel ports:", ", ".join("%s %s" % p for p in mem))
if set(mem) != want: fails.append("W1 the die's memory-side ports are not exactly the read interface: %s" % sorted(set(mem) ^ want))
# W2
for f, m in mods:
    bad = [n for d, n in ports(texts[f], m) if d == "output" and WRITE.search(n) and (m, n) not in EXEMPT]
    print("W2 %s: %d outputs, write-like: %s" % (m, sum(d == "output" for d, _ in ports(texts[f], m)), bad or "none"))
    if bad: fails.append("W2 %s has write-like outputs %s" % (m, bad))
# W3
ALLOWED = {"need_tag", "walk_base", "off", "PAGE_BEATS", "gpages_m1", "first_page", "bp_q", "gpage"}
DATA = ("rsp_data", "ring", "head_beat", "act", "row_sum", "plaintext", "xe", "xetok", "rkind", "tags")
for f, m in mods[1:3]:
    t = texts[f]
    a = re.findall(r"assign\s+req_addr\s*=\s*([^;]+);", t)
    if len(a) != 1: fails.append("W3 %s: %d req_addr assignments" % (m, len(a))); continue
    ids = set(re.findall(r"[A-Za-z_]\w*", re.sub(r"\d+'[dhb]?\w*", " ", a[0])))
    # first_page is itself defined from the walk
    fp = re.findall(r"wire\s+\[[^\]]*\]\s*first_page\s*=\s*([^;]+);", t)
    for e in fp: ids |= {"first_page"} | set(re.findall(r"[A-Za-z_]\w*", e))
    extra = ids - ALLOWED - {"walk_base", "off"}
    print("W3 %s: req_addr depends on %s" % (m, sorted(ids)))
    if extra: fails.append("W3 %s: req_addr depends on %s" % (m, sorted(extra)))
    # the registered page counters: every value assigned to them is a function of the walk and constants
    reg = re.findall(r"\b(?:bp_q|gpage|goff)\s*<=\s*([^;]+);", t) + re.findall(r"\bbp_prod\s*=\s*([^;]+);", t)
    if "bp_q" in ids and not reg: fails.append("W3 %s: no assignment of the page counters found" % m)
    for e in reg:
        got = set(re.findall(r"[A-Za-z_]\w*", re.sub(r"\d+'[dhb]?\w*", " ", e))) - {"bp_prod", "DK", "DM", "gpage", "goff", "GB", "PAGE_BEATS", "walk_base"}
        if got: fails.append("W3 %s: a page counter depends on %s" % (m, sorted(got)))
    for sig in DATA:
        for line in re.findall(r"assign\s+req_\w+\s*=[^;]*;", t) + reg:
            if re.search(r"\b%s\b" % sig, line): fails.append("W3 %s: %s reaches a request: %s" % (m, sig, line.strip()))
# W4: arrays written in always blocks are internal (never a port name)
for f, m in mods:
    t = texts[f]
    pn = {n for _, n in ports(t, m)}
    arrays = set(re.findall(r"\b(\w+)\s*\[[^\]]*\]\s*(?:\[[^\]]*\]\s*)*<=", t))
    onport = sorted(a for a in arrays if a in pn)
    print("W4 %s: arrays written %s; on a port: %s" % (m, sorted(arrays), onport or "none"))
    if onport: fails.append("W4 %s writes port arrays %s" % (m, onport))
# W5, W6
top, dp, kv = src("ergo_die_top.sv"), src("ergo_die_dp.sv"), src("ergo_kv_path.sv")
if mutant == "second_bus":
    a = "output logic kv_wr_valid, input logic kv_wr_ready,"
    if top.count(a) != 1: print("MUTANT NOT APPLIED"); sys.exit(0)
    top = top.replace(a, "output logic aux_wr_valid, output logic [511:0] aux_wr_data,\n    " + a)
if mutant == "kv_unfenced":
    a = "assign kv_wr_valid = on && wst == W_BODY && s_write_valid && beat_in_fence;"
    ta, tb = "w_ok_a == YES_A && beat_in_fence && ", "w_ok_b == YES_B && beat_in_fence_b && "
    if kv.count(a) == 1: kv = kv.replace(a, "assign kv_wr_valid = on && wst == W_BODY && s_write_valid;")
    elif kv.count(ta) == 1 and kv.count(tb) == 1: kv = kv.replace(ta, "w_ok_a == YES_A && ").replace(tb, "w_ok_b == YES_B && ")
    else: print("MUTANT NOT APPLIED"); sys.exit(0)
if mutant == "kv_token_decoy":
    a, w = "NO_A = 8'h5A", "    wire w_beat_ok = bt_a"
    if kv.count(a) != 1 or kv.count(w) != 1: print("MUTANT NOT APPLIED"); sys.exit(0)
    kv = kv.replace(a, "NO_A = 8'hA5").replace(w, "    if (0) begin: decoy localparam logic [7:0] YES_A = 8'hA5, NO_A = 8'h5A, YES_B = 8'h3C, NO_B = 8'hC3; end\n" + w)
if mutant == "kv_unfenced_b":
    tb = "w_ok_b == YES_B && beat_in_fence_b && "
    if kv.count(tb) != 1: print("MUTANT NOT APPLIED"); sys.exit(0)
    kv = kv.replace(tb, "w_ok_b == YES_B && ")
if mutant == "kv_fence_port":
    a = "output logic kv_wr_valid, input logic kv_wr_ready,"
    if top.count(a) != 1: print("MUTANT NOT APPLIED"); sys.exit(0)
    top = top.replace(a, "input logic [31:0] KV_LO_pin,\n    " + a).replace(".KV_LO(KV_LO)", ".KV_LO(KV_LO_pin)")
BUS = {"kv_wr_valid", "kv_wr_lane", "kv_wr_addr", "kv_wr_data", "kv_wr_last", "kv_wr_ack_ready"}
READ = {"req_valid", "req_tag", "req_addr"}
for text, m in ((top, "ergo_die_top"), (dp, "ergo_die_dp")):
    outs = [n for d, n in ports(text, m) if d == "output"]
    memside = {n for n in outs if n.startswith(("req_", "kv_wr_"))}
    other = [n for n in outs if WRITE.search(n) and n not in BUS]
    print("W5 %s: memory-side outputs %s; other write-like outputs: %s" % (m, sorted(memside), other or "none"))
    if memside != BUS | READ: fails.append("W5 %s: memory-side outputs are not the read requests and the one K/V bus: %s" % (m, sorted(memside ^ (BUS | READ))))
    if other: fails.append("W5 %s has write-like outputs %s" % (m, other))
    ins = [n for d, n in ports(text, m) if d == "input"]
    fence_pins = [n for n in ins if re.search(r"kv_(lo|hi)|fence", n, re.I)]
    if fence_pins: fails.append("W5 %s: the fence is reachable from a port: %s" % (m, fence_pins))
    if not re.search(r"\.KV_LO\(KV_LO\)", text) or not re.search(r"\.KV_HI\(KV_HI\)", text):
        fails.append("W5 %s does not pass its own KV_LO / KV_HI parameters down" % m)
    if not re.search(r"parameter\s+logic\s*\[31:0\]\s*KV_LO\b", text) or not re.search(r"parameter\s+logic\s*\[31:0\]\s*KV_HI\b", text):
        fails.append("W5 %s: KV_LO / KV_HI are not parameters" % m)
def one(pat, what):
    a = re.findall(pat, kv)
    if len(a) != 1: fails.append("W6 ergo_kv_path: %d assignments of %s" % (len(a), what)); return ""
    return a[0]
v = one(r"assign\s+kv_wr_valid\s*=\s*([^;]+);", "kv_wr_valid")
f = one(r"wire\s+beat_in_fence\s*=\s*([^;]+);", "beat_in_fence")
ad = one(r"assign\s+kv_wr_addr\s*=\s*([^;]+);", "kv_wr_addr")
da = one(r"assign\s+kv_wr_data\s*=\s*([^;]+);", "kv_wr_data")
print("W6 ergo_kv_path: kv_wr_valid = %s; beat_in_fence = %s" % (v.strip(), f.strip()))
def conj(c):
    # the terms of a plain conjunction (outer parentheses dropped); None if it has || or ?: at the top
    c = re.sub(r"\s+", " ", c.strip())
    if "||" in c or "?" in c: return None
    return [t.strip() for t in c.split("&&")]
if v and re.search(r"&&\s*beat_in_fence\b", v):
    pass                                                    # the plain form: the fence term on kv_wr_valid itself
elif v and conj(v) is not None and "w_beat_ok" in conj(v):    # a top-level term of a plain conjunction
    ok = one(r"wire\s+w_beat_ok\s*=\s*([^;]+);", "w_beat_ok")
    if ok and re.sub(r"\s+", "", ok) != "bt_a==YES_A&&bt_b==YES_B": fails.append("W6 w_beat_ok is not bt_a == YES_A && bt_b == YES_B: %s" % ok.strip())
    for tok, yes, no, fence in (("bt_a", "YES_A", "NO_A", "beat_in_fence"), ("bt_b", "YES_B", "NO_B", "beat_in_fence_b")):
        t = one(r"wire\s*\[7:0\]\s*%s\s*=\s*\((.+?)\)\s*\?\s*%s\s*:\s*%s\s*;" % (tok, yes, no), tok + " (as (cond) ? %s : %s)" % (yes, no))
        terms = conj(t) if t else None
        if len(re.findall(r"\b%s\s*<?=(?!=)" % tok, kv)) != 1: fails.append("W6 %s is assigned more than once" % tok)
        if t and (terms is None or fence not in terms):
            fails.append("W6 %s's condition is not a conjunction with the term %s: %s" % (tok, fence, t.strip()))
    if len(re.findall(r"\bw_beat_ok\s*<?=(?!=)", kv)) != 1: fails.append("W6 w_beat_ok is assigned more than once")
    fb = one(r"wire\s+beat_in_fence_b\s*=\s*([^;]+);", "beat_in_fence_b")
    if fb and re.sub(r"\s+", "", fb) != "!(w_beat_addr_b<KV_LO||w_beat_addr_b>=KV_HI)":
        fails.append("W6 beat_in_fence_b is not the compare with KV_LO and KV_HI: %s" % fb.strip())
    cs = dict(re.findall(r"\b(YES_A|NO_A|YES_B|NO_B)\s*=\s*(8'h[0-9A-Fa-f]{2})", kv))
    for k in ("YES_A", "NO_A", "YES_B", "NO_B"):     # one definition each (decoy constants)
        if len(re.findall(r"\b%s\s*=(?!=)" % k, kv)) != 1: fails.append("W6 the token constant %s is defined more than once" % k)
    if len(cs) != 4 or len({x.lower() for x in cs.values()}) != 4: fails.append("W6 the four token constants are not distinct: %s" % cs)
    print("W6 ergo_kv_path (token form): w_beat_ok = %s; tokens %s" % ((ok or "").strip(), cs))
else:
    fails.append("W6 kv_wr_valid does not require beat_in_fence")
if f and re.sub(r"\s+", "", f) != "w_beat_addr>=KV_LO&&w_beat_addr<KV_HI": fails.append("W6 beat_in_fence is not the compare with KV_LO and KV_HI: %s" % f.strip())
if ad and re.sub(r"\s+", "", ad) != "kv_wr_valid?w_beat_addr:'0": fails.append("W6 kv_wr_addr is not the fenced beat address: %s" % ad.strip())
if da and not re.sub(r"\s+", "", da).startswith("kv_wr_valid?"): fails.append("W6 kv_wr_data is not gated by kv_wr_valid")
if not re.search(r"parameter\s+logic\s*\[31:0\]\s*KV_LO\b", kv): fails.append("W6 ergo_kv_path: KV_LO is not a parameter")
print("%s: %d failure(s)" % ("FAIL" if fails else "PASS", len(fails)))
for x in fails: print("  " + x)
sys.exit(1 if fails else 0)
