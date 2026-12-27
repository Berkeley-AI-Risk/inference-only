#!/usr/bin/env python3
"""Structural wiring and build-default checker for rtl/ergo_card.sv.

Checks:
  C1  Memory-facing read outputs are exactly req_valid, req_tag, req_addr; read inputs are
      rsp_valid, rsp_tag, rsp_data; the only write-like outputs are the fenced kv_wr_* bus
      (and kv_wr_ack_ready). No extra write port or config/schedule input exists.
  C2  KV_LO and KV_HI are build-time parameters forwarded to ergo_die_top, never ports.
  C3  Exactly one 8-die generate loop instantiates unmodified ergo_die_top with
      .LINK_POSITION(r) and .link_bind_rank(RANK_BITS'(r)).
  C4  Board ring wiring matches die_top_ring3: die r lane 0 -> rank (r+1)%8 lane 0,
      lane 1 -> rank (r+7)%8 lane 1, including ready and per-flit unit tags.
  C5  Optional commit barrier parameter BARRIER drives col_commit_all = !BARRIER || (&col_prepared)
      into every die's .col_commit port.
  C6  Single shared 32-bit ses_generation input is broadcast to all eight dies (compatibility pin).
  C7  Every port of ergo_die_top is connected by name in the instance exactly once.
  C8  Check all per-rank slices, including leases and salt, digest ROM selection and link width.

  C9  Match the die defaults, fixed switches, elaboration guard and complete wrapper body.
      This checks the source text in this wrapper's style. It cannot validate build overrides
      or the contents of a ROM. Use the compiler and the rank manifests for those checks.

Usage:
  python3 -B check_card_ports.py CARD_RTL_DIR DIE_RTL_DIR [--mutant NAME]
"""
import re
import sys


# Token boundaries and quoted paths matter when comparing expressions.
def tokens(s):
    return re.findall(r'"(?:\\.|[^"\\])*"|[\w$]+|==|!=|\|\||&&|\+\+|\+:|::|\S', s)


def strip_comments(s):
    return re.sub(r'("(?:\\.|[^"\\])*")|//[^\n]*|/\*.*?\*/',
                  lambda m: m.group(1) or " ", s, flags=re.S)


def parse_module_header(text, mod):
    m = re.search(r"\bmodule\s+%s\b" % mod, text)
    if not m:
        raise SystemExit(f"module {mod} not found")
    s = re.sub(r"^\s*import\s+[\w:*]+\s*;", "", text[m.end():])
    if not re.match(r"\s*#\s*\(", s):
        raise SystemExit(f"expected parameter list in {mod}")
    params_hdr = ""
    if s.lstrip().startswith("#"):
        i = s.index("(")
        depth = 0
        for j in range(i, len(s)):
            depth += s[j] == "("
            depth -= s[j] == ")"
            if depth == 0:
                params_hdr = s[i + 1:j]
                s = s[j + 1:]
                break
    if not s.lstrip().startswith("("):
        raise SystemExit(f"expected port list in {mod}")
    i = s.index("(")
    depth = 0
    for j in range(i, len(s)):
        depth += s[j] == "("
        depth -= s[j] == ")"
        if depth == 0:
            ports_hdr = s[i + 1:j]
            body_start = j + 1
            break
    end_m = re.search(r"\bendmodule\b", s[body_start:])
    if not end_m or text[:m.start()].strip() or s[body_start + end_m.end():].strip():
        raise SystemExit(f"expected exactly one module in {mod}")
    body = s[body_start:body_start + end_m.start()]
    ports = []
    dirn = width = None
    for chunk in ports_hdr.split(","):
        dm = re.search(r"\b(input|output|inout)\b", chunk)
        if dm:
            dirn = dm.group(1)
            width = "".join(re.findall(r"\[[^]]+\]", chunk))
        nm = re.findall(r"([A-Za-z_]\w*)\s*$", chunk.strip())
        if nm and dirn:
            ports.append((dirn, nm[0], width))
    params = {}
    for declaration in params_hdr.split(","):
        pm = re.fullmatch(r"\s*parameter\s+((?:int|bit|longint|string|logic\s+\[\d+:0\])\s+)?"
                          r"(\w+)\s*=\s*(.+?)\s*", declaration, re.S)
        if not pm or pm[2] in params:
            raise SystemExit(f"unknown or duplicate parameter in {mod}: {declaration}")
        params[pm[2]] = (tokens(pm[1] or ""), tokens(pm[3]))
    return params, ports, body, ports_hdr


def main():
    if len(sys.argv) not in (3, 5) or (len(sys.argv) == 5 and sys.argv[3] != "--mutant"):
        raise SystemExit("usage: check_card_ports.py CARD_RTL_DIR DIE_RTL_DIR [--mutant NAME]")
    card_rtl, die_rtl = sys.argv[1], sys.argv[2]
    mutant = sys.argv[4] if len(sys.argv) >= 5 and sys.argv[3] == "--mutant" else None

    card_src = open(f"{card_rtl}/ergo_card.sv").read()
    die_src = open(f"{die_rtl}/ergo_die_top.sv").read()

    def mutate(a, b):
        nonlocal card_src
        if card_src.count(a) != 1:
            print(f"MUTANT NOT APPLIED: {a!r}", file=sys.stderr)
            sys.exit(2)
        card_src = card_src.replace(a, b)

    # Named negative controls are in-memory source copies, never build inputs.
    defaults = {
        "barrier_off": ("BARRIER", "0"),
        "root_check_off": ("ROOT_CHECK", "0"),
        "layout_bind_off": ("LAYOUT_BIND", "0"),
        "link_bind_off": ("LINK_BIND", "1'b0"),
        "link_overlap_off": ("LINK_OVERLAP", "1'b0"),
        "verify_buffer_off": ("VERIFY_BUFFER", "0"),
        "expert_hide": ("EXPERT_HIDE", "2"),
        "link_emulation": ("LINK_EMULATION", "1"),
        "small_roots": ("ROOT_PAGES", "8"),
        "zero_tag": ("MODEL_TAG", "256'b0"),
        "shared_rom": ("DIGEST_FILE_1", '"rank-0/root-block-digests.hex"'),
    }
    additions = {
        "defparam": "defparam dies[0].dt.ROOT_CHECK = 0;",
        "bind": "bind ergo_card unexpected u();",
        "force": "initial force col_commit_all = 1;",
        "extra_body": "wire unexpected = live[0];",
    }
    if mutant in defaults:
        name, value = defaults[mutant]
        match = re.search(rf"(?m)^(\s*parameter[^\n=]*\b{name}\s*=\s*)[^,\n]+", card_src)
        if not match:
            raise SystemExit(f"missing default for {name}")
        mutate(match[0], match[1] + value)
    elif mutant in additions:
        mutate("endmodule", additions[mutant] + "\nendmodule")
    elif mutant == "lint_directive":
        mutate("if (!ROOT_CHECK", "/* verilator lint_off MODMISSING */\n    if (!ROOT_CHECK")
    elif mutant in ("wrong_package", "missing_package"):
        mutate("import qwen_card_shape::*;", "import other::*;" if mutant == "wrong_package" else "")
    elif mutant == "wrong_pin_type":
        mutate("input  logic [7:0]               live, go,", "input tri1 [7:0] live, go,")
    elif mutant == "missing_rate_check":
        mutate(" || TOKEN_MIN_CLOCKS < 1", "")
    elif mutant == "missing_guard":
        mutate("!LINK_BIND || ", "")
    elif mutant == "write_port":
        mutate("output logic [8*N_LANES*32-1:0]  req_addr,",
               "output logic [8*N_LANES*32-1:0]  req_addr,\n    output logic [8*N_LANES-1:0]     mem_we,")
    elif mutant == "kv_fence_port":
        mutate("input  logic [31:0]              ses_generation,",
               "input  logic [31:0]              ses_generation,\n    input  logic [31:0]              kv_lo_port,")
        mutate(".KV_LO            (KV_LO),", ".KV_LO            (kv_lo_port),")
    elif mutant == "bad_ring":
        mutate("assign rx_data[r][0]  = tx_data[DN][0];",
               "assign rx_data[r][0]  = tx_data[UP][0];")
    elif mutant == "no_barrier":
        mutate("wire col_commit_all = !BARRIER || (&col_prepared);",
               "wire col_commit_all = 1'b1;")
    elif mutant == "wrong_salt":
        mutate("wkey_salt[256*r +: 256]", "wkey_salt[256*UP +: 256]")
    elif mutant == "wrong_lease":
        mutate("lp_valid[r]", "lp_valid[DN]")
    elif mutant == "wrong_rom":
        mutate("r == 4 ? DIGEST_FILE_4", "r == 4 ? DIGEST_FILE_3")
    elif mutant == "narrow_unit":
        mutate("$clog2(LINK_NU)", "$clog2(LINK_UNITS)")
    elif mutant:
        raise SystemExit(f"unknown mutant {mutant}")
    if mutant:
        print(f"MUTANT {mutant} (control: must FAIL)")

    card = strip_comments(card_src)
    c_params, c_ports, c_body, c_header = parse_module_header(card, "ergo_card")
    d_params, d_ports, _, _ = parse_module_header(strip_comments(die_src), "ergo_die_top")

    ins = [n for d, n, _ in c_ports if d == "input"]
    outs = [n for d, n, _ in c_ports if d == "output"]
    fails = 0

    def check(ok, msg):
        nonlocal fails
        print(f"  {'ok  ' if ok else 'FAIL'} {msg}")
        if not ok:
            fails += 1

    print(f"ergo_card: {len(c_params)} params, {len(ins)} inputs, {len(outs)} outputs")
    mem_re = re.compile(r"^(req|rsp|mem|hbm|dram|ch|pc)_", re.I)
    write_re = re.compile(r"(^|_)(wr|write|wdata|we|wen|wstrb|store|cmd_write|mask)(_|$)", re.I)
    mem_out = sorted(n for n in outs if mem_re.match(n))
    mem_in = sorted(n for n in ins if mem_re.match(n))
    check(mem_out == ["req_addr", "req_tag", "req_valid"], f"C1 read outputs: {mem_out}")
    check(mem_in == ["rsp_data", "rsp_tag", "rsp_valid"], f"C1 read inputs: {mem_in}")
    allowed_wr_out = {"kv_wr_valid", "kv_wr_lane", "kv_wr_addr", "kv_wr_data", "kv_wr_last", "kv_wr_ack_ready"}
    wr_out = {n for n in outs if write_re.search(n)}
    check(wr_out == allowed_wr_out, f"C1 write-like outputs are exactly the fenced kv_wr bus: {sorted(wr_out)}")
    bad_in = [n for n in ins if re.match(r"^(cfg|sched|table|layout|desc|kv_lo|kv_hi)", n, re.I)]
    check(not bad_in, f"C1/C2 no schedule/config/fence inputs: {bad_in or 'none'}")

    check("KV_LO" in c_params and "KV_HI" in c_params, "C2 KV_LO and KV_HI are parameters of ergo_card")
    inst_m = re.search(r"ergo_die_top\s*#\s*\((.*?)\)\s*dt\s*\((.*?)\)\s*;", c_body, re.S)
    check(bool(inst_m) and len(re.findall(r"\bergo_die_top\b", c_body)) == 1,
          "C3 one ergo_die_top instance dt in source")
    pconns = dict(re.findall(r"\.(\w+)\s*\(([^()]*)\)", inst_m.group(1))) if inst_m else {}
    conns = dict(re.findall(r"\.(\w+)\s*\(([^()]*(?:\([^()]*\)[^()]*)*)\)", inst_m.group(2))) if inst_m else {}
    check(pconns.get("KV_LO", "").strip() == "KV_LO" and pconns.get("KV_HI", "").strip() == "KV_HI",
          f"C2 KV_LO/KV_HI forwarded as parameters: {pconns.get('KV_LO')}, {pconns.get('KV_HI')}")

    check(re.search(r"for\s*\(\s*genvar\s+r\s*=\s*0\s*;\s*r\s*<\s*8\s*;\s*r\+\+\s*\)\s*begin\s*:\s*dies", c_body) is not None,
          "C3 8-die generate loop for r = 0..7")
    check(pconns.get("LINK_POSITION", "").strip() == "r", f"C3 LINK_POSITION bound to r: {pconns.get('LINK_POSITION')}")
    check(re.sub(r"\s+", "", conns.get("link_bind_rank", "")) == "RANK_BITS'(r)",
          f"C3 link_bind_rank bound to RANK_BITS'(r): {conns.get('link_bind_rank')}")

    norm_body = re.sub(r"\s+", " ", c_body)
    ring_checks = [
        "localparam int UP = (r + 1) % 8;",
        "localparam int DN = (r + 7) % 8;",
        "assign rx_valid[r][0] = tx_valid[DN][0];",
        "assign rx_data[r][0] = tx_data[DN][0];",
        "assign rx_unit[r][0] = tx_unit[DN][0];",
        "assign tx_ready[DN][0] = rx_ready[r][0];",
        "assign rx_valid[r][1] = tx_valid[UP][1];",
        "assign rx_data[r][1] = tx_data[UP][1];",
        "assign rx_unit[r][1] = tx_unit[UP][1];",
        "assign tx_ready[UP][1] = rx_ready[r][1];",
    ]
    missing_ring = [s for s in ring_checks if s not in norm_body]
    check(not missing_ring, f"C4 board ring wiring matches die_top_ring3: missing={missing_ring or 'none'}")

    check("BARRIER" in c_params, "C5 BARRIER parameter present")
    check("wire col_commit_all = !BARRIER || (&col_prepared);" in norm_body
          and conns.get("col_commit", "").strip() == "col_commit_all",
          "C5 col_commit_all = !BARRIER || (&col_prepared) wired to every die")

    ses_decl = [raw for d, n, raw in c_ports if d == "input" and n == "ses_generation"]
    check(len(ses_decl) == 1 and "[31:0]" in ses_decl[0] and conns.get("ses_generation", "").strip() == "ses_generation",
          f"C6 shared 32-bit ses_generation broadcast: {ses_decl}")

    def compact(s):
        return re.sub(r"\s+", "", s)

    def check_map(actual, expected, label):
        bad = sorted(name for name in set(actual) | set(expected)
                     if actual.get(name) != expected.get(name))
        check(not bad, f"{label} ({len(expected)}): mismatches={bad or 'none'}")

    # Match the fixed style of this wrapper, including inherited widths in ANSI declarations.
    # Leave general SystemVerilog parsing and type checking to the linter.
    params = {p: p for p in d_params}
    params.update(LINK_POSITION="r", DIGEST_FILE="RANK_DIGEST_FILE")
    check_map({p: compact(v) for p, v in pconns.items()}, params, "C7 die parameters")
    check(inst_m and all(len(re.findall(r"\.\w+\s*\(", inst_m.group(i))) == n
                         for i, n in [(1, len(params)), (2, len(d_ports))]),
          "C7 no duplicate or omitted named connections")
    internal = {"link_bind_rank": "RANK_BITS'(r)", "col_commit": "col_commit_all"}
    for side in ("tx", "rx"):
        for signal in ("valid", "ready", "data", "unit"):
            name = f"{side}_{signal}"
            internal["link_" + name] = name + "[r]"
    shared = {"clk", "rst_n", "ses_generation", "tok_we", "tok_id"}
    pins, wires = {}, {}
    for direction, name, width in d_ports:
        if name in internal:
            wires[name] = internal[name]
        elif name in shared:
            pins[name] = (direction, width)
            wires[name] = name
        elif not width:
            pins[name] = (direction, "[7:0]")
            wires[name] = f"{name}[r]"
        else:
            bits = width[1:-3]
            count = str(int(bits) + 1) if bits.isdecimal() else re.sub(r"-1$", "", bits)
            pins[name] = (direction, f"[8*{count}-1:0]")
            wires[name] = f"{name}[{count}*r+:{count}]"
    check_map({k: compact(v) for k, v in conns.items()}, wires, "C7 die port wiring")
    check_map({n: (d, w) for d, n, w in c_ports}, pins, "C8 card directions and widths")
    check(len(c_ports) == len(pins), "C8 no duplicate card pins")
    selector = "".join(f"r=={r}?DIGEST_FILE_{r}:" for r in range(7)) + "DIGEST_FILE_7;"
    check("localparamstringRANK_DIGEST_FILE=" + selector in compact(c_body),
          "C8 digest ROM selected by rank")
    header = compact(strip_comments(card_src).split(")(", 1)[0])
    check("LINK_NU=LINK_UNITS+(LINK_BIND?1:0)," in header and
          "LINK_UB=LINK_NU>1?$clog2(LINK_NU):1," in header and
          "logic[7:0][1:0][LINK_UB-1:0]tx_unit,rx_unit;" in compact(c_body),
          "C8 unit tags include the binding unit")

    # Only the physical position and digest ROM differ by slot. Compare types as
    # well as defaults so a narrower type cannot silently truncate a value.
    expected = {k: v for k, v in d_params.items() if k not in ("LINK_POSITION", "DIGEST_FILE")}
    expected["BARRIER"] = (["bit"], ["1"])
    for r in range(8):
        expected[f"DIGEST_FILE_{r}"] = (["string"], [f'"rank-{r}/root-block-digests.hex"'])
    check_map(c_params, expected, "C9 card defaults and types")
    fixed = {"BARRIER": "1", "ROOT_CHECK": "1", "LAYOUT_BIND": "1", "LINK_BIND": "1'b1",
             "LINK_OVERLAP": "1'b1", "VERIFY_BUFFER": "1", "EXPERT_HIDE": "0", "LINK_EMULATION": "-1"}
    check_map({k: c_params[k][1] for k in fixed if k in c_params},
              {k: tokens(v) for k, v in fixed.items()}, "C9 fixed defaults")
    check(not re.search(r"\b(defparam|bind|force)\b", card), "C9 no defparam, bind or force")

    check(not re.search(r"\b(verilator|synopsys|synthesis|pragma|translate_off)\b", card_src),
          "C9 no tool directive, even in comments")
    check(re.match(r"\s*module\s+ergo_card\s+import\s+qwen_card_shape::\*\s*;", card) is not None,
          "C9 card package")
    # A bare name may inherit the direction, logic type and width of the preceding pin.
    decl = r"(?:input|output)\s+logic\b\s*(?:\[[^]]+\]\s*)?[A-Za-z_]\w*"
    fields = [field.strip() for field in c_header.split(",")]
    check(all(re.fullmatch(decl, field) or (i > 0 and re.fullmatch(r"[A-Za-z_]\w*", field))
              for i, field in enumerate(fields)), "C9 only input logic and output logic pins")

    # Account for the entire body in source order. Reuse the C4 and C7 maps
    # rather than deleting recognized substrings and trusting what surrounds them.
    def named(mapping):
        return ", ".join(f".{name}({value})" for name, value in mapping.items())

    expected_body = """;
        if (CARD_RANKS != 8) begin : bad_ranks
            initial $fatal(1, "ergo_card: CARD_RANKS must be 8");
        end
        if (!ROOT_CHECK || !LAYOUT_BIND || !LINK_BIND || !VERIFY_BUFFER || EXPERT_HIDE != 0 ||
            MODEL == '0 || LAYOUT == '0 || MODEL_TAG == '0 || TOKEN_MIN_CLOCKS < 1) begin : bad_protection
            ergo_card_refused_protection_off_or_identity_unset stop ();
        end
        logic [7:0][1:0] tx_valid, tx_ready, rx_valid, rx_ready;
        logic [7:0][1:0][255:0] tx_data, rx_data;
        logic [7:0][1:0][LINK_UB-1:0] tx_unit, rx_unit;
        wire col_commit_all = !BARRIER || (&col_prepared);
        for (genvar r = 0; r < 8; r++) begin : dies
    """ + " ".join(ring_checks) + f"""
        localparam string RANK_DIGEST_FILE = {selector}
        ergo_die_top #({named(params)}) dt ({named(wires)});
        end
    """
    check(tokens(c_body) == tokens(expected_body), "C9 exact guard and body with no extra statements")

    print(f"{'PASS' if not fails else 'FAIL'}: {fails} failure(s)")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
