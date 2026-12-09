#!/usr/bin/env python3
"""Structural port and wiring checker for rtl/ergo_card.sv.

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
      into every die's .col_commit port (CONTROLS.md C15).
  C6  Single shared 32-bit ses_generation input is broadcast to all eight dies (CONTROLS.md C17).
  C7  Every port of ergo_die_top is connected by name in the instance (none silently omitted).

Usage:
  python3 -B check_card_ports.py CARD_RTL_DIR DIE_RTL_DIR [--mutant write_port|kv_fence_port|bad_ring|no_barrier]
"""
import re
import sys


def strip_comments(s):
    return re.sub(r"//[^\n]*|/\*.*?\*/", "", s, flags=re.S)


def parse_module_header(text, mod):
    m = re.search(r"\bmodule\s+%s\b" % mod, text)
    if not m:
        raise SystemExit(f"module {mod} not found")
    s = re.sub(r"^\s*import\s+[\w:*]+\s*;", "", text[m.end():])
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
    body = s[body_start:body_start + end_m.start()]
    ports = []
    dirn = None
    for chunk in ports_hdr.split(","):
        dm = re.search(r"\b(input|output|inout)\b", chunk)
        if dm:
            dirn = dm.group(1)
        nm = re.findall(r"([A-Za-z_]\w*)\s*$", chunk.strip())
        if nm and dirn:
            ports.append((dirn, nm[0], chunk.strip()))
    params = re.findall(r"\bparameter\b[^,=]*\b([A-Za-z_]\w*)\s*=", params_hdr)
    return params, ports, body


def main():
    if len(sys.argv) < 3:
        raise SystemExit("usage: check_card_ports.py CARD_RTL_DIR DIE_RTL_DIR [--mutant NAME]")
    card_rtl, die_rtl = sys.argv[1], sys.argv[2]
    mutant = sys.argv[4] if len(sys.argv) >= 5 and sys.argv[3] == "--mutant" else None

    card_src = open(f"{card_rtl}/ergo_card.sv").read()
    die_src = open(f"{die_rtl}/ergo_die_top.sv").read()

    def mutate(a, b):
        nonlocal card_src
        if card_src.count(a) != 1:
            print(f"MUTANT NOT APPLIED: {a!r}")
            sys.exit(0)
        card_src = card_src.replace(a, b)

    if mutant == "write_port":
        mutate("output logic [8*N_LANES*32-1:0]  req_addr,",
               "output logic [8*N_LANES*32-1:0]  req_addr,\n    output logic [8*N_LANES-1:0]     mem_we,")
    elif mutant == "kv_fence_port":
        mutate("input  logic [31:0]              ses_generation,",
               "input  logic [31:0]              ses_generation,\n    input  logic [31:0]              kv_lo_port,")
        mutate(".KV_LO          (KV_LO),", ".KV_LO          (kv_lo_port),")
    elif mutant == "bad_ring":
        mutate("assign rx_data[r][0]  = tx_data[DN][0];",
               "assign rx_data[r][0]  = tx_data[UP][0];")
    elif mutant == "no_barrier":
        mutate("wire col_commit_all = !BARRIER || (&col_prepared);",
               "wire col_commit_all = 1'b1;")
    elif mutant:
        raise SystemExit(f"unknown mutant {mutant}")
    if mutant:
        print(f"MUTANT {mutant} (control: must FAIL)")

    c_params, c_ports, c_body = parse_module_header(strip_comments(card_src), "ergo_card")
    d_params, d_ports, _ = parse_module_header(strip_comments(die_src), "ergo_die_top")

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
    check(bool(inst_m), "C3 ergo_die_top instance dt found")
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

    die_port_names = {n for _, n, _ in d_ports}
    missing_ports = sorted(die_port_names - set(conns.keys()))
    extra_ports = sorted(set(conns.keys()) - die_port_names)
    check(not missing_ports and not extra_ports,
          f"C7 all {len(die_port_names)} ergo_die_top ports connected: missing={missing_ports}, extra={extra_ports}")

    print(f"{'PASS' if not fails else 'FAIL'}: {fails} failure(s)")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
