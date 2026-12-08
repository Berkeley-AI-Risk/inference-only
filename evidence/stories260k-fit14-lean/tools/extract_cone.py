#!/usr/bin/env python3
"""
Extract verified topological combinational cones from Stories260k/Generated/ServiceNetlist.lean
and service_wiremap.json for use with ConeEngine (`unroll_cone_2state` / `unroll_cone_3state`).
"""

import argparse
import json
import re
from pathlib import Path

BASE = Path(__file__).resolve().parent.parent
NETLIST_LEAN = BASE / "Stories260k" / "Generated" / "ServiceNetlist.lean"
WIREMAP_JSON = BASE / "Stories260k" / "Generated" / "service_wiremap.json"


def parse_service_netlist():
    text = NETLIST_LEAN.read_text()
    wmap = json.loads(WIREMAP_JSON.read_text())

    # Parse combCells in order across chunks
    comb_cells = []  # list of (idx, raw_lean_str, kind, outputs, inputs)
    in_comb = False
    in_dff = False
    dffs = []  # list of dict(idx, name, kind, q, d, ce, ctrl, negEdge)
    proms = []
    sdpbs = []
    sdpx9bs = []

    def parse_nat_array(s):
        return [int(x) for x in re.findall(r"\d+", s)]

    lines = text.splitlines()
    for line in lines:
        s = line.strip()
        if s.startswith("private def serviceComb_chunk"):
            in_comb = True
            continue
        if s.startswith("private def serviceDffs_chunk"):
            in_dff = True
            continue
        if in_comb and s == "]":
            in_comb = False
            continue
        if in_dff and s == "]":
            in_dff = False
            continue
        if in_comb and s.startswith("."):
            raw = s.rstrip(",")
            idx = len(comb_cells)
            m = re.match(r"^\.(vcc|gnd)\s+(\d+)$", raw)
            if m:
                comb_cells.append((idx, raw, m.group(1), [int(m.group(2))], []))
                continue
            m = re.match(r"^\.(buf|inv)\s+(\d+)\s+(\d+)$", raw)
            if m:
                comb_cells.append((idx, raw, m.group(1), [int(m.group(2))], [int(m.group(3))]))
                continue
            m = re.match(r"^\.lut2\s+(0x[0-9a-fA-F]+|\d+)\s+(\d+)\s+(\d+)\s+(\d+)$", raw)
            if m:
                comb_cells.append((idx, raw, "lut2", [int(m.group(2))], [int(m.group(3)), int(m.group(4))]))
                continue
            m = re.match(r"^\.lut3\s+(0x[0-9a-fA-F]+|\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)$", raw)
            if m:
                comb_cells.append((idx, raw, "lut3", [int(m.group(2))], [int(m.group(3)), int(m.group(4)), int(m.group(5))]))
                continue
            m = re.match(r"^\.lut4\s+(0x[0-9a-fA-F]+|\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)$", raw)
            if m:
                comb_cells.append((idx, raw, "lut4", [int(m.group(2))], [int(m.group(3)), int(m.group(4)), int(m.group(5)), int(m.group(6))]))
                continue
            m = re.match(r"^\.mux2\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)$", raw)
            if m:
                comb_cells.append((idx, raw, "mux2", [int(m.group(1))], [int(m.group(2)), int(m.group(3)), int(m.group(4))]))
                continue
            m = re.match(r"^\.alu\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)$", raw)
            if m:
                comb_cells.append((idx, raw, "alu", [int(m.group(2)), int(m.group(3))], [int(m.group(4)), int(m.group(5)), int(m.group(6)), int(m.group(7))]))
                continue
            m = re.match(r"^\.ram16Rd\s+(\d+)\s+#\[([^\]]*)\]\s+#\[([^\]]*)\]$", raw)
            if m:
                comb_cells.append((idx, raw, "ram16Rd", parse_nat_array(m.group(2)), parse_nat_array(m.group(3))))
                continue
            m = re.match(r"^\.mult12\s+#\[([^\]]*)\]\s+#\[([^\]]*)\]\s+#\[([^\]]*)\]$", raw)
            if m:
                comb_cells.append((idx, raw, "mult12", parse_nat_array(m.group(1)), parse_nat_array(m.group(2)) + parse_nat_array(m.group(3))))
                continue
            m = re.match(r"^\.(mult27Rd|multAluRd)\s+(\d+)\s+#\[([^\]]*)\]$", raw)
            if m:
                comb_cells.append((idx, raw, m.group(1), parse_nat_array(m.group(3)), []))
                continue
            raise ValueError(f"Unparsed comb cell: {raw}")

        if in_dff and s.startswith("{"):
            m = re.search(
                r'kind := \.(\w+).*?negEdge := (true|false).*?q := (\d+).*?d := (\d+).*?ce := (\d+).*?ctrl := (\d+)',
                s,
            )
            if not m:
                raise ValueError(f"Unparsed DFF: {s}")
            idx = len(dffs)
            dffs.append({
                "idx": idx,
                "name": wmap["dff_names"][idx],
                "kind": m.group(1),
                "negEdge": m.group(2) == "true",
                "q": int(m.group(3)),
                "d": int(m.group(4)),
                "ce": int(m.group(5)),
                "ctrl": int(m.group(6)),
            })

    # Parse proms, sdpbs, sdpx9bs, ram16s, dsps
    def parse_structs(section_prefix):
        out = []
        in_sec = False
        for line in lines:
            s = line.strip()
            if s.startswith(f"private def {section_prefix}") or s.startswith(f"def {section_prefix}"):
                in_sec = True
                continue
            if in_sec and s == "]":
                in_sec = False
                continue
            if in_sec and s.startswith("{"):
                out.append(s.rstrip(","))
        return out

    prom_raw = parse_structs("serviceProms")
    for idx, s in enumerate(prom_raw):
        dout = parse_nat_array(re.search(r"dout := #\[([^\]]*)\]", s).group(1))
        ad = parse_nat_array(re.search(r"ad := #\[([^\]]*)\]", s).group(1))
        ce = int(re.search(r"ce := (\d+)", s).group(1))
        rst = int(re.search(r"rst := (\d+)", s).group(1))
        bw = int(re.search(r"bitWidth := (\d+)", s).group(1))
        romIdx = int(re.search(r"romIdx := (\d+)", s).group(1))
        proms.append({"idx": idx, "name": wmap["prom_names"][idx], "dout": dout, "ad": ad, "ce": ce, "rst": rst, "bitWidth": bw, "romIdx": romIdx})

    sdpb_raw = parse_structs("serviceSdpbs")
    for idx, s in enumerate(sdpb_raw):
        dout = parse_nat_array(re.search(r"dout := #\[([^\]]*)\]", s).group(1))
        ada = parse_nat_array(re.search(r"ada := #\[([^\]]*)\]", s).group(1))
        adb = parse_nat_array(re.search(r"adb := #\[([^\]]*)\]", s).group(1))
        di = parse_nat_array(re.search(r"di := #\[([^\]]*)\]", s).group(1))
        cea = int(re.search(r"cea := (\d+)", s).group(1))
        ceb = int(re.search(r"ceb := (\d+)", s).group(1))
        rst = int(re.search(r"rst := (\d+)", s).group(1))
        bw = int(re.search(r"bitWidth := (\d+)", s).group(1))
        sdpbs.append({"idx": idx, "name": wmap["sdpb_names"][idx], "dout": dout, "ada": ada, "adb": adb, "di": di, "cea": cea, "ceb": ceb, "rst": rst, "bitWidth": bw})

    sdpx9b_raw = parse_structs("serviceSdpx9bs")
    for idx, s in enumerate(sdpx9b_raw):
        dout = parse_nat_array(re.search(r"dout := #\[([^\]]*)\]", s).group(1))
        ada = parse_nat_array(re.search(r"ada := #\[([^\]]*)\]", s).group(1))
        adb = parse_nat_array(re.search(r"adb := #\[([^\]]*)\]", s).group(1))
        di = parse_nat_array(re.search(r"di := #\[([^\]]*)\]", s).group(1))
        cea = int(re.search(r"cea := (\d+)", s).group(1))
        ceb = int(re.search(r"ceb := (\d+)", s).group(1))
        rst = int(re.search(r"rst := (\d+)", s).group(1))
        sdpx9bs.append({"idx": idx, "name": wmap["sdpx9b_names"][idx], "dout": dout, "ada": ada, "adb": adb, "di": di, "cea": cea, "ceb": ceb, "rst": rst})

    ram16_raw = parse_structs("serviceRam16s")
    ram16s = []
    for idx, s in enumerate(ram16_raw):
        wad = parse_nat_array(re.search(r"wad := #\[([^\]]*)\]", s).group(1))
        di = parse_nat_array(re.search(r"di := #\[([^\]]*)\]", s).group(1))
        wre = int(re.search(r"wre := (\d+)", s).group(1))
        ram16s.append({"idx": idx, "name": wmap["ram16_names"][idx], "wad": wad, "di": di, "wre": wre})

    dsp_raw = parse_structs("serviceDsps")
    dsps = []
    for idx, s in enumerate(dsp_raw):
        a = parse_nat_array(re.search(r"\ba := #\[([^\]]*)\]", s).group(1))
        b = parse_nat_array(re.search(r"\bb := #\[([^\]]*)\]", s).group(1))
        ce = int(re.search(r"ce := (\d+)", s).group(1))
        rst = int(re.search(r"rst := (\d+)", s).group(1))
        wa = int(re.search(r"wa := (\d+)", s).group(1))
        wb = int(re.search(r"wb := (\d+)", s).group(1))
        dsps.append({"idx": idx, "name": wmap["dsp_names"][idx], "a": a, "b": b, "ce": ce, "rst": rst, "wa": wa, "wb": wb})

    # Build reverse maps
    wire_to_comb = {}
    for cell in comb_cells:
        for o in cell[3]:
            wire_to_comb[o] = cell[0]

    wire_source = {0: ("input", "core_clk", 0), 1: ("input", "service_rst_n", 1), 2: ("input", "uart_rx_d", 2)}
    for d in dffs:
        wire_source[d["q"]] = ("dff", d["name"], d["idx"])
    for p in proms:
        for bit, w in enumerate(p["dout"]):
            wire_source[w] = ("prom", p["name"], p["idx"], bit)
    for s in sdpbs:
        for bit, w in enumerate(s["dout"]):
            wire_source[w] = ("sdpb", s["name"], s["idx"], bit)
    for s in sdpx9bs:
        for bit, w in enumerate(s["dout"]):
            wire_source[w] = ("sdpx9b", s["name"], s["idx"], bit)

    id_to_names = {}
    for name, wid in wmap["wire_names"].items():
        id_to_names.setdefault(wid, []).append(name)

    return {
        "wmap": wmap,
        "comb_cells": comb_cells,
        "dffs": dffs,
        "proms": proms,
        "sdpbs": sdpbs,
        "sdpx9bs": sdpx9bs,
        "ram16s": ram16s,
        "dsps": dsps,
        "wire_to_comb": wire_to_comb,
        "wire_source": wire_source,
        "id_to_names": id_to_names,
    }


NON_GATE_KINDS = {"ram16Rd", "mult12", "mult27Rd", "multAluRd"}


def extract_cone(data, root_wires, stop_wires=None):
    stop_wires = set(stop_wires or [])
    wire_to_comb = data["wire_to_comb"]
    comb_cells = data["comb_cells"]

    visited_cells = set()
    leaves = set()
    stack = list(root_wires)
    seen_wires = set()

    while stack:
        w = stack.pop()
        if w in seen_wires:
            continue
        seen_wires.add(w)
        if w in stop_wires:
            leaves.add(w)
            continue
        cidx = wire_to_comb.get(w)
        if cidx is None:
            leaves.add(w)
            continue
        cell = comb_cells[cidx]
        if cell[2] in NON_GATE_KINDS:
            leaves.add(w)
            continue
        if cidx not in visited_cells:
            visited_cells.add(cidx)
            for inp in cell[4]:
                stack.append(inp)

    sorted_indices = sorted(visited_cells)
    cells = [comb_cells[i] for i in sorted_indices]
    return sorted_indices, cells, sorted(leaves)


def emit_lean_cone(name, indices, cells, chunk_size=250):
    lines = []
    lines.append(f"def {name}Indices : Array Nat := #[{', '.join(str(i) for i in indices)}]")
    if len(cells) <= chunk_size:
        lines.append(f"def {name}Cells : Array CombCell := #[")
        for idx, c in enumerate(cells):
            comma = "," if idx + 1 < len(cells) else ""
            lines.append(f"  {c[1]}{comma}")
        lines.append("]")
    else:
        chunks = []
        for start in range(0, len(cells), chunk_size):
            ci = len(chunks)
            cname = f"{name}Cells_c{ci}"
            chunks.append(cname)
            sub = cells[start:start + chunk_size]
            lines.append(f"private def {cname} : Array CombCell := #[")
            for idx, c in enumerate(sub):
                comma = "," if idx + 1 < len(sub) else ""
                lines.append(f"  {c[1]}{comma}")
            lines.append("]")
        lines.append(f"def {name}Cells : Array CombCell := " + " ++ ".join(chunks))
    lines.append(f"theorem {name}Valid : checkConeCells serviceNetlist {name}Indices {name}Cells = true := by")
    lines.append("  native_decide")
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dff-regex", action="append", default=[], help="Select DFFs matching regex; roots = their d/ce/ctrl wires")
    ap.add_argument("--wire-regex", action="append", default=[], help="Select wires matching regex as roots")
    ap.add_argument("--wire-id", action="append", type=int, default=[], help="Explicit root wire IDs")
    ap.add_argument("--stop-wire", action="append", type=int, default=[], help="Stop wire IDs")
    ap.add_argument("--name", default="cone", help="Lean definition prefix")
    ap.add_argument("--emit-lean", action="store_true", help="Print Lean definitions")
    args = ap.parse_args()

    data = parse_service_netlist()
    roots = set(args.wire_id)
    matched_dffs = []
    for pat in args.dff_regex:
        rx = re.compile(pat)
        for d in data["dffs"]:
            if rx.search(d["name"]):
                matched_dffs.append(d)
                roots.update([d["d"], d["ce"], d["ctrl"]])
    for pat in args.wire_regex:
        rx = re.compile(pat)
        for name, wid in data["wmap"]["wire_names"].items():
            if rx.search(name):
                roots.add(wid)

    indices, cells, leaves = extract_cone(data, sorted(roots), args.stop_wire)
    print(f"-- Cone `{args.name}`: {len(cells)} comb cells, {len(leaves)} leaf wires, {len(matched_dffs)} matched DFFs, {len(roots)} root wires")
    for w in leaves:
        src = data["wire_source"].get(w)
        if src is None:
            cidx = data["wire_to_comb"].get(w)
            src = ("comb_stop", data["comb_cells"][cidx][2], cidx) if cidx is not None else ("unknown",)
        print(f"--   leaf wire {w}: {src}")
    if args.emit_lean:
        print()
        print(emit_lean_cone(args.name, indices, cells))


if __name__ == "__main__":
    main()
