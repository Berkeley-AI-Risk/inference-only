#!/usr/bin/env python3
"""ports_from_tree.py TREE_JSON OUT_JSON: write card_rank's ports, in declaration order, as a Yosys-style core.json
({"modules": {"card_rank": {"ports": {name: {"direction", "bits"}}}}}) from `verilator --json-only` output, so that
the die-bench generator gen_bench.py (not in this folder) can generate die_bench.sv at a non-default card shape.
Only the names, directions and widths are meaningful; bits are numbered placeholders."""
import json, sys, re
t = json.load(open(sys.argv[1]))
idx = {}
def walk(n):
    if isinstance(n, dict):
        a = n.get("addr")
        if a: idx.setdefault(a, n)
        for v in n.values(): walk(v)
    elif isinstance(n, list):
        for v in n: walk(v)
walk(t)
def rng(s):
    a, b = map(int, re.fullmatch(r"\[?(-?\d+):(-?\d+)\]?", s).groups()); return abs(a - b) + 1
def width(a):
    d = idx[a]; ty = d["type"]
    if ty == "BASICDTYPE":
        r = d.get("range") or d.get("declRange")
        return rng(r) if r else 1
    if ty in ("PACKARRAYDTYPE", "UNPACKARRAYDTYPE"):
        return rng(d["declRange"]) * width(d["refDTypep"])
    if ty == "REFDTYPE": return width(d["refDTypep"])
    raise SystemExit(f"unhandled dtype {ty} at {a}")
top = next(m for m in t["modulesp"] if m["name"] == "card_rank")
ports, n = {}, 2
for s in top["stmtsp"]:
    if s.get("type") == "VAR" and s.get("isPrimaryIO"):
        w = width(s["dtypep"]); ports[s["name"]] = {"direction": s["direction"].lower(), "bits": list(range(n, n + w))}; n += w
json.dump({"modules": {"card_rank": {"ports": ports}}}, open(sys.argv[2], "w"), indent=0)
print(" ".join(f'{k}:{v["direction"][0]}{len(v["bits"])}' for k, v in ports.items()))
