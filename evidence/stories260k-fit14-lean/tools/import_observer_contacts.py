#!/usr/bin/env python3
"""Import the 47 monitored observer lanes and control contacts from ACL2's
pinned `sources/event-inputs.lisp` and bind every wire directly to dense
`WireId`s in `Stories260k/Generated/service_wiremap.json`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path
from typing import Any, Dict, List

EVENT_INPUTS_SHA256_PREFIX = ""


def parse_sexp(src: str) -> List[Any]:
    # Strip Lisp line comments
    clean = re.sub(r";[^\n]*", "", src)
    tokens = re.findall(r"'\(|\(|\)|\"[^\"]*\"|[^\s()]+", clean)
    pos = 0

    def parse_one() -> Any:
        nonlocal pos
        t = tokens[pos]
        pos += 1
        if t == "'(":
            out = []
            while tokens[pos] != ")":
                out.append(parse_one())
            pos += 1
            return ["quote", out]
        if t == "(":
            out = []
            while tokens[pos] != ")":
                out.append(parse_one())
            pos += 1
            return out
        if t.startswith('"'):
            return t[1:-1]
        if t.lstrip("-").isdigit():
            return int(t)
        return t

    forms = []
    while pos < len(tokens):
        forms.append(parse_one())
    return forms


def build_pin_map(vg_path: Path, wn: Dict[str, int]) -> Dict[str, Any]:
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import import_netlist as inl

    mods = inl.Parser(inl.tokenize(vg_path.read_text(encoding="utf-8"))).parse_all()
    pin_map: Dict[str, Any] = {}

    def expand_sig_bits(mod: Any, prefix: str, items: List[Any]) -> List[Any]:
        bits: List[Any] = []
        for name, hi, lo in items:
            if name == "CONST":
                bits.extend([("const", int(c)) for c in hi])
            elif name in ("0", "1"):
                bits.append(("const", int(name)))
            elif hi is not None and lo is not None:
                step = -1 if hi >= lo else 1
                for i in range(hi, lo + step, step):
                    w = f"{prefix}/{name}[{i}]"
                    bits.append(("wire", wn[w]) if w in wn else ("raw", w))
            elif hi is not None:
                w = f"{prefix}/{name}[{hi}]"
                bits.append(("wire", wn[w]) if w in wn else ("raw", w))
            else:
                if name in mod.decls and (mod.decls[name].msb != mod.decls[name].lsb or f"{prefix}/{name}[{mod.decls[name].lsb}]" in wn):
                    wd = mod.decls[name]
                    step = -1 if wd.msb >= wd.lsb else 1
                    for i in range(wd.msb, wd.lsb + step, step):
                        w = f"{prefix}/{name}[{i}]"
                        bits.append(("wire", wn[w]) if w in wn else ("raw", w))
                else:
                    w = f"{prefix}/{name}"
                    if w in wn:
                        bits.append(("wire", wn[w]))
                    elif f"{w}[0]" in wn:
                        bits.append(("wire", wn[f"{w}[0]"]))
                    else:
                        bits.append(("raw", w))
        return bits

    def walk(mod_name: str, prefix: str) -> None:
        mod = mods[mod_name]
        for inst in mod.instances:
            ipref = f"{prefix}/{inst.name}"
            if inst.kind in mods:
                walk(inst.kind, ipref)
            else:
                for port, items in inst.pins.items():
                    bits = expand_sig_bits(mod, prefix, items)
                    if len(bits) == 1:
                        pin_map[f"{ipref}/{port}"] = bits[0]
                        pin_map[f"{ipref}/{port}[0]"] = bits[0]
                    else:
                        for k in range(len(bits)):
                            pin_map[f"{ipref}/{port}[{k}]"] = bits[len(bits) - 1 - k]

    walk("stories260k_service", "chip/service")
    return pin_map


def parse_defconsts(path: Path) -> Dict[str, Any]:
    forms = parse_sexp(path.read_text(encoding="utf-8"))
    consts: Dict[str, Any] = {}
    for f in forms:
        if isinstance(f, list) and len(f) >= 3 and f[0] == "defconst":
            val = f[2]
            if isinstance(val, list) and len(val) == 2 and val[0] == "quote":
                val = val[1]
            elif isinstance(val, str) and val.startswith("'"):
                val = val[1:]
            consts[f[1]] = val
    return consts


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--event-inputs", type=Path, required=True)
    ap.add_argument("--issue-contacts", type=Path, default=None)
    ap.add_argument("--polarity-inputs", type=Path, default=None)
    ap.add_argument("--vg", type=Path, default=None)
    ap.add_argument("--wiremap", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()

    raw = args.event_inputs.read_bytes()
    ev_sha = hashlib.sha256(raw).hexdigest()
    consts = parse_defconsts(args.event_inputs)
    wiremap = json.loads(args.wiremap.read_text())
    wn: Dict[str, int] = wiremap["wire_names"]

    pin_map: Dict[str, Any] = {}
    if args.vg is not None:
        pin_map = build_pin_map(args.vg, wn)

    if "*s14-native-event-lanes*" not in consts:
        raise RuntimeError("Missing *s14-native-event-lanes*")

    lanes = consts["*s14-native-event-lanes*"]
    controls = consts["*s14-native-event-control*"]
    dest_indices = consts.get("*s14-event-destination-indices*", [])
    assert len(lanes) == 47, f"Expected 47 lanes, got {len(lanes)}"

    issue_pins = []
    if args.issue_contacts is not None:
        ic = parse_defconsts(args.issue_contacts)
        issue_pins = ic["*s14-physical-issue-pins*"]
    polarity_contacts = []
    if args.polarity_inputs is not None:
        pc = parse_defconsts(args.polarity_inputs)
        polarity_contacts = pc["*s14-multiply-polarity-contacts*"]

    def resolve_pin_expr(e: Any) -> str:
        if isinstance(e, int):
            assert e in (0, 1)
            return f".const {str(bool(e)).lower()}"
        if isinstance(e, str):
            if e == "uart_tx":
                return f".wire {wn['chip/service/uart_tx_d']}"
            if e in wn:
                return f".wire {wn[e]}"
            if e in pin_map:
                kind, val = pin_map[e]
                if kind == "const":
                    return f".const {str(bool(val)).lower()}"
                if kind == "wire":
                    return f".wire {val}"
                raise KeyError(f"Unresolved raw pin {e!r} -> {val!r}")
            alt = e.replace("\\", "").replace(" [", "[").strip()
            if alt in wn:
                return f".wire {wn[alt]}"
            if alt.endswith("[0]") and alt[:-3] in wn:
                return f".wire {wn[alt[:-3]]}"
            raise KeyError(f"Unresolved observer wire/pin {e!r} (alt={alt!r})")
        if isinstance(e, list) and len(e) == 3 and e[0] == "and":
            return f".and ({resolve_pin_expr(e[1])}) ({resolve_pin_expr(e[2])})"
        raise ValueError(f"Unsupported observer bit expr: {e!r}")

    def emit_word(bits: List[Any]) -> str:
        return "#[" + ", ".join(resolve_pin_expr(b) for b in bits) + "]"

    lines = [
        "/-",
        "  AUTO-GENERATED by tools/import_observer_contacts.py",
        f"  Source event-inputs.lisp SHA-256: {ev_sha}",
        f"  Netlist SHA-256: {wiremap['netlist_sha256']}",
        "  Exact wire bindings for all 47 monitored observer lanes and control signals",
        "  in the flattened `stories260k_service` netlist.",
        "-/",
        "",
        "import Stories260k.Netlist",
        "",
        "namespace Stories260k.Generated.ObserverContacts",
        "",
        "open Stories260k Stories260k.Netlist",
        "",
        "inductive ProbeBit where",
        "  | const (v : Bool)",
        "  | wire  (id : WireId)",
        "  | and   (a b : ProbeBit)",
        "  deriving DecidableEq, Repr, BEq, Inhabited",
        "",
        "structure LaneContact where",
        "  bank    : String",
        "  offset  : Nat",
        "  re      : ProbeBit",
        "  we      : ProbeBit",
        "  ra      : Array ProbeBit",
        "  wa      : Array ProbeBit",
        "  rd      : Array ProbeBit",
        "  wd      : Array ProbeBit",
        "  signed  : Bool",
        "  deriving Repr, Inhabited",
        "",
    ]
    lane_names = []
    for idx, lane in enumerate(lanes):
        bank, offset, re_e, we_e, ra_e, wa_e, rd_e, wd_e, signed_flag = lane
        lname = f"lane_{idx}"
        lane_names.append(lname)
        lines.append(
            f"private def {lname} : LaneContact :=\n"
            f"  {{ bank := \"{bank}\", offset := {offset}, re := {resolve_pin_expr(re_e)}, we := {resolve_pin_expr(we_e)},\n"
            f"    ra := {emit_word(ra_e)}, wa := {emit_word(wa_e)},\n"
            f"    rd := {emit_word(rd_e)}, wd := {emit_word(wd_e)},\n"
            f"    signed := {str(signed_flag != 0).lower()} }}\n"
        )
    lines.append("def observerLanes : Array LaneContact := #[\n  " + ", ".join(lane_names) + "\n]\n")

    lines.append("def controlContacts : Array (String × Array ProbeBit) := #[")
    ctrl_strs = []
    for entry in controls:
        cname, bits = entry
        ctrl_strs.append(f"  (\"{cname}\", {emit_word(bits)})")
    lines.append(",\n".join(ctrl_strs))
    lines.append("]\n")
    lines.append("def eventDestIndices : Array Nat := #[" + ", ".join(str(i) for i in dest_indices) + "]\n")

    if issue_pins:
        pin_defs = []
        for idx, (pname, bits) in enumerate(issue_pins):
            dname = f"issuePin_{idx}"
            lines.append(f"private def {dname} : String × Array ProbeBit :=\n  (\"{pname}\", {emit_word(bits)})\n")
            pin_defs.append(dname)
        lines.append("def physicalIssuePins : Array (String × Array ProbeBit) := #[\n  " + ", ".join(pin_defs) + "\n]\n")
    else:
        lines.append("def physicalIssuePins : Array (String × Array ProbeBit) := #[]\n")

    if polarity_contacts:
        lines.append("def multiplyPolarityContacts : Array (String × Array ProbeBit) := #[")
        pstrs = [f"  (\"{pname}\", {emit_word(bits)})" for pname, bits in polarity_contacts]
        lines.append(",\n".join(pstrs))
        lines.append("]\n")
    else:
        lines.append("def multiplyPolarityContacts : Array (String × Array ProbeBit) := #[]\n")

    lines.append("end Stories260k.Generated.ObserverContacts\n")

    args.out.write_text("\n".join(lines), encoding="utf-8")
    print(f"Bound {len(lanes)} lanes, {len(controls)} controls, {len(dest_indices)} dest indices, {len(issue_pins)} issue pin groups, {len(polarity_contacts)} polarity contacts into {args.out}")


if __name__ == "__main__":
    main()
