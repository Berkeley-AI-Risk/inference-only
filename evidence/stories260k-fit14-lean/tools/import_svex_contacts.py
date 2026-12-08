#!/usr/bin/env python3
"""Generate `Stories260k/Generated/SvexContacts.lean` strictly from public
`Berkeley-AI-Risk/inference-only` (`evidence/stories260k-fit14`) files:
  - `sources/event-inputs.lisp`
  - `sources/issue-contacts.lisp`
  - `sources/polarity-inputs.lisp`
  - `netlist/stories260k.vg`
  - `Stories260k/Generated/service_wiremap.json`

Emits:
  1. Exact ACL2 string-keyed observer tables (`svexObserverLanes`,
     `svexControlContacts`, `svexPhysicalIssuePins`,
     `svexMultiplyPolarityContacts`),
  2. Complete `pre` (3,379) and `post` (1,808) contact-string-to-`ProbeBit`
     tables (`svexPreContacts`, `svexPostContacts`),
  3. Pure-public DFF `svar`-to-bit bindings (`svexDffBindings`, 1,787 entries)
     derived solely from shallowest net names in `stories260k.vg`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any, Dict, List, Set, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
import import_netlist as imp
import import_observer_contacts as ioc


def lean_str(s: str) -> str:
    return '"' + s.replace('\\', '\\\\').replace('"', '\\"') + '"'


def hier_to_svar(path: str, delay: int = 1) -> str:
    assert path.startswith("chip/service/"), path
    rel = path[len("chip/service/"):]
    parts = rel.split("/")
    def q(s: str) -> str:
        return '"' + s.replace('\\', '\\\\') + '"'
    if len(parts) == 1:
        return f"(:VAR {q(parts[0])} . {delay})"
    return "(:VAR (" + " ".join(q(p) for p in parts[:-1]) + " . " + q(parts[-1]) + f") . {delay})"


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--evidence-dir", type=Path, required=True)
    ap.add_argument("--wiremap", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()

    src_dir = args.evidence_dir / "sources"
    vg_path = args.evidence_dir / "netlist" / "stories260k.vg"
    ev_path = src_dir / "event-inputs.lisp"
    ic_path = src_dir / "issue-contacts.lisp"
    pc_path = src_dir / "polarity-inputs.lisp"

    ev_sha = hashlib.sha256(ev_path.read_bytes()).hexdigest()
    ic_sha = hashlib.sha256(ic_path.read_bytes()).hexdigest()
    pc_sha = hashlib.sha256(pc_path.read_bytes()).hexdigest()

    wiremap = json.loads(args.wiremap.read_text(encoding="utf-8"))
    wn: Dict[str, int] = wiremap["wire_names"]
    pin_map = ioc.build_pin_map(vg_path, wn)

    ev = ioc.parse_defconsts(ev_path)
    ic = ioc.parse_defconsts(ic_path)
    pc = ioc.parse_defconsts(pc_path)

    lanes = ev["*s14-native-event-lanes*"]
    controls = ev["*s14-native-event-control*"]
    issue_pins = ic["*s14-physical-issue-pins*"]
    polarity_contacts = pc["*s14-multiply-polarity-contacts*"]
    assert len(lanes) == 47

    def resolve_pb(e: Any) -> str:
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
            raise KeyError(f"Unresolved observer wire/pin {e!r}")
        raise ValueError(f"Unsupported contact atom: {e!r}")

    def emit_svex_pb(e: Any) -> str:
        if isinstance(e, int):
            assert e in (0, 1)
            return f".const {str(bool(e)).lower()}"
        if isinstance(e, str):
            return f".contact {lean_str(e)}"
        if isinstance(e, list) and len(e) == 3 and e[0] == "and":
            return f".and ({emit_svex_pb(e[1])}) ({emit_svex_pb(e[2])})"
        raise ValueError(f"Unsupported observer bit expr: {e!r}")

    def emit_svex_word(bits: List[Any]) -> str:
        return "#[" + ", ".join(emit_svex_pb(b) for b in bits) + "]"

    # Collect all pre and post contact strings referenced by the observer
    pre_strs: Set[str] = set()
    post_strs: Set[str] = set()

    def collect(e: Any, target: Set[str]) -> None:
        if isinstance(e, str):
            target.add(e)
        elif isinstance(e, list) and len(e) == 3 and e[0] == "and":
            collect(e[1], target)
            collect(e[2], target)

    for lane in lanes:
        _, _, re_e, we_e, ra_e, wa_e, rd_e, wd_e, _ = lane
        collect(re_e, pre_strs)
        collect(we_e, pre_strs)
        for x in ra_e + wa_e + wd_e:
            collect(x, pre_strs)
        for x in rd_e:
            collect(x, pre_strs)
            collect(x, post_strs)

    for cname, bits in controls:
        if cname == ":uart":
            for x in bits:
                collect(x, post_strs)
        elif cname in (":busy", ":divider", ":root"):
            for x in bits:
                collect(x, pre_strs)
                collect(x, post_strs)
        else:
            for x in bits:
                collect(x, pre_strs)

    for name, bits in issue_pins:
        for x in bits:
            if "/Q" in name or name.endswith("-Q"):
                collect(x, post_strs)
            else:
                collect(x, pre_strs)

    for _, bits in polarity_contacts:
        for x in bits:
            collect(x, pre_strs)

    pre_sorted = sorted(pre_strs)
    post_sorted = sorted(post_strs)
    assert len(pre_sorted) == 3379, f"Expected 3379 pre contacts, got {len(pre_sorted)}"
    assert len(post_sorted) == 1808, f"Expected 1808 post contacts, got {len(post_sorted)}"

    # Derive pure-public DFF svar bindings directly from stories260k.vg
    mods = imp.Parser(imp.tokenize(vg_path.read_text(encoding="utf-8"))).parse_all()
    flat = imp.flatten_module(mods, "stories260k_service", "chip/service")

    low_idx_map: Dict[str, int] = {}
    def walk_decls(mod_name: str, prefix: str) -> None:
        mod = mods[mod_name]
        for wname, decl in mod.decls.items():
            clean = wname[1:].rstrip(" ") if wname.startswith("\\") else wname
            low_idx_map[f"{prefix}/{clean}"] = min(decl.msb, decl.lsb)
        for inst in mod.instances:
            if inst.kind in mods:
                walk_decls(inst.kind, f"{prefix}/{inst.name}")
    walk_decls("stories260k_service", "chip/service")

    wid_to_names: Dict[int, List[str]] = defaultdict(list)
    for name, wid in flat.wire_names.items():
        wid_to_names[wid].append(name)

    def wire_to_svar_bit(wname: str) -> Tuple[str, int]:
        m = re.match(r"^(.*)\[(\d+)\]$", wname)
        if m:
            base, bit = m.group(1), int(m.group(2))
            if base.endswith(" "):
                base = base[:-1]
            parts = base.split("/")
            if parts[-1].startswith("\\"):
                parts[-1] = parts[-1][1:]
            clean_base = "/".join(parts)
            lo = low_idx_map.get(clean_base, 0)
            return hier_to_svar(clean_base), bit - lo
        parts = wname.split("/")
        if parts[-1].startswith("\\"):
            parts[-1] = parts[-1][1:].rstrip(" ")
        clean_base = "/".join(parts)
        return hier_to_svar(clean_base), 0

    dff_bindings: List[Tuple[str, int]] = []
    for dff in flat.dffs:
        cands = sorted(wid_to_names[dff["q"]], key=lambda w: (w.count("/"), w))
        dff_bindings.append(wire_to_svar_bit(cands[0]))
    assert len(dff_bindings) == 1787

    lines: List[str] = [
        "/-",
        "  AUTO-GENERATED by tools/import_svex_contacts.py (strictly from public files)",
        f"  event-inputs.lisp SHA-256:    {ev_sha}",
        f"  issue-contacts.lisp SHA-256:  {ic_sha}",
        f"  polarity-inputs.lisp SHA-256: {pc_sha}",
        f"  stories260k.vg SHA-256:       {wiremap['netlist_sha256']}",
        "  Exact ACL2 string-keyed observer contacts, 3,379 pre / 1,808 post bindings,",
        "  and 1,787 pure-public DFF svar bindings for `stories260k_service`.",
        "-/",
        "",
        "import Stories260k.Generated.ObserverContacts",
        "",
        "namespace Stories260k.Generated.SvexContacts",
        "",
        "open Stories260k.Generated.ObserverContacts",
        "",
        "inductive SvexProbeBit where",
        "  | const   (v : Bool)",
        "  | contact (name : String)",
        "  | and     (a b : SvexProbeBit)",
        "  deriving DecidableEq, Repr, BEq, Inhabited",
        "",
        "structure SvexLaneContact where",
        "  bank   : String",
        "  offset : Nat",
        "  re     : SvexProbeBit",
        "  we     : SvexProbeBit",
        "  ra     : Array SvexProbeBit",
        "  wa     : Array SvexProbeBit",
        "  rd     : Array SvexProbeBit",
        "  wd     : Array SvexProbeBit",
        "  signed : Bool",
        "  deriving DecidableEq, Repr, BEq, Inhabited",
        "",
    ]

    lane_names = []
    for idx, lane in enumerate(lanes):
        bank, offset, re_e, we_e, ra_e, wa_e, rd_e, wd_e, signed_flag = lane
        lname = f"svexLane_{idx}"
        lane_names.append(lname)
        lines.append(
            f"private def {lname} : SvexLaneContact :=\n"
            f"  {{ bank := {lean_str(bank)}, offset := {offset},\n"
            f"    re := {emit_svex_pb(re_e)}, we := {emit_svex_pb(we_e)},\n"
            f"    ra := {emit_svex_word(ra_e)}, wa := {emit_svex_word(wa_e)},\n"
            f"    rd := {emit_svex_word(rd_e)}, wd := {emit_svex_word(wd_e)},\n"
            f"    signed := {str(signed_flag != 0).lower()} }}\n"
        )
    lines.append("def svexObserverLanes : Array SvexLaneContact := #[\n  " + ", ".join(lane_names) + "\n]\n")

    lines.append("def svexControlContacts : Array (String × Array SvexProbeBit) := #[")
    lines.append(",\n".join(f"  ({lean_str(cname)}, {emit_svex_word(bits)})" for cname, bits in controls))
    lines.append("]\n")

    ip_names = []
    for idx, (name, bits) in enumerate(issue_pins):
        pname = f"svexIssuePin_{idx}"
        ip_names.append(pname)
        lines.append(f"private def {pname} : String × Array SvexProbeBit :=\n  ({lean_str(name)}, {emit_svex_word(bits)})\n")
    lines.append("def svexPhysicalIssuePins : Array (String × Array SvexProbeBit) := #[\n  " + ", ".join(ip_names) + "\n]\n")

    lines.append("def svexMultiplyPolarityContacts : Array (String × Array SvexProbeBit) := #[")
    lines.append(",\n".join(f"  ({lean_str(name)}, {emit_svex_word(bits)})" for name, bits in polarity_contacts))
    lines.append("]\n")

    # Chunk large arrays into 256-entry private defs for fast Lean elaboration!
    def emit_chunked(def_name: str, ty: str, items: List[str], chunk_size: int = 256) -> None:
        chunk_names = []
        for start in range(0, len(items), chunk_size):
            cname = f"{def_name}_chunk_{start // chunk_size}"
            chunk_names.append(cname)
            chunk = items[start:start + chunk_size]
            lines.append(f"private def {cname} : Array ({ty}) := #[")
            lines.append(",\n".join(f"  {x}" for x in chunk))
            lines.append("]\n")
        lines.append(f"def {def_name} : Array ({ty}) :=")
        lines.append("  " + " ++ ".join(chunk_names) + "\n")

    emit_chunked(
        "svexPreContacts",
        "String × ProbeBit",
        [f"({lean_str(c)}, {resolve_pb(c)})" for c in pre_sorted],
    )
    emit_chunked(
        "svexPostContacts",
        "String × ProbeBit",
        [f"({lean_str(c)}, {resolve_pb(c)})" for c in post_sorted],
    )
    emit_chunked(
        "svexDffBindings",
        "String × Nat",
        [f"({lean_str(sv)}, {bit})" for sv, bit in dff_bindings],
    )

    lines.append("end Stories260k.Generated.SvexContacts\n")
    args.out.write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote {args.out}: {len(lanes)} lanes, {len(pre_sorted)} pre, {len(post_sorted)} post, {len(dff_bindings)} DFF bindings")


if __name__ == "__main__":
    main()
