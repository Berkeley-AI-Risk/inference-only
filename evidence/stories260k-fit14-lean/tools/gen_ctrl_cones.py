#!/usr/bin/env python3
"""Generate Stories260k/Proof/CoreControlCones.lean with verified DFF specs and comb cones
for `stories260k_core`'s controller (54 DFFs), bank-select DFFs (6 DFFs), all 47 observer
lane enables & addresses, and all 5 issue strobes directly inside 16,102-wire `serviceNetlist`.
"""

import re
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(BASE / "tools"))
import extract_cone as ec


def fmt_dff_spec(d):
    return (
        f"{{ idx := {d['idx']}, kind := .{d['kind']}, q := {d['q']}, "
        f"d := {d['d']}, ce := {d['ce']}, ctrl := {d['ctrl']} }}"
    )


def find_bus_dffs(dffs, prefix, width):
    out = []
    for b in range(width):
        matches = [d for d in dffs if re.match(rf"^{re.escape(prefix)}_{b}_s\d+$", d["name"])]
        assert len(matches) == 1, f"Expected 1 DFF for {prefix}_{b}, got {matches}"
        out.append(matches[0])
    return out


def find_single_dff(dffs, prefix):
    matches = [d for d in dffs if re.match(rf"^{re.escape(prefix)}_s\d+$", d["name"])]
    assert len(matches) == 1, f"Expected 1 DFF for {prefix}, got {matches}"
    return matches[0]


def emit_cone(lines, name, idxs, cells):
    lines.append(f"def {name}Indices : Array Nat := #[{', '.join(str(i) for i in idxs)}]")
    lines.append(f"def {name}Cells : Array CombCell := #[")
    for c in cells:
        lines.append(f"  {c[1]},")
    lines.append("]")
    lines.append(
        f"theorem {name}Valid : checkConeCells serviceNetlist {name}Indices {name}Cells = true := by native_decide"
    )
    lines.append("")


def emit_dffs(lines, name, dlist):
    lines.append(f"def {name} : Array DffPinSpec := #[")
    for d in dlist:
        lines.append(f"  {fmt_dff_spec(d)},")
    lines.append("]")
    lines.append(
        f"theorem {name}_valid : checkDffSpecs serviceNetlist {name} = true := by native_decide"
    )
    lines.append("")


def main():
    data = ec.parse_service_netlist()
    dffs = data["dffs"]

    # 1. All 54 core controller DFFs
    busy_d = find_single_dff(dffs, "chip/service/core/busy")
    fault_d = find_single_dff(dffs, "chip/service/core/fault")
    pc_d = find_bus_dffs(dffs, "chip/service/core/pc", 8)
    age_d = find_bus_dffs(dffs, "chip/service/core/age", 7)
    pos_d = find_bus_dffs(dffs, "chip/service/core/pos", 7)
    lastq_d = find_bus_dffs(dffs, "chip/service/core/last_q", 7)
    ell_d = find_bus_dffs(dffs, "chip/service/core/ell", 3)
    ii_d = find_bus_dffs(dffs, "chip/service/core/ii", 9)
    jj_d = find_bus_dffs(dffs, "chip/service/core/jj", 8)
    kk_d = find_bus_dffs(dffs, "chip/service/core/kk", 3)
    ctrl_dffs = [busy_d, fault_d] + pc_d + age_d + pos_d + lastq_d + ell_d + ii_d + jj_d + kk_d
    assert len(ctrl_dffs) == 54
    assert all(d["kind"] == "dffre" and d["ctrl"] == 56 for d in ctrl_dffs)

    # 2. 6 bank-select DFFs
    wrom_adareg = [
        next(d for d in dffs if d["name"] == f"chip/service/core/weight_rom_ADAREG_G[{b}]_s")
        for b in range(14, 18)
    ]
    kc_sel = find_single_dff(dffs, "chip/service/core/kc_selected")
    vc_sel = find_single_dff(dffs, "chip/service/core/vc_selected")
    bank_sel_dffs = wrom_adareg + [kc_sel, vc_sel]
    assert len(bank_sel_dffs) == 6

    ctrl_qs = {d["q"] for d in ctrl_dffs}
    svc_dffs = [
        d for d in dffs
        if d["name"].startswith("chip/service/") and not d["name"].startswith("chip/service/core/")
    ]
    svc_qs = {d["q"] for d in svc_dffs}
    arith_fb = {2532, 2533, 2534, 3865, 3866, 3867}  # root_busy, root_valid, exp_ok, div_valid, div_busy, div_fault
    base_stop = {1, 7, 56, 94, 278} | ctrl_qs | svc_qs

    # Cone 1: coreCtrlCone (all 54 ctrl DFFs + done(6) + tape_read(5188))
    ctrl_roots = {6, 5188}
    for d in ctrl_dffs:
        ctrl_roots.update([d["d"], d["ce"], d["ctrl"]])
    ctrl_idxs, ctrl_cells, ctrl_leaves = ec.extract_cone(
        data, sorted(ctrl_roots), stop_wires=base_stop | arith_fb
    )
    ctrl_ext = [w for w in ctrl_leaves if w not in base_stop and w not in arith_fb]
    assert not ctrl_ext, f"Unexpected coreCtrlCone leaves: {ctrl_ext}"
    print(f"coreCtrlCone: {len(ctrl_idxs)} cells, 0 extra leaves")

    # Parse ObserverContacts.lean for all 47 lanes
    oc = (BASE / "Stories260k/Generated/ObserverContacts.lean").read_text()
    en_roots = {6, 5439, 1187, 764, 5188, 544, 545, 548, 1241}
    addr_roots = set()
    wrom_en_roots = {2040, 2044, 2043, 3638, 3639, 1241}
    wrom_ra_roots = set()
    for m in re.finditer(r"private def lane_(\d+) : LaneContact :=\s*\{(.*?)\}", oc, re.S):
        body = m.group(2)
        bank = re.search(r'bank := "([^"]+)"', body).group(1)
        re_w = [int(x) for x in re.findall(r"\.wire (\d+)", re.search(r"re := ([^,]+)", body).group(1))]
        we_w = [int(x) for x in re.findall(r"\.wire (\d+)", re.search(r"we := ([^,]+)", body).group(1))]
        ra_w = [int(x) for x in re.findall(r"\.wire (\d+)", re.search(r"ra := #\[([^\]]*)\]", body).group(1))]
        wa_w = [int(x) for x in re.findall(r"\.wire (\d+)", re.search(r"wa := #\[([^\]]*)\]", body).group(1))]
        if bank == ":weights":
            wrom_en_roots.update(re_w)
            wrom_ra_roots.update(ra_w)
        elif bank != ":exp":
            en_roots.update(re_w)
            if bank != ":tape":
                en_roots.update(we_w)
                addr_roots.update(wa_w)
            if bank != ":tape":
                addr_roots.update(ra_w)

    # Cone 2: coreLaneEnCone (30 lane re+we + strobes + kc/vc sel D/CE)
    en_idxs, en_cells, en_leaves = ec.extract_cone(data, sorted(en_roots), stop_wires=base_stop)
    en_ext = [w for w in en_leaves if w not in base_stop]
    assert not en_ext, f"Unexpected coreLaneEnCone leaves: {en_ext}"
    print(f"coreLaneEnCone: {len(en_idxs)} cells, 0 extra leaves")

    # Cone 3: coreLaneAddrCone (all non-weight/non-exp/non-tape ra & wa)
    ad_idxs, ad_cells, ad_leaves = ec.extract_cone(data, sorted(addr_roots), stop_wires=base_stop)
    ad_ext = [w for w in ad_leaves if w not in base_stop]
    assert not ad_ext, f"Unexpected coreLaneAddrCone leaves: {ad_ext}"
    print(f"coreLaneAddrCone: {len(ad_idxs)} cells, 0 extra leaves")

    # Cone 4: coreWeightAddrCone (16 weight bank re + 14-bit ra + ADAREG_G[14..17] D/CE)
    # Find the .mult12 cell for ii * 172
    mult12_cell = next(c for c in data["comb_cells"] if c[2] == "mult12")
    ii172_outs = mult12_cell[3][:18]  # 18-bit product (bits 0..17)
    tok_op_wires = [2671, 2670, 2668, 2665, 2664, 2662, 2660, 2658, 2655, 2651]
    wrom_stop = base_stop | set(tok_op_wires) | set(ii172_outs)
    wr_idxs, wr_cells, wr_leaves = ec.extract_cone(
        data, sorted(wrom_en_roots | wrom_ra_roots), stop_wires=wrom_stop
    )
    wr_ext = [w for w in wr_leaves if w not in wrom_stop]
    assert not wr_ext, f"Unexpected coreWeightAddrCone leaves: {wr_ext}"
    print(f"coreWeightAddrCone: {len(wr_idxs)} cells, mult12 idx={mult12_cell[0]}, 0 extra leaves")

    # Partition coreWeightAddrCone into pre (tok-independent), tok (10 masking LUTs), post (downstream)
    tok_set = set(tok_op_wires)
    tainted = set(tok_set)
    wr_pre_i, wr_pre_c = [], []
    wr_tok_i, wr_tok_c = [], []
    wr_post_i, wr_post_c = [], []
    for idx, cell in zip(wr_idxs, wr_cells):
        outs, ins = cell[3], cell[4]
        if any(w in tok_set for w in ins):
            wr_tok_i.append(idx); wr_tok_c.append(cell); tainted.update(outs)
        elif any(w in tainted for w in ins):
            wr_post_i.append(idx); wr_post_c.append(cell); tainted.update(outs)
        else:
            wr_pre_i.append(idx); wr_pre_c.append(cell)
    print(f"  partitioned: pre={len(wr_pre_i)}, tok={len(wr_tok_i)}, post={len(wr_post_i)}")

    # Emit Stories260k/Proof/CoreControlCones.lean
    lines = [
        "/-",
        "  AUTO-GENERATED by tools/gen_ctrl_cones.py",
        "  Verified DFF pin specs and combinational cones inside 16,102-wire `serviceNetlist` for:",
        f"    1. `coreCtrlDffs` ({len(ctrl_dffs)} DFFs) & `coreCtrlCone` ({len(ctrl_idxs)} cells)",
        f"    2. `coreBankSelDffs` ({len(bank_sel_dffs)} DFFs)",
        f"    3. `coreLaneEnCone` ({len(en_idxs)} cells: 30 lane enables + strobes + kc/vc sel)",
        f"    4. `coreLaneAddrCone` ({len(ad_idxs)} cells: all non-weight/exp/tape lane addresses)",
        f"    5. `coreWeightAddrCone` ({len(wr_idxs)} cells + 1 `mult12`: 16 weight bank enables + 18-bit address)",
        "-/",
        "",
        "import Stories260k.Generated.ServiceNetlist",
        "import Stories260k.Proof.ConeEngine",
        "",
        "namespace Stories260k.Proof.CoreControlCones",
        "",
        "open Stories260k Stories260k.Netlist Stories260k.Generated.Service Stories260k.Proof.ConeEngine",
        "",
        "/-! ## 1. Core Controller DFFs (54 `dffre`s, `ctrl = 56`) -/",
        "",
        f"abbrev ctrl_pos_dffs   : Array Nat := #[{', '.join(str(d['idx']) for d in pos_d)}]",
        f"abbrev ctrl_lastq_dffs : Array Nat := #[{', '.join(str(d['idx']) for d in lastq_d)}]",
        f"abbrev ctrl_ell_dffs   : Array Nat := #[{', '.join(str(d['idx']) for d in ell_d)}]",
        f"abbrev ctrl_ii_dffs    : Array Nat := #[{', '.join(str(d['idx']) for d in ii_d)}]",
        f"abbrev ctrl_jj_dffs    : Array Nat := #[{', '.join(str(d['idx']) for d in jj_d)}]",
        f"abbrev ctrl_kk_dffs    : Array Nat := #[{', '.join(str(d['idx']) for d in kk_d)}]",
        "",
        f"abbrev wrom_adareg_dffs : Array Nat := #[{', '.join(str(d['idx']) for d in wrom_adareg)}]",
        f"abbrev kc_selected_dff  : Nat := {kc_sel['idx']}",
        f"abbrev vc_selected_dff  : Nat := {vc_sel['idx']}",
        "",
        f"abbrev tokenOperandWires : Array Nat := #[{', '.join(str(w) for w in tok_op_wires)}]",
        f"abbrev ii172Wires        : Array Nat := #[{', '.join(str(w) for w in ii172_outs)}]",
        f"abbrev wromRaWires       : Array Nat := #[5935, 5937, 5939, 5941, 5943, 5945, 5947, 5949, 5951, 5953, 5955, 5957, 5959, 5961]",
        f"abbrev wromBankEnWires   : Array Nat := #[2042, 2046, 2047, 2048, 2049, 2051, 2052, 2053, 2054, 2056, 2057, 2058, 2059, 2061, 2062, 2063]",
        "",
    ]
    emit_dffs(lines, "coreCtrlDffs", ctrl_dffs)
    emit_dffs(lines, "coreBankSelDffs", bank_sel_dffs)

    # Also emit the single mult12 cell + its VCC wire 5637 + GND wire 1241
    vcc5637 = next(c for c in data["comb_cells"] if 5637 in c[3])
    gnd1241 = next(c for c in data["comb_cells"] if 1241 in c[3])
    emit_cone(lines, "ii172MultCone", [gnd1241[0], vcc5637[0], mult12_cell[0]], [gnd1241, vcc5637, mult12_cell])
    emit_cone(lines, "coreCtrlCone", ctrl_idxs, ctrl_cells)
    emit_cone(lines, "coreLaneEnCone", en_idxs, en_cells)
    emit_cone(lines, "coreLaneAddrCone", ad_idxs, ad_cells)
    emit_cone(lines, "coreWeightAddrCone", wr_idxs, wr_cells)
    emit_cone(lines, "coreWeightPreCone", wr_pre_i, wr_pre_c)
    emit_cone(lines, "coreWeightTokCone", wr_tok_i, wr_tok_c)
    emit_cone(lines, "coreWeightPostCone", wr_post_i, wr_post_c)

    lines.append("end Stories260k.Proof.CoreControlCones")
    out_path = BASE / "Stories260k/Proof/CoreControlCones.lean"
    out_path.write_text("\n".join(lines) + "\n")
    print(f"Wrote {out_path} ({len(lines)} lines)")


if __name__ == "__main__":
    main()
