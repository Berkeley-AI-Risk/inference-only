#!/usr/bin/env python3
"""Generate Stories260k/Proof/CoreDatapathCones.lean with verified DFF specs, wire tables,
and modular combinational cones for the entire `stories260k_core` datapath directly inside
16,102-wire `serviceNetlist`.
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


def find_fetch_dffs(dffs, prefix, width):
    out = []
    for b in range(width):
        target = f"{prefix}[{b}].fetch_reg"
        matches = [d for d in dffs if d["name"] == target]
        assert len(matches) == 1, f"Expected 1 fetch DFF for {target}, got {matches}"
        out.append(matches[0])
    return out


def emit_dffs(lines, name, dlist):
    lines.append(f"def {name} : Array DffPinSpec := #[")
    for d in dlist:
        lines.append(f"  {fmt_dff_spec(d)},")
    lines.append("]")
    lines.append(
        f"theorem {name}_valid : checkDffSpecs serviceNetlist {name} = true := by native_decide"
    )
    lines.append("")


def emit_wires(lines, name, ws):
    lines.append(f"def {name} : Array Nat := #[{', '.join(str(w) for w in ws)}]")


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


def main():
    data = ec.parse_service_netlist()
    dffs = data["dffs"]
    comb = data["comb_cells"]

    # Parse ObserverContacts.lean for canonical lane rd/wd wires
    oc = (BASE / "Stories260k/Generated/ObserverContacts.lean").read_text()
    lane_rd = {}
    lane_wd = {}
    for m in re.finditer(r"private def lane_(\d+) : LaneContact :=\s*\{(.*?)\}", oc, re.S):
        idx = int(m.group(1))
        body = m.group(2)
        rd = [int(x) for x in re.findall(r"\.wire (\d+)", re.search(r"rd := #\[([^\]]*)\]", body).group(1))]
        wd = [int(x) for x in re.findall(r"\.wire (\d+)", re.search(r"wd := #\[([^\]]*)\]", body).group(1))]
        lane_rd[idx] = rd
        lane_wd[idx] = wd

    # Core scalar _q and _operand_bit DFFs
    scalar_specs = [
        ("token", 10, 0),
        ("ss", 48, 1),
        ("den", 48, 2),
        ("a", 64, 3),
        ("b", 64, 4),
        ("c", 64, 5),
        ("e", 32, 6),
        ("best", 48, 7),
        ("winner", 10, 8),
    ]
    scalar_q_dffs = {}
    scalar_op_dffs = {}
    for name, width, lidx in scalar_specs:
        qd = find_bus_dffs(dffs, f"chip/service/core/{name}_q", width)
        od = find_fetch_dffs(dffs, f"chip/service/core/{name}_operand_bit", width)
        assert [d["q"] for d in od] == lane_rd[lidx], f"Mismatch rd for {name}"
        assert [d["d"] for d in od] == [d["q"] for d in qd], f"Mismatch fetch_reg.d -> _q.q for {name}"
        assert [d["d"] for d in qd] == lane_wd[lidx], f"Mismatch _q.d -> result for {name}"
        scalar_q_dffs[name] = qd
        scalar_op_dffs[name] = od

    simple_val_dffs = find_bus_dffs(dffs, "chip/service/core/simple_value", 64)
    max_q_dffs = find_bus_dffs(dffs, "chip/service/core/max_q", 48)
    sum_q_dffs = find_bus_dffs(dffs, "chip/service/core/sum_q", 40)
    assert [d["q"] for d in max_q_dffs] == lane_rd[17]
    assert [d["q"] for d in sum_q_dffs] == lane_rd[18]

    # Key wire buses
    result_wires = lane_wd[3]  # 64-bit result[63:0]
    assert len(result_wires) == 64
    simple_d_wires = [d["d"] for d in simple_val_dffs]
    simple_q_wires = [d["q"] for d in simple_val_dffs]

    def parse_issue_pin(name):
        m = re.search(rf'\("{re.escape(name)}", #\[([^\]]*)\]\)', oc)
        assert m, f"Missing issue pin {name}"
        return [int(x) for x in re.findall(r"\.wire (\d+)", m.group(1))]

    arg0_wires = parse_issue_pin("native-arg0")
    arg1_wires = parse_issue_pin("native-arg1")
    assert len(arg0_wires) == 64 and len(arg1_wires) == 64

    wq_map = {}
    for wid, nms in data["id_to_names"].items():
        for nm in nms:
            mm = re.match(r"^chip/service/core/weight_q\[(\d+)\]$", nm)
            if mm:
                wq_map[int(mm.group(1))] = wid
    weight_q_wires = [wq_map[i] for i in range(10)]

    w10_b_wires = [763, 761, 759, 757, 755, 753, 751, 749, 747, 745, 743, 741, 739, 737, 735, 733]
    mul_a_lo_wires = [694, 691, 688, 685, 682, 679, 676, 673, 670, 667, 664, 661, 658, 655, 652, 649, 646, 643, 640, 637, 634, 631, 628, 625, 622, 619]
    mul_a_hi_wires = [616, 613, 610, 607, 604, 601, 598, 595, 592, 589, 586, 583, 580, 577, 574, 571, 568, 565, 562, 559, 555]
    mul_b_wires = [762, 760, 758, 756, 754, 752, 750, 748, 746, 744, 742, 740, 738, 736, 734, 732, 730, 728, 726, 724, 722, 720, 718, 716, 714, 712, 710, 708, 706, 704, 702, 700, 697]
    exp_val_wires = lane_rd[44]
    div_dividend_d = parse_issue_pin("divider/dividend_shift_q/D")
    div_divisor_d = parse_issue_pin("divider/divisor_q/D")
    root_rad_d = parse_issue_pin("root/radicand_shift_q/D")
    assert len(div_dividend_d) == 64 and len(div_divisor_d) == 64 and len(root_rad_d) == 46

    # Extract ADD and SUB 64-bit ALU outputs inside simple_d
    stop0 = set(arg0_wires + arg1_wires + w10_b_wires + weight_q_wires + exp_val_wires)
    sd_raw_idxs, _, _ = ec.extract_cone(data, simple_d_wires, stop_wires=stop0)
    add_alu_idxs = []
    sub_alu_idxs = []
    add_sum_wires = []
    sub_diff_wires = []
    add_cout_wires = []
    sub_cout_wires = []
    for ci in sd_raw_idxs:
        idx, raw, kind, outs, ins = comb[ci]
        if kind == "alu":
            if raw.startswith(".alu 0 "):
                add_alu_idxs.append(ci)
                add_sum_wires.append(outs[0])
                add_cout_wires.append(outs[1])
            elif raw.startswith(".alu 1 "):
                sub_alu_idxs.append(ci)
                sub_diff_wires.append(outs[0])
                sub_cout_wires.append(outs[1])
    assert len(add_alu_idxs) == 64 and len(sub_alu_idxs) == 64
    # Verify add_alu_idxs[k] takes arg0[k], arg1[k] in exact bit order!
    for k in range(64):
        _, _, _, _, ins_a = comb[add_alu_idxs[k]]
        _, _, _, _, ins_s = comb[sub_alu_idxs[k]]
        assert ins_a[0] == arg0_wires[k] and ins_a[1] == arg1_wires[k], f"ADD bit {k} mismatch"
        assert ins_s[0] == arg0_wires[k] and ins_s[1] == arg1_wires[k], f"SUB bit {k} mismatch"
    simple_addsub_idxs, simple_addsub_cells, _ = ec.extract_cone(
        data, add_sum_wires + sub_diff_wires + [add_cout_wires[-1], sub_cout_wires[-1]],
        stop_wires=set(arg0_wires + arg1_wires)
    )
    print(f"simpleAddSubCone: {len(simple_addsub_idxs)} cells")

    alu_stop = set(add_sum_wires + sub_diff_wires + add_cout_wires + sub_cout_wires)
    stop1 = stop0 | alu_stop

    # Extract all datapath combinational cones
    cones = []
    def add_cone(name, targets, sw=None):
        idxs, cells, leaves = ec.extract_cone(data, targets, stop_wires=sw or set())
        print(f"  {name}: {len(idxs)} cells, {len(leaves)} leaves")
        cones.append((name, idxs, cells))

    add_cone("resultLoCone", result_wires[:32])
    add_cone("resultHiCone", result_wires[32:])
    add_cone("weightMuxCone", weight_q_wires)
    add_cone("arg0Chunk0Cone", arg0_wires[0:16])
    add_cone("arg0Chunk1Cone", arg0_wires[16:32])
    add_cone("arg0Chunk2Cone", arg0_wires[32:48])
    add_cone("arg0Chunk3Cone", arg0_wires[48:64])
    add_cone("arg1Chunk0Cone", arg1_wires[0:16], set(weight_q_wires))
    add_cone("arg1Chunk1Cone", arg1_wires[16:32], set(weight_q_wires))
    add_cone("arg1Chunk2Cone", arg1_wires[32:48], set(weight_q_wires))
    add_cone("arg1Chunk3Cone", arg1_wires[48:64], set(weight_q_wires))
    add_cone("w10BCone", w10_b_wires)
    add_cone("mulALoCone", mul_a_lo_wires, set(arg0_wires + arg1_wires))
    add_cone("mulAHiCone", mul_a_hi_wires, set(arg0_wires + arg1_wires))
    add_cone("mulBCone", mul_b_wires, set(arg0_wires + arg1_wires + w10_b_wires))
    add_cone("expClampCone", [2160, 2161], set(arg0_wires))
    add_cone("rootLoadCone", root_rad_d, set(arg0_wires + [7, 7879]))
    add_cone("divDivisLoadCone", div_divisor_d + [6597], set(arg1_wires + weight_q_wires + [6220, 6431, 7334, 7]))
    add_cone("divDividLoadCone", div_dividend_d + [7336], set(arg0_wires + [6220, 6431, 7334, 7]))
    cones.append(("simpleAddSubCone", simple_addsub_idxs, simple_addsub_cells))
    add_cone("simpleDChunk0Cone", simple_d_wires[0:16], stop1)
    add_cone("simpleDChunk1Cone", simple_d_wires[16:32], stop1)
    add_cone("simpleDChunk2Cone", simple_d_wires[32:48], stop1)
    add_cone("simpleDChunk3Cone", simple_d_wires[48:64], stop1)

    # Also find comb cell indices for ram16Rd 0..21 and constant gnd/vcc wires (1241, 5637, 7387, 7906)
    ram16_rd_idxs = [None] * 22
    const_cells = {}
    for ci, raw, kind, outs, ins in comb:
        if kind == "ram16Rd":
            ridx = int(raw.split()[1])
            ram16_rd_idxs[ridx] = ci
        if kind in ("gnd", "vcc") and outs[0] in (1241, 5637, 7387, 7906):
            const_cells[outs[0]] = (ci, kind)
    assert all(x is not None for x in ram16_rd_idxs)
    assert len(const_cells) == 4, f"Missing const cells: {const_cells}"
    print("const_cells:", const_cells)
    print("ram16_rd_idxs:", ram16_rd_idxs)

    # Emit Lean file
    lines = [
        "/-",
        "  AUTO-GENERATED by tools/gen_datapath_cones.py",
        "  Verified DFF specs (928 core datapath DFFs), canonical wire tables, and modular",
        "  combinational cones for `stories260k_core` datapath inside 16,102-wire `serviceNetlist`.",
        "-/",
        "",
        "import Stories260k.Proof.ConeEngine",
        "",
        "namespace Stories260k.Proof.CoreDatapathCones",
        "",
        "open Stories260k.Netlist Stories260k.Generated.Service Stories260k.Proof.ConeEngine",
        "",
        "/-! ## 1. Verified Core Datapath DFF Pin Specs (928 DFFs) -/",
        "",
    ]
    for name, _, _ in scalar_specs:
        emit_dffs(lines, f"{name}QDffs", scalar_q_dffs[name])
        emit_dffs(lines, f"{name}OpDffs", scalar_op_dffs[name])
    emit_dffs(lines, "simpleValDffs", simple_val_dffs)
    emit_dffs(lines, "maxQDffs", max_q_dffs)
    emit_dffs(lines, "sumQDffs", sum_q_dffs)

    lines += ["/-! ## 2. Canonical Datapath Wire Tables -/", ""]
    emit_wires(lines, "resultWires", result_wires)
    emit_wires(lines, "dpArg0Wires", arg0_wires)
    emit_wires(lines, "dpArg1Wires", arg1_wires)
    emit_wires(lines, "weightQWires", weight_q_wires)
    emit_wires(lines, "dpW10BWires", w10_b_wires)
    emit_wires(lines, "dpMulALoWires", mul_a_lo_wires)
    emit_wires(lines, "dpMulAHiWires", mul_a_hi_wires)
    emit_wires(lines, "dpMulBWires", mul_b_wires)
    emit_wires(lines, "simpleDWires", simple_d_wires)
    emit_wires(lines, "simpleQWires", simple_q_wires)
    emit_wires(lines, "addSumWires", add_sum_wires)
    emit_wires(lines, "subDiffWires", sub_diff_wires)
    lines.append(f"def addCoutWire : Nat := {add_cout_wires[-1]}")
    lines.append(f"def subCoutWire : Nat := {sub_cout_wires[-1]}")
    emit_wires(lines, "dpExpOutWires", exp_val_wires)
    emit_wires(lines, "dpDivDividendDWires", div_dividend_d)
    emit_wires(lines, "dpDivDivisorDWires", div_divisor_d)
    emit_wires(lines, "dpRootRadDWires", root_rad_d)
    emit_wires(lines, "dpWinnerOutWires", [33, 30, 27, 24, 21, 18, 15, 12, 9])
    emit_wires(lines, "ctrlPcWires", [dffs[i]["q"] for i in [1237, 1236, 1235, 1234, 1233, 1232, 1231, 1230]])
    emit_wires(lines, "ctrlAgeWires", [dffs[i]["q"] for i in [1287, 1243, 1242, 1241, 1240, 1239, 1238]])
    emit_wires(lines, "ctrlIiWires", [dffs[i]["q"] for i in [1269, 1268, 1267, 1266, 1265, 1264, 1263, 1262, 1261]])
    emit_wires(lines, "wromAdaregWires", [dffs[i]["q"] for i in [1281, 1282, 1283, 1284]])
    emit_wires(lines, "macValWires", [dffs[i]["q"] for i in range(1227, 1163, -1)])
    emit_wires(lines, "divQuotWires", [dffs[i]["q"] for i in range(1568, 1504, -1)])
    emit_wires(lines, "rootResWires", [dffs[i]["q"] for i in range(1735, 1712, -1)])
    emit_wires(lines, "rootRadQWires", [dffs[i]["q"] for i in list(range(1666, 1621, -1)) + [1738]])
    emit_wires(lines, "divDivisorQWires", [dffs[i]["q"] for i in list(range(1617, 1586, -1)) + [1312] + list(range(1586, 1571, -1)) + list(range(1311, 1294, -1))])
    emit_wires(lines, "divDividendQWires", [dffs[i]["q"] for i in range(1376, 1312, -1)])

    # Lane rd wire tables for all non-weight/exp lanes + weight banks 0..15
    lane_names = {
        0: "tokenRdWires", 1: "ssRdWires", 2: "denRdWires", 3: "aRdWires",
        4: "bRdWires", 5: "cRdWires", 6: "eRdWires", 7: "bestRdWires", 8: "winnerRdWires",
        9: "xRdWires", 10: "nRdWires", 11: "qRdWires", 12: "kRdWires", 13: "vRdWires",
        14: "outRdWires", 15: "scoreRdWires", 16: "probRdWires", 17: "maxRdWires",
        18: "sumRdWires", 19: "attRdWires", 20: "gateRdWires", 21: "upRdWires",
        22: "logitRdWires", 23: "kc0RdWires", 24: "kc1RdWires", 25: "vc0RdWires",
        26: "vc1RdWires", 43: "rotaryRdWires", 46: "tapeRdWires",
    }
    for lidx, nm in sorted(lane_names.items()):
        emit_wires(lines, nm, lane_rd[lidx])
    for bank in range(16):
        emit_wires(lines, f"weightBank{bank}RdWires", lane_rd[27 + bank])

    lines.append("")
    lines.append(f"def maxRam16RdIndices : Array Nat := #[{', '.join(str(x) for x in ram16_rd_idxs[:12])}]")
    lines.append(f"def sumRam16RdIndices : Array Nat := #[{', '.join(str(x) for x in ram16_rd_idxs[12:])}]")
    for wid, (ci, kind) in sorted(const_cells.items()):
        lines.append(f"def constCellIdx_{wid} : Nat := {ci}")
        lines.append(f"theorem constCell_{wid}_valid : checkConeCells serviceNetlist #[{ci}] #[.{kind} {wid}] = true := by native_decide")
    lines.append("")

    lines += ["/-! ## 3. Verified Modular Datapath Combinational Cones -/", ""]
    for name, idxs, cells in cones:
        emit_cone(lines, name, idxs, cells)

    lines.append("end Stories260k.Proof.CoreDatapathCones")
    out_path = BASE / "Stories260k/Proof/CoreDatapathCones.lean"
    out_path.write_text("\n".join(lines) + "\n")
    print(f"Wrote {out_path} ({len(lines)} lines)")


if __name__ == "__main__":
    main()
