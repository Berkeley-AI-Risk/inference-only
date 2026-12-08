#!/usr/bin/env python3
"""Generate Stories260k/Proof/ArithCones.lean with verified DFF specs and comb cones
for all 4 arithmetic units directly inside 16,102-wire serviceNetlist:
  1. exponential (board1_fixed_attention_exp_lut_sync: 3 DFFs + 8 pROMs + valid/fault)
  2. root        (board0_exact_isqrt_u45_iterative: 144 DFFs, 359 comb cells)
  3. mul         (DSP 0/1/2 ce/rst + accumulator/product/mac_value: 192 DFFs, 330 comb cells)
  4. divider     (board0_exact_rne_div_signed64_iterative: 330 DFFs, sliced into 5 clean cones)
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
    id2n = data["id_to_names"]

    # Load arg0 wires from ObserverContacts.lean ("formal/acc-D")
    oc = (BASE / "Stories260k/Generated/ObserverContacts.lean").read_text()
    pins = {
        m.group(1): [int(x) for x in re.findall(r"\.wire (\d+)", m.group(2))]
        for m in re.finditer(
            r'private def issuePin_\d+.*?:\s*String × Array ProbeBit :=\s*\("([^"]+)",\s*#\[([^\]]*)\]\)',
            oc,
            re.S,
        )
    }
    arg0_wires = pins["formal/acc-D"]
    assert len(arg0_wires) == 64

    # Core controller Q wires
    ctrl_names = {"busy", "fault", "pc", "age", "pos", "last_q", "ell", "ii", "jj", "kk"}
    ctrl_qs = {
        d["q"]
        for d in dffs
        if d["name"].startswith("chip/service/core/")
        and re.sub(r"_\d+_s\d+$|_s\d+$", "", d["name"].split("/")[-1]) in ctrl_names
    }
    base_stop = {1, 7, 56, 94, 278} | ctrl_qs

    # ------------------------------------------------------------------
    # 1. EXP (3 DFFs + 8 pROMs + invalid_encoding(3805) + exp_ok(2534))
    # ------------------------------------------------------------------
    exp_valid_dff = find_single_dff(dffs, "chip/service/core/exponential/response_valid_q")
    exp_endpt_dff = find_single_dff(dffs, "chip/service/core/exponential/endpoint_select_q")
    exp_range_dff = find_single_dff(dffs, "chip/service/core/exponential/range_fault_o")
    exp_dffs = [exp_valid_dff, exp_endpt_dff, exp_range_dff]
    exp_proms = [p for p in data["proms"] if p["name"].startswith("chip/service/core/exponential/")]
    assert len(exp_proms) == 8
    exp_prom_outs = []
    for p in exp_proms:
        exp_prom_outs.extend(p["dout"])
    exp_idx_wires = [2158, 2162, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172]
    # Stop at service/ctrl + arg0[0..11] + 660 (arg0[12]) + 2159 (arg0[63]) + 2160 (arg0_12==0) + 2161 (arg0[62:13]==0)
    exp_stop = base_stop | set(arg0_wires[:12]) | {660, 2159, 2160, 2161}
    exp_roots = {7996, 7997, 7998, 8015, 8016, 8017, 3805, 2534} | set(exp_idx_wires)
    exp_idxs, exp_cells, exp_leaves = ec.extract_cone(data, sorted(exp_roots), stop_wires=exp_stop)
    exp_seeds = {d["q"] for d in exp_dffs} | set(exp_prom_outs)
    exp_ext = [w for w in exp_leaves if w not in exp_stop and w not in exp_seeds]
    assert not exp_ext, f"Unexpected EXP leaves: {exp_ext}"
    print(f"EXP cone: {len(exp_idxs)} comb cells, 0 extra leaves")

    # ------------------------------------------------------------------
    # 2. ROOT (144 DFFs, 359 comb cells)
    # ------------------------------------------------------------------
    root_busy = find_single_dff(dffs, "chip/service/core/root/busy_q")
    root_iter = find_bus_dffs(dffs, "chip/service/core/root/iteration_q", 5)
    root_rad = find_bus_dffs(dffs, "chip/service/core/root/radicand_shift_q", 46)
    root_rem = find_bus_dffs(dffs, "chip/service/core/root/remainder_q", 45)
    root_root = find_bus_dffs(dffs, "chip/service/core/root/root_q", 23)
    root_valid = find_single_dff(dffs, "chip/service/core/root/response_valid_o")
    root_res = find_bus_dffs(dffs, "chip/service/core/root/response_result_o", 23)
    root_dffs = [root_busy, root_valid] + root_iter + root_rad + root_rem + root_root + root_res
    assert len(root_dffs) == 144

    root_stop = base_stop | set(arg0_wires[:45])
    root_roots = set()
    for d in root_dffs:
        root_roots.update([d["d"], d["ce"], d["ctrl"]])
    root_idxs, root_cells, root_leaves = ec.extract_cone(data, sorted(root_roots), stop_wires=root_stop)
    root_qs = {d["q"] for d in root_dffs}
    root_ext = [w for w in root_leaves if w not in root_stop and w not in root_qs]
    assert not root_ext, f"Unexpected ROOT leaves: {root_ext}"
    print(f"ROOT cone: {len(root_idxs)} comb cells, 0 extra leaves")

    # ------------------------------------------------------------------
    # 3. MUL (192 DFFs + 3 DSP ce/rst, 330 comb cells)
    # ------------------------------------------------------------------
    acc_dffs = find_bus_dffs(dffs, "chip/service/core/accumulator", 64)
    prod_dffs = find_bus_dffs(dffs, "chip/service/core/product", 64)
    mac_dffs = find_bus_dffs(dffs, "chip/service/core/mac_value", 64)
    mul_dffs = acc_dffs + prod_dffs + mac_dffs
    assert len(mul_dffs) == 192

    dsp0_outs = data["comb_cells"][257][3]
    dsp1_outs = data["comb_cells"][258][3]
    dsp2_outs = data["comb_cells"][306][3]
    assert len(dsp0_outs) == 63 and len(dsp1_outs) == 63 and len(dsp2_outs) == 48

    mul_stop = base_stop | set(arg0_wires) | set(dsp0_outs) | set(dsp1_outs) | set(dsp2_outs)
    mul_roots = {1187, 1241, 764, 8041, 5399, 2530}  # DSP ce/rst + select-net/carry-net
    for d in mul_dffs:
        mul_roots.update([d["d"], d["ce"], d["ctrl"]])
    mul_idxs, mul_cells, mul_leaves = ec.extract_cone(data, sorted(mul_roots), stop_wires=mul_stop)
    mul_qs = {d["q"] for d in mul_dffs}
    mul_ext = [w for w in mul_leaves if w not in mul_stop and w not in mul_qs]
    assert not mul_ext, f"Unexpected MUL leaves: {mul_ext}"
    print(f"MUL cone: {len(mul_idxs)} comb cells, 0 extra leaves")

    # ------------------------------------------------------------------
    # 4. DIVIDER (330 DFFs, sliced into 5 clean cones)
    # ------------------------------------------------------------------
    div_busy = find_single_dff(dffs, "chip/service/core/divider/busy_q")
    div_iter = find_bus_dffs(dffs, "chip/service/core/divider/iteration_q", 6)
    div_neg = find_single_dff(dffs, "chip/service/core/divider/negative_q")
    div_dbz = find_single_dff(dffs, "chip/service/core/divider/divide_by_zero_q")
    div_divisor = find_bus_dffs(dffs, "chip/service/core/divider/divisor_q", 64)
    div_dividend = find_bus_dffs(dffs, "chip/service/core/divider/dividend_shift_q", 64)
    div_quot = find_bus_dffs(dffs, "chip/service/core/divider/quotient_q", 63)
    div_rem = find_bus_dffs(dffs, "chip/service/core/divider/remainder_q", 64)
    div_valid = find_single_dff(dffs, "chip/service/core/divider/response_valid_o")
    div_fault = find_single_dff(dffs, "chip/service/core/divider/response_fault_o")
    div_res = find_bus_dffs(dffs, "chip/service/core/divider/response_result_o", 64)
    div_dffs = (
        [div_busy, div_neg, div_dbz, div_valid, div_fault]
        + div_iter + div_divisor + div_dividend + div_quot + div_rem + div_res
    )
    assert len(div_dffs) == 330
    div_qs = {d["q"] for d in div_dffs}

    # Exact arg1[0..46] cut wires from divisor_q[0..46] (bit 31 uses 3 wires: 1769, 1790, 1791)
    arg1_lo47_stop = set()
    arg1_lo47 = []
    for b in range(47):
        d = div_divisor[b]
        ins = data["comb_cells"][data["wire_to_comb"][d["d"]]][4]
        cands = [w for w in ins if w not in (d["q"], 7, 6220)]
        arg1_lo47_stop.update(cands)
        arg1_lo47.append(cands[0] if len(cands) == 1 else 0)
    # a_operand[47..63] Q wires from divisor_q[47..63]
    a_op_hi17 = []
    for b in range(47, 64):
        d = div_divisor[b]
        ins = data["comb_cells"][data["wire_to_comb"][d["d"]]][4]
        cands = [w for w in ins if w not in (7, 1178, 1720)]
        assert len(cands) == 1
        a_op_hi17.append(cands[0])

    # 4a. divCtrlCone: busy, iter, neg, valid, fault (0 extra leaves!)
    div_ctrl_dffs = [div_busy, div_neg, div_valid, div_fault] + div_iter
    div_ctrl_stop = base_stop | {arg0_wires[63]} | div_qs
    div_ctrl_roots = {6220}
    for d in div_ctrl_dffs:
        div_ctrl_roots.update([d["d"], d["ce"], d["ctrl"]])
    dc_idxs, dc_cells, dc_leaves = ec.extract_cone(data, sorted(div_ctrl_roots), stop_wires=div_ctrl_stop)
    assert not [w for w in dc_leaves if w not in div_ctrl_stop], f"divCtrl extra: {[w for w in dc_leaves if w not in div_ctrl_stop]}"
    print(f"DIV ctrl cone: {len(dc_idxs)} comb cells, 0 extra leaves")

    # 4b. divDivisorCone: divisor_q[64] + divide_by_zero_q (stopping at arg1_lo47_stop + a_op_hi17 + 1720)
    div_dv_dffs = [div_dbz] + div_divisor
    div_dv_stop = base_stop | arg1_lo47_stop | set(a_op_hi17) | {1720} | div_qs
    div_dv_roots = set()
    for d in div_dv_dffs:
        div_dv_roots.update([d["d"], d["ce"], d["ctrl"]])
    ddv_idxs, ddv_cells, ddv_leaves = ec.extract_cone(data, sorted(div_dv_roots), stop_wires=div_dv_stop)
    assert not [w for w in ddv_leaves if w not in div_dv_stop], f"divDivisor extra: {[w for w in ddv_leaves if w not in div_dv_stop]}"
    print(f"DIV divisor+dbz cone: {len(ddv_idxs)} comb cells, 0 extra leaves")

    # 4c. divStepCone: quotient_q[63] + remainder_q[64] (0 extra leaves!)
    div_st_dffs = div_quot + div_rem
    div_st_stop = base_stop | div_qs
    div_st_roots = set()
    for d in div_st_dffs:
        div_st_roots.update([d["d"], d["ce"], d["ctrl"]])
    dst_idxs, dst_cells, dst_leaves = ec.extract_cone(data, sorted(div_st_roots), stop_wires=div_st_stop)
    assert not [w for w in dst_leaves if w not in div_st_stop], f"divStep extra: {[w for w in dst_leaves if w not in div_st_stop]}"
    print(f"DIV quot+rem cone: {len(dst_idxs)} comb cells, 0 extra leaves")

    # 4d. divOutCone: response_result_o[64] (0 extra leaves!)
    div_out_stop = base_stop | div_qs
    div_out_roots = set()
    for d in div_res:
        div_out_roots.update([d["d"], d["ce"], d["ctrl"]])
    dout_idxs, dout_cells, dout_leaves = ec.extract_cone(data, sorted(div_out_roots), stop_wires=div_out_stop)
    assert not [w for w in dout_leaves if w not in div_out_stop], f"divOut extra: {[w for w in dout_leaves if w not in div_out_stop]}"
    print(f"DIV result cone: {len(dout_idxs)} comb cells, 0 extra leaves")

    # 4e. divDividendCone: dividend_shift_q[64] stopping at neg_wires (n1417..n1479) + arg0[0..63]
    neg_wires = {}
    for b in range(1, 64):
        d = div_dividend[b]
        ins = data["comb_cells"][data["wire_to_comb"][d["d"]]][4]
        for w in ins:
            if w not in div_qs and w not in arg0_wires and w not in (6220, 6431, 6471):
                neg_wires[b] = w
    div_dd_stop = base_stop | set(arg0_wires) | set(neg_wires.values()) | div_qs | {6471}
    div_dd_roots = set()
    for d in div_dividend:
        div_dd_roots.update([d["d"], d["ce"], d["ctrl"]])
    ddd_idxs, ddd_cells, ddd_leaves = ec.extract_cone(data, sorted(div_dd_roots), stop_wires=div_dd_stop)
    ddd_ext = [w for w in ddd_leaves if w not in div_dd_stop]
    assert not ddd_ext, f"divDividend extra: {ddd_ext}"
    print(f"DIV dividend cone (stopping at neg_wires): {len(ddd_idxs)} comb cells, 0 extra leaves")

    # Emit Stories260k/Proof/ArithCones.lean
    lines = [
        "/-",
        "  AUTO-GENERATED by `tools/gen_arith_cones.py`.",
        "  Verified `DffPinSpec`s and combinational `ConeSpec`s inside `serviceNetlist` for:",
        "    1. `exponential` (`board1_fixed_attention_exp_lut_sync`, 3 DFFs + 8 pROMs)",
        "    2. `root`        (`board0_exact_isqrt_u45_iterative`, 144 DFFs, 359 comb cells)",
        "    3. `mul`         (`accumulator` + `product` + `mac_value` + 3 DSPs, 192 DFFs, 330 comb cells)",
        "    4. `divider`     (`board0_exact_rne_div_signed64_iterative`, 330 DFFs, 5 sliced cones)",
        "-/",
        "",
        "import Stories260k.Proof.ConeEngine",
        "",
        "namespace Stories260k.Proof.ArithCones",
        "",
        "open Stories260k Stories260k.Netlist Stories260k.Generated.Service Stories260k.Proof.ConeEngine",
        "",
        f"abbrev arg0Wires : Array Nat := #[{', '.join(str(w) for w in arg0_wires)}]",
        f"abbrev arg1Lo47Wires : Array Nat := #[{', '.join(str(w) for w in arg1_lo47)}]",
        f"abbrev aOpHi17Wires : Array Nat := #[{', '.join(str(w) for w in a_op_hi17)}]",
        f"abbrev expIdxWires : Array Nat := #[{', '.join(str(w) for w in exp_idx_wires)}]",
        f"abbrev expPromOutWires : Array Nat := #[{', '.join(str(w) for w in exp_prom_outs)}]",
        f"abbrev dsp0OutWires : Array Nat := #[{', '.join(str(w) for w in dsp0_outs)}]",
        f"abbrev dsp1OutWires : Array Nat := #[{', '.join(str(w) for w in dsp1_outs)}]",
        f"abbrev dsp2OutWires : Array Nat := #[{', '.join(str(w) for w in dsp2_outs)}]",
        f"abbrev divNegWires : Array Nat := #[{', '.join(str(neg_wires.get(b, 0)) for b in range(64))}]",
        "",
        f"abbrev exp_valid_dff : Nat := {exp_valid_dff['idx']}",
        f"abbrev exp_endpt_dff : Nat := {exp_endpt_dff['idx']}",
        f"abbrev exp_range_dff : Nat := {exp_range_dff['idx']}",
        "",
        f"abbrev root_busy_dff  : Nat := {root_busy['idx']}",
        f"abbrev root_valid_dff : Nat := {root_valid['idx']}",
        f"abbrev root_iter_dffs : Array Nat := #[{', '.join(str(d['idx']) for d in root_iter)}]",
        f"abbrev root_rad_dffs  : Array Nat := #[{', '.join(str(d['idx']) for d in root_rad)}]",
        f"abbrev root_rem_dffs  : Array Nat := #[{', '.join(str(d['idx']) for d in root_rem)}]",
        f"abbrev root_root_dffs : Array Nat := #[{', '.join(str(d['idx']) for d in root_root)}]",
        f"abbrev root_res_dffs  : Array Nat := #[{', '.join(str(d['idx']) for d in root_res)}]",
        "",
        f"abbrev mul_acc_dffs  : Array Nat := #[{', '.join(str(d['idx']) for d in acc_dffs)}]",
        f"abbrev mul_prod_dffs : Array Nat := #[{', '.join(str(d['idx']) for d in prod_dffs)}]",
        f"abbrev mul_mac_dffs  : Array Nat := #[{', '.join(str(d['idx']) for d in mac_dffs)}]",
        "",
        f"abbrev div_busy_dff     : Nat := {div_busy['idx']}",
        f"abbrev div_neg_dff      : Nat := {div_neg['idx']}",
        f"abbrev div_dbz_dff      : Nat := {div_dbz['idx']}",
        f"abbrev div_valid_dff    : Nat := {div_valid['idx']}",
        f"abbrev div_fault_dff    : Nat := {div_fault['idx']}",
        f"abbrev div_iter_dffs    : Array Nat := #[{', '.join(str(d['idx']) for d in div_iter)}]",
        f"abbrev div_divisor_dffs : Array Nat := #[{', '.join(str(d['idx']) for d in div_divisor)}]",
        f"abbrev div_divid_dffs   : Array Nat := #[{', '.join(str(d['idx']) for d in div_dividend)}]",
        f"abbrev div_quot_dffs    : Array Nat := #[{', '.join(str(d['idx']) for d in div_quot)}]",
        f"abbrev div_rem_dffs     : Array Nat := #[{', '.join(str(d['idx']) for d in div_rem)}]",
        f"abbrev div_res_dffs     : Array Nat := #[{', '.join(str(d['idx']) for d in div_res)}]",
        "",
    ]

    emit_dffs(lines, "expDffs", exp_dffs)
    emit_cone(lines, "expCone", exp_idxs, exp_cells)

    emit_dffs(lines, "rootDffs", root_dffs)
    emit_cone(lines, "rootCone", root_idxs, root_cells)

    emit_dffs(lines, "mulDffs", mul_dffs)
    emit_cone(lines, "mulCone", mul_idxs, mul_cells)

    emit_dffs(lines, "divCtrlDffs", div_ctrl_dffs)
    emit_cone(lines, "divCtrlCone", dc_idxs, dc_cells)

    emit_dffs(lines, "divDivisorDffs", div_dv_dffs)
    emit_cone(lines, "divDivisorCone", ddv_idxs, ddv_cells)

    emit_dffs(lines, "divStepDffs", div_st_dffs)
    emit_cone(lines, "divStepCone", dst_idxs, dst_cells)

    emit_dffs(lines, "divOutDffs", div_res)
    emit_cone(lines, "divOutCone", dout_idxs, dout_cells)

    emit_dffs(lines, "divDividendDffs", div_dividend)
    emit_cone(lines, "divDividendCone", ddd_idxs, ddd_cells)

    lines.append("end Stories260k.Proof.ArithCones")
    out_path = BASE / "Stories260k/Proof/ArithCones.lean"
    out_path.write_text("\n".join(lines) + "\n")
    print(f"Wrote {out_path} ({len(lines)} lines)")


if __name__ == "__main__":
    main()
