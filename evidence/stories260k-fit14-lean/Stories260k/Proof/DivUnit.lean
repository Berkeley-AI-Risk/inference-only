/-
  Gate-level equivalence & 64-cycle exact RNE-division proof for `chip/service/core/divider`
  (`board0_exact_rne_div_signed64_iterative`, 330 DFFs across 5 sliced cones) directly inside
  the full flattened 16,102-wire `serviceNetlist`.

  Proves:
  1. `div_reset_establishes`: asserted reset clears all 330 DFFs from any 4-state powerup.
  2. `div_step_equiv`: single-cycle 3-state gate-level equivalence directly on 16,102-wire
     `serviceNetlist`, proving all 330 DFFs + `load_en`/`CE`/`CLEAR` pins match `divStep`.
  3. `div_64_cycles_exact`: pure-Lean 64-step restoring-division + RNE-rounding invariant
     proving for all `num : BitVec 64` (`|num.toInt| < 2^63`) and `den : BitVec 64`
     (`0 < den.toNat < 2^63`), after 64 busy cycles `busy = false, valid = true, fault = false`
     and `res.toInt = Spec.tpRound num.toInt (Int.ofNat den.toNat)`.
-/

import Std.Tactic.BVDecide
import Stories260k.Proof.ConeEngine
import Stories260k.Proof.ArithCones
import Stories260k.Proof.ArithCommon
import Stories260k.Spec.Program

namespace Stories260k.Proof.DivUnit

open Stories260k Stories260k.Netlist Stories260k.Spec
open Stories260k.Generated.Service Stories260k.Proof.ConeEngine
open Stories260k.Proof.ArithCones Stories260k.Proof.ArithCommon

/-! ## 1. Hardware State & Exact 1-Cycle RTL Model -/

structure DivRegs where
  busy  : Bool
  neg   : Bool
  dbz   : Bool
  valid : Bool
  fault : Bool
  iter  : BitVec 6
  divis : BitVec 64
  divid : BitVec 64
  quot  : BitVec 63
  rem   : BitVec 64
  res   : BitVec 64
  deriving DecidableEq, Repr

def divReset : DivRegs :=
  { busy := false, neg := false, dbz := false, valid := false, fault := false,
    iter := 0#6, divis := 0#64, divid := 0#64, quot := 0#63, rem := 0#64, res := 0#64 }

def DivHwState (st : CircuitState) (d : DivRegs) : Prop :=
  st.dffs.getD div_busy_dff .x = Bit4.ofBool d.busy ∧
  st.dffs.getD div_neg_dff .x = Bit4.ofBool d.neg ∧
  st.dffs.getD div_dbz_dff .x = Bit4.ofBool d.dbz ∧
  st.dffs.getD div_valid_dff .x = Bit4.ofBool d.valid ∧
  st.dffs.getD div_fault_dff .x = Bit4.ofBool d.fault ∧
  dffBitsEq st div_iter_dffs d.iter ∧
  dffBitsEq st div_divisor_dffs d.divis ∧
  dffBitsEq st div_divid_dffs d.divid ∧
  dffBitsEq st div_quot_dffs d.quot ∧
  dffBitsEq st div_rem_dffs d.rem ∧
  dffBitsEq st div_res_dffs d.res

/-- Exact 1-cycle RTL transition of `board0_exact_rne_div_signed64_iterative` when `rstN = true`. -/
abbrev divStep (permit : Bool) (c : CoreStatus) (arg0 arg1 : BitVec 64) (d : DivRegs) : DivRegs :=
  let live := c.busy && permit && !c.fault
  let isDiv := isDivPc c.pc
  let reqValid := live && (c.age == 2#7) && isDiv
  let reqReady := permit && !d.busy && !d.valid
  let reqFire := reqValid && reqReady
  let respReady := live && (c.age == 127#7) && isDiv
  let respRetire := d.valid && respReady
  let shiftedRem : BitVec 65 := d.rem ++ BitVec.ofBool (d.divid.getLsbD 63)
  let divis65 : BitVec 65 := 0#1 ++ d.divis
  let ge : Bool := decide (divis65 ≤ shiftedRem)
  let reducedRem : BitVec 65 := if ge then shiftedRem - divis65 else shiftedRem
  let shiftedQuot : BitVec 64 := d.quot ++ BitVec.ofBool ge
  let twiceRem : BitVec 65 := reducedRem.extractLsb' 0 64 ++ 0#1
  let roundUp : Bool := decide (divis65 < twiceRem) || ((twiceRem == divis65) && shiftedQuot.getLsbD 0)
  let roundedMag : BitVec 64 := shiftedQuot + (if roundUp then 1#64 else 0#64)
  let finalRes : BitVec 64 := if d.dbz then 0#64 else if d.neg then -roundedMag else roundedMag
  let lastIter := d.iter == 63#6
  { busy := if !permit then false else if reqFire then true else if d.busy then !lastIter else d.busy
    neg := if !permit then false else if reqFire then arg0.getLsbD 63 else d.neg
    dbz := if !permit then false else if reqFire then arg1 == 0#64 else d.dbz
    valid :=
      if !permit then false
      else if reqFire then (if respRetire then false else d.valid)
      else if d.busy && lastIter then true
      else if respRetire then false
      else d.valid
    fault :=
      if !permit then false
      else if reqFire then false
      else if d.busy && lastIter then d.dbz
      else if respRetire then false
      else d.fault
    iter :=
      if !permit then 0#6
      else if reqFire then 0#6
      else if d.busy && !lastIter then d.iter + 1#6
      else d.iter
    divis := if !permit then 0#64 else if reqFire then arg1 else d.divis
    divid :=
      if !permit then 0#64
      else if reqFire then (if arg0.getLsbD 63 then -arg0 else arg0)
      else if d.busy then d.divid.extractLsb' 0 63 ++ 0#1
      else d.divid
    quot :=
      if !permit then 0#63
      else if reqFire then 0#63
      else if d.busy then shiftedQuot.truncate 63
      else d.quot
    rem :=
      if !permit then 0#64
      else if reqFire then 0#64
      else if d.busy then reducedRem.truncate 64
      else d.rem
    res :=
      if !permit then 0#64
      else if reqFire then 0#64
      else if d.busy && lastIter then finalRes
      else if respRetire then 0#64
      else d.res }

/-! ## 2. Reset Establishes `DivHwState` From Arbitrary 4-State Powerup -/

private theorem divCtrlDffs_ctrl_zero : checkAllDffCtrlZero divCtrlDffs 278 = true := by native_decide
private theorem divDivisorDffs_ctrl_zero : checkAllDffCtrlZero divDivisorDffs 278 = true := by native_decide
private theorem divStepDffs_ctrl_zero : checkAllDffCtrlZero divStepDffs 278 = true := by native_decide
private theorem divOutDffs_ctrl_zero : checkAllDffCtrlZero divOutDffs 278 = true := by native_decide
private theorem divDividendDffs_ctrl_zero : checkAllDffCtrlZero divDividendDffs 278 = true := by native_decide

theorem div_reset_establishes (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx : Bool) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs false rx))
    DivHwState (stepSeqEdge serviceNetlist roms st preW false) divReset := by
  intro preW
  have h278 : preW.getD 278 .x = .one := wire278_eq st hsh false rx
  have hC := dffSpecs_reset_all_zero divCtrlDffs 278 divCtrlDffs_valid divCtrlDffs_ctrl_zero roms st preW h278
  have hD := dffSpecs_reset_all_zero divDivisorDffs 278 divDivisorDffs_valid divDivisorDffs_ctrl_zero roms st preW h278
  have hS := dffSpecs_reset_all_zero divStepDffs 278 divStepDffs_valid divStepDffs_ctrl_zero roms st preW h278
  have hO := dffSpecs_reset_all_zero divOutDffs 278 divOutDffs_valid divOutDffs_ctrl_zero roms st preW h278
  have hN := dffSpecs_reset_all_zero divDividendDffs 278 divDividendDffs_valid divDividendDffs_ctrl_zero roms st preW h278
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dff_zero_of_reset _ divCtrlDffs div_busy_dff hC (by native_decide)
  · exact dff_zero_of_reset _ divCtrlDffs div_neg_dff hC (by native_decide)
  · exact dff_zero_of_reset _ divDivisorDffs div_dbz_dff hD (by native_decide)
  · exact dff_zero_of_reset _ divCtrlDffs div_valid_dff hC (by native_decide)
  · exact dff_zero_of_reset _ divCtrlDffs div_fault_dff hC (by native_decide)
  · exact dffBitsEq_zero_of_reset _ divCtrlDffs div_iter_dffs hC (by native_decide)
  · exact dffBitsEq_zero_of_reset _ divDivisorDffs div_divisor_dffs hD (by native_decide)
  · exact dffBitsEq_zero_of_reset _ divDividendDffs div_divid_dffs hN (by native_decide)
  · exact dffBitsEq_zero_of_reset _ divStepDffs div_quot_dffs hS (by native_decide)
  · exact dffBitsEq_zero_of_reset _ divStepDffs div_rem_dffs hS (by native_decide)
  · exact dffBitsEq_zero_of_reset _ divOutDffs div_res_dffs hO (by native_decide)

/-! ## 3. Single-Cycle 3-State Gate-Level Equivalence Across All 5 Divider Cones -/

/-- Exact D-input wire arrays for `divisor_q[63:0]` and `dividend_shift_q[63:0]` (matching
    `formal/divider/divisor_q/D` and `formal/divider/dividend_shift_q/D` in `ObserverContacts.lean`). -/
abbrev divDivisorDWires : Array Nat :=
  (divDivisorDffs.extract 1 65).map (·.d)

abbrev divDividendDWires : Array Nat :=
  divDividendDffs.map (·.d)

/-- Tiny 4-cell helper cone for wires `6431` (`!permit || load_en`), `7387` (`VCC`),
    `7334` (`!permit || load_en || busy_q`), and `6471` (`permit && divid[0]`). -/
def divAuxConeIndices : Array Nat := #[289, 3565, 3981, 3984]
def divAuxConeCells : Array CombCell := #[
  .vcc 7387,
  .lut2 0x8 6471 6744 7,
  .lut3 0xef 7334 3866 6220 7,
  .lut2 0xb 6431 6220 7,
]
theorem divAuxConeValid : checkConeCells serviceNetlist divAuxConeIndices divAuxConeCells = true := by
  native_decide

/-- Pure-kernel DFF capture helper: when `ce = 1` and `ctrl = 0`, every DFF in `specs` captures its `.d` wire. -/
private theorem dffBitsEq_capture (st : CircuitState) (roms : Array (Array Nat)) (preW : Array Bit4)
    (specs : Array DffPinSpec) (hchk : checkDffSpecs serviceNetlist specs = true)
    (idxs dWires : Array Nat) {n : Nat} (bv : BitVec n)
    (ce1 ce2 ctrlW : WireId)
    (hce1 : preW.getD ce1 .x = Bit4.ofBool true)
    (hce2 : preW.getD ce2 .x = Bit4.ofBool true)
    (hctrl : preW.getD ctrlW .x = Bit4.ofBool false)
    (hd : wireBitsEq preW dWires bv)
    (hcov : (Array.ofFn (n := n) fun k =>
      specs.any (fun sp => sp.idx == idxs.getD k.val 0 && sp.d == dWires.getD k.val 0 &&
        (sp.ce == ce1 || sp.ce == ce2) && sp.ctrl == ctrlW)).all id = true) :
    dffBitsEq (stepSeqEdge serviceNetlist roms st preW false) idxs bv := by
  intro k hk
  have h1 := Array.all_eq_true.mp hcov k (by simp [hk])
  simp only [Array.getElem_ofFn, id_eq, Array.any_eq_true] at h1
  rcases h1 with ⟨j, hj, hjeq⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hjeq
  rcases hjeq with ⟨⟨⟨hidx, hspD⟩, hspCe⟩, hspCtrl⟩
  have hn := dffSpec_next specs hchk j hj roms st preW
  dsimp only at hn
  rw [hidx, hspD, hspCtrl, hctrl, hd k hk] at hn
  have hceT : preW.getD specs[j].ce .x = Bit4.ofBool true := by
    rcases hspCe with h | h
    · rw [h]; exact hce1
    · rw [h]; exact hce2
  rw [hceT] at hn
  cases hknd : specs[j].kind <;> (rw [hknd] at hn; cases hb : bv.getLsbD k <;> (rw [hb] at hn; exact hn))

/-- Cone 1 (`divCtrlCone`, 175 cells, 10 DFFs + `6220` + aux CE wires). -/
theorem div_ctrl_step_equiv (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool)
    (c : CoreStatus) (d : DivRegs) (arg0_63 argKnown : Bool)
    (hstatus : CoreStatusHw st c) (hdiv : DivHwState st d)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (h2159 : ofDual arg0_63 argKnown ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2159 .x)
    (hneedArg : (c.busy && permit && !c.fault && (c.age == 2#7) && isDivPc c.pc && !d.busy && !d.valid) = true →
      argKnown = true) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let d' := divStep permit c (if arg0_63 then (1#64 <<< 63) else 0#64) 0#64 d
    let reqFire := c.busy && permit && !c.fault && (c.age == 2#7) && isDivPc c.pc && !d.busy && !d.valid
    (stepSeqEdge serviceNetlist roms st preW false).dffs.getD div_busy_dff .x = Bit4.ofBool d'.busy ∧
    (stepSeqEdge serviceNetlist roms st preW false).dffs.getD div_neg_dff .x = Bit4.ofBool d'.neg ∧
    (stepSeqEdge serviceNetlist roms st preW false).dffs.getD div_valid_dff .x = Bit4.ofBool d'.valid ∧
    (stepSeqEdge serviceNetlist roms st preW false).dffs.getD div_fault_dff .x = Bit4.ofBool d'.fault ∧
    dffBitsEq (stepSeqEdge serviceNetlist roms st preW false) div_iter_dffs d'.iter ∧
    preW.getD 6220 .x = Bit4.ofBool reqFire ∧
    preW.getD 7387 .x = Bit4.ofBool true ∧
    preW.getD 6431 .x = Bit4.ofBool (!permit || reqFire) ∧
    preW.getD 7334 .x = Bit4.ofBool (!permit || reqFire || d.busy) ∧
    preW.getD 6471 .x = Bit4.ofBool (permit && d.divid.getLsbD 0) := by
  intro preW d' reqFire
  rcases hstatus with ⟨hcbusy, hcfault, hcpc, hcage⟩
  rcases hdiv with ⟨hdb, hdn, hddbz, hdv, hdf, hdi, hdvis, hdvid, hdq, hdr, hdres⟩
  have hw_1 := (service_seed_wires st hsh true rx).2.1
  have hw_278 : preW.getD 278 .x = Bit4.ofBool false := wire278_eq st hsh true rx
  have hCells := checkConeCells_sound serviceNetlist divCtrlConeIndices divCtrlConeCells
    serviceNetlist_ssa divCtrlConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  have hAux := checkConeCells_sound serviceNetlist divAuxConeIndices divAuxConeCells
    serviceNetlist_ssa divAuxConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  unpack_dff_bits
  bind_dff_wires coreStatusDffs_valid st hsh true rx
  bind_dff_wires divCtrlDffs_valid st hsh true rx
  bind_dff_wires divDivisorDffs_valid st hsh true rx
  bind_dff_wires divDividendDffs_valid st hsh true rx
  unroll_cone_3state hCells
  unroll_cone_3state hAux
  step_dff_3state divCtrlDffs_valid roms st true rx
  dsimp only [d', divStep, reqFire]
  reduce_bit_goals
  clear_netlist_hyps
  rcases c with ⟨cbusy, cfault, cpc, cage⟩
  rcases d with ⟨db, dn, ddbz, dv, df, di, dvis, dvid, dq, dr, dres⟩
  dsimp only at hneedArg ⊢
  bv_decide

/-- Cone 2 (`divStepCone`, 461 cells, 127 DFFs: `quot_q[62:0]` + `remainder_q[63:0]`, 100% 2-state!). -/
private theorem div_step_cone_equiv (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool)
    (c : CoreStatus) (d : DivRegs)
    (hstatus : CoreStatusHw st c) (hdiv : DivHwState st d)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let d' := divStep permit c 0#64 0#64 d
    dffBitsEq (stepSeqEdge serviceNetlist roms st preW false) div_quot_dffs d'.quot ∧
    dffBitsEq (stepSeqEdge serviceNetlist roms st preW false) div_rem_dffs d'.rem := by
  intro preW d'
  rcases hstatus with ⟨hcbusy, hcfault, hcpc, hcage⟩
  rcases hdiv with ⟨hdb, hdn, hddbz, hdv, hdf, hdi, hdvis, hdvid, hdq, hdr, hdres⟩
  have hw_1 := (service_seed_wires st hsh true rx).2.1
  have hw_278 : preW.getD 278 .x = Bit4.ofBool false := wire278_eq st hsh true rx
  have hCells := checkConeCells_sound serviceNetlist divStepConeIndices divStepConeCells
    serviceNetlist_ssa divStepConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  unpack_dff_bits
  bind_dff_wires coreStatusDffs_valid st hsh true rx
  bind_dff_wires divCtrlDffs_valid st hsh true rx
  bind_dff_wires divDivisorDffs_valid st hsh true rx
  bind_dff_wires divDividendDffs_valid st hsh true rx
  bind_dff_wires divStepDffs_valid st hsh true rx
  unroll_cone_2state hCells
  step_dff_2state divStepDffs_valid roms st true rx
  dsimp only [d', divStep]
  reduce_bit_goals
  clear_netlist_hyps
  rcases c with ⟨cbusy, cfault, cpc, cage⟩
  rcases d with ⟨db, dn, ddbz, dv, df, di, dvis, dvid, dq, dr, dres⟩
  dsimp only
  bv_decide

private abbrev divSubWires : Array Nat := #[6429, 6713, 6716, 6719, 6434, 6722, 6725, 7212, 6437, 7210, 6440, 7208, 7206, 7204, 6728, 6731, 6734, 7115, 7096, 6443, 7202, 6737, 6446, 7200, 6740, 6743, 7198, 6449, 7196, 7194, 7192, 7190, 7188, 6452, 7186, 6455, 7184, 7182, 7180, 7178, 7176, 7174, 7172, 7170, 7168, 7166, 7164, 7162, 6458, 7160, 7158, 6461, 7156, 7154, 7152, 7150, 7148, 7146, 7144, 7117, 7141, 7139, 6464, 6467]
private def divSubConeIndices : Array Nat := #[289, 290, 799, 800, 1651, 1652, 2245, 2246, 2462, 2463, 2619, 2620, 2774, 2775, 3059, 3060, 3201, 3202, 3264, 3265, 3350, 3351, 3441, 3442, 3474, 3475, 3554, 3555, 3630, 3631, 3679, 3680, 3768, 3769, 3884, 3885, 4088, 4089, 4152, 4153, 4168, 4169, 4183, 4184, 4197, 4198, 4213, 4214, 4241, 4242, 4254, 4255, 4268, 4269, 4282, 4283, 4295, 4296, 4338, 4339, 4352, 4353, 4366, 4367, 4380, 4381, 4394, 4395, 4408, 4409, 4422, 4423, 4436, 4437, 4450, 4451, 4464, 4465, 4479, 4480, 4492, 4493, 4503, 4504, 4514, 4515, 4524, 4525, 4534, 4535, 4544, 4545, 4553, 4554, 4561, 4562, 4569, 4570, 4578, 4579, 4587, 4588, 4595, 4596, 4604, 4605, 4613, 4614, 4622, 4623, 4630, 4631, 4639, 4640, 4648, 4649, 4657, 4658, 4666, 4667, 4675, 4676, 4684, 4685, 4693, 4694, 4702, 4703, 4712, 4713, 4721]
private def divSubConeCells : Array CombCell := #[
  .vcc 7387,
  .gnd 7388,
  .alu 1 6429 7514 6430 6923 7387 7387,
  .alu 1 7385 7386 7387 6923 7388 6430,
  .alu 1 6713 7515 6712 7057 7387 7514,
  .alu 1 7389 7390 6712 7057 7388 7386,
  .alu 1 6716 7516 6715 7055 7387 7515,
  .alu 1 7391 7392 6715 7055 7388 7390,
  .alu 1 6719 7517 6718 7058 7387 7516,
  .alu 1 7393 7394 6718 7058 7388 7392,
  .alu 1 6434 7518 6435 7106 7387 7517,
  .alu 1 7395 7396 6435 7106 7388 7394,
  .alu 1 6722 7519 6721 7108 7387 7518,
  .alu 1 7397 7398 6721 7108 7388 7396,
  .alu 1 6725 7520 6724 7109 7387 7519,
  .alu 1 7399 7400 6724 7109 7388 7398,
  .alu 1 7212 7521 7213 7110 7387 7520,
  .alu 1 7401 7402 7213 7110 7388 7400,
  .alu 1 6437 7522 6438 7102 7387 7521,
  .alu 1 7403 7404 6438 7102 7388 7402,
  .alu 1 7210 7523 7211 7082 7387 7522,
  .alu 1 7405 7406 7211 7082 7388 7404,
  .alu 1 6440 7524 6441 7079 7387 7523,
  .alu 1 7407 7408 6441 7079 7388 7406,
  .alu 1 7208 7525 7209 7084 7387 7524,
  .alu 1 7409 7410 7209 7084 7388 7408,
  .alu 1 7206 7526 7207 7062 7387 7525,
  .alu 1 7411 7412 7207 7062 7388 7410,
  .alu 1 7204 7527 7205 7060 7387 7526,
  .alu 1 7413 7414 7205 7060 7388 7412,
  .alu 1 6728 7528 6727 7008 7387 7527,
  .alu 1 7415 7416 6727 7008 7388 7414,
  .alu 1 6731 7529 6730 7067 7387 7528,
  .alu 1 7417 7418 6730 7067 7388 7416,
  .alu 1 6734 7530 6733 7099 7387 7529,
  .alu 1 7419 7420 6733 7099 7388 7418,
  .alu 1 7115 7531 7116 7098 7387 7530,
  .alu 1 7421 7422 7116 7098 7388 7420,
  .alu 1 7096 7532 7097 7069 7387 7531,
  .alu 1 7423 7424 7097 7069 7388 7422,
  .alu 1 6443 7533 6444 7091 7387 7532,
  .alu 1 7425 7426 6444 7091 7388 7424,
  .alu 1 7202 7534 7203 7086 7387 7533,
  .alu 1 7427 7428 7203 7086 7388 7426,
  .alu 1 6737 7535 6736 7088 7387 7534,
  .alu 1 7429 7430 6736 7088 7388 7428,
  .alu 1 6446 7536 6447 7087 7387 7535,
  .alu 1 7431 7432 6447 7087 7388 7430,
  .alu 1 7200 7537 7201 7111 7387 7536,
  .alu 1 7433 7434 7201 7111 7388 7432,
  .alu 1 6740 7538 6739 7066 7387 7537,
  .alu 1 7435 7436 6739 7066 7388 7434,
  .alu 1 6743 7539 6742 7064 7387 7538,
  .alu 1 7437 7438 6742 7064 7388 7436,
  .alu 1 7198 7540 7199 7063 7387 7539,
  .alu 1 7439 7440 7199 7063 7388 7438,
  .alu 1 6449 7541 6450 6945 7387 7540,
  .alu 1 7441 7442 6450 6945 7388 7440,
  .alu 1 7196 7542 7197 6947 7387 7541,
  .alu 1 7443 7444 7197 6947 7388 7442,
  .alu 1 7194 7543 7195 6950 7387 7542,
  .alu 1 7445 7446 7195 6950 7388 7444,
  .alu 1 7192 7544 7193 7028 7387 7543,
  .alu 1 7447 7448 7193 7028 7388 7446,
  .alu 1 7190 7545 7191 7026 7387 7544,
  .alu 1 7449 7450 7191 7026 7388 7448,
  .alu 1 7188 7546 7189 7029 7387 7545,
  .alu 1 7451 7452 7189 7029 7388 7450,
  .alu 1 6452 7547 6453 7032 7387 7546,
  .alu 1 7453 7454 6453 7032 7388 7452,
  .alu 1 7186 7548 7187 6959 7387 7547,
  .alu 1 7455 7456 7187 6959 7388 7454,
  .alu 1 6455 7549 6456 6957 7387 7548,
  .alu 1 7457 7458 6456 6957 7388 7456,
  .alu 1 7184 7550 7185 6961 7387 7549,
  .alu 1 7459 7460 7185 6961 7388 7458,
  .alu 1 7182 7551 7183 6965 7387 7550,
  .alu 1 7461 7462 7183 6965 7388 7460,
  .alu 1 7180 7552 7181 7038 7387 7551,
  .alu 1 7463 7464 7181 7038 7388 7462,
  .alu 1 7178 7553 7179 7036 7387 7552,
  .alu 1 7465 7466 7179 7036 7388 7464,
  .alu 1 7176 7554 7177 7034 7387 7553,
  .alu 1 7467 7468 7177 7034 7388 7466,
  .alu 1 7174 7555 7175 7040 7387 7554,
  .alu 1 7469 7470 7175 7040 7388 7468,
  .alu 1 7172 7556 7173 6973 7387 7555,
  .alu 1 7471 7472 7173 6973 7388 7470,
  .alu 1 7170 7557 7171 6971 7387 7556,
  .alu 1 7473 7474 7171 6971 7388 7472,
  .alu 1 7168 7558 7169 7052 7387 7557,
  .alu 1 7475 7476 7169 7052 7388 7474,
  .alu 1 7166 7559 7167 7050 7387 7558,
  .alu 1 7477 7478 7167 7050 7388 7476,
  .alu 1 7164 7560 7165 7048 7387 7559,
  .alu 1 7479 7480 7165 7048 7388 7478,
  .alu 1 7162 7561 7163 7046 7387 7560,
  .alu 1 7481 7482 7163 7046 7388 7480,
  .alu 1 6458 7562 6459 6984 7387 7561,
  .alu 1 7483 7484 6459 6984 7388 7482,
  .alu 1 7160 7563 7161 6986 7387 7562,
  .alu 1 7485 7486 7161 6986 7388 7484,
  .alu 1 7158 7564 7159 6975 7387 7563,
  .alu 1 7487 7488 7159 6975 7388 7486,
  .alu 1 6461 7565 6462 7042 7387 7564,
  .alu 1 7489 7490 6462 7042 7388 7488,
  .alu 1 7156 7566 7157 7045 7387 7565,
  .alu 1 7491 7492 7157 7045 7388 7490,
  .alu 1 7154 7567 7155 6995 7387 7566,
  .alu 1 7493 7494 7155 6995 7388 7492,
  .alu 1 7152 7568 7153 6993 7387 7567,
  .alu 1 7495 7496 7153 6993 7388 7494,
  .alu 1 7150 7569 7151 6991 7387 7568,
  .alu 1 7497 7498 7151 6991 7388 7496,
  .alu 1 7148 7570 7149 6989 7387 7569,
  .alu 1 7499 7500 7149 6989 7388 7498,
  .alu 1 7146 7571 7147 6998 7387 7570,
  .alu 1 7501 7502 7147 6998 7388 7500,
  .alu 1 7144 7572 7145 6910 7387 7571,
  .alu 1 7503 7504 7145 6910 7388 7502,
  .alu 1 7117 7573 7143 6908 7387 7572,
  .alu 1 7505 7506 7143 6908 7388 7504,
  .alu 1 7141 7574 7142 6913 7387 7573,
  .alu 1 7507 7508 7142 6913 7388 7506,
  .alu 1 7139 7575 7140 6911 7387 7574,
  .alu 1 7509 7510 7140 6911 7388 7508,
  .alu 1 6464 7576 6465 6815 7387 7575,
  .alu 1 7511 7512 6465 6815 7388 7510,
  .alu 1 6467 7577 6468 6915 7387 7576,
  .alu 1 7513 6610 6468 6915 7388 7512,
  .lut2 0x1 6432 6610 6611,
]
private theorem divSubConeValid : checkConeCells serviceNetlist divSubConeIndices divSubConeCells = true := by native_decide

private def divRoundConeIndices : Array Nat := #[4711, 4722, 4723, 4724, 4725, 4726, 4727, 4728, 4729, 4730, 4731, 4732, 4733, 4734, 4735, 4736, 4737, 4738, 4739, 4740, 4741, 4742, 4744, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4752, 4753, 4754, 4755, 4756, 4757, 4758, 4759, 4760, 4761, 4762, 4763, 4764, 4765, 4766, 4767, 4768, 4769, 4770, 4771, 4772, 4773, 4774, 4775, 4776, 4777, 4778, 4779, 4780, 4781, 4782, 4783, 4806, 4807, 4808, 4809, 4810, 4811, 4812, 4813, 4814, 4815, 4816, 4817, 4818, 4819, 4821, 4823, 4826, 4828, 4830, 4832, 4836, 4838, 4839, 4840, 4841, 4843, 4845, 4846, 4848, 4850, 4852, 4854, 4856, 4858, 4860, 4862, 4864, 4866, 4868, 4870, 4872, 4874, 4876, 4878, 4880, 4882, 4884, 4886, 4888, 4890, 4891, 4894, 4896, 4898, 4900, 4902, 4903, 4905, 4907, 4910, 4913, 4915, 4917, 4918, 4920, 4931, 4932, 4933, 4934, 4935, 4936, 4937, 4938, 4939, 4940, 4941, 4942, 4943, 4944, 4945, 4946, 4947, 4948, 4949, 4950, 4951, 4952, 4953, 4965, 4966, 4967, 4968, 4969, 4970, 4971, 4972, 4973, 4974, 4975, 4976, 4986, 4987, 4988, 4989, 4990, 4991, 4992, 4993, 4994, 4995, 5002, 5003, 5007, 5008, 5010, 5011]
private def divRoundConeCells : Array CombCell := #[
  .lut4 0xb0bb 7100 6429 7057 6464 6915,
  .lut4 0x3335 6711 6712 6713 6610 6611,
  .lut4 0x3335 6714 6715 6716 6610 6611,
  .lut4 0x3335 6717 6718 6719 6610 6611,
  .lut4 0x3335 6720 6721 6722 6610 6611,
  .lut4 0x3335 6723 6724 6725 6610 6611,
  .lut4 0x3335 6726 6727 6728 6610 6611,
  .lut4 0x3335 6729 6730 6731 6610 6611,
  .lut4 0x3335 6732 6733 6734 6610 6611,
  .lut4 0x3335 6735 6736 6737 6610 6611,
  .lut4 0x3335 6738 6739 6740 6610 6611,
  .lut4 0x3335 6741 6742 6743 6610 6611,
  .lut4 0xccca 7056 6430 6429 6610 6611,
  .lut4 0xccca 7107 6435 6434 6610 6611,
  .lut4 0xccca 7114 6447 6446 6610 6611,
  .lut4 0xaaac 7083 6440 6441 6610 6611,
  .lut4 0xaaac 7081 6437 6438 6610 6611,
  .lut4 0xaaac 7044 6461 6462 6610 6611,
  .lut4 0xaaac 6985 6458 6459 6610 6611,
  .lut4 0xaaac 6960 6455 6456 6610 6611,
  .lut4 0x5553 6958 6452 6453 6610 6611,
  .lut4 0x5553 6948 6449 6450 6610 6611,
  .lut4 0x5553 6816 7139 7140 6610 6611,
  .lut4 0x5553 6912 7141 7142 6610 6611,
  .lut4 0x5553 6914 7117 7143 6610 6611,
  .lut4 0x5553 6907 7144 7145 6610 6611,
  .lut4 0x5553 6909 7146 7147 6610 6611,
  .lut4 0x5553 6999 7148 7149 6610 6611,
  .lut4 0x5553 6990 7150 7151 6610 6611,
  .lut4 0x5553 6992 7152 7153 6610 6611,
  .lut4 0x5553 6994 7154 7155 6610 6611,
  .lut4 0x5553 6996 7156 7157 6610 6611,
  .lut4 0x5553 7043 7158 7159 6610 6611,
  .lut4 0x5553 6974 7160 7161 6610 6611,
  .lut4 0x5553 6983 7162 7163 6610 6611,
  .lut4 0x5553 7047 7164 7165 6610 6611,
  .lut4 0x5553 7049 7166 7167 6610 6611,
  .lut4 0x5553 7051 7168 7169 6610 6611,
  .lut4 0x5553 7053 7170 7171 6610 6611,
  .lut4 0x5553 6970 7172 7173 6610 6611,
  .lut4 0x5553 6972 7174 7175 6610 6611,
  .lut4 0x5553 7041 7176 7177 6610 6611,
  .lut4 0x5553 7035 7178 7179 6610 6611,
  .lut4 0x5553 7037 7180 7181 6610 6611,
  .lut4 0x5553 7039 7182 7183 6610 6611,
  .lut4 0x5553 6964 7184 7185 6610 6611,
  .lut4 0x5553 6956 7186 7187 6610 6611,
  .lut4 0x5553 7031 7188 7189 6610 6611,
  .lut4 0x5553 7030 7190 7191 6610 6611,
  .lut4 0x5553 7025 7192 7193 6610 6611,
  .lut4 0x5553 7027 7194 7195 6610 6611,
  .lut4 0x5553 6949 7196 7197 6610 6611,
  .lut4 0x5553 6946 7198 7199 6610 6611,
  .lut4 0x5553 7065 7200 7201 6610 6611,
  .lut4 0x5553 7089 7202 7203 6610 6611,
  .lut4 0x5553 7094 7096 7097 6610 6611,
  .lut4 0x5553 7068 7115 7116 6610 6611,
  .lut4 0x5553 7007 7204 7205 6610 6611,
  .lut4 0x5553 7059 7206 7207 6610 6611,
  .lut4 0x5553 7061 7208 7209 6610 6611,
  .lut4 0x5553 7080 7210 7211 6610 6611,
  .lut4 0x5553 7103 7212 7213 6610 6611,
  .lut4 0x3500 6818 6464 6465 6432 6915,
  .lut4 0xf50c 6926 6465 6464 6915 6432,
  .lut4 0x3500 6951 6449 6450 6432 6947,
  .lut4 0x3500 6966 6455 6456 6432 6961,
  .lut4 0xc0a 6976 6458 6459 6986 6432,
  .lut4 0xc0a 7019 6443 6444 7086 6432,
  .lut4 0xc0a 7033 6452 6453 6959 6432,
  .lut4 0x3500 7054 6461 6462 6432 7045,
  .lut4 0x3500 7070 7096 7097 6432 7091,
  .lut4 0xc0a 7085 6440 6441 7084 6432,
  .lut4 0xc0a 7090 6446 6447 7111 6432,
  .lut4 0x3500 7104 6437 6438 6432 7082,
  .lut4 0x3500 7105 6443 6444 6432 7086,
  .lut4 0xc0a 7113 7115 7116 7069 6432,
  .lut4 0x777 7003 6714 7058 6711 7055,
  .lut4 0xeee0 7074 7106 6717 7058 6714,
  .lut4 0x1777 7101 7110 6723 6720 7109,
  .lut2 0x8 7009 6726 7067,
  .lut4 0xfae8 7112 7099 7067 6729 6726,
  .lut4 0x777 7071 6732 7098 6729 7099,
  .lut4 0xeee0 7023 7063 6741 7064 6738,
  .lut4 0xee0e 7002 7055 6711 7056 7057,
  .lut4 0x7077 7075 6717 7106 7107 7108,
  .lut4 0xe0ee 7077 7109 6720 7108 7107,
  .lut4 0x7077 7095 6735 7087 7114 7111,
  .lut4 0x777 6920 6816 6815 6912 6911,
  .lut4 0xeee0 6813 6911 6912 6913 6914,
  .lut4 0x1777 6817 6911 6912 6914 6913,
  .lut4 0xeee0 6814 6815 6816 6908 6907,
  .lut4 0x777 6812 6907 6908 6909 6910,
  .lut4 0xeee0 6906 6910 6909 6998 6999,
  .lut4 0x777 6997 6999 6998 6990 6989,
  .lut4 0xeee0 6903 6989 6990 6991 6992,
  .lut4 0x777 6922 6992 6991 6994 6993,
  .lut4 0xeee0 6904 6993 6994 6995 6996,
  .lut4 0xee0e 6977 7042 7043 7044 7045,
  .lut4 0x777 6987 7043 7042 6974 6975,
  .lut4 0x7077 6901 6983 6984 6985 6986,
  .lut4 0xeee0 6978 6984 6983 7046 7047,
  .lut4 0x777 6982 7047 7046 7049 7048,
  .lut4 0xeee0 6979 7048 7049 7050 7051,
  .lut4 0x777 6981 7051 7050 7053 7052,
  .lut4 0xeee0 6980 7052 7053 6971 6970,
  .lut4 0x777 6897 6970 6971 6972 6973,
  .lut4 0xeee0 6969 6973 6972 7040 7041,
  .lut4 0x777 7001 7041 7040 7035 7034,
  .lut4 0xeee0 6967 7034 7035 7036 7037,
  .lut4 0x777 7000 7037 7036 7039 7038,
  .lut4 0xeee0 6968 7038 7039 6965 6964,
  .lut4 0x777 6892 6956 6957 6958 6959,
  .lut4 0xee0e 6893 6957 6956 6960 6961,
  .lut4 0x777 6962 7031 7032 7030 7029,
  .lut4 0xeee0 6954 7029 7030 7026 7025,
  .lut4 0x777 6952 7025 7026 7027 7028,
  .lut4 0xeee0 6953 7028 7027 6950 6949,
  .lut4 0xeee0 6889 6945 6946 6947 6948,
  .lut4 0x777 7005 6946 6945 6741 7063,
  .lut4 0x777 7006 6738 7064 7065 7066,
  .lut4 0xeee0 7020 7087 6735 7088 7089,
  .lut2 0x8 7092 7068 7069,
  .lut4 0xeee0 7018 7008 7007 7060 7059,
  .lut4 0x777 7004 7059 7060 7061 7062,
  .lut4 0xee0e 7015 7079 7080 7081 7082,
  .lut4 0x7077 7016 7080 7079 7083 7084,
  .lut4 0xeee0 7078 7102 7103 7110 6723,
  .lut4 0xaffc 6822 6468 6467 6926 6432,
  .lut4 0x2b 7072 7101 7102 7103 7104,
  .lut4 0xe8 7093 7112 6732 7098 7113,
  .lut4 0x700 7010 7068 7069 7070 7071,
  .lut4 0xe00 7021 7065 7066 7090 7023,
  .lut4 0x4f00 7076 7002 7003 7074 7075,
  .lut4 0x700 7073 7089 7088 7105 7095,
  .lut4 0x71 6615 6815 6816 6817 6818,
  .lut4 0x700 6988 6996 6995 7054 6812,
  .lut3 0xd0 6905 6903 6922 6997,
  .lut4 0xe00 6898 6974 6975 6976 6977,
  .lut4 0x4f00 6900 6981 6979 6982 6978,
  .lut3 0x80 6899 6978 6979 6980,
  .lut4 0x8000 6918 6980 6981 6987 6997,
  .lut4 0x700 6895 6964 6965 6966 6897,
  .lut3 0xb0 6963 7000 6967 7001,
  .lut4 0xe00 6955 7031 7032 7033 6893,
  .lut4 0x8000 6916 6962 7000 7001 6969,
  .lut4 0x700 6890 6949 6950 6951 6952,
  .lut4 0x8000 6919 7006 6953 6954 6892,
  .lut4 0xe00 7017 7061 7062 7085 7018,
  .lut4 0x8000 6917 7002 7003 7004 7005,
  .lut4 0x8000 7012 7074 7075 7015 7016,
  .lut4 0xfea8 7022 7091 7092 7093 7094,
  .lut4 0x700 6921 7007 7008 7009 7010,
  .lut4 0xbf00 7014 7076 7077 7078 7072,
  .lut4 0x8000 7011 7072 7073 6901 6982,
  .lut4 0xd00 7024 7095 7020 7073 7021,
  .lut4 0x8f00 6811 6903 6904 6905 6906,
  .lut4 0xb000 6902 6987 6977 6905 6988,
  .lut4 0x8f00 6896 6967 6968 6963 6969,
  .lut4 0xb000 6891 6953 6952 6954 6955,
  .lut3 0xb0 6894 6962 6955 6963,
  .lut4 0xa200 6924 6890 6913 7117 7100,
  .lut4 0x8000 6819 6916 6917 6918 6919,
  .lut4 0x4000 6943 7019 7020 7021 7022,
  .lut3 0x80 6820 6920 6921 6922,
  .lut3 0xb0 6942 7004 7018 6921,
  .lut4 0x4f00 6941 7014 7015 7016 7017,
  .lut4 0x8000 6925 7011 6895 6988 7012,
  .lut4 0xb00 6944 7006 7023 7024 7005,
  .lut4 0xb000 6614 6811 6812 6813 6814,
  .lut4 0x4f00 6810 6900 6901 6898 6902,
  .lut4 0xb000 6809 6896 6897 6898 6899,
  .lut4 0xb000 6808 6892 6893 6894 6895,
  .lut4 0x1000 6821 6923 6432 6924 6925,
  .lut4 0x4f00 6888 6941 6942 6943 6944,
  .lut4 0x7f 6616 6819 6820 6821 6822,
  .lut4 0x4f00 6807 6888 6889 6890 6891,
  .lut4 0x4f00 6613 6807 6808 6809 6810,
  .lut4 0x4f00 6612 6613 6614 6615 6616,
]
private theorem divRoundConeValid : checkConeCells serviceNetlist divRoundConeIndices divRoundConeCells = true := by native_decide

private def divResConeIndices : Array Nat := #[137, 138, 139, 141, 144, 148, 151, 152, 153, 154, 155, 156, 157, 158, 159, 164, 165, 166, 167, 168, 169, 171, 173, 174, 175, 176, 178, 183, 186, 190, 191, 192, 193, 197, 201, 208, 209, 211, 259, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 401, 404, 408, 409, 430, 431, 432, 436, 437, 438, 440, 441, 443, 448, 479, 485, 486, 487, 492, 495, 502, 503, 522, 524, 526, 540, 541, 542, 546, 548, 552, 554, 555, 556, 558, 566, 567, 568, 577, 578, 579, 580, 581, 582, 601, 604, 606, 610, 613, 615, 616, 619, 620, 622, 623, 633, 707, 716, 719, 720, 728, 739, 751, 752, 794, 795, 796, 797, 798, 890, 898, 908, 925, 927, 1026, 1081, 1086, 1161, 1188, 1256, 1260, 1276, 1313, 1314, 1326, 1328, 1366, 1369, 1372, 1373, 1436, 1512, 1513, 1518, 1520, 1645, 1646, 1647, 1648, 1649, 1650, 1742, 1743, 1852, 1941, 1949, 1961, 1979, 1988, 2063, 2064, 2073, 2075, 2295, 2322, 2352, 2364, 2367, 2368, 2537, 2556, 2684, 2720, 2835, 3562, 3637, 3638, 3717, 3798, 3893, 4095, 4160, 4743, 4804, 4805, 4928, 4929, 4930, 4960, 4961, 4962, 4963, 4964, 4983, 4984, 4985, 5001, 5012, 5013, 5014, 5015, 5016, 5017, 5018, 5019, 5020, 5021, 5022, 5023, 5024, 5025, 5026, 5027, 5028, 5029, 5030, 5031, 5032, 5033, 5034, 5035, 5036, 5037, 5038, 5039, 5040, 5041, 5042, 5043, 5044, 5045, 5046, 5047, 5048, 5049, 5050, 5051, 5052, 5053, 5054, 5055, 5056, 5057, 5058, 5059, 5060, 5061, 5062, 5063, 5064, 5065, 5066, 5067, 5068, 5069, 5070, 5071, 5072, 5073, 5074, 5075, 5076, 5077, 5078, 5079, 5080, 5081, 5082, 5083, 5084, 5085, 5086, 5087, 5088, 5089, 5090, 5091, 5092, 5093, 5094, 5095, 5096, 5097, 5098, 5099, 5100, 5101, 5102, 5103, 5104, 5105, 5106, 5107, 5108, 5109, 5110, 5111, 5112, 5113, 5114, 5115, 5116, 5117, 5118, 5119, 5120, 5121, 5122, 5123, 5124, 5125, 5126, 5127, 5128, 5129, 5130, 5131, 5132, 5133, 5134, 5135, 5136, 5137, 5138, 5139, 5140, 5141, 5142, 5143, 5144, 5145, 5146, 5147, 5148, 5149, 5150, 5151, 5152, 5153, 5154, 5155, 5156, 5157, 5158, 5159, 5160, 5161, 5162, 5163, 5164, 5165, 5166, 5167, 5168, 5169, 5170, 5171, 5172, 5173, 5174, 5175, 5176, 5177, 5178, 5179, 5180, 5181, 5182, 5183, 5184, 5185, 5186, 5187, 5188, 5189, 5190, 5191, 5192, 5193, 5194, 5195, 5196, 5197, 5198, 5199, 5200, 5201, 5202, 5203, 5204, 5205, 5206, 5207, 5208, 5209, 5210, 5211, 5212, 5213, 5214, 5215, 5216, 5217, 5218, 5219, 5220, 5221, 5222, 5223, 5224, 5225, 5226, 5227, 5228, 5229, 5230, 5231, 5232, 5233, 5234, 5235, 5236, 5237, 5238, 5239, 5240, 5241, 5242]
private def divResConeCells : Array CombCell := #[
  .lut4 0x100 2238 2148 2151 2157 2154,
  .lut4 0x1000 2239 1182 2240 1181 2241,
  .lut4 0x100 551 1182 2240 1181 2241,
  .lut4 0x100 554 2151 2154 2157 2148,
  .lut4 0x1000 1975 2148 2157 2154 2151,
  .lut4 0x4000 2004 2240 1182 1181 2241,
  .lut4 0x8000 2100 768 769 2093 2097,
  .lut4 0x100 2117 2148 2154 2157 2151,
  .lut4 0x1000 2118 2240 1181 1182 2241,
  .lut4 0x1 2236 2148 2151 2154 2157,
  .lut4 0x1 2237 1182 2240 1181 2241,
  .lut4 0x1000 2243 1182 2241 1181 2240,
  .lut4 0x4000 2245 2241 2240 1181 1182,
  .lut4 0x4000 2246 1182 2240 1181 2241,
  .lut4 0x1 2288 2097 2099 2102 2105,
  .lut4 0x100 2516 1182 1181 2241 2240,
  .lut4 0x4000 2519 1181 2240 1182 2241,
  .lut4 0x1000 2520 2154 2157 2148 2151,
  .lut4 0x1000 2521 2151 2157 2154 2148,
  .lut4 0x100 2523 1182 2240 2241 1181,
  .lut4 0x8000 2528 1182 2240 1181 2241,
  .lut4 0x100 2652 2240 1181 2241 1182,
  .lut2 0x4 2675 2240 1181,
  .lut3 0x80 2679 1182 2240 2241,
  .lut2 0x1 2687 1182 2240,
  .lut3 0xe7 4000 2240 1181 2241,
  .lut4 0x1000 2694 1181 2241 1182 2240,
  .lut3 0x40 3632 2241 1181 2240,
  .lut3 0x80 4637 2240 1181 2241,
  .lut3 0x10 4159 1181 2241 2240,
  .lut3 0x10 3814 1182 1181 2241,
  .lut2 0x4 3643 1182 2240,
  .lut4 0x1000 3860 2240 2241 1181 1182,
  .lut3 0x40 3815 2240 1182 2241,
  .lut4 0x1800 4111 1182 2240 1181 2241,
  .lut2 0x4 4924 2241 1181,
  .lut2 0x8 4932 1182 2240,
  .lut3 0x7c 4705 1181 2240 2241,
  .lut2 0x8 6383 6347 6680,
  .lut4 0x8000 6608 6603 6604 6605 6806,
  .lut2 0x8 6624 6621 6254,
  .lut4 0x8000 6635 6306 6311 6633 6317,
  .lut3 0x80 6644 6639 6641 6642,
  .lut2 0x8 6654 6650 6652,
  .lut4 0x8000 6677 6667 6673 6674 6373,
  .lut3 0x80 6856 6394 6398 6400,
  .lut4 0x7ffe 6691 6400 6394 6398 6405,
  .lut3 0x2b 6707 6705 6696 6697,
  .lut4 0x1 6826 6224 6227 6230 6234,
  .lut2 0x8 6823 6230 6234,
  .lut4 0x8000 6824 6238 6241 6245 6247,
  .lut3 0x1 6825 6241 6245 6247,
  .lut4 0x1 6829 6621 6254 6257 6625,
  .lut4 0x1 6832 6278 6281 6286 6289,
  .lut3 0x80 6835 6281 6286 6289,
  .lut4 0x8000 6836 6293 6296 6301 6631,
  .lut4 0x7f01 6839 6293 6301 6631 6296,
  .lut4 0x7ffe 6840 6311 6306 6633 6317,
  .lut4 0x1 6843 6333 6337 6339 6646,
  .lut4 0x80fe 6848 6360 6661 6364 6846,
  .lut3 0x1 6852 6678 6380 6680,
  .lut3 0x7e 6859 6652 6648 6650,
  .lut4 0x7ffe 6927 6268 6263 6271 6275,
  .lut2 0x8 6930 6339 6646,
  .lut3 0x7e 6931 6641 6639 6642,
  .lut4 0x80fe 6933 6667 6674 6373 6673,
  .lut3 0x7e 6934 6678 6380 6680,
  .lut2 0x8 4943 2241 2238,
  .lut4 0x1555 5012 2239 1182 2240 2241,
  .lut4 0x800 4667 2241 554 1181 2240,
  .lut4 0x800 1998 2241 554 2240 1181,
  .lut4 0x8000 3646 2099 2102 2105 2100,
  .lut3 0x35 1183 2117 554 2241,
  .lut2 0x8 3555 2117 2239,
  .lut4 0x400 2013 2241 2117 2240 1181,
  .lut4 0x8000 2123 2240 1181 2241 2117,
  .lut2 0x8 4716 551 2236,
  .lut4 0x800 5011 2241 2236 2240 1181,
  .lut4 0x400 5006 2241 2236 2240 1181,
  .lut2 0x8 4654 2237 1975,
  .lut2 0x8 2303 1975 2243,
  .lut3 0x1 4945 551 2118 2245,
  .lut4 0x777 1977 1975 2243 1975 2245,
  .lut4 0x777 553 2237 2117 2246 554,
  .lut2 0x8 1177 2246 2238,
  .lut4 0x8000 3647 768 769 2093 2288,
  .lut2 0x8 2690 2117 2519,
  .lut2 0x8 1891 2520 2243,
  .lut2 0x8 2183 2520 2237,
  .lut4 0x777 4970 2520 2245 2236 2239,
  .lut4 0x200 3666 2520 1182 1181 2241,
  .lut4 0x5553 4971 2236 2520 1182 2240,
  .lut4 0x777 1174 2238 2004 2521 2237,
  .lut2 0x8 1202 2521 2118,
  .lut2 0x8 2674 2521 2246,
  .lut4 0x777 3721 2520 2246 2521 2004,
  .lut4 0x777 4642 2004 2117 551 2521,
  .lut4 0x200 3640 2521 1181 2241 2240,
  .lut4 0x777 1173 554 2523 2521 2243,
  .lut2 0x8 1294 2238 2523,
  .lut2 0x8 1326 2520 2523,
  .lut2 0x8 3857 2236 2523,
  .lut4 0x777 1178 2528 2238 2521 2516,
  .lut2 0x8 1301 2520 2528,
  .lut4 0x777 2227 2237 1975 2521 2528,
  .lut4 0x777 1956 2528 554 2652 2117,
  .lut2 0x8 2021 2520 2652,
  .lut2 0x8 2226 2521 2652,
  .lut2 0x8 2656 2236 2652,
  .lut4 0x777 3635 554 2118 2652 2117,
  .lut2 0x8 3667 2652 1975,
  .lut4 0x777 4522 554 2237 2521 2652,
  .lut2 0x8 4714 2652 2238,
  .lut4 0x777 4709 2516 2238 2652 1975,
  .lut4 0x4000 1287 2241 1182 2521 2675,
  .lut4 0x6000 1305 1181 2241 2687 2238,
  .lut3 0x10 3907 1182 4000 554,
  .lut3 0x40 3899 4000 2521 1182,
  .lut2 0x8 2027 2520 2694,
  .lut4 0x777 2287 554 2694 2236 2679,
  .lut4 0x100 3996 2151 2154 2157 2694,
  .lut2 0x8 4707 1975 2694,
  .lut3 0x80 3665 1182 554 3632,
  .lut4 0x777 4969 2117 4159 554 2528,
  .lut4 0x6000 3897 1181 2241 3643 2238,
  .lut4 0xfe00 4747 2237 3860 2118 2238,
  .lut3 0xe0 5010 3860 2516 2238,
  .lut4 0x777 2467 3814 2520 2236 3815,
  .lut2 0x8 2897 2117 4111,
  .lut4 0x7000 4708 2241 1181 2521 4932,
  .lut3 0x40 3811 4705 1182 554,
  .lut4 0x8000 6221 3866 6607 6609 6608,
  .lut4 0x8000 6685 6678 6380 6680 6677,
  .lut4 0x8000 6827 6257 6625 6824 6624,
  .lut4 0x8000 6834 6835 6271 6275 6278,
  .lut4 0x8000 6929 6930 6333 6337 6644,
  .lut3 0x4 2529 1181 2240 1183,
  .lut4 0x1f 4725 2004 2237 2238 2123,
  .lut4 0xef 4719 2241 2240 554 5011,
  .lut3 0x10 5013 2243 2694 4945,
  .lut3 0x70 3664 2694 1975 1977,
  .lut4 0x7000 3720 551 2236 553 1174,
  .lut3 0x70 1464 2236 3860 3721,
  .lut4 0x7 4717 2117 2004 1998 3640,
  .lut4 0x700 4668 2238 4637 2674 2227,
  .lut2 0x8 2006 553 1956,
  .lut4 0x111 4671 2656 1301 2652 2238,
  .lut4 0xbf 4649 1181 4943 1182 3667,
  .lut4 0xd00 4670 4924 4971 3555 4522,
  .lut4 0x1 4710 5006 1287 1294 1202,
  .lut4 0x7 4722 2245 2236 1301 1287,
  .lut3 0x40 3870 3907 1173 1178,
  .lut3 0x7 4718 2118 2236 3899,
  .lut4 0x1 4723 2027 1891 1177 1305,
  .lut4 0x80a2 3816 2241 2520 2675 2287,
  .lut4 0xbf 4644 1181 2521 2687 3996,
  .lut4 0x1 3813 4707 2021 2690 2183,
  .lut3 0x7 4672 2118 2520 3665,
  .lut4 0x7 4706 2239 2521 2013 3897,
  .lut4 0x7 4720 2245 2520 2013 3897,
  .lut4 0x4000 4669 4747 4969 4642 4970,
  .lut4 0xf0bb 4715 5010 1174 2243 2521,
  .lut3 0x80 6688 6684 6390 6685,
  .lut4 0xf70f 6833 6271 6275 6834 6832,
  .lut4 0x8000 6928 6636 6834 6836 6635,
  .lut3 0x35 6841 6929 6644 6843,
  .lut2 0x8 6844 6648 6929,
  .lut4 0x8000 6932 6648 6929 6650 6652,
  .lut4 0xd00 3826 2123 1182 1326 4719,
  .lut4 0x7077 4724 2528 2238 5013 554,
  .lut4 0xc500 4721 3857 5012 2521 2006,
  .lut4 0x1000 3818 4708 1891 4709 4710,
  .lut4 0x1000 3722 2021 4667 4668 3870,
  .lut4 0x4000 3825 4716 4717 4718 1977,
  .lut4 0x1000 3829 2674 2226 4722 4723,
  .lut4 0x7f00 3817 2241 2238 2687 4644,
  .lut4 0x4000 3812 1998 3721 4672 4706,
  .lut4 0x4000 3827 4654 4720 1464 4649,
  .lut4 0x8000 3723 4669 4670 4671 4672,
  .lut4 0x1 3824 4714 2529 3666 4715,
  .lut4 0x4000 3830 2897 4724 3664 4725,
  .lut4 0x1f00 3828 2243 2694 2236 4721,
  .lut4 0x1000 2468 2027 3816 3817 3818,
  .lut4 0x4000 2466 3811 3635 3812 3813,
  .lut4 0x8000 2347 3720 3721 3722 3723,
  .lut4 0x8000 2479 3824 3825 3826 3827,
  .lut4 0x2000 2480 3828 3816 3829 3830,
  .lut4 0x4000 1130 2303 2466 2467 2468,
  .lut2 0x4 3648 2479 2480,
  .lut4 0x400 2536 2479 2480 2347 1130,
  .lut4 0x3533 2095 3646 3647 2347 3648,
  .lut4 0x4000 2234 2541 93 1 7,
  .lut2 0x2 1171 2234 2095,
  .lut3 0x40 770 2093 2234 2288,
  .lut3 0x40 1191 768 769 770,
  .lut4 0x1000 6220 3865 3866 1191 2536,
  .lut3 0xef 6219 6220 6221 7,
  .lut4 0xff80 6218 1171 2536 3865 6219,
  .lut4 0xf700 6223 7 6221 7119 6218,
  .lut4 0x1ffe 6617 6610 6611 6224 6227,
  .lut4 0x4000 6619 6432 6224 6227 6823,
  .lut4 0x4000 6622 6238 6825 6432 6826,
  .lut2 0x8 6828 6619 6827,
  .lut4 0x8000 6628 6263 6268 6619 6827,
  .lut4 0xf077 6620 6619 6824 6622 6347,
  .lut3 0x80 6634 6628 6834 6836,
  .lut2 0x8 6838 6628 6834,
  .lut2 0x8 6842 6628 6928,
  .lut4 0x8000 6847 6932 6655 6628 6928,
  .lut3 0x80 6647 6628 6928 6929,
  .lut4 0x8000 6651 6636 6634 6635 6844,
  .lut3 0x80 6687 6846 6847 6848,
  .lut4 0x8000 6683 6846 6847 6848 6685,
  .lut3 0x80 6708 6687 6688 6856,
  .lut4 0xbf02 6228 6224 6432 6612 6347,
  .lut4 0x40fe 6231 6617 6432 6612 6347,
  .lut2 0x4 6237 6612 6619,
  .lut4 0xb24d 6250 6620 6347 6612 6621,
  .lut4 0xbf00 6253 6621 6612 6622 6347,
  .lut2 0x4 6272 6612 6628,
  .lut4 0x40bf 6320 6612 6634 6635 6636,
  .lut3 0x4b 6348 6612 6647 6648,
  .lut4 0x40bf 6354 6612 6650 6651 6652,
  .lut4 0x40bf 6357 6612 6651 6654 6655,
  .lut4 0x4000 6361 6612 6655 6651 6654,
  .lut3 0x4b 6387 6612 6683 6684,
  .lut3 0x40 6395 6612 6687 6688,
  .lut4 0x4000 6425 6612 6405 6692 6708,
  .lut4 0x3ff5 6626 6828 6829 6622 6612,
  .lut4 0xfb4f 6637 6612 6838 6839 6296,
  .lut4 0x40b 6638 6612 6634 6840 6311,
  .lut4 0x10ef 6649 6612 6841 6842 6843,
  .lut4 0x4000 6662 6612 6846 6360 6847,
  .lut4 0xbff4 6670 6612 6847 6848 6846,
  .lut4 0x40b 6702 6612 6647 6859 6650,
  .lut4 0x40b 6830 6612 6828 6927 6268,
  .lut4 0x40b 6845 6612 6842 6931 6641,
  .lut4 0xbff4 6851 6612 6687 6933 6673,
  .lut4 0x1000 6853 6934 6612 6687 6677,
  .lut4 0xbff4 6857 6612 6683 6684 6390,
  .lut3 0x40 6640 6612 6628 6928,
  .lut4 0x4000 6307 6612 6628 6834 6836,
  .lut3 0x40 6294 6612 6628 6834,
  .lut4 0x800 6279 6271 6275 6612 6628,
  .lut3 0x40 6623 6612 6619 6824,
  .lut3 0x40 6264 6612 6619 6827,
  .lut4 0x800 6244 6238 6241 6612 6619,
  .lut4 0x4000 6668 6612 6846 6847 6848,
  .lut4 0x1000 6618 6610 6611 6612 6826,
  .lut4 0xa8fe 6225 6347 6610 6611 6612,
  .lut4 0x5401 7214 6223 6610 6611 6612,
  .lut4 0x2000 6297 6293 6612 6628 6834,
  .lut4 0x2000 6252 6621 6612 6619 6824,
  .lut4 0x6555 6324 6639 6612 6628 6928,
  .lut3 0x14 6226 6223 6227 6228,
  .lut3 0x41 6229 6223 6230 6231,
  .lut3 0x71 6233 6347 6230 6231,
  .lut2 0x4 6249 6223 6250,
  .lut3 0x7e 6664 6360 6846 6361,
  .lut4 0x3ffd 6401 6347 6394 6398 6395,
  .lut4 0x4001 6408 6691 6400 6692 6395,
  .lut4 0x7ffe 6690 6394 6398 6400 6395,
  .lut4 0x807f 6695 6405 6395 6856 6692,
  .lut3 0x80 6855 6394 6398 6395,
  .lut4 0x7ff8 6860 6395 6856 6405 6692,
  .lut4 0x8000 6406 6395 6394 6398 6400,
  .lut2 0x9 6413 6696 6425,
  .lut4 0xbffd 6424 6707 6705 6706 6425,
  .lut2 0x8 6704 6696 6425,
  .lut4 0x7ffe 6858 6696 6697 6705 6425,
  .lut3 0x95 6699 6697 6696 6425,
  .lut2 0x8 6265 6347 6626,
  .lut2 0x2 6703 6357 6649,
  .lut2 0x9 6660 6661 6662,
  .lut2 0x8 6363 6661 6662,
  .lut3 0x8 6657 6702 6357 6649,
  .lut2 0x4 6629 6626 6830,
  .lut4 0x4010 6630 6626 6832 6830 6833,
  .lut3 0xb0 6277 6626 6830 6347,
  .lut4 0x4000 6656 6637 6320 6638 6845,
  .lut2 0x1 6676 6670 6851,
  .lut4 0x110 6681 6670 6851 6852 6853,
  .lut4 0x20 6693 6357 6857 6702 6649,
  .lut3 0x87 6327 6639 6640 6641,
  .lut4 0x807f 6330 6639 6641 6640 6642,
  .lut4 0x8000 6340 6333 6337 6640 6644,
  .lut3 0x80 6653 6640 6648 6929,
  .lut4 0x8000 6334 6640 6639 6641 6642,
  .lut4 0x9555 6351 6650 6640 6648 6929,
  .lut4 0x2aa8 6313 6347 6306 6311 6307,
  .lut4 0x807f 6314 6306 6311 6307 6633,
  .lut4 0x8000 6318 6306 6311 6633 6307,
  .lut4 0x7ffe 6837 6306 6311 6633 6307,
  .lut2 0x8 6282 6278 6279,
  .lut4 0x7ffe 6831 6278 6281 6286 6279,
  .lut4 0x8000 6288 6281 6286 6278 6279,
  .lut4 0x7800 6260 6623 6624 6257 6347,
  .lut3 0x80 6256 6623 6621 6254,
  .lut2 0x9 6666 6667 6668,
  .lut4 0x8000 6372 6667 6673 6674 6668,
  .lut3 0x87 6377 6668 6677 6678,
  .lut3 0x80 6379 6678 6668 6677,
  .lut3 0x80 6389 6684 6668 6685,
  .lut4 0x4001 6849 6670 6673 6668 6667,
  .lut3 0x87 6672 6667 6668 6673,
  .lut3 0x80 6850 6667 6673 6668,
  .lut4 0x2bbb 6854 6380 6678 6668 6677,
  .lut4 0x9555 6370 6674 6667 6673 6668,
  .lut2 0x4 6236 6618 6347,
  .lut4 0xfcc4 6240 6618 6347 6238 6237,
  .lut4 0xef00 6243 6238 6241 6618 6347,
  .lut3 0x14 6222 6223 6224 6225,
  .lut4 0x2aa8 6303 6347 6296 6301 6297,
  .lut4 0x807f 6304 6296 6301 6297 6631,
  .lut4 0x10e 6251 6252 6253 6223 6254,
  .lut4 0x3e00 6258 6253 6254 6252 6347,
  .lut4 0x807f 6261 6254 6257 6252 6625,
  .lut2 0x2 6326 6347 6324,
  .lut3 0x41 6232 6223 6233 6234,
  .lut4 0x8100 6415 6696 6697 6425 6408,
  .lut3 0x60 6689 6855 6400 6347,
  .lut4 0x41 6698 6690 6696 6425 6860,
  .lut3 0x41 6694 6690 6406 6405,
  .lut3 0x1 6709 6860 6690 6424,
  .lut4 0x807 6420 6697 6704 6347 6705,
  .lut4 0x7f80 6422 6697 6705 6704 6706,
  .lut4 0x7800 6700 6697 6704 6705 6347,
  .lut4 0x4114 6262 6223 6263 6264 6265,
  .lut4 0x7cc8 6267 6265 6347 6263 6264,
  .lut4 0x4001 6627 6265 6268 6264 6263,
  .lut4 0x7d00 6283 6629 6278 6279 6347,
  .lut2 0x4 6292 6630 6347,
  .lut4 0x7d00 6298 6630 6293 6294 6347,
  .lut4 0xbf00 6321 6637 6630 6638 6347,
  .lut2 0x4 6632 6637 6630,
  .lut3 0xb0 6308 6637 6630 6347,
  .lut4 0x4114 6276 6223 6277 6278 6279,
  .lut4 0x7f00 6359 6630 6656 6657 6347,
  .lut2 0x8 6643 6630 6656,
  .lut4 0x8000 6659 6630 6656 6702 6703,
  .lut3 0x40 6665 6664 6656 6630,
  .lut4 0x8 6679 6630 6656 6670 6851,
  .lut3 0x8 6346 6630 6656 6649,
  .lut3 0x70 6332 6630 6656 6347,
  .lut4 0x8000 6376 6630 6656 6657 6676,
  .lut4 0x8000 6384 6630 6656 6657 6681,
  .lut3 0x80 6686 6630 6656 6681,
  .lut4 0x1000 6701 6857 6858 6408 6681,
  .lut4 0x8000 6409 6693 6630 6656 6681,
  .lut3 0x70 6329 6327 6324 6347,
  .lut3 0x60 6343 6339 6340 6347,
  .lut3 0x87 6344 6339 6340 6646,
  .lut4 0x2aa8 6356 6347 6650 6652 6653,
  .lut3 0x1 6645 6333 6337 6334,
  .lut2 0x2 6353 6347 6351,
  .lut4 0xef00 6316 6837 6637 6630 6347,
  .lut4 0xfb00 6290 6626 6830 6831 6347,
  .lut4 0x4000 6671 6670 6666 6630 6656,
  .lut4 0x8000 6367 6630 6656 6657 6849,
  .lut3 0x90 6675 6674 6850 6849,
  .lut4 0x6bf4 6682 6854 6380 6347 6680,
  .lut4 0x10e 6235 6236 6237 6223 6238,
  .lut3 0x14 6239 6223 6240 6241,
  .lut4 0x10e 6242 6243 6244 6223 6245,
  .lut4 0xfca0 6248 6243 6244 6347 6245,
  .lut4 0x4114 6255 6223 6256 6257 6258,
  .lut4 0xe01 6259 6260 6258 6223 6261,
  .lut3 0x14 6266 6223 6267 6268,
  .lut2 0x4 6270 6627 6347,
  .lut4 0xbcc4 6274 6627 6347 6271 6272,
  .lut4 0x4114 6280 6223 6281 6282 6283,
  .lut4 0x3fe8 6285 6347 6281 6282 6283,
  .lut4 0x4114 6291 6223 6292 6293 6294,
  .lut4 0x4114 6295 6223 6296 6297 6298,
  .lut4 0xe01 6302 6303 6298 6223 6304,
  .lut4 0x3fe8 6300 6347 6296 6297 6298,
  .lut3 0x41 6319 6223 6320 6321,
  .lut3 0xb 6323 6320 6347 6321,
  .lut4 0xbcc4 6310 6632 6347 6306 6307,
  .lut4 0x4114 6305 6223 6306 6307 6308,
  .lut4 0xe01 6312 6313 6308 6223 6314,
  .lut4 0x4114 6358 6223 6359 6360 6361,
  .lut4 0xbcc4 6336 6643 6347 6333 6334,
  .lut4 0xdf00 6350 6348 6649 6643 6347,
  .lut4 0xfcc4 6658 6659 6347 6360 6361,
  .lut3 0x8c 6663 6664 6347 6659,
  .lut3 0x8c 6669 6670 6347 6659,
  .lut4 0x7f00 6365 6660 6657 6665 6347,
  .lut4 0x7f00 6381 6377 6657 6679 6347,
  .lut4 0x40b 6345 6346 6347 6223 6348,
  .lut4 0x4114 6331 6223 6332 6333 6334,
  .lut4 0x40b 6375 6376 6347 6223 6377,
  .lut4 0x40b 6386 6384 6347 6223 6387,
  .lut4 0x7f00 6391 6387 6657 6686 6347,
  .lut4 0x8000 6419 6701 6643 6702 6703,
  .lut2 0x4 6393 6409 6347,
  .lut4 0xbcc4 6397 6409 6347 6394 6395,
  .lut4 0xc05 6402 6689 6690 6223 6409,
  .lut3 0xb0 6404 6690 6409 6347,
  .lut4 0xc3bc 6410 6694 6409 6347 6695,
  .lut2 0x8 6412 6409 6408,
  .lut4 0xc3bc 6416 6698 6409 6347 6699,
  .lut3 0x70 6418 6415 6409 6700,
  .lut4 0x8f70 6426 6409 6709 6347 6710,
  .lut4 0x1f00 6341 6645 6340 6643 6347,
  .lut4 0x4114 6315 6223 6316 6317 6318,
  .lut4 0x4114 6287 6223 6288 6289 6290,
  .lut4 0xf70 6368 6657 6671 6347 6672,
  .lut4 0x40b 6369 6367 6347 6223 6370,
  .lut4 0x7f00 6374 6675 6643 6657 6347,
  .lut2 0x4 6385 6223 6682,
  .lut3 0x14 6246 6223 6247 6248,
  .lut4 0x4114 6269 6223 6270 6271 6272,
  .lut3 0x14 6273 6223 6274 6275,
  .lut3 0x14 6284 6223 6285 6286,
  .lut3 0x14 6299 6223 6300 6301,
  .lut3 0x14 6322 6223 6323 6324,
  .lut4 0xb04 6325 6326 6323 6223 6327,
  .lut4 0xb04 6328 6329 6323 6223 6330,
  .lut3 0x14 6309 6223 6310 6311,
  .lut3 0x14 6335 6223 6336 6337,
  .lut3 0x41 6349 6223 6350 6351,
  .lut4 0xe01 6352 6353 6350 6223 6354,
  .lut4 0xe01 6355 6356 6350 6223 6357,
  .lut3 0x14 7383 6223 6658 6846,
  .lut4 0x4114 7118 6223 6661 6662 6663,
  .lut4 0x4114 7384 6223 6667 6668 6669,
  .lut4 0x4114 6362 6223 6363 6364 6365,
  .lut4 0x4114 6378 6223 6379 6380 6381,
  .lut4 0x4114 6388 6223 6389 6390 6391,
  .lut4 0xb04 6421 6419 6347 6223 6422,
  .lut4 0x4114 6392 6223 6393 6394 6395,
  .lut3 0x14 6396 6223 6397 6398,
  .lut4 0x6b00 6399 6347 6400 6401 6402,
  .lut4 0x4114 6403 6223 6404 6405 6406,
  .lut4 0x1003 6407 6408 6223 6409 6410,
  .lut4 0x40b 6411 6412 6347 6223 6413,
  .lut4 0x1003 6414 6415 6223 6409 6416,
  .lut4 0x1 6417 6418 6223 6419 6420,
  .lut4 0xb04 6423 6424 6425 6223 6426,
  .lut4 0x4114 6338 6223 6339 6340 6341,
  .lut4 0xe01 6342 6343 6341 6223 6344,
  .lut3 0x1 6366 6223 6367 6368,
  .lut4 0x4114 6371 6223 6372 6373 6374,
  .lut4 0xd00 6382 6383 6376 6384 6385,
]
private theorem divResConeValid : checkConeCells serviceNetlist divResConeIndices divResConeCells = true := by native_decide

/-- Stage 3a (`divSubCone`, 131 cells): `sub_wires = (sr - dv65)[63:0]`, `6610 = (dvis ≤ sr[63:0])`, `6432 = !ge`. -/
private theorem div_sub_cone_equiv (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rx : Bool) (d : DivRegs) (hdiv : DivHwState st d) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let sr : BitVec 65 := d.rem ++ BitVec.ofBool (d.divid.getLsbD 63)
    let dv65 : BitVec 65 := 0#1 ++ d.divis
    let ge : Bool := decide (dv65 ≤ sr)
    wireBitsEq preW divSubWires ((sr - dv65).truncate 64) ∧
    preW.getD 6610 .x = Bit4.ofBool (decide (d.divis ≤ sr.truncate 64)) ∧
    preW.getD 6432 .x = Bit4.ofBool (!ge) := by
  intro preW sr dv65 ge
  rcases hdiv with ⟨hdb, hdn, hddbz, hdv, hdf, hdi, hdvis, hdvid, hdq, hdr, hdres⟩
  have hCells := checkConeCells_sound serviceNetlist divSubConeIndices divSubConeCells
    serviceNetlist_ssa divSubConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  unpack_dff_bits
  bind_dff_wires divDivisorDffs_valid st hsh true rx
  bind_dff_wires divDividendDffs_valid st hsh true rx
  bind_dff_wires divStepDffs_valid st hsh true rx
  unroll_cone_2state hCells
  reduce_bit_goals
  clear_netlist_hyps
  rcases d with ⟨db, dn, ddbz, dv, df, di, dvis, dvid, dq, dr, dres⟩
  dsimp only [sr, dv65, ge]
  bv_decide

/-- Stage 3b helper (`divRoundCone`, 178 cells): `6612 = !roundUp` given abstract `sub64, w6610, geB`. -/
private theorem div_round_cone_gen (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rx : Bool) (d : DivRegs) (sub64 : BitVec 64) (w6610 geB : Bool)
    (hdiv : DivHwState st d)
    (hsubW : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      divSubWires sub64)
    (h6610 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 6610 .x =
      Bit4.ofBool w6610)
    (h6432 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 6432 .x =
      Bit4.ofBool (!geB))
    (hgeRel : geB = (w6610 || d.rem.getLsbD 63)) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let rr64 : BitVec 64 := if geB then sub64 else (d.rem.extractLsb' 0 63 ++ BitVec.ofBool (d.divid.getLsbD 63))
    let tr65 : BitVec 65 := rr64 ++ 0#1
    preW.getD 6612 .x = Bit4.ofBool (!(decide ((0#1 ++ d.divis) < tr65) || ((tr65 == (0#1 ++ d.divis)) && geB))) := by
  intro preW rr64 tr65
  rcases hdiv with ⟨hdb, hdn, hddbz, hdv, hdf, hdi, hdvis, hdvid, hdq, hdr, hdres⟩
  have hCells := checkConeCells_sound serviceNetlist divRoundConeIndices divRoundConeCells
    serviceNetlist_ssa divRoundConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  unpack_dff_bits
  bind_dff_wires divDivisorDffs_valid st hsh true rx
  bind_dff_wires divDividendDffs_valid st hsh true rx
  bind_dff_wires divStepDffs_valid st hsh true rx
  unpack_wire_bits
  unroll_cone_2state hCells
  reduce_bit_goals
  clear_netlist_hyps
  rcases d with ⟨db, dn, ddbz, dv, df, di, dvis, dvid, dq, dr, dres⟩
  dsimp only [rr64, tr65] at hgeRel ⊢
  bv_decide

private theorem div_ge_split (rem divis : BitVec 64) (b : Bool) :
    decide ((0#1 ++ divis) ≤ (rem ++ BitVec.ofBool b)) =
    (decide (divis ≤ (rem ++ BitVec.ofBool b).truncate 64) || rem.getLsbD 63) := by
  bv_decide

private theorem div_roundUp_match (rem divis : BitVec 64) (b : Bool) :
    (let sr : BitVec 65 := rem ++ BitVec.ofBool b
     let dv65 : BitVec 65 := 0#1 ++ divis
     let ge : Bool := decide (dv65 ≤ sr)
     let rr64 : BitVec 64 := if ge then (sr - dv65).truncate 64 else (rem.extractLsb' 0 63 ++ BitVec.ofBool b)
     let tr65 : BitVec 65 := rr64 ++ 0#1
     !(decide (dv65 < tr65) || ((tr65 == dv65) && ge))) =
    (let sr : BitVec 65 := rem ++ BitVec.ofBool b
     let dv65 : BitVec 65 := 0#1 ++ divis
     let ge : Bool := decide (dv65 ≤ sr)
     let rr : BitVec 65 := if ge then sr - dv65 else sr
     let tr : BitVec 65 := rr.extractLsb' 0 64 ++ 0#1
     !(decide (dv65 < tr) || ((tr == dv65) && ge))) := by
  bv_decide

private theorem div_sq_lsb0 (q : BitVec 63) (ge : Bool) :
    (q ++ BitVec.ofBool ge).getLsbD 0 = ge := by
  bv_decide

/-- Stage 3b (`divRoundCone`, 178 cells): `6612 = !roundUp` from `sub_wires, 6610, 6432, rem, divis, divid[63]`. -/
private theorem div_round_cone_equiv (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rx : Bool) (d : DivRegs) (hdiv : DivHwState st d)
    (hsubW : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      divSubWires (((d.rem ++ BitVec.ofBool (d.divid.getLsbD 63)) - (0#1 ++ d.divis)).truncate 64))
    (h6610 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 6610 .x =
      Bit4.ofBool (decide (d.divis ≤ (d.rem ++ BitVec.ofBool (d.divid.getLsbD 63)).truncate 64)))
    (h6432 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 6432 .x =
      Bit4.ofBool (!decide ((0#1 ++ d.divis) ≤ (d.rem ++ BitVec.ofBool (d.divid.getLsbD 63))))) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let sr : BitVec 65 := d.rem ++ BitVec.ofBool (d.divid.getLsbD 63)
    let dv65 : BitVec 65 := 0#1 ++ d.divis
    let ge : Bool := decide (dv65 ≤ sr)
    let rr : BitVec 65 := if ge then sr - dv65 else sr
    let tr : BitVec 65 := rr.extractLsb' 0 64 ++ 0#1
    let ru : Bool := decide (dv65 < tr) || ((tr == dv65) && ge)
    preW.getD 6612 .x = Bit4.ofBool (!ru) := by
  intro preW sr dv65 ge rr tr ru
  have hgeRel := div_ge_split d.rem d.divis (d.divid.getLsbD 63)
  have h1 := div_round_cone_gen st hsh rx d ((sr - dv65).truncate 64)
    (decide (d.divis ≤ sr.truncate 64)) ge hdiv hsubW h6610 h6432 hgeRel
  rw [h1]
  exact congrArg Bit4.ofBool (div_roundUp_match d.rem d.divis (d.divid.getLsbD 63))

set_option maxHeartbeats 800000 in
/-- Stage 3c (`divResCone`, 445 cells): `response_result_o[63:0]` from `6610, 6432, 6612` (zero subtractor/comparator!). -/
private theorem div_res_cone_equiv (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool)
    (c : CoreStatus) (d : DivRegs) (w6610 ge ru : Bool) (resNext : BitVec 64)
    (hstatus : CoreStatusHw st c) (hdiv : DivHwState st d)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (h6610 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 6610 .x =
      Bit4.ofBool w6610)
    (h6432 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 6432 .x =
      Bit4.ofBool (!ge))
    (h6612 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 6612 .x =
      Bit4.ofBool (!ru))
    (hgeRel : ge = (w6610 || d.rem.getLsbD 63))
    (hresDef : resNext =
      let live := c.busy && permit && !c.fault
      let isDiv := isDivPc c.pc
      let reqFire := live && (c.age == 2#7) && isDiv && (permit && !d.busy && !d.valid)
      let respRetire := d.valid && (live && (c.age == 127#7) && isDiv)
      let sq : BitVec 64 := d.quot ++ BitVec.ofBool ge
      let rm : BitVec 64 := sq + (if ru then 1#64 else 0#64)
      let fr : BitVec 64 := if d.dbz then 0#64 else if d.neg then -rm else rm
      if !permit then 0#64
      else if reqFire then 0#64
      else if d.busy && (d.iter == 63#6) then fr
      else if respRetire then 0#64
      else d.res) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    dffBitsEq (stepSeqEdge serviceNetlist roms st preW false) div_res_dffs resNext := by
  intro preW
  rcases hstatus with ⟨hcbusy, hcfault, hcpc, hcage⟩
  rcases hdiv with ⟨hdb, hdn, hddbz, hdv, hdf, hdi, hdvis, hdvid, hdq, hdr, hdres⟩
  have hw_1 := (service_seed_wires st hsh true rx).2.1
  have hw_278 : preW.getD 278 .x = Bit4.ofBool false := wire278_eq st hsh true rx
  have hCells := checkConeCells_sound serviceNetlist divResConeIndices divResConeCells
    serviceNetlist_ssa divResConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  unpack_dff_bits
  bind_dff_wires coreStatusDffs_valid st hsh true rx
  bind_dff_wires divCtrlDffs_valid st hsh true rx
  bind_dff_wires divDivisorDffs_valid st hsh true rx
  bind_dff_wires divStepDffs_valid st hsh true rx
  bind_dff_wires divOutDffs_valid st hsh true rx
  unroll_cone_2state hCells
  step_dff_2state divOutDffs_valid roms st true rx
  reduce_bit_goals
  clear_netlist_hyps
  rcases c with ⟨cbusy, cfault, cpc, cage⟩
  rcases d with ⟨db, dn, ddbz, dv, df, di, dvis, dvid, dq, dr, dres⟩
  dsimp only at hgeRel hresDef ⊢
  bv_decide

/-- Cone 3 (`divOutCone` assembled from 3 fast subcones: `divSubCone` + `divRoundCone` + `divResCone`, < 3s total!). -/
private theorem div_out_cone_equiv (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool)
    (c : CoreStatus) (d : DivRegs)
    (hstatus : CoreStatusHw st c) (hdiv : DivHwState st d)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let d' := divStep permit c 0#64 0#64 d
    dffBitsEq (stepSeqEdge serviceNetlist roms st preW false) div_res_dffs d'.res := by
  intro preW d'
  rcases div_sub_cone_equiv st hsh rx d hdiv with ⟨hsubW, h6610, h6432⟩
  have h6612 := div_round_cone_equiv st hsh rx d hdiv hsubW h6610 h6432
  have hgeRel := div_ge_split d.rem d.divis (d.divid.getLsbD 63)
  have hsq0 := div_sq_lsb0 d.quot (decide ((0#1 ++ d.divis) ≤ (d.rem ++ BitVec.ofBool (d.divid.getLsbD 63))))
  have hresDef : d'.res =
      let live := c.busy && permit && !c.fault
      let isDiv := isDivPc c.pc
      let reqFire := live && (c.age == 2#7) && isDiv && (permit && !d.busy && !d.valid)
      let respRetire := d.valid && (live && (c.age == 127#7) && isDiv)
      let ge := decide ((0#1 ++ d.divis) ≤ (d.rem ++ BitVec.ofBool (d.divid.getLsbD 63)))
      let ru :=
        let sr : BitVec 65 := d.rem ++ BitVec.ofBool (d.divid.getLsbD 63)
        let dv65 : BitVec 65 := 0#1 ++ d.divis
        let rr : BitVec 65 := if ge then sr - dv65 else sr
        let tr : BitVec 65 := rr.extractLsb' 0 64 ++ 0#1
        decide (dv65 < tr) || ((tr == dv65) && ge)
      let sq : BitVec 64 := d.quot ++ BitVec.ofBool ge
      let rm : BitVec 64 := sq + (if ru then 1#64 else 0#64)
      let fr : BitVec 64 := if d.dbz then 0#64 else if d.neg then -rm else rm
      if !permit then 0#64
      else if reqFire then 0#64
      else if d.busy && (d.iter == 63#6) then fr
      else if respRetire then 0#64
      else d.res := by
    dsimp only [d', divStep]
    rw [hsq0]
  exact div_res_cone_equiv roms st hsh rx permit c d
    (decide (d.divis ≤ (d.rem ++ BitVec.ofBool (d.divid.getLsbD 63)).truncate 64))
    (decide ((0#1 ++ d.divis) ≤ (d.rem ++ BitVec.ofBool (d.divid.getLsbD 63))))
    (let sr : BitVec 65 := d.rem ++ BitVec.ofBool (d.divid.getLsbD 63)
     let dv65 : BitVec 65 := 0#1 ++ d.divis
     let ge : Bool := decide (dv65 ≤ sr)
     let rr : BitVec 65 := if ge then sr - dv65 else sr
     let tr : BitVec 65 := rr.extractLsb' 0 64 ++ 0#1
     decide (dv65 < tr) || ((tr == dv65) && ge))
    d'.res hstatus hdiv hpermit h6610 h6432 h6612 hgeRel hresDef

/-- Cone 4 non-load (`divDivisorCone`, 256 cells, 65 DFFs: `dbz` + `divisor_q[63:0]` when `reqFire = false`).
    Arbitrary `X` on `arg1` cannot affect `dbz` or `divisor_q`! -/
private theorem div_divisor_nonload_equiv (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool)
    (c : CoreStatus) (d : DivRegs)
    (hstatus : CoreStatusHw st c) (hdiv : DivHwState st d)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (hnofire : (c.busy && permit && !c.fault && (c.age == 2#7) && isDivPc c.pc && !d.busy && !d.valid) = false) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    (stepSeqEdge serviceNetlist roms st preW false).dffs.getD div_dbz_dff .x = Bit4.ofBool (if !permit then false else d.dbz) ∧
    dffBitsEq (stepSeqEdge serviceNetlist roms st preW false) div_divisor_dffs (if !permit then 0#64 else d.divis) := by
  intro preW
  rcases hstatus with ⟨hcbusy, hcfault, hcpc, hcage⟩
  rcases hdiv with ⟨hdb, hdn, hddbz, hdv, hdf, hdi, hdvis, hdvid, hdq, hdr, hdres⟩
  have hw_1 := (service_seed_wires st hsh true rx).2.1
  have hw_278 : preW.getD 278 .x = Bit4.ofBool false := wire278_eq st hsh true rx
  have hCells := checkConeCells_sound serviceNetlist divDivisorConeIndices divDivisorConeCells
    serviceNetlist_ssa divDivisorConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  unpack_dff_bits
  bind_dff_wires coreStatusDffs_valid st hsh true rx
  bind_dff_wires divCtrlDffs_valid st hsh true rx
  bind_dff_wires divDivisorDffs_valid st hsh true rx
  unroll_cone_3state hCells
  step_dff_3state divDivisorDffs_valid roms st true rx
  reduce_bit_goals
  clear_netlist_hyps
  rcases c with ⟨cbusy, cfault, cpc, cage⟩
  rcases d with ⟨db, dn, ddbz, dv, df, di, dvis, dvid, dq, dr, dres⟩
  dsimp only at hnofire ⊢
  bv_decide

/-- Cone 5 non-load (`divDividendCone`, 222 cells, 64 DFFs: `dividend_shift_q[63:0]` when `reqFire = false`).
    Arbitrary `X` on `arg0` cannot affect `dividend_shift_q`! -/
private theorem div_dividend_nonload_equiv (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool)
    (c : CoreStatus) (d : DivRegs)
    (hstatus : CoreStatusHw st c) (hdiv : DivHwState st d)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (h6471 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 6471 .x =
      Bit4.ofBool (permit && d.divid.getLsbD 0))
    (hnofire : (c.busy && permit && !c.fault && (c.age == 2#7) && isDivPc c.pc && !d.busy && !d.valid) = false) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    dffBitsEq (stepSeqEdge serviceNetlist roms st preW false) div_divid_dffs
      (if !permit then 0#64 else if d.busy then d.divid.extractLsb' 0 63 ++ 0#1 else d.divid) := by
  intro preW
  rcases hstatus with ⟨hcbusy, hcfault, hcpc, hcage⟩
  rcases hdiv with ⟨hdb, hdn, hddbz, hdv, hdf, hdi, hdvis, hdvid, hdq, hdr, hdres⟩
  have hw_1 := (service_seed_wires st hsh true rx).2.1
  have hw_278 : preW.getD 278 .x = Bit4.ofBool false := wire278_eq st hsh true rx
  have hCells := checkConeCells_sound serviceNetlist divDividendConeIndices divDividendConeCells
    serviceNetlist_ssa divDividendConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  unpack_dff_bits
  bind_dff_wires coreStatusDffs_valid st hsh true rx
  bind_dff_wires divCtrlDffs_valid st hsh true rx
  bind_dff_wires divDividendDffs_valid st hsh true rx
  unroll_cone_3state hCells
  step_dff_3state divDividendDffs_valid roms st true rx
  reduce_bit_goals
  clear_netlist_hyps
  rcases c with ⟨cbusy, cfault, cpc, cage⟩
  rcases d with ⟨db, dn, ddbz, dv, df, di, dvis, dvid, dq, dr, dres⟩
  dsimp only at hnofire ⊢
  bv_decide

private theorem divDivisorDffs_0 : divDivisorDffs[0]'(by decide) =
    { idx := 1294, kind := .dffce, q := 7119, d := 6597, ce := 6431, ctrl := 278 } := rfl

/-- Full single-cycle 3-state gate-level equivalence of all 330 `chip/service/core/divider` DFFs
    + load-pin control wires (`6220, 6431, 7387, 7334`) directly inside 16,102-wire `serviceNetlist`! -/
theorem div_step_equiv (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool)
    (c : CoreStatus) (d : DivRegs) (arg0 arg1 : BitVec 64) (argKnown : Bool)
    (hstatus : CoreStatusHw st c) (hdiv : DivHwState st d)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (h2159 : ofDual (arg0.getLsbD 63) argKnown ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2159 .x)
    (hneedArg : (c.busy && permit && !c.fault && (c.age == 2#7) && isDivPc c.pc && !d.busy && !d.valid) = true →
      argKnown = true)
    (hdivisD : (c.busy && permit && !c.fault && (c.age == 2#7) && isDivPc c.pc && !d.busy && !d.valid) = true →
      wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
        divDivisorDWires arg1)
    (hdbzD : (c.busy && permit && !c.fault && (c.age == 2#7) && isDivPc c.pc && !d.busy && !d.valid) = true →
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 6597 .x =
        Bit4.ofBool (arg1 == 0#64))
    (hdividD : (c.busy && permit && !c.fault && (c.age == 2#7) && isDivPc c.pc && !d.busy && !d.valid) = true →
      wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
        divDividendDWires (if arg0.getLsbD 63 then -arg0 else arg0)) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let reqFire := c.busy && permit && !c.fault && (c.age == 2#7) && isDivPc c.pc && !d.busy && !d.valid
    DivHwState (stepSeqEdge serviceNetlist roms st preW false) (divStep permit c arg0 arg1 d) ∧
    preW.getD 6220 .x = Bit4.ofBool reqFire ∧
    preW.getD 7387 .x = Bit4.ofBool true ∧
    preW.getD 6431 .x = Bit4.ofBool (!permit || reqFire) ∧
    preW.getD 7334 .x = Bit4.ofBool (!permit || reqFire || d.busy) := by
  intro preW reqFire
  have hCtrl := div_ctrl_step_equiv roms st hsh rx permit c d (arg0.getLsbD 63) argKnown
    hstatus hdiv hpermit h2159 hneedArg
  have hStep := div_step_cone_equiv roms st hsh rx permit c d hstatus hdiv hpermit
  have hOut := div_out_cone_equiv roms st hsh rx permit c d hstatus hdiv hpermit
  rcases hCtrl with ⟨hbusy1, hneg1, hvalid1, hfault1, hiter1, h6220, h7387, h6431, h7334, h6471⟩
  have hnegBit : (if arg0.getLsbD 63 then 1#64 <<< 63 else 0#64).getLsbD 63 = arg0.getLsbD 63 := by
    cases arg0.getLsbD 63 <;> decide
  have hw_278 : preW.getD 278 .x = Bit4.ofBool false := wire278_eq st hsh true rx
  -- Prove `dbz`, `divisor`, and `dividend` by splitting on `reqFire`
  have hDivisDbz :
      (stepSeqEdge serviceNetlist roms st preW false).dffs.getD div_dbz_dff .x = Bit4.ofBool (divStep permit c arg0 arg1 d).dbz ∧
      dffBitsEq (stepSeqEdge serviceNetlist roms st preW false) div_divisor_dffs (divStep permit c arg0 arg1 d).divis ∧
      dffBitsEq (stepSeqEdge serviceNetlist roms st preW false) div_divid_dffs (divStep permit c arg0 arg1 d).divid := by
    dsimp only [divStep]
    by_cases hf : reqFire = true
    · have hpT : permit = true := by
        cases permit
        · simp [reqFire] at hf
        · rfl
      have hf' : (c.busy && permit && !c.fault && (c.age == 2#7) && isDivPc c.pc && (permit && !d.busy && !d.valid)) = true := by
        have h1 := hf; dsimp only [reqFire] at h1
        rw [hpT] at h1 ⊢
        simp only [Bool.and_eq_true, Bool.true_and] at h1 ⊢
        exact ⟨h1.1.1, h1.1.2, h1.2⟩
      have h6431T : preW.getD 6431 .x = Bit4.ofBool true := by
        rw [h6431]; dsimp only [reqFire] at hf; rw [hf]; simp
      have h7334T : preW.getD 7334 .x = Bit4.ofBool true := by
        rw [h7334]; dsimp only [reqFire] at hf; rw [hf]; simp
      simp only [hpT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hf'' : (c.busy && true && !c.fault && (c.age == 2#7) && isDivPc c.pc && (true && !d.busy && !d.valid)) = true := by
        rw [hpT] at hf'; exact hf'
      simp only [hf'', ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · have hn := dffSpec_next divDivisorDffs divDivisorDffs_valid 0 (by decide) roms st preW
        dsimp only at hn
        rw [divDivisorDffs_0] at hn
        dsimp only at hn
        rw [hw_278, h6431T, hdbzD hf] at hn
        cases hb : (arg1 == 0#64) <;> (rw [hb] at hn; exact hn)
      · exact dffBitsEq_capture st roms preW divDivisorDffs divDivisorDffs_valid
          div_divisor_dffs divDivisorDWires arg1 6431 7387 278 h6431T h7387 hw_278
          (hdivisD hf) (by native_decide)
      · exact dffBitsEq_capture st roms preW divDividendDffs divDividendDffs_valid
          div_divid_dffs divDividendDWires (if arg0.getLsbD 63 then -arg0 else arg0)
          7334 7334 278 h7334T h7334T hw_278 (hdividD hf) (by native_decide)
    · have hfF : reqFire = false := by cases h : reqFire <;> simp_all
      have hfF' : (c.busy && permit && !c.fault && (c.age == 2#7) && isDivPc c.pc && (permit && !d.busy && !d.valid)) = false := by
        cases permit
        · simp
        · simpa [reqFire] using hfF
      have hdv := div_divisor_nonload_equiv roms st hsh rx permit c d hstatus hdiv hpermit hfF
      have hdd := div_dividend_nonload_equiv roms st hsh rx permit c d hstatus hdiv hpermit h6471 hfF
      simp only [hfF', Bool.false_eq_true, ↓reduceIte]
      exact ⟨hdv.1, hdv.2, hdd⟩
  -- Note `busy, valid, fault, iter, quot, rem, res` don't depend on `arg0, arg1` at all!
  refine ⟨⟨hbusy1, ?_, hDivisDbz.1, hvalid1, hfault1, hiter1,
           hDivisDbz.2.1, hDivisDbz.2.2, hStep.1, hStep.2, hOut⟩,
    h6220, h7387, h6431, h7334⟩
  dsimp only [divStep] at hneg1 ⊢
  rw [hnegBit] at hneg1
  exact hneg1

/-! ## 4. Pure-Lean 64-Cycle Restoring Division & RNE-Rounding Exactness Proof -/

/-- Single busy step of `divStep` (when `permit = true, d.busy = true, reqFire = false`). -/
def divBusyStep (d : DivRegs) : DivRegs :=
  let shiftedRem : BitVec 65 := d.rem ++ BitVec.ofBool (d.divid.getLsbD 63)
  let divis65 : BitVec 65 := 0#1 ++ d.divis
  let ge : Bool := decide (divis65 ≤ shiftedRem)
  let reducedRem : BitVec 65 := if ge then shiftedRem - divis65 else shiftedRem
  let shiftedQuot : BitVec 64 := d.quot ++ BitVec.ofBool ge
  let twiceRem : BitVec 65 := reducedRem.extractLsb' 0 64 ++ 0#1
  let roundUp : Bool := decide (divis65 < twiceRem) || ((twiceRem == divis65) && shiftedQuot.getLsbD 0)
  let roundedMag : BitVec 64 := shiftedQuot + (if roundUp then 1#64 else 0#64)
  let finalRes : BitVec 64 := if d.dbz then 0#64 else if d.neg then -roundedMag else roundedMag
  let lastIter := d.iter == 63#6
  { busy := !lastIter
    neg := d.neg
    dbz := d.dbz
    valid := if lastIter then true else d.valid
    fault := if lastIter then d.dbz else d.fault
    iter := if lastIter then d.iter else d.iter + 1#6
    divis := d.divis
    divid := d.divid.extractLsb' 0 63 ++ 0#1
    quot := shiftedQuot.truncate 63
    rem := reducedRem.truncate 64
    res := if lastIter then finalRes else d.res }

def divBusyIter : Nat → DivRegs → DivRegs
  | 0, d => d
  | k + 1, d => divBusyIter k (divBusyStep d)

/-- Loop invariant after `k` busy steps (`0 ≤ k ≤ 64`) on unsigned magnitude `mag < 2^63`
    and divisor `0 < den < 2^63`. -/
def DivInv (neg : Bool) (mag den k : Nat) (d : DivRegs) : Prop :=
  k ≤ 64 ∧
  d.neg = neg ∧
  d.dbz = false ∧
  d.divis.toNat = den ∧
  (k < 64 → d.busy = true ∧ d.valid = false ∧ d.fault = false ∧ d.iter.toNat = k) ∧
  d.divid.toNat = (mag % 2 ^ (64 - k)) * 2 ^ k ∧
  d.quot.toNat * den + d.rem.toNat = mag / 2 ^ (64 - k) ∧
  d.rem.toNat < den

private theorem bv_append1_toNat {n : Nat} (a : BitVec n) (b : Bool) :
    (a ++ BitVec.ofBool b).toNat = 2 * a.toNat + b.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.pow_one]
  cases b
  · simp [BitVec.ofBool]; omega
  · simp only [BitVec.ofBool, Bool.toNat_true, Bool.cond_true]
    have h1 : (a.toNat * 2 ||| 1) = a.toNat * 2 + 1 := by
      apply Nat.eq_of_testBit_eq
      intro j
      cases j with
      | zero => simp [Nat.testBit_zero]
      | succ j =>
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ]
        have hdiv1 : 1 / 2 = 0 := rfl
        have hdiv2 : (a.toNat * 2) / 2 = a.toNat := by omega
        have hdiv3 : (a.toNat * 2 + 1) / 2 = a.toNat := by omega
        rw [hdiv1, hdiv2, Nat.zero_testBit, Bool.or_false, Nat.testBit_succ, hdiv3]
    have h1n : (1 : BitVec 1).toNat = 1 := rfl
    rw [h1n, h1]; omega

private theorem bv_append_zero1_toNat {n : Nat} (a : BitVec n) :
    (a ++ 0#1).toNat = 2 * a.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.pow_one]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero]
  omega

private theorem bv_zext1_toNat {n : Nat} (a : BitVec n) :
    (0#1 ++ a).toNat = a.toNat := by
  simp [BitVec.toNat_append]

private theorem div_pow2_step1 (n m : Nat) :
    n / 2 ^ m = 2 * (n / 2 ^ (m + 1)) + (n % 2 ^ (m + 1)) / 2 ^ m := by
  have hp : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have h1 : 2 ^ m * (2 * (n / 2 ^ (m + 1))) + n % 2 ^ (m + 1) = n := by
    calc 2 ^ m * (2 * (n / 2 ^ (m + 1))) + n % 2 ^ (m + 1)
        = (2 ^ m * 2) * (n / 2 ^ (m + 1)) + n % 2 ^ (m + 1) := by rw [Nat.mul_assoc]
      _ = 2 ^ (m + 1) * (n / 2 ^ (m + 1)) + n % 2 ^ (m + 1) := by rw [← hp]
      _ = n := Nat.div_add_mod n (2 ^ (m + 1))
  calc n / 2 ^ m
      = (2 ^ m * (2 * (n / 2 ^ (m + 1))) + n % 2 ^ (m + 1)) / 2 ^ m := by rw [h1]
    _ = 2 * (n / 2 ^ (m + 1)) + (n % 2 ^ (m + 1)) / 2 ^ m := Nat.mul_add_div hpos _ _

private theorem mod_pow2_step1 (n m : Nat) :
    n % 2 ^ m = (n % 2 ^ (m + 1)) % 2 ^ m := by
  rw [Nat.pow_succ, Nat.mod_mul_right_mod]

theorem divInv_zero (neg : Bool) (mag den : Nat) (hmag : mag < 2 ^ 63) (hden0 : 0 < den) (hden : den < 2 ^ 63) :
    DivInv neg mag den 0
      { busy := true, neg := neg, dbz := false, valid := false, fault := false,
        iter := 0#6, divis := BitVec.ofNat 64 den, divid := BitVec.ofNat 64 mag,
        quot := 0#63, rem := 0#64, res := 0#64 } := by
  refine ⟨by omega, rfl, rfl, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : den < 2 ^ 64)]
  · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mag < 2 ^ 64)]
  · simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
    exact (Nat.div_eq_of_lt (by omega)).symm
  · simpa using hden0

theorem divInv_step (neg : Bool) (mag den k : Nat)
    (hmag : mag < 2 ^ 63) (hden0 : 0 < den) (hden : den < 2 ^ 63)
    (hk : k < 63) (d : DivRegs) (hinv : DivInv neg mag den k d) :
    DivInv neg mag den (k + 1) (divBusyStep d) := by
  rcases hinv with ⟨_, hneg, hdbz, hdivis, hlt, hdivid, hqr, hremLt⟩
  rcases hlt (by omega) with ⟨hbusy, hvalid, hfault, hiter⟩
  have hm : 64 - k = (63 - k) + 1 := by omega
  have hpow63 : 2 ^ 63 = 2 ^ (63 - k) * 2 ^ k := by
    rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
  have htop : (d.divid.getLsbD 63).toNat = (mag % 2 ^ (64 - k)) / 2 ^ (63 - k) := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rw [hdivid, hpow63, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos k)]
    have hlt2 : (mag % 2 ^ (64 - k)) / 2 ^ (63 - k) < 2 := by
      have hmodlt := Nat.mod_lt mag (Nat.two_pow_pos (64 - k))
      have hp2 : 2 ^ (64 - k) = 2 * 2 ^ (63 - k) := by rw [hm, Nat.pow_succ]; omega
      exact Nat.div_lt_of_lt_mul (by omega)
    generalize (mag % 2 ^ (64 - k)) / 2 ^ (63 - k) = b at hlt2 ⊢
    match b with | 0 => rfl | 1 => rfl | _ + 2 => omega
  have hsr : (d.rem ++ BitVec.ofBool (d.divid.getLsbD 63)).toNat =
      2 * d.rem.toNat + (d.divid.getLsbD 63).toNat := bv_append1_toNat d.rem _
  have hdv65 : (0#1 ++ d.divis).toNat = den := by rw [bv_zext1_toNat, hdivis]
  have hdividNext : (d.divid.extractLsb' 0 63 ++ 0#1).toNat =
      (mag % 2 ^ (64 - (k + 1))) * 2 ^ (k + 1) := by
    rw [bv_append_zero1_toNat]
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
    rw [hdivid, hpow63, Nat.mul_mod_mul_right]
    have h63 : 64 - (k + 1) = 63 - k := by omega
    rw [h63, hm, ← mod_pow2_step1 mag (63 - k)]
    have hp : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    calc 2 * (mag % 2 ^ (63 - k) * 2 ^ k)
        = (mag % 2 ^ (63 - k)) * (2 * 2 ^ k) := by rw [Nat.mul_left_comm]
      _ = (mag % 2 ^ (63 - k)) * 2 ^ (k + 1) := by rw [hp]
  have hprefixStep : mag / 2 ^ (64 - (k + 1)) =
      2 * (d.quot.toNat * den + d.rem.toNat) + (d.divid.getLsbD 63).toNat := by
    have h63 : 64 - (k + 1) = 63 - k := by omega
    rw [h63, htop, hqr, hm]
    exact div_pow2_step1 mag (63 - k)
  have hbitLt : (d.divid.getLsbD 63).toNat < 2 := by cases d.divid.getLsbD 63 <;> decide
  have hiterNe : (d.iter == 63#6) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro heq
    have : d.iter.toNat = 63 := by rw [heq]; rfl
    omega
  have hiterInc : (d.iter + 1#6).toNat = k + 1 := by
    rw [BitVec.toNat_add, hiter]; simp only [BitVec.toNat_ofNat]; omega
  -- Bound `2 * d.quot.toNat + 1 < 2^63` because `(k + 1) ≤ 63` => `mag / 2^(64 - (k+1)) < 2^62`!
  have hmagDivLt : mag / 2 ^ (64 - (k + 1)) < 2 ^ 62 := by
    have hpow : 2 ^ (64 - (k + 1)) ≥ 2 := by
      have : 1 ≤ 64 - (k + 1) := by omega
      have := Nat.pow_le_pow_right (by omega : 0 < 2) this
      simpa using this
    exact Nat.div_lt_of_lt_mul (by omega)
  have hge_iff : decide ((0#1 ++ d.divis) ≤ (d.rem ++ BitVec.ofBool (d.divid.getLsbD 63))) =
      decide (den ≤ 2 * d.rem.toNat + (d.divid.getLsbD 63).toNat) := by
    simp only [BitVec.le_def, hdv65, hsr]
  dsimp only [divBusyStep]
  simp only [hiterNe, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by omega, hneg, hdbz, hdivis, fun _ => ⟨rfl, hvalid, hfault, hiterInc⟩, hdividNext, ?_, ?_⟩
  · -- `quot' * den + rem' = prefix(k + 1)`
    by_cases hge : den ≤ 2 * d.rem.toNat + (d.divid.getLsbD 63).toNat
    · have hgeB : decide ((0#1 ++ d.divis) ≤ (d.rem ++ BitVec.ofBool (d.divid.getLsbD 63))) = true := by
        rw [hge_iff]; exact decide_eq_true hge
      dsimp only; rw [hgeB]
      simp only [↓reduceIte, BitVec.truncate, BitVec.toNat_setWidth, bv_append1_toNat, Bool.toNat_true]
      have hsub : ((d.rem ++ BitVec.ofBool (d.divid.getLsbD 63)) - (0#1 ++ d.divis)).toNat =
          2 * d.rem.toNat + (d.divid.getLsbD 63).toNat - den := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hdv65, hsr]; exact hge), hsr, hdv65]
      have hqLt : 2 * d.quot.toNat + 1 < 2 ^ 63 := by
        have hmul : (2 * d.quot.toNat + 1) * den ≤ 2 * (d.quot.toNat * den + d.rem.toNat) + (d.divid.getLsbD 63).toNat := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
        have : 2 * d.quot.toNat + 1 ≤ (2 * d.quot.toNat + 1) * den := Nat.le_mul_of_pos_right _ hden0
        omega
      rw [hsub, Nat.mod_eq_of_lt hqLt, Nat.mod_eq_of_lt (by omega), hprefixStep]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_add]
      omega
    · have hgeB : decide ((0#1 ++ d.divis) ≤ (d.rem ++ BitVec.ofBool (d.divid.getLsbD 63))) = false := by
        rw [hge_iff]; exact decide_eq_false hge
      dsimp only; rw [hgeB]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.truncate, BitVec.toNat_setWidth, bv_append1_toNat, Bool.toNat_false, Nat.add_zero]
      have hqLt : 2 * d.quot.toNat < 2 ^ 63 := by
        have : 2 * d.quot.toNat ≤ 2 * d.quot.toNat * den := Nat.le_mul_of_pos_right _ hden0
        have : 2 * d.quot.toNat * den = 2 * (d.quot.toNat * den) := Nat.mul_assoc _ _ _
        omega
      rw [Nat.mod_eq_of_lt hqLt, Nat.mod_eq_of_lt (by omega), hprefixStep]
      rw [Nat.mul_assoc, Nat.mul_add]
      omega
  · -- `rem' < den`
    by_cases hge : den ≤ 2 * d.rem.toNat + (d.divid.getLsbD 63).toNat
    · have hgeB : decide ((0#1 ++ d.divis) ≤ (d.rem ++ BitVec.ofBool (d.divid.getLsbD 63))) = true := by
        rw [hge_iff]; exact decide_eq_true hge
      dsimp only; rw [hgeB]
      simp only [↓reduceIte, BitVec.truncate, BitVec.toNat_setWidth]
      have hsub : ((d.rem ++ BitVec.ofBool (d.divid.getLsbD 63)) - (0#1 ++ d.divis)).toNat =
          2 * d.rem.toNat + (d.divid.getLsbD 63).toNat - den := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hdv65, hsr]; exact hge), hsr, hdv65]
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hgeB : decide ((0#1 ++ d.divis) ≤ (d.rem ++ BitVec.ofBool (d.divid.getLsbD 63))) = false := by
        rw [hge_iff]; exact decide_eq_false hge
      dsimp only; rw [hgeB]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.truncate, BitVec.toNat_setWidth, hsr]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

theorem divBusyIter_inv (neg : Bool) (mag den k m : Nat)
    (hmag : mag < 2 ^ 63) (hden0 : 0 < den) (hden : den < 2 ^ 63)
    (hkm : k + m ≤ 63) (d : DivRegs) (hinv : DivInv neg mag den k d) :
    DivInv neg mag den (k + m) (divBusyIter m d) := by
  induction m generalizing k d with
  | zero => exact hinv
  | succ m ih =>
    have h1 := divInv_step neg mag den k hmag hden0 hden (by omega) d hinv
    have h2 := ih (k + 1) (by omega) (divBusyStep d) h1
    have heq : k + 1 + m = k + (m + 1) := by omega
    rw [heq] at h2
    exact h2

/-- Helper: `divBusyIter 64 d = divBusyStep (divBusyIter 63 d)`. -/
private theorem divBusyIter_succ_right (n : Nat) (d : DivRegs) :
    divBusyIter (n + 1) d = divBusyStep (divBusyIter n d) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => exact ih (divBusyStep d)

/-- **64-Cycle Exact RNE Division Theorem**:
    For EVERY signed 64-bit numerator `num` (`num.toInt ≠ -2^63`, i.e., `|num.toInt| < 2^63`)
    and positive denominator `den` (`0 < den.toNat < 2^63`), loading `divider` and running
    64 busy cycles produces `busy = false, valid = true, fault = false` and
    `res.toInt = Spec.tpRound num.toInt (Int.ofNat den.toNat)`! -/
theorem div_64_cycles_exact (num den : BitVec 64)
    (hnum : num.toInt.natAbs < 2 ^ 63)
    (hden0 : 0 < den.toNat) (hden : den.toNat < 2 ^ 63) :
    let d0 : DivRegs :=
      { busy := true, neg := num.getLsbD 63, dbz := (den == 0#64), valid := false, fault := false,
        iter := 0#6, divis := den, divid := if num.getLsbD 63 then -num else num,
        quot := 0#63, rem := 0#64, res := 0#64 }
    let d64 := divBusyIter 64 d0
    d64.busy = false ∧ d64.valid = true ∧ d64.fault = false ∧
    d64.res.toInt = tpRound num.toInt (Int.ofNat den.toNat) := by
  intro d0 d64
  have hdbz0 : (den == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h0; rw [h0] at hden0; simp at hden0
  have hnegIff : num.getLsbD 63 = decide (num.toInt < 0) := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    have hlt := num.isLt
    unfold BitVec.toInt
    by_cases h : 2 * num.toNat < 2 ^ 64
    · have hdiv : num.toNat / 2 ^ 63 = 0 := by omega
      simp [h, hdiv]
    · have hdiv : num.toNat / 2 ^ 63 = 1 := by omega
      simp [h, hdiv]; omega
  have hmagEq : (if num.getLsbD 63 then -num else num) = BitVec.ofNat 64 num.toInt.natAbs := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : num.toInt.natAbs < 2 ^ 64)]
    have hlt := num.isLt
    by_cases h : num.toInt < 0
    · have h63 : num.getLsbD 63 = true := by rw [hnegIff]; exact decide_eq_true h
      simp only [h63, ↓reduceIte, BitVec.toNat_neg]
      have hge : ¬ (2 * num.toNat < 2 ^ 64) := by
        unfold BitVec.toInt at h; split at h <;> omega
      have htoInt : num.toInt = (num.toNat : Int) - (2 ^ 64 : Int) := by
        unfold BitVec.toInt; simp [hge]
      have hpos : 0 < num.toNat := by omega
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have h63 : num.getLsbD 63 = false := by rw [hnegIff]; exact decide_eq_false h
      simp only [h63, Bool.false_eq_true, ↓reduceIte]
      have hlt2 : 2 * num.toNat < 2 ^ 64 := by
        unfold BitVec.toInt at h; split at h <;> omega
      have htoInt : num.toInt = (num.toNat : Int) := by
        unfold BitVec.toInt; simp [hlt2]
      omega
  have hd0Eq : d0 =
      { busy := true, neg := num.getLsbD 63, dbz := false, valid := false, fault := false,
        iter := 0#6, divis := BitVec.ofNat 64 den.toNat, divid := BitVec.ofNat 64 num.toInt.natAbs,
        quot := 0#63, rem := 0#64, res := 0#64 } := by
    dsimp only [d0]
    rw [hdbz0, hmagEq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- Run 63 steps via `divBusyIter_inv`
  have h63 := divBusyIter_inv (num.getLsbD 63) num.toInt.natAbs den.toNat 0 63
    hnum hden0 hden (by omega) d0 (hd0Eq ▸ divInv_zero (num.getLsbD 63) num.toInt.natAbs den.toNat hnum hden0 hden)
  let d63 := divBusyIter 63 d0
  have hd64Eq : d64 = divBusyStep d63 := divBusyIter_succ_right 63 d0
  rcases h63 with ⟨_, hneg63, hdbz63, hdivis63, hlt63, hdivid63, hqr63, hremLt63⟩
  rcases hlt63 (by omega) with ⟨hbusy63, _, _, hiter63⟩
  have hiterLast : (d63.iter == 63#6) = true := by
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; exact hiter63
  -- Analyze the 64th (final) step `divBusyStep d63`
  have htop : (d63.divid.getLsbD 63).toNat = num.toInt.natAbs % 2 := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    simp only [Nat.zero_add] at hdivid63
    rw [hdivid63, Nat.mul_div_cancel _ (Nat.two_pow_pos 63)]
    have hlt2 := Nat.mod_lt num.toInt.natAbs (by omega : 0 < 2)
    generalize num.toInt.natAbs % 2 = b at hlt2 ⊢
    match b with | 0 => rfl | 1 => rfl | _ + 2 => omega
  have hsr : (d63.rem ++ BitVec.ofBool (d63.divid.getLsbD 63)).toNat =
      2 * d63.rem.toNat + num.toInt.natAbs % 2 := by
    rw [bv_append1_toNat, htop]
  have hdv65 : (0#1 ++ d63.divis).toNat = den.toNat := by rw [bv_zext1_toNat, hdivis63]
  have hmagFull : num.toInt.natAbs =
      2 * (d63.quot.toNat * den.toNat + d63.rem.toNat) + num.toInt.natAbs % 2 := by
    simp only [Nat.zero_add] at hqr63
    have h1 : num.toInt.natAbs / 2 = d63.quot.toNat * den.toNat + d63.rem.toNat := by
      simpa using hqr63.symm
    omega
  -- Compute exact `q = mag / den` and `r = mag % den` from `shiftedQuot` and `reducedRem`!
  let ge : Bool := decide ((0#1 ++ d63.divis) ≤ (d63.rem ++ BitVec.ofBool (d63.divid.getLsbD 63)))
  let reducedRem : BitVec 65 :=
    if ge then (d63.rem ++ BitVec.ofBool (d63.divid.getLsbD 63)) - (0#1 ++ d63.divis)
    else (d63.rem ++ BitVec.ofBool (d63.divid.getLsbD 63))
  let shiftedQuot : BitVec 64 := d63.quot ++ BitVec.ofBool ge
  have hqrFinal : shiftedQuot.toNat * den.toNat + reducedRem.toNat = num.toInt.natAbs ∧
      reducedRem.toNat < den.toNat := by
    have hge_iff : ge = decide (den.toNat ≤ 2 * d63.rem.toNat + num.toInt.natAbs % 2) := by
      dsimp only [ge]; simp only [BitVec.le_def, hdv65, hsr]
    have hmod2 : num.toInt.natAbs % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases hge : den.toNat ≤ 2 * d63.rem.toNat + num.toInt.natAbs % 2
    · have hgeT : ge = true := by rw [hge_iff]; exact decide_eq_true hge
      have hq : shiftedQuot.toNat = 2 * d63.quot.toNat + 1 := by
        dsimp only [shiftedQuot]; rw [hgeT, bv_append1_toNat]; rfl
      have hr : reducedRem.toNat = 2 * d63.rem.toNat + num.toInt.natAbs % 2 - den.toNat := by
        dsimp only [reducedRem]; rw [hgeT]; simp only [↓reduceIte]
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hdv65, hsr]; exact hge), hsr, hdv65]
      have hrLt : d63.rem.toNat < den.toNat := hremLt63
      rw [hq, hr, hmagFull, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_add]
      omega
    · have hgeF : ge = false := by rw [hge_iff]; exact decide_eq_false hge
      have hq : shiftedQuot.toNat = 2 * d63.quot.toNat := by
        dsimp only [shiftedQuot]; rw [hgeF, bv_append1_toNat]; simp
      have hr : reducedRem.toNat = 2 * d63.rem.toNat + num.toInt.natAbs % 2 := by
        dsimp only [reducedRem]; rw [hgeF]; simp only [Bool.false_eq_true, ↓reduceIte, hsr]
      rw [hq, hr, hmagFull, Nat.mul_assoc, Nat.mul_add]
      omega
  -- By uniqueness of Euclidean division: `shiftedQuot.toNat = mag / den` and `reducedRem.toNat = mag % den`!
  have hquotEq : shiftedQuot.toNat = num.toInt.natAbs / den.toNat := by
    have h1 := hqrFinal.1
    have h2 := hqrFinal.2
    have hdiv := Nat.div_add_mod num.toInt.natAbs den.toNat
    have hmod := Nat.mod_lt num.toInt.natAbs hden0
    calc shiftedQuot.toNat
        = (den.toNat * shiftedQuot.toNat + reducedRem.toNat) / den.toNat := by
          rw [Nat.mul_add_div hden0, Nat.div_eq_of_lt h2, Nat.add_zero]
      _ = num.toInt.natAbs / den.toNat := by rw [Nat.mul_comm, h1]
  have hremEq : reducedRem.toNat = num.toInt.natAbs % den.toNat := by
    have h1 := hqrFinal.1
    have h2 := hqrFinal.2
    calc reducedRem.toNat
        = (den.toNat * shiftedQuot.toNat + reducedRem.toNat) % den.toNat := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
      _ = num.toInt.natAbs % den.toNat := by rw [Nat.mul_comm, h1]
  -- Now verify `twiceRem`, `roundUp`, `roundedMag`, and final signed `res`!
  have htwice : (reducedRem.extractLsb' 0 64 ++ 0#1).toNat = 2 * (num.toInt.natAbs % den.toNat) := by
    rw [bv_append_zero1_toNat]
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
    rw [hremEq, Nat.mod_eq_of_lt (by have := Nat.mod_lt num.toInt.natAbs hden0; omega)]
  have hqOdd : shiftedQuot.getLsbD 0 = (num.toInt.natAbs / den.toNat % 2 == 1) := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod, hquotEq]
    have hlt2 := Nat.mod_lt (num.toInt.natAbs / den.toNat) (by omega : 0 < 2)
    generalize num.toInt.natAbs / den.toNat % 2 = m at hlt2 ⊢
    match m with | 0 => rfl | 1 => rfl | _ + 2 => omega
  let roundUp : Bool :=
    decide ((0#1 ++ d63.divis) < (reducedRem.extractLsb' 0 64 ++ 0#1)) ||
    (((reducedRem.extractLsb' 0 64 ++ 0#1) == (0#1 ++ d63.divis)) && shiftedQuot.getLsbD 0)
  have hroundUpEq : roundUp =
      (decide (2 * (num.toInt.natAbs % den.toNat) > den.toNat) ||
       (decide (2 * (num.toInt.natAbs % den.toNat) = den.toNat) && (num.toInt.natAbs / den.toNat % 2 == 1))) := by
    dsimp only [roundUp]
    have hlt : decide ((0#1 ++ d63.divis) < (reducedRem.extractLsb' 0 64 ++ 0#1)) =
        decide (2 * (num.toInt.natAbs % den.toNat) > den.toNat) := by
      simp only [BitVec.lt_def, hdv65, htwice]
    have heq : ((reducedRem.extractLsb' 0 64 ++ 0#1) == (0#1 ++ d63.divis)) =
        decide (2 * (num.toInt.natAbs % den.toNat) = den.toNat) := by
      cases h : ((reducedRem.extractLsb' 0 64 ++ 0#1) == (0#1 ++ d63.divis))
      · simp only [beq_eq_false_iff_ne, ne_eq] at h
        have hne : 2 * (num.toInt.natAbs % den.toNat) ≠ den.toNat := by
          intro he; apply h; apply BitVec.eq_of_toNat_eq; rw [htwice, hdv65, he]
        simp [hne]
      · simp only [beq_iff_eq] at h
        have he : 2 * (num.toInt.natAbs % den.toNat) = den.toNat := by
          rw [← htwice, ← hdv65, h]
        simp [he]
    rw [hlt, heq, hqOdd]
  -- Check `qRounded < 2^63` so neither `roundedMag` nor `-roundedMag` overflows 64-bit signed!
  let q := num.toInt.natAbs / den.toNat
  let r := num.toInt.natAbs % den.toNat
  let qRounded : Nat :=
    if 2 * r > den.toNat then q + 1
    else if 2 * r < den.toNat then q
    else if q % 2 == 1 then q + 1
    else q
  have hqBnd : qRounded < 2 ^ 63 := by
    have hqLe : q ≤ num.toInt.natAbs := Nat.div_le_self _ _
    by_cases hd1 : den.toNat = 1
    · have hr0 : r = 0 := by dsimp only [r]; rw [hd1]; exact Nat.mod_one _
      have : qRounded = q := by dsimp only [qRounded]; simp [hr0, hd1]
      omega
    · have hd2 : 2 ≤ den.toNat := by omega
      have hqHalf : q ≤ num.toInt.natAbs / 2 := Nat.div_le_div_left hd2 (by omega)
      dsimp only [qRounded]
      split
      · omega
      · split
        · omega
        · split <;> omega
  have hroundedEq : (shiftedQuot + (if roundUp then 1#64 else 0#64)).toNat = qRounded := by
    rw [BitVec.toNat_add, hquotEq, hroundUpEq]
    dsimp only [qRounded, q, r]
    by_cases hgt : 2 * (num.toInt.natAbs % den.toNat) > den.toNat
    · simp only [hgt, decide_true, Bool.true_or, ↓reduceIte, BitVec.toNat_ofNat]
      have : num.toInt.natAbs / den.toNat + 1 < 2 ^ 64 := by
        have : qRounded = num.toInt.natAbs / den.toNat + 1 := by simp [qRounded, q, r, hgt]
        omega
      have h1lt : (1 : Nat) % 2 ^ 64 = 1 := rfl
      rw [h1lt]
      exact Nat.mod_eq_of_lt this
    · by_cases hlt : 2 * (num.toInt.natAbs % den.toNat) < den.toNat
      · have hne : ¬ (2 * (num.toInt.natAbs % den.toNat) = den.toNat) := by omega
        simp only [hgt, hlt, hne, decide_false, Bool.false_or, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
        have : num.toInt.natAbs / den.toNat < 2 ^ 64 := by omega
        exact Nat.mod_eq_of_lt this
      · have heq : 2 * (num.toInt.natAbs % den.toNat) = den.toNat := by omega
        simp only [hgt, hlt, decide_false, Bool.false_or, ↓reduceIte]
        simp only [heq, decide_true, Bool.true_and]
        cases hodd : (num.toInt.natAbs / den.toNat % 2 == 1)
        · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
          exact Nat.mod_eq_of_lt (by omega)
        · simp only [↓reduceIte, BitVec.toNat_ofNat]
          have hq1 : qRounded = num.toInt.natAbs / den.toNat + 1 := by
            simp [qRounded, q, r, hgt, hlt, hodd]
          have h1lt : (1 : Nat) % 2 ^ 64 = 1 := rfl
          rw [h1lt]
          exact Nat.mod_eq_of_lt (by omega)
  -- Assemble all 4 conclusions
  rw [hd64Eq]
  dsimp only [divBusyStep]
  simp only [hiterLast, Bool.not_true, ↓reduceIte]
  refine ⟨trivial, trivial, hdbz63, ?_⟩
  rw [hdbz63]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Compare `finalRes.toInt` with `tpRound num.toInt (Int.ofNat den.toNat)`
  have htpDen : (max (1 : Int) (Int.ofNat den.toNat)).toNat = den.toNat := by
    simp only [Int.ofNat_eq_natCast]; omega
  unfold tpRound
  simp only [htpDen]
  change (if d63.neg = true then -(shiftedQuot + if roundUp = true then 1#64 else 0#64)
          else shiftedQuot + if roundUp = true then 1#64 else 0#64).toInt =
         if num.toInt < 0 then -Int.ofNat qRounded else Int.ofNat qRounded
  rw [hneg63, hnegIff]
  by_cases hneg : num.toInt < 0
  · simp only [hneg, decide_true, ↓reduceIte]
    have hrm := hroundedEq
    let rm := shiftedQuot + if roundUp = true then 1#64 else 0#64
    change (-rm).toInt = -Int.ofNat qRounded
    by_cases hq0 : qRounded = 0
    · have hrm0 : rm = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrm, hq0]; rfl)
      rw [hrm0, hq0]; rfl
    · have hnegNat : (-rm).toNat = 2 ^ 64 - qRounded := by
        rw [BitVec.toNat_neg, hrm]
        exact Nat.mod_eq_of_lt (by omega)
      unfold BitVec.toInt
      rw [hnegNat]
      have hge : ¬ (2 * (2 ^ 64 - qRounded) < 2 ^ 64) := by omega
      simp only [hge, ↓reduceIte, Int.ofNat_eq_natCast]
      omega
  · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
    unfold BitVec.toInt
    rw [hroundedEq]
    have hlt2 : 2 * qRounded < 2 ^ 64 := by omega
    simp only [hlt2, ↓reduceIte]
    rfl

end Stories260k.Proof.DivUnit
