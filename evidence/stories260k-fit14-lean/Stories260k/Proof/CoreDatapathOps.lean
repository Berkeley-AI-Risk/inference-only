/-
  Gate-level combinational datapath equivalence & 3-state X-isolation proofs (Part 2):
  `w10B` (`arg2[15:0]`), `mulInputs` (`mulA_lo`, `mulA_hi`, `mulB`), `expClamp`,
  `rootLoad`, `divLoad`, `simpleAddSub`, and `simple_value_d[63:0]` (all 10 fast ops).
-/

import Std.Tactic.BVDecide
import Stories260k.Proof.CoreDatapathMux

namespace Stories260k.Proof.CoreDatapathOps

open Stories260k Stories260k.Primitives Stories260k.Netlist
open Stories260k.Generated.Service
open Stories260k.Proof.ConeEngine Stories260k.Proof.ArithCommon
open Stories260k.Proof.CoreControl Stories260k.Proof.CoreDatapathCones
open Stories260k.Proof.CoreDatapathMux

/-! ## 7. `w10B` (`arg2[15:0]`), `mulA_lo`, `mulA_hi`, `mulB` (3-State X-Isolated) -/

private theorem w10B_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < w10BConeCells.size), CombCellEq st W w10BConeCells[j])
    (pc : BitVec 8) (hpc : pc < 104#8) (ii : BitVec 9)
    (x n rotary kc0 kc1 vc0 vc1 : BitVec 16) (kcSel vcSel : Bool)
    (attLo gateLo : BitVec 16)
    (xK nK rotaryK kc0K kc1K vc0K vc1K kcSelK vcSelK attK gateK : Bool)
    (hk : dpArg2Known pc xK nK rotaryK kc0K kc1K vc0K vc1K kcSel kcSelK vcSel vcSelK attK gateK = true)
    (hpcW : wireBitsEq W ctrlPcWires pc) (hiiW : wireBitsEq W ctrlIiWires ii)
    (hX : wireBitsDual W xRdWires x xK) (hN : wireBitsDual W nRdWires n nK)
    (hRot : wireBitsDual W rotaryRdWires rotary rotaryK)
    (hKc0 : wireBitsDual W kc0RdWires kc0 kc0K) (hKc1 : wireBitsDual W kc1RdWires kc1 kc1K)
    (hVc0 : wireBitsDual W vc0RdWires vc0 vc0K) (hVc1 : wireBitsDual W vc1RdWires vc1 vc1K)
    (hKcSel : ofDual kcSel kcSelK ≤ W.getD 3675 .x) (hVcSel : ofDual vcSel vcSelK ≤ W.getD 3672 .x)
    (hAtt : wireBitsDual W (attRdWires.extract 0 16) attLo attK)
    (hGate : wireBitsDual W (gateRdWires.extract 0 16) gateLo gateK) :
    wireBitsEq W dpW10BWires
      (if pc == 3#8 || pc == 60#8 || pc == 91#8 then x
       else if pc == 4#8 || pc == 61#8 || pc == 92#8 then 256#16
       else if pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 68#8 || pc == 72#8 || pc == 99#8 then n
       else if pc == 23#8 || pc == 25#8 || pc == 31#8 || pc == 33#8 then rotary
       else if pc == 43#8 then (if kcSel then kc1 else kc0)
       else if pc == 51#8 then (if vcSel then vc1 else vc0)
       else if pc == 54#8 then attLo
       else if pc == 85#8 then gateLo
       else if pc == 102#8 then ii.zeroExtend 16
       else 0#16) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

theorem core_w10B_equiv (st : CircuitState) (rst rx : Bool)
    (pc : BitVec 8) (hpc : pc < 104#8) (ii : BitVec 9) (lat : CoreReadLatches)
    (hk : dpArg2KnownSpec pc lat = true)
    (hpcW : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) ctrlPcWires pc)
    (hiiW : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) ctrlIiWires ii)
    (hlat : CoreReadLatchesHw (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) lat) :
    wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      dpW10BWires ((dpArg2Spec pc ii lat).extractLsb' 0 16) := by
  rcases hlat with ⟨_, _, _, _, _, _, _, _, _, _, hX, hN, _, _, _, _, _, _, _, _, hAtt, hGate, _, _, hRot, hKc0, hKc1, hVc0, hVc1, hKcSel, hVcSel, _, _⟩
  have hC := checkConeCells_sound serviceNetlist w10BConeIndices w10BConeCells
    serviceNetlist_ssa w10BConeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have h := w10B_core st _ hC pc hpc ii lat.x lat.n lat.rotary lat.kc0 lat.kc1 lat.vc0 lat.vc1
    lat.kcSel lat.vcSel (lat.att.extractLsb' 0 16) (lat.gate.extractLsb' 0 16)
    lat.xK lat.nK lat.rotaryK lat.kc0K lat.kc1K lat.vc0K lat.vc1K lat.kcSelK lat.vcSelK lat.attK lat.gateK
    hk hpcW hiiW hX hN hRot hKc0 hKc1 hVc0 hVc1 hKcSel hVcSel
    (wireBitsDual_slice hAtt 0 16 (by omega)) (wireBitsDual_slice hGate 0 16 (by omega))
  have heq : (if pc == 3#8 || pc == 60#8 || pc == 91#8 then lat.x
       else if pc == 4#8 || pc == 61#8 || pc == 92#8 then 256#16
       else if pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 68#8 || pc == 72#8 || pc == 99#8 then lat.n
       else if pc == 23#8 || pc == 25#8 || pc == 31#8 || pc == 33#8 then lat.rotary
       else if pc == 43#8 then (if lat.kcSel then lat.kc1 else lat.kc0)
       else if pc == 51#8 then (if lat.vcSel then lat.vc1 else lat.vc0)
       else if pc == 54#8 then lat.att.extractLsb' 0 16
       else if pc == 85#8 then lat.gate.extractLsb' 0 16
       else if pc == 102#8 then ii.zeroExtend 16
       else 0#16) = (dpArg2Spec pc ii lat).extractLsb' 0 16 := by
    unfold dpArg2Spec dpArg2Val
    simp only [ite_extractLsb', extractLsb'_signExtend_eq16,
      extractLsb'_signExtend_lo (n := 40) _ (by omega),
      extractLsb'_signExtend_lo (n := 56) _ (by omega),
      extractLsb'_zeroExtend_lo16]
    have h77 : (1073741824#64).extractLsb' 0 16 = 0#16 := by decide
    have h4 : (256#64).extractLsb' 0 16 = 256#16 := by decide
    have h0 : (0#64).extractLsb' 0 16 = 0#16 := by decide
    rw [h77, h4, h0]
    cases h : (pc == 77#8)
    · simp
    · have h77eq : pc = 77#8 := beq_iff_eq.mp h
      subst h77eq; rfl
  rwa [heq] at h

abbrev isMulOnlyPc (pc : BitVec 8) : Bool :=
  pc == 6#8 || pc == 7#8 || pc == 22#8 || pc == 24#8 || pc == 30#8 || pc == 32#8 || pc == 44#8 ||
  pc == 63#8 || pc == 64#8 || pc == 78#8 || pc == 79#8 || pc == 81#8 || pc == 94#8 || pc == 95#8

private theorem mulALo_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < mulALoConeCells.size), CombCellEq st W mulALoConeCells[j])
    (pc : BitVec 8) (hgen : isMultiplyPc pc = true) (hnw10 : isW10Pc pc = false)
    (arg0Lo arg1Lo : BitVec 26)
    (hpcW : wireBitsEq W ctrlPcWires pc)
    (ha0 : wireBitsEq W (dpArg0Wires.extract 0 26) arg0Lo)
    (ha1 : wireBitsEq W (dpArg1Wires.extract 0 26) arg1Lo) :
    wireBitsEq W dpMulALoWires (if isMulOnlyPc pc then arg0Lo else arg1Lo) := by
  unpack_wire_bits
  unroll_cone_2state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem mulAHi_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < mulAHiConeCells.size), CombCellEq st W mulAHiConeCells[j])
    (pc : BitVec 8) (hgen : isMultiplyPc pc = true) (hnw10 : isW10Pc pc = false)
    (arg0Hi arg1Hi : BitVec 21)
    (hpcW : wireBitsEq W ctrlPcWires pc)
    (ha0 : wireBitsEq W (dpArg0Wires.extract 26 47) arg0Hi)
    (ha1 : wireBitsEq W (dpArg1Wires.extract 26 47) arg1Hi) :
    wireBitsEq W dpMulAHiWires (if isMulOnlyPc pc then arg0Hi else arg1Hi) := by
  unpack_wire_bits
  unroll_cone_2state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem mulB_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < mulBConeCells.size), CombCellEq st W mulBConeCells[j])
    (pc : BitVec 8) (hgen : isMultiplyPc pc = true) (hnw10 : isW10Pc pc = false)
    (arg1Lo33 : BitVec 33) (arg2Lo16 : BitVec 16)
    (xS nS rotS kc0S kc1S vc0S vc1S kcSel vcSel : Bool)
    (attHi gateHi : BitVec 17)
    (xK nK rotK kc0K kc1K vc0K vc1K kcSelK vcSelK attK gateK : Bool)
    (hk : (if isMulOnlyPc pc then true
           else dpArg2Known pc xK nK rotK kc0K kc1K vc0K vc1K kcSel kcSelK vcSel vcSelK attK gateK) = true)
    (harg2LoEq : isMulOnlyPc pc = false →
      arg2Lo16.getLsbD 15 =
        (if pc == 3#8 || pc == 60#8 || pc == 91#8 then xS
         else if pc == 4#8 || pc == 61#8 || pc == 92#8 then false
         else if pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 68#8 || pc == 72#8 || pc == 99#8 then nS
         else if pc == 23#8 || pc == 25#8 || pc == 31#8 || pc == 33#8 then rotS
         else if pc == 43#8 then (if kcSel then kc1S else kc0S)
         else if pc == 51#8 then (if vcSel then vc1S else vc0S)
         else arg2Lo16.getLsbD 15))
    (hpcW : wireBitsEq W ctrlPcWires pc)
    (ha1 : wireBitsEq W (dpArg1Wires.extract 0 33) arg1Lo33)
    (hw10 : wireBitsDual W dpW10BWires arg2Lo16 (!isMulOnlyPc pc))
    (hXS : ofDual xS xK ≤ W.getD (xRdWires.getD 15 0) .x)
    (hNS : ofDual nS nK ≤ W.getD (nRdWires.getD 15 0) .x)
    (hRotS : ofDual rotS rotK ≤ W.getD (rotaryRdWires.getD 15 0) .x)
    (hKc0S : ofDual kc0S kc0K ≤ W.getD (kc0RdWires.getD 15 0) .x)
    (hKc1S : ofDual kc1S kc1K ≤ W.getD (kc1RdWires.getD 15 0) .x)
    (hVc0S : ofDual vc0S vc0K ≤ W.getD (vc0RdWires.getD 15 0) .x)
    (hVc1S : ofDual vc1S vc1K ≤ W.getD (vc1RdWires.getD 15 0) .x)
    (hKcSel : ofDual kcSel kcSelK ≤ W.getD 3675 .x)
    (hVcSel : ofDual vcSel vcSelK ≤ W.getD 3672 .x)
    (hAttHi : wireBitsDual W (attRdWires.extract 16 33) attHi attK)
    (hGateHi : wireBitsDual W (gateRdWires.extract 16 33) gateHi gateK) :
    wireBitsEq W dpMulBWires
      (if isMulOnlyPc pc then arg1Lo33
       else if pc == 54#8 then attHi ++ arg2Lo16
       else if pc == 85#8 then gateHi ++ arg2Lo16
       else arg2Lo16.signExtend 33) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem mulArg2LoSign_eq (pc : BitVec 8) (ii : BitVec 9) (lat : CoreReadLatches) :
    ((dpArg2Spec pc ii lat).extractLsb' 0 16).getLsbD 15 =
      (if pc == 3#8 || pc == 60#8 || pc == 91#8 then lat.x.getLsbD 15
       else if pc == 4#8 || pc == 61#8 || pc == 92#8 then false
       else if pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 68#8 || pc == 72#8 || pc == 99#8 then lat.n.getLsbD 15
       else if pc == 23#8 || pc == 25#8 || pc == 31#8 || pc == 33#8 then lat.rotary.getLsbD 15
       else if pc == 43#8 then (if lat.kcSel then lat.kc1.getLsbD 15 else lat.kc0.getLsbD 15)
       else if pc == 51#8 then (if lat.vcSel then lat.vc1.getLsbD 15 else lat.vc0.getLsbD 15)
       else ((dpArg2Spec pc ii lat).extractLsb' 0 16).getLsbD 15) := by
  by_cases c1 : (pc == 3#8 || pc == 60#8 || pc == 91#8) = true
  · simp [c1, dpArg2Spec, dpArg2Val, extractLsb'_signExtend_eq16]
  · by_cases c4 : (pc == 4#8 || pc == 61#8 || pc == 92#8) = true
    · simp [c1, c4, dpArg2Spec, dpArg2Val]
    · by_cases c11 : (pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 68#8 || pc == 72#8 || pc == 99#8) = true
      · simp [c1, c4, c11, dpArg2Spec, dpArg2Val, extractLsb'_signExtend_eq16]
      · by_cases c23 : (pc == 23#8 || pc == 25#8 || pc == 31#8 || pc == 33#8) = true
        · simp [c1, c4, c11, c23, dpArg2Spec, dpArg2Val, extractLsb'_signExtend_eq16]
        · by_cases c43 : (pc == 43#8) = true
          · cases hk : lat.kcSel <;> simp [c1, c4, c11, c23, c43, hk, dpArg2Spec, dpArg2Val, extractLsb'_signExtend_eq16]
          · by_cases c51 : (pc == 51#8) = true
            · cases hk : lat.vcSel <;> simp [c1, c4, c11, c23, c43, c51, hk, dpArg2Spec, dpArg2Val, extractLsb'_signExtend_eq16]
            · simp [c1, c4, c11, c23, c43, c51]

private theorem mulB_spec_eq (pc : BitVec 8) (hgen : isMultiplyPc pc = true)
    (ii : BitVec 9) (lat : CoreReadLatches) :
    (if isMulOnlyPc pc then (dpArg1Spec pc ii lat).extractLsb' 0 33
     else if pc == 54#8 then lat.att.extractLsb' 16 17 ++ (dpArg2Spec pc ii lat).extractLsb' 0 16
     else if pc == 85#8 then lat.gate.extractLsb' 16 17 ++ (dpArg2Spec pc ii lat).extractLsb' 0 16
     else ((dpArg2Spec pc ii lat).extractLsb' 0 16).signExtend 33) =
    (if isMulOnlyPc pc then dpArg1Spec pc ii lat else dpArg2Spec pc ii lat).truncate 33 := by
  have hSext33 : ∀ (v : BitVec 16), (v.signExtend 64).truncate 33 = ((v.signExtend 64).extractLsb' 0 16).signExtend 33 := by
    intro v; bv_decide
  have hCat56 : ∀ (v : BitVec 56),
      v.extractLsb' 16 17 ++ (v.signExtend 64).extractLsb' 0 16 = (v.signExtend 64).truncate 33 := by
    intro v; bv_decide
  have hCat40 : ∀ (v : BitVec 40),
      v.extractLsb' 16 17 ++ (v.signExtend 64).extractLsb' 0 16 = (v.signExtend 64).truncate 33 := by
    intro v; bv_decide
  have hTrunc33 : ∀ (v : BitVec 64), v.extractLsb' 0 33 = v.truncate 33 := by
    intro v; bv_decide
  have hcases :
      isMulOnlyPc pc = true ∨
      pc = 3#8 ∨ pc = 4#8 ∨ pc = 11#8 ∨ pc = 15#8 ∨ pc = 19#8 ∨ pc = 23#8 ∨ pc = 25#8 ∨
      pc = 31#8 ∨ pc = 33#8 ∨ pc = 43#8 ∨ pc = 51#8 ∨ pc = 54#8 ∨ pc = 60#8 ∨ pc = 61#8 ∨
      pc = 68#8 ∨ pc = 72#8 ∨ pc = 85#8 ∨ pc = 91#8 ∨ pc = 92#8 ∨ pc = 99#8 := by
    revert pc hgen; bv_decide
  rcases hcases with hm | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [hm, ↓reduceIte]; exact hTrunc33 _
  · exact (hSext33 lat.x).symm
  · rfl
  · exact (hSext33 lat.n).symm
  · exact (hSext33 lat.n).symm
  · exact (hSext33 lat.n).symm
  · exact (hSext33 lat.rotary).symm
  · exact (hSext33 lat.rotary).symm
  · exact (hSext33 lat.rotary).symm
  · exact (hSext33 lat.rotary).symm
  · exact (hSext33 (if lat.kcSel = true then lat.kc1 else lat.kc0)).symm
  · exact (hSext33 (if lat.vcSel = true then lat.vc1 else lat.vc0)).symm
  · exact hCat56 lat.att
  · exact (hSext33 lat.x).symm
  · rfl
  · exact (hSext33 lat.n).symm
  · exact (hSext33 lat.n).symm
  · exact hCat40 lat.gate
  · exact (hSext33 lat.x).symm
  · rfl
  · exact (hSext33 lat.n).symm

set_option maxRecDepth 2000 in
theorem core_mulInputs_equiv (st : CircuitState) (rst rx : Bool)
    (pc : BitVec 8) (hpc : pc < 104#8) (ii : BitVec 9) (lat : CoreReadLatches)
    (hgen : isMultiplyPc pc = true) (hnw10 : isW10Pc pc = false)
    (ha0 : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      dpArg0Wires (dpArg0Spec pc lat))
    (ha1 : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      dpArg1Wires (dpArg1Spec pc ii lat))
    (hk2 : isMulOnlyPc pc = false → dpArg2KnownSpec pc lat = true)
    (hpcW : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) ctrlPcWires pc)
    (hiiW : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) ctrlIiWires ii)
    (hlat : CoreReadLatchesHw (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) lat) :
    let W := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))
    let aIn : BitVec 47 := (if isMulOnlyPc pc then dpArg0Spec pc lat else dpArg1Spec pc ii lat).truncate 47
    let bIn : BitVec 33 := (if isMulOnlyPc pc then dpArg1Spec pc ii lat else dpArg2Spec pc ii lat).truncate 33
    wireBitsEq W dpMulALoWires (aIn.extractLsb' 0 26) ∧
    wireBitsEq W dpMulAHiWires (aIn.extractLsb' 26 21) ∧
    wireBitsEq W dpMulBWires bIn := by
  intro W aIn bIn
  have hCAlo := checkConeCells_sound serviceNetlist mulALoConeIndices mulALoConeCells
    serviceNetlist_ssa mulALoConeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hCAhi := checkConeCells_sound serviceNetlist mulAHiConeIndices mulAHiConeCells
    serviceNetlist_ssa mulAHiConeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hCB := checkConeCells_sound serviceNetlist mulBConeIndices mulBConeCells
    serviceNetlist_ssa mulBConeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have ha0Slice : ∀ lo len (h : lo + len ≤ 64), wireBitsEq W (dpArg0Wires.extract lo (lo + len)) ((dpArg0Spec pc lat).extractLsb' lo len) := by
    intro lo len h k hk
    have h1 := wireBitsDual_slice (wireBitsDual_of_eq ha0) lo len h k hk
    exact eq_of_ofDual_le h1
  have ha1Slice : ∀ lo len (h : lo + len ≤ 64), wireBitsEq W (dpArg1Wires.extract lo (lo + len)) ((dpArg1Spec pc ii lat).extractLsb' lo len) := by
    intro lo len h k hk
    have h1 := wireBitsDual_slice (wireBitsDual_of_eq ha1) lo len h k hk
    exact eq_of_ofDual_le h1
  have hAlo := mulALo_core st W hCAlo pc hgen hnw10
    ((dpArg0Spec pc lat).extractLsb' 0 26) ((dpArg1Spec pc ii lat).extractLsb' 0 26)
    hpcW (ha0Slice 0 26 (by omega)) (ha1Slice 0 26 (by omega))
  have hAhi := mulAHi_core st W hCAhi pc hgen hnw10
    ((dpArg0Spec pc lat).extractLsb' 26 21) ((dpArg1Spec pc ii lat).extractLsb' 26 21)
    hpcW (ha0Slice 26 21 (by omega)) (ha1Slice 26 21 (by omega))
  have hw10Dual : wireBitsDual W dpW10BWires ((dpArg2Spec pc ii lat).extractLsb' 0 16) (!isMulOnlyPc pc) := by
    cases hm : isMulOnlyPc pc
    · exact wireBitsDual_of_eq (core_w10B_equiv st rst rx pc hpc ii lat (hk2 hm) hpcW hiiW hlat)
    · exact wireBitsDual_false _ _ _
  rcases hlat with ⟨_, _, _, _, _, _, _, _, _, _, hX, hN, _, _, _, _, _, _, _, _, hAtt, hGate, _, _, hRot, hKc0, hKc1, hVc0, hVc1, hKcSel, hVcSel, _, _⟩
  have hkB : (if isMulOnlyPc pc then true else dpArg2Known pc lat.xK lat.nK lat.rotaryK lat.kc0K lat.kc1K lat.vc0K lat.vc1K lat.kcSel lat.kcSelK lat.vcSel lat.vcSelK lat.attK lat.gateK) = true := by
    cases hm : isMulOnlyPc pc
    · simpa [dpArg2KnownSpec] using hk2 hm
    · simp
  have hB := mulB_core st W hCB pc hgen hnw10
    ((dpArg1Spec pc ii lat).extractLsb' 0 33) ((dpArg2Spec pc ii lat).extractLsb' 0 16)
    (lat.x.getLsbD 15) (lat.n.getLsbD 15) (lat.rotary.getLsbD 15)
    (lat.kc0.getLsbD 15) (lat.kc1.getLsbD 15) (lat.vc0.getLsbD 15) (lat.vc1.getLsbD 15)
    lat.kcSel lat.vcSel (lat.att.extractLsb' 16 17) (lat.gate.extractLsb' 16 17)
    lat.xK lat.nK lat.rotaryK lat.kc0K lat.kc1K lat.vc0K lat.vc1K lat.kcSelK lat.vcSelK lat.attK lat.gateK
    hkB (fun _ => mulArg2LoSign_eq pc ii lat)
    hpcW (ha1Slice 0 33 (by omega)) hw10Dual
    (hX 15 (by omega)) (hN 15 (by omega)) (hRot 15 (by omega))
    (hKc0 15 (by omega)) (hKc1 15 (by omega)) (hVc0 15 (by omega)) (hVc1 15 (by omega))
    hKcSel hVcSel
    (wireBitsDual_slice hAtt 16 17 (by omega)) (wireBitsDual_slice hGate 16 17 (by omega))
  refine ⟨?_, ?_, ?_⟩
  · have : (if isMulOnlyPc pc then (dpArg0Spec pc lat).extractLsb' 0 26 else (dpArg1Spec pc ii lat).extractLsb' 0 26) = aIn.extractLsb' 0 26 := by
      dsimp only [aIn]; cases isMulOnlyPc pc <;>
        (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 47 by omega])
    rwa [this] at hAlo
  · have : (if isMulOnlyPc pc then (dpArg0Spec pc lat).extractLsb' 26 21 else (dpArg1Spec pc ii lat).extractLsb' 26 21) = aIn.extractLsb' 26 21 := by
      dsimp only [aIn]; cases isMulOnlyPc pc <;>
        (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show 26 + i < 47 by omega])
    rwa [this] at hAhi
  · rwa [mulB_spec_eq pc hgen ii lat] at hB

/-! ## 8. Arithmetic Load Adapters (`expClamp`, `rootLoad`, `divLoad`) -/

private theorem expClamp_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < expClampConeCells.size), CombCellEq st W expClampConeCells[j])
    (pc : BitVec 8) (hlut : isLutPc pc = true)
    (a : BitVec 64)
    (hpcW : wireBitsEq W ctrlPcWires pc)
    (ha0 : wireBitsEq W dpArg0Wires a)
    (hA : wireBitsEq W aRdWires a) :
    W.getD 2160 .x = Bit4.ofBool (a.getLsbD 12 && (a.extractLsb' 0 12 != 0#12)) ∧
    W.getD 2161 .x = Bit4.ofBool (a.extractLsb' 13 50 == 0#50) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

theorem core_exp_clamp_equiv (st : CircuitState) (rst rx : Bool)
    (pc : BitVec 8) (hlut : isLutPc pc = true) (a : BitVec 64)
    (hpcW : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) ctrlPcWires pc)
    (ha0 : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) dpArg0Wires a)
    (hA : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) aRdWires a) :
    let W := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))
    W.getD 2160 .x = Bit4.ofBool (a.getLsbD 12 && (a.extractLsb' 0 12 != 0#12)) ∧
    W.getD 2161 .x = Bit4.ofBool (a.extractLsb' 13 50 == 0#50) := by
  have hC := checkConeCells_sound serviceNetlist expClampConeIndices expClampConeCells
    serviceNetlist_ssa expClampConeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  exact expClamp_core st _ hC pc hlut a hpcW ha0 hA

private theorem rootLoad_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < rootLoadConeCells.size), CombCellEq st W rootLoadConeCells[j])
    (pc : BitVec 8) (age : BitVec 7) (arg0 : BitVec 45)
    (hroot : isRootPc pc = true) (hage2 : age = 2#7)
    (h1 : W.getD 1 .x = Bit4.ofBool true)
    (h7 : W.getD 7 .x = Bit4.ofBool true)
    (h93 : W.getD 93 .x = Bit4.ofBool true)
    (h2541 : W.getD 2541 .x = Bit4.ofBool false)
    (h2532 : W.getD 2532 .x = Bit4.ofBool false)
    (h2533 : W.getD 2533 .x = Bit4.ofBool false)
    (hpcW : wireBitsEq W ctrlPcWires pc)
    (hageW : wireBitsEq W ctrlAgeWires age)
    (ha0 : wireBitsEq W (dpArg0Wires.extract 0 45) arg0)
    (hradQ : wireBitsDual W rootRadQWires 0#46 false) :
    wireBitsEq W dpRootRadDWires (0#1 ++ arg0) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

theorem core_root_load_equiv (st : CircuitState) (rx : Bool)
    (pc : BitVec 8) (age : BitVec 7) (arg0 : BitVec 45)
    (hroot : isRootPc pc = true) (hage2 : age = 2#7)
    (hsh : StateShape serviceNetlist st)
    (h7 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x = Bit4.ofBool true)
    (h93 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 93 .x = Bit4.ofBool true)
    (h2541 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2541 .x = Bit4.ofBool false)
    (h2532 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2532 .x = Bit4.ofBool false)
    (h2533 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2533 .x = Bit4.ofBool false)
    (hpcW : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) ctrlPcWires pc)
    (hageW : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) ctrlAgeWires age)
    (ha0 : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) (dpArg0Wires.extract 0 45) arg0) :
    wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      dpRootRadDWires (0#1 ++ arg0) := by
  have hC := checkConeCells_sound serviceNetlist rootLoadConeIndices rootLoadConeCells
    serviceNetlist_ssa rootLoadConeValid st (seedAll serviceNetlist st (svcInputs true rx)) (seedAll_size _ _ _)
  exact rootLoad_core st _ hC pc age arg0 hroot hage2
    (service_seed_wires st hsh true rx).2.1 h7 h93 h2541 h2532 h2533 hpcW hageW ha0
    (wireBitsDual_false _ _ _)

end Stories260k.Proof.CoreDatapathOps
