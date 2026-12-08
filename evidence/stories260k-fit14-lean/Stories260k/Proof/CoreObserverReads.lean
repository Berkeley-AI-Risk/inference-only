/-
  Full 47-lane read-port observer proof, `orderPhysicalReads` ↔ `firstReads` equivalence,
  `GhostFetchedInv`, and `observedIssueArgs` equivalence for `stories260k_core`
  (`Stories260k.Observer.observeBoardEdge`).
-/

import Stories260k.Proof.CoreObserverCommon
import Stories260k.Proof.ExpUnit
import Stories260k.Proof.RootUnit
import Stories260k.Proof.DivUnit
import Stories260k.Proof.MulUnit
import Stories260k.Proof.CoreDatapathSimple
import Stories260k.Proof.CoreRanges

namespace Stories260k.Proof.CoreObserverReads

set_option linter.unusedSimpArgs false

open Stories260k Stories260k.Primitives Stories260k.Netlist Stories260k.Spec
open Stories260k.Observer
open Stories260k.Generated.Service Stories260k.Generated.ObserverContacts
open Stories260k.Generated.RomData
open Stories260k.Proof.ConeEngine Stories260k.Proof.ArithCommon Stories260k.Proof.ArithCones
open Stories260k.Proof.RomBinding
open Stories260k.Proof.CoreControl Stories260k.Proof.CoreControlCones
open Stories260k.Proof.CoreDatapathCones Stories260k.Proof.CoreDatapathMux
open Stories260k.Proof.CoreDatapathOps Stories260k.Proof.CoreDatapathSimple
open Stories260k.Proof.CoreDatapathMem Stories260k.Proof.CorePlan Stories260k.Proof.CoreRanges
open Stories260k.Proof.ExpUnit Stories260k.Proof.CoreObserverCommon

/-! ## 1. Read-Port Wire Bridges (`weightBankRdWires`, `exp`, `laneWord`) -/

private def weightBankRdWiresTable : Array (Array WireId) := #[
  weightBank0RdWires, weightBank1RdWires, weightBank2RdWires, weightBank3RdWires,
  weightBank4RdWires, weightBank5RdWires, weightBank6RdWires, weightBank7RdWires,
  weightBank8RdWires, weightBank9RdWires, weightBank10RdWires, weightBank11RdWires,
  weightBank12RdWires, weightBank13RdWires, weightBank14RdWires, weightBank15RdWires
]

private theorem checkWeightPromDout :
    (Array.ofFn (n := 16) fun bank =>
      (Array.ofFn (n := 10) fun b =>
        let idx := 1 + bank.val * 10 + b.val
        let pr := serviceNetlist.proms.getD idx default
        decide (idx < serviceNetlist.proms.size) &&
        (pr.bitWidth == 1) &&
        (pr.dout == #[(weightBankRdWiresTable.getD bank.val #[]).getD b.val 0])).all id).all id = true := by
  native_decide

/-- Direct read-port wire bridge for the active weight PROM bank (`lanes 27..42`). -/
theorem weightBankRdWires_q_eq (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rst rx : Bool) (wromBank : BitVec 4) (latVal : BitVec 10)
    (hw : WeightPromHw st wromBank latVal true) :
    wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      (weightBankRdWires wromBank.toNat) latVal := by
  have hbankLt : wromBank.toNat < 16 := wromBank.isLt
  have htab : weightBankRdWiresTable.getD wromBank.toNat #[] = weightBankRdWires wromBank.toNat := by
    have hall : ∀ k : Fin 16, weightBankRdWiresTable.getD k.val #[] = weightBankRdWires k.val := by
      intro ⟨k, hk⟩
      match k with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
      | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
      | _ + 16 => omega
    exact hall ⟨wromBank.toNat, hbankLt⟩
  have h1 := Array.all_eq_true.mp checkWeightPromDout wromBank.toNat (by simp [hbankLt])
  simp only [Array.getElem_ofFn, id_eq] at h1
  intro b hb
  have h2 := Array.all_eq_true.mp h1 b (by simp [hb])
  simp only [Array.getElem_ofFn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  rcases h2 with ⟨⟨hidxLt, hbw⟩, hdout⟩
  rw [htab] at hdout
  have hgetP : ∀ {α : Type} [Inhabited α] (arr : Array α) (i : Nat) (hi : i < arr.size), arr.getD i default = arr[i]'hi :=
    fun arr i hi => by simp [Array.getD, hi]
  rw [hgetP serviceNetlist.proms _ hidxLt] at hbw hdout
  have hsz1 : ∀ (d : Array WireId) (w : WireId), d = #[w] → 0 < d.size := by
    intro d w h; subst h; simp
  have hseed := (service_seed_wires st hsh rst rx).2.2.2.2.1 (1 + wromBank.toNat * 10 + b) hidxLt
    0 (hsz1 _ _ hdout) (by omega)
  have hd0 : ∀ (d : Array WireId) (w : WireId) (h : d = #[w]), d[0]'(hsz1 d w h) = w := by
    intro d w h; subst h; rfl
  rw [hd0 _ _ hdout] at hseed
  rw [hseed, hbw]
  exact (hw rfl).2 b hb

theorem laneWord_signed_of_wireBitsEq {n : Nat} (W : Array Bit4) (lane : LaneContact)
    (wids : Array Nat) (bv : BitVec n) (hn : 1 ≤ n)
    (hsz : wids.size = n) (hrd : lane.rd = wids.map .wire) (hsgn : lane.signed = true)
    (hw : wireBitsEq W wids bv) :
    laneWord lane false W = some bv.toInt := by
  dsimp only [laneWord]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [evalProbeWord_of_wireBitsEq W wids lane.rd bv hsz hrd hw]
  dsimp only
  rw [hsgn, hrd]
  simp only [↓reduceIte, Array.size_map, hsz]
  rw [logextInt_bitVec_toNat hn bv]

theorem laneWord_unsigned_of_wireBitsEq {n : Nat} (W : Array Bit4) (lane : LaneContact)
    (wids : Array Nat) (bv : BitVec n)
    (hsz : wids.size = n) (hrd : lane.rd = wids.map .wire) (hsgn : lane.signed = false)
    (hw : wireBitsEq W wids bv) :
    laneWord lane false W = some (Int.ofNat bv.toNat) := by
  dsimp only [laneWord]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [evalProbeWord_of_wireBitsEq W wids lane.rd bv hsz hrd hw]
  dsimp only
  rw [hsgn]
  rfl

private theorem lane44_rd_eq : (observerLanes[44]'(by decide)).rd = (expPromOutWires.extract 0 31).map .wire := by
  native_decide

private theorem lane44_signed_eq : (observerLanes[44]'(by decide)).signed = false := rfl

theorem lane45_word_eq (W : Array Bit4) :
    laneWord (observerLanes[45]'(by decide)) false W = some 121 := by
  have hbits : (observerLanes[45]'(by decide)).rd =
      Array.ofFn (n := 31) fun i => ProbeBit.const ((121 : Nat).testBit i.val) := by
    native_decide
  have hsgn : (observerLanes[45]'(by decide)).signed = false := rfl
  have hev : evalProbeWord W (Array.ofFn (n := 31) fun i => ProbeBit.const ((121 : Nat).testBit i.val)) = some 121 :=
    evalProbeWord_of_bits W _ 121 (by decide) fun i hi => by simp [evalProbeBit]
  dsimp only [laneWord]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hbits, hev]
  dsimp only; rw [hsgn]; rfl

theorem lane44_word_eq (W : Array Bit4) (romVal : BitVec 32)
    (hw : wireBitsEq W expPromOutWires romVal) :
    laneWord (observerLanes[44]'(by decide)) false W = some (Int.ofNat (romVal.truncate 31).toNat) := by
  have hslice : wireBitsEq W (expPromOutWires.extract 0 31) (romVal.truncate 31) := by
    intro b hb
    have h1 := hw b (by omega)
    have hsz32 : expPromOutWires.size = 32 := rfl
    have hszE : (expPromOutWires.extract 0 31).size = 31 := by rw [Array.size_extract, hsz32]; decide
    have hb1 : b < (expPromOutWires.extract 0 31).size := by omega
    have hb2 : b < expPromOutWires.size := by omega
    have hget : (expPromOutWires.extract 0 31).getD b 0 = expPromOutWires.getD b 0 := by
      rw [show (expPromOutWires.extract 0 31).getD b 0 = (expPromOutWires.extract 0 31)[b]'hb1 by
            simp only [Array.getD, hb1, ↓reduceDIte]; rfl,
          Array.getElem_extract,
          show expPromOutWires.getD b 0 = expPromOutWires[b]'hb2 by
            simp only [Array.getD, hb2, ↓reduceDIte]; rfl]
      simp only [Nat.zero_add]
    rw [hget, h1, BitVec.truncate, BitVec.getLsbD_setWidth]
    simp only [hb, decide_true, Bool.true_and]
  exact laneWord_unsigned_of_wireBitsEq W (observerLanes[44]'(by decide))
    (expPromOutWires.extract 0 31) (romVal.truncate 31)
    (by rw [Array.size_extract, show expPromOutWires.size = 32 from rfl]; decide)
    lane44_rd_eq lane44_signed_eq hslice

/-! ## 2. All 47 Read-Enable Wires (`coreReadLaneRe`) -/

/-- Exact combinational read-enable predicate for lane `k ∈ 0..46` given `(pc, age, ellHi, wbank, expEndpt)`. -/
def coreReadLaneRe (k : Nat) (pc : BitVec 8) (age : BitVec 7) (ellHi : Bool)
    (wbank : BitVec 4) (expEndpt : Bool) : Bool :=
  match k with
  | 0  => (age == 0#7) && (pc == 1#8)
  | 1  => (age == 0#7) && (pc == 3#8 || pc == 4#8 || pc == 60#8 || pc == 61#8 || pc == 91#8 || pc == 92#8)
  | 2  => (age == 0#7) && (pc == 5#8 || pc == 8#8 || pc == 62#8 || pc == 65#8 || pc == 93#8 || pc == 96#8)
  | 3  => (age == 0#7) && (pc == 7#8 || pc == 8#8 || pc == 9#8 || pc == 13#8 || pc == 17#8 || pc == 21#8 ||
           pc == 23#8 || pc == 25#8 || pc == 31#8 || pc == 33#8 || pc == 45#8 || pc == 48#8 || pc == 56#8 || pc == 58#8 ||
           pc == 64#8 || pc == 65#8 || pc == 66#8 || pc == 70#8 || pc == 74#8 || pc == 76#8 || pc == 79#8 || pc == 81#8 ||
           pc == 82#8 || pc == 87#8 || pc == 89#8 || pc == 95#8 || pc == 96#8 || pc == 97#8)
  | 4  => (age == 0#7) && (pc == 26#8 || pc == 28#8 || pc == 34#8 || pc == 36#8 || pc == 79#8 || pc == 82#8 || pc == 83#8)
  | 5  => (age == 0#7) && (pc == 27#8 || pc == 29#8 || pc == 35#8 || pc == 37#8)
  | 6  => (age == 0#7) && (pc == 77#8 || pc == 80#8)
  | 7  => (age == 0#7) && (pc == 102#8 || pc == 103#8)
  | 8  => (age == 0#7) && (pc == 102#8)
  | 9  => (age == 0#7) && (pc == 3#8 || pc == 6#8 || pc == 57#8 || pc == 60#8 || pc == 63#8 || pc == 88#8 || pc == 91#8 || pc == 94#8)
  | 10 => (age == 0#7) && (pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 68#8 || pc == 72#8 || pc == 99#8)
  | 11 => (age == 0#7) && (pc == 11#8 || pc == 12#8 || pc == 22#8 || pc == 23#8 || pc == 24#8 || pc == 25#8 || pc == 43#8)
  | 12 => (age == 0#7) && (pc == 15#8 || pc == 16#8 || pc == 30#8 || pc == 31#8 || pc == 32#8 || pc == 33#8 || pc == 38#8)
  | 13 => (age == 0#7) && (pc == 19#8 || pc == 20#8 || pc == 39#8)
  | 14 => (age == 0#7) && (pc == 54#8 || pc == 55#8 || pc == 57#8 || pc == 85#8 || pc == 86#8 || pc == 88#8)
  | 15 => (age == 0#7) && (pc == 43#8 || pc == 44#8 || pc == 46#8 || pc == 47#8)
  | 16 => (age == 0#7) && (pc == 49#8 || pc == 51#8)
  | 17 => (age == 0#7) && (pc == 46#8 || pc == 47#8)
  | 18 => (age == 0#7) && (pc == 49#8 || pc == 52#8)
  | 19 => (age == 0#7) && (pc == 51#8 || pc == 52#8 || pc == 54#8)
  | 20 => (age == 0#7) && (pc == 68#8 || pc == 69#8 || pc == 75#8 || pc == 77#8 || pc == 78#8 || pc == 85#8)
  | 21 => (age == 0#7) && (pc == 72#8 || pc == 73#8 || pc == 78#8)
  | 22 => (age == 0#7) && (pc == 99#8 || pc == 100#8 || pc == 102#8 || pc == 103#8)
  | 23 => (age == 0#7) && (pc == 43#8) && !ellHi
  | 24 => (age == 0#7) && (pc == 43#8) && ellHi
  | 25 => (age == 0#7) && (pc == 51#8) && !ellHi
  | 26 => (age == 0#7) && (pc == 51#8) && ellHi
  | 43 => (age == 0#7) && (pc == 22#8 || pc == 23#8 || pc == 24#8 || pc == 25#8 || pc == 30#8 || pc == 31#8 || pc == 32#8 || pc == 33#8)
  | 44 => (age == 1#7) && isLutPc pc && !expEndpt
  | 45 => (age == 1#7) && isLutPc pc && expEndpt
  | 46 => (age == 0#7) && (pc == 0#8)
  | n  =>
    if 27 ≤ n && n < 43 then
      ((pc == 1#8 && age == 1#7) || (pc != 1#8 && isWeightPc pc && age == 0#7)) &&
      (wbank == BitVec.ofNat 4 (n - 27))
    else false

private def coreReadLaneReWires : Array Nat := #[
  5262, 5357, 2229, 2225, 5271, 5272, 5273, 2224, 2223,
  5364, 5270, 1950, 1954, 5277, 1957, 5276, 5275, 5274,
  5278, 5325, 5319, 5356, 1974, 543, 546, 547, 549,
  2042, 2046, 2047, 2048, 2049, 2051, 2052, 2053,
  2054, 2056, 2057, 2058, 2059, 2061, 2062, 2063,
  5235, 8015, 0, 5188
]

private theorem core_read_lane_re_eq : ∀ k : Fin 47,
    k.val ≠ 45 →
    (observerLanes[k.val]'(by rw [observerLanes_size]; omega)).re =
      .wire (coreReadLaneReWires[k.val]'(by show k.val < 47; omega)) := by
  native_decide

private theorem core_wrom_en_wire_eq : ∀ b : Fin 16,
    wromBankEnWires.getD b.val 0 = coreReadLaneReWires[27 + b.val]'(by show 27 + b.val < 47; omega) := by
  native_decide

private theorem lane45_re_eq : (observerLanes[45]'(by decide)).re = .and (.wire 7996) (.wire 7997) := rfl

theorem all47_read_enables_eq (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rx permit : Bool) (c : CoreCtrlRegs) (e : ExpRegs)
    (tok : BitVec 10) (tokKnown : Bool) (arg0 : BitVec 64) (arg0Known : Bool)
    (hctrl : CoreCtrlHwState st c)
    (hexp : ExpHwState st e)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x = Bit4.ofBool permit)
    (htok : wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) tokenOperandWires tok tokKnown)
    (hneedTok : (c.busy && permit && !c.fault && (c.age == 1#7) && (c.pc == 1#8)) = true → tokKnown = true)
    (hargLo12 : wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      arg0Lo12Wires (arg0.extractLsb' 0 12) arg0Known)
    (h660 : ofDual (arg0.getLsbD 12) arg0Known ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 660 .x)
    (h2159 : ofDual (arg0.getLsbD 63) arg0Known ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2159 .x)
    (h2160 : ofDual (arg0.getLsbD 12 && (arg0.extractLsb' 0 12 != 0#12)) arg0Known ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2160 .x)
    (h2161 : ofDual (arg0.extractLsb' 13 50 == 0#50) arg0Known ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2161 .x)
    (hneedArg : (c.busy && permit && !c.fault && (c.age == 1#7) && isLutPc c.pc) = true → arg0Known = true)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hkkLt : c.kk.zeroExtend 10 < pcNk c.pc)
    (htokLt : (c.pc == 1#8) = true → tok.toNat < 512) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let live := c.busy && permit && !c.fault
    let wbank := (weightAddrSpec c tok).extractLsb' 14 4
    ∀ (k : Nat) (hk : k < 47),
      evalProbeBit preW (observerLanes[k]'(by rw [observerLanes_size]; omega)).re =
        Bit4.ofBool (live && coreReadLaneRe k c.pc c.age (c.ell.getLsbD 2) wbank (expIsEndpt arg0)) := by
  intro preW live wbank k hk
  have hEn := core_lane_en_equiv serviceRoms st hsh rx permit c hctrl hpermit hpcLt hellLt hiiLt hjjLt hkkLt
  dsimp only at hEn
  rcases hEn with ⟨_, _, _, _,
    eTokR, eSsR, eDenR, eAR, eBR, eCR, eER, eBestR, eWinR,
    _, _, _, _, _, _, _, _, _,
    eXR, eNR, eQR, eKR, eVR, eOutR, eScR, ePrR, eMaxR, eSumR, eAttR, eGateR, eUpR, eLogR,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, eKc0R, eKc1R, _, _, eVc0R, eVc1R, _, _, eRotR, eTapeR, _, _⟩
  have hWrom := core_weight_addr_equiv serviceRoms st hsh rx permit c tok tokKnown hctrl hpermit htok hneedTok
    hpcLt hellLt hiiLt hjjLt htokLt
  have hExp := exp_observer_wires st hsh rx permit c.toStatus e arg0 arg0Known
    hctrl.toStatus hexp hpermit hargLo12 h660 h2159 h2160 h2161 hneedArg
  by_cases hk45 : k = 45
  · subst hk45
    rw [lane45_re_eq]
    dsimp only [evalProbeBit, coreReadLaneRe, live, CoreCtrlRegs.toStatus] at hExp ⊢
    exact hExp.2.1.trans (congrArg Bit4.ofBool (by
      cases c.busy <;> cases permit <;> cases c.fault <;> cases (c.age == 1#7) <;>
        cases isLutPc c.pc <;> cases expIsEndpt arg0 <;> rfl))
  · rw [core_read_lane_re_eq ⟨k, hk⟩ hk45, evalProbeBit_wire]
    by_cases hw : 27 ≤ k ∧ k < 43
    · have hb := hWrom.2.1 (k - 27) (by omega)
      have hweq := core_wrom_en_wire_eq ⟨k - 27, by omega⟩
      have hidx : 27 + (k - 27) = k := by omega
      simp only [hidx] at hweq
      rw [hweq] at hb
      have hcond : coreReadLaneRe k c.pc c.age (c.ell.getLsbD 2) wbank (expIsEndpt arg0) =
          (((c.pc == 1#8 && c.age == 1#7) || (c.pc != 1#8 && isWeightPc c.pc && c.age == 0#7)) &&
            (wbank == BitVec.ofNat 4 (k - 27))) := by
        have hcases : k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨
            k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 39 ∨ k = 40 ∨ k = 41 ∨ k = 42 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hcond]
      exact hb.trans (by dsimp only [live, wbank]; simp [Bool.and_assoc])
    · match k with
      | 0  => exact eTokR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 1  => exact eSsR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 2  => exact eDenR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 3  => exact eAR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 4  => exact eBR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 5  => exact eCR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 6  => exact eER.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 7  => exact eBestR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 8  => exact eWinR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 9  => exact eXR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 10 => exact eNR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 11 => exact eQR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 12 => exact eKR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 13 => exact eVR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 14 => exact eOutR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 15 => exact eScR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 16 => exact ePrR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 17 => exact eMaxR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 18 => exact eSumR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 19 => exact eAttR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 20 => exact eGateR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 21 => exact eUpR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 22 => exact eLogR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 23 => exact eKc0R.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 24 => exact eKc1R.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 25 => exact eVc0R.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 26 => exact eVc1R.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 43 => exact eRotR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 44 =>
        dsimp only [live, coreReadLaneRe, CoreCtrlRegs.toStatus] at hExp ⊢
        exact hExp.1.trans (congrArg Bit4.ofBool (by
          cases c.busy <;> cases permit <;> cases c.fault <;> cases (c.age == 1#7) <;>
            cases isLutPc c.pc <;> cases expIsEndpt arg0 <;> rfl))
      | 46 => exact eTapeR.trans (by dsimp only [live, coreReadLaneRe]; simp [Bool.and_assoc])
      | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 => omega
      | 45 => exact absurd rfl hk45
      | _ + 47 => omega

/-! ## 3. Generic `orderPhysicalReads` Lemmas & Silent / `age = 1` Read Theorems -/

theorem orderPhysicalReads_nil (roles : List ObserverRole) :
    orderPhysicalReads roles [] = [] := by
  induction roles with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem addr_beq_refl (x : Addr) : (x == x) = true := by
  cases x with
  | rom k _ _ _ => cases k <;> simp [BEq.beq, instBEqAddr.beq, instBEqRomKind.beq]
  | scalar bnk => cases bnk <;> simp [BEq.beq, instBEqAddr.beq, instBEqBank.beq]
  | idx1 bnk _ => cases bnk <;> simp [BEq.beq, instBEqAddr.beq, instBEqBank.beq]
  | idx2 bnk _ _ => cases bnk <;> simp [BEq.beq, instBEqAddr.beq, instBEqBank.beq]
  | idx3 bnk _ _ _ => cases bnk <;> simp [BEq.beq, instBEqAddr.beq, instBEqBank.beq]

private theorem activeRow_beq_bank {r1 r2 : ActiveRow} (h : (r1 == r2) = true) : r1.bank = r2.bank := by
  rcases r1 with ⟨bk1, li1, ad1, vl1, ue1⟩
  rcases r2 with ⟨bk2, li2, ad2, vl2, ue2⟩
  simp only [BEq.beq, instBEqActiveRow.beq, Bool.and_eq_true] at h
  exact decide_eq_true_eq.mp h.1

private theorem activeRow_beq_self (r : ActiveRow) : (r == r) = true := by
  rcases r with ⟨bk, li, ad, vl, ue⟩
  simp only [BEq.beq, instBEqActiveRow.beq, Bool.and_eq_true, decide_true, true_and, and_true, beq_self_eq_true]
  constructor
  · cases ad with
    | none => rfl
    | some x => exact addr_beq_refl x
  · cases vl <;> simp [instBEqOption.beq]

theorem orderPhysicalReads_singleton (roles : List ObserverRole) (row : ActiveRow) :
    orderPhysicalReads roles [row] = [row] := by
  induction roles with
  | nil => rfl
  | cons r rs ih =>
    unfold orderPhysicalReads
    dsimp only [List.find?]
    cases h : (row.bank == observerRoleBank r)
    · exact ih
    · simp only [removeFirst, activeRow_beq_self, ↓reduceIte, orderPhysicalReads_nil]

/-- Pure index-level counterpart of `orderPhysicalReads`. -/
def laneBank (k : Nat) : String :=
  match observerLanes[k]? with
  | some l => l.bank
  | none => ""

def orderLaneIndices : List ObserverRole → List Nat → List Nat
  | [], ks => ks
  | r :: rs, ks =>
    let b := observerRoleBank r
    match ks.find? (fun k => laneBank k == b) with
    | some k => k :: orderLaneIndices rs (removeFirst k ks)
    | none => orderLaneIndices rs ks

private theorem list_find?_map {α β : Type} (f : α → β) (p : β → Bool) (xs : List α) :
    (xs.map f).find? p = (xs.find? (fun x => p (f x))).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons]
    cases p (f x) <;> simp [ih]

private theorem removeFirst_map_of_bank_nodup (ks : List Nat) (f : Nat → ActiveRow)
    (k : Nat) (hbank : ∀ j ∈ ks, (f j).bank = laneBank j) (hnodup : (ks.map laneBank).Nodup)
    (hmem : k ∈ ks) :
    removeFirst (f k) (ks.map f) = (removeFirst k ks).map f := by
  induction ks with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup ⊢
    rcases hnodup with ⟨hxNot, hxsNodup⟩
    simp only [removeFirst]
    by_cases hkx : k = x
    · subst hkx
      simp only [activeRow_beq_self, beq_self_eq_true, ↓reduceIte]
    · have hfxne : (f k == f x) = false := by
        cases h : (f k == f x)
        · rfl
        · have hbe : (f k).bank = (f x).bank := activeRow_beq_bank h
          have hb1 : (f k).bank = laneBank k := hbank k (by simp [hmem])
          have hb2 : (f x).bank = laneBank x := hbank x (by simp)
          have hbk : laneBank k = laneBank x := by rw [← hb1, ← hb2, hbe]
          have hkin : k ∈ xs := by rcases List.mem_cons.mp hmem with rfl | h'; exact absurd rfl hkx; exact h'
          exact absurd (hbk ▸ List.mem_map_of_mem hkin) hxNot
      have hne : (k == x) = false := beq_false_of_ne hkx
      have hkin : k ∈ xs := by rcases List.mem_cons.mp hmem with rfl | h'; exact absurd rfl hkx; exact h'
      simp only [hfxne, hne, Bool.false_eq_true, ↓reduceIte, List.map_cons]
      rw [ih (fun j hj => hbank j (by simp [hj])) hxsNodup hkin]

private theorem removeFirst_mem_sub {α : Type} [BEq α] [LawfulBEq α] (x : α) (xs : List α) :
    ∀ y ∈ removeFirst x xs, y ∈ xs := by
  induction xs with
  | nil => intro y hy; cases hy
  | cons a as ih =>
    intro y hy
    simp only [removeFirst] at hy
    split at hy
    · exact List.mem_cons_of_mem a hy
    · rcases List.mem_cons.mp hy with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih y h')

private theorem nodup_map_removeFirst (k : Nat) (ks : List Nat) (h : (ks.map laneBank).Nodup) :
    ((removeFirst k ks).map laneBank).Nodup := by
  induction ks with
  | nil => exact h
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [removeFirst]
    split
    · exact h.2
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih h.2⟩
      rcases List.mem_map.mp hmem with ⟨y, hy, hby⟩
      exact h.1 (List.mem_map.mpr ⟨y, removeFirst_mem_sub k as y hy, hby⟩)

/-- Parametric ordering theorem: when active lane banks are distinct, `orderPhysicalReads`
    commutes with mapping lane index `k ↦ f k`! -/
theorem orderPhysicalReads_map_eq (roles : List ObserverRole) (ks : List Nat) (f : Nat → ActiveRow)
    (hbank : ∀ k ∈ ks, (f k).bank = laneBank k)
    (hnodup : (ks.map laneBank).Nodup) :
    orderPhysicalReads roles (ks.map f) = (orderLaneIndices roles ks).map f := by
  induction roles generalizing ks with
  | nil => rfl
  | cons r rs ih =>
    unfold orderPhysicalReads orderLaneIndices
    dsimp only
    rw [list_find?_map]
    have hpred : (ks.find? fun x => (f x).bank == observerRoleBank r) =
        ks.find? (fun x => laneBank x == observerRoleBank r) := by
      clear ih hnodup
      induction ks with
      | nil => rfl
      | cons a as ih' =>
        simp only [List.find?_cons, hbank a (by simp)]
        cases (laneBank a == observerRoleBank r)
        · exact ih' (fun j hj => hbank j (by simp [hj]))
        · rfl
    rw [hpred]
    cases hf : ks.find? (fun x => laneBank x == observerRoleBank r) with
    | none => exact ih ks hbank hnodup
    | some k =>
      have hkMem : k ∈ ks := List.mem_of_find?_eq_some hf
      simp only [Option.map_some, List.map_cons]
      rw [removeFirst_map_of_bank_nodup ks f k hbank hnodup hkMem]
      congr 1
      exact ih (removeFirst k ks)
        (fun j hj => hbank j (removeFirst_mem_sub k ks j hj))
        (nodup_map_removeFirst k ks hnodup)

/-- When `!live || (c.age != 0#7 && c.age != 1#7)`, ALL 47 read lanes are silent (`[]`). -/
theorem activePhysicalRows_read_silent (preW postW : Array Bit4)
    (live : Bool) (c : CoreCtrlRegs) (wbank : BitVec 4) (expEndpt : Bool)
    (hRe : ∀ (k : Nat) (hk : k < 47),
      evalProbeBit preW (observerLanes[k]'(by rw [observerLanes_size]; omega)).re =
        Bit4.ofBool (live && coreReadLaneRe k c.pc c.age (c.ell.getLsbD 2) wbank expEndpt))
    (hsil : live = false ∨ (c.age ≠ 0#7 ∧ c.age ≠ 1#7)) :
    activePhysicalRows false preW postW = [] := by
  have hact := activePhysicalRows_of_spec false preW postW (fun _ => none) fun k hk => by
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hRe k hk]
    rcases hsil with hlf | ⟨h0, h1⟩
    · rw [hlf]; rfl
    · have ha0 : (c.age == 0#7) = false := beq_false_of_ne h0
      have ha1 : (c.age == 1#7) = false := beq_false_of_ne h1
      have hcr : coreReadLaneRe k c.pc c.age (c.ell.getLsbD 2) wbank expEndpt = false := by
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
        | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 43 | 44 | 45 | 46 =>
          simp [coreReadLaneRe, ha0, ha1]
        | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 =>
          simp [coreReadLaneRe, ha0, ha1]
        | _ + 47 => omega
      rw [hcr, Bool.and_false]; rfl
  rw [hact, filterMap_range_none]

/-! ## 4. Weight-ROM Flat Address ↔ `weightAddrSpec` and `age = 1` Read Theorem -/

/-- Exact arithmetic identity: for all 12 weight-reading PCs, `(weightAddrSpec c tok).toNat`
    equals `weightFlatAddr` of the exact `RomKind` and coordinates! -/
theorem weightAddrSpec_toNat_eq (c : CoreCtrlRegs) (tok : BitVec 10)
    (_hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (htokLt : (c.pc == 1#8) = true → tok.toNat < 512)
    (hfinalEll : c.pc = 94#8 → c.ell = 0#3) :
    (c.pc = 1#8  → (weightAddrSpec c tok).toNat = weightFlatAddr .emb 0 tok.toNat c.ii.toNat) ∧
    (c.pc = 6#8  → (weightAddrSpec c tok).toNat = weightFlatAddr .an c.ell.toNat 0 c.ii.toNat) ∧
    (c.pc = 11#8 → (weightAddrSpec c tok).toNat = weightFlatAddr .wq c.ell.toNat c.ii.toNat c.jj.toNat) ∧
    (c.pc = 15#8 → (weightAddrSpec c tok).toNat = weightFlatAddr .wk c.ell.toNat c.ii.toNat c.jj.toNat) ∧
    (c.pc = 19#8 → (weightAddrSpec c tok).toNat = weightFlatAddr .wv c.ell.toNat c.ii.toNat c.jj.toNat) ∧
    (c.pc = 54#8 → (weightAddrSpec c tok).toNat = weightFlatAddr .wo c.ell.toNat c.ii.toNat c.jj.toNat) ∧
    (c.pc = 63#8 → (weightAddrSpec c tok).toNat = weightFlatAddr .fn c.ell.toNat 0 c.ii.toNat) ∧
    (c.pc = 68#8 → (weightAddrSpec c tok).toNat = weightFlatAddr .w1 c.ell.toNat c.ii.toNat c.jj.toNat) ∧
    (c.pc = 72#8 → (weightAddrSpec c tok).toNat = weightFlatAddr .w3 c.ell.toNat c.ii.toNat c.jj.toNat) ∧
    (c.pc = 85#8 → (weightAddrSpec c tok).toNat = weightFlatAddr .w2 c.ell.toNat c.ii.toNat c.jj.toNat) ∧
    (c.pc = 94#8 → (weightAddrSpec c tok).toNat = weightFlatAddr .final 0 0 c.ii.toNat) ∧
    (c.pc = 99#8 → (weightAddrSpec c tok).toNat = weightFlatAddr .emb 0 c.ii.toNat c.jj.toNat) := by
  have he : c.ell.toNat < 5 := hellLt
  have hi_eq : (c.ii.zeroExtend 10).toNat = c.ii.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.ii.isLt; omega)]
  have hj_eq : (c.jj.zeroExtend 10).toNat = c.jj.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.jj.isLt; omega)]
  have hi18 : (c.ii.zeroExtend 18).toNat = c.ii.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.ii.isLt; omega)]
  have hj18 : (c.jj.zeroExtend 18).toNat = c.jj.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.jj.isLt; omega)]
  have he18 : (c.ell.zeroExtend 18).toNat = c.ell.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have ht18 : (tok.zeroExtend 18).toNat = tok.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := tok.isLt; omega)]
  have hltI : c.ii.toNat < (pcNi c.pc).toNat := by rw [← hi_eq]; exact hiiLt
  have hltJ : c.jj.toNat < (pcNj c.pc c.pos).toNat := by rw [← hj_eq]; exact hjjLt
  have hsh6 : ∀ (x : BitVec 18), x.toNat < 512 → (x <<< 6).toNat = x.toNat * 64 := by
    intro x hx; rw [BitVec.toNat_shiftLeft]; simp only [Nat.shiftLeft_eq]; rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp; rw [hp] at hltI; have ht := htokLt (by rw [hp]; rfl)
    have hni : (pcNi 1#8).toNat = 64 := rfl
    unfold weightAddrSpec weightFlatAddr; simp only [hp, beq_self_eq_true, ↓reduceIte]
    rw [BitVec.toNat_add, hsh6 _ (by omega), ht18, hi18, Nat.mod_eq_of_lt (by omega)]; omega
  · intro hp; rw [hp] at hltI; have hni : (pcNi 6#8).toNat = 64 := rfl
    unfold weightAddrSpec weightFlatAddr; simp only [hp]
    change (32768#18 + (c.ell.zeroExtend 18 <<< 6) + c.ii.zeroExtend 18).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, hsh6 _ (by omega), he18, hi18]
    simp only [BitVec.toNat_ofNat]; omega
  · intro hp; rw [hp] at hltI hltJ; have hni : (pcNi 11#8).toNat = 64 := rfl; have hnj : (pcNj 11#8 c.pos).toNat = 64 := rfl
    unfold weightAddrSpec weightFlatAddr; simp only [hp]
    change (33088#18 + c.ell.zeroExtend 18 * 4096#18 + (c.ii.zeroExtend 18 <<< 6) + c.jj.zeroExtend 18).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, hsh6 _ (by omega), he18, hi18, hj18]
    simp only [BitVec.toNat_ofNat]; omega
  · intro hp; rw [hp] at hltI hltJ; have hni : (pcNi 15#8).toNat = 32 := rfl; have hnj : (pcNj 15#8 c.pos).toNat = 64 := rfl
    unfold weightAddrSpec weightFlatAddr; simp only [hp]
    change (53568#18 + c.ell.zeroExtend 18 * 2048#18 + (c.ii.zeroExtend 18 <<< 6) + c.jj.zeroExtend 18).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, hsh6 _ (by omega), he18, hi18, hj18]
    simp only [BitVec.toNat_ofNat]; omega
  · intro hp; rw [hp] at hltI hltJ; have hni : (pcNi 19#8).toNat = 32 := rfl; have hnj : (pcNj 19#8 c.pos).toNat = 64 := rfl
    unfold weightAddrSpec weightFlatAddr; simp only [hp]
    change (63808#18 + c.ell.zeroExtend 18 * 2048#18 + (c.ii.zeroExtend 18 <<< 6) + c.jj.zeroExtend 18).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, hsh6 _ (by omega), he18, hi18, hj18]
    simp only [BitVec.toNat_ofNat]; omega
  · intro hp; rw [hp] at hltI hltJ; have hni : (pcNi 54#8).toNat = 64 := rfl; have hnj : (pcNj 54#8 c.pos).toNat = 64 := rfl
    unfold weightAddrSpec weightFlatAddr; simp only [hp]
    change (74048#18 + c.ell.zeroExtend 18 * 4096#18 + (c.ii.zeroExtend 18 <<< 6) + c.jj.zeroExtend 18).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, hsh6 _ (by omega), he18, hi18, hj18]
    simp only [BitVec.toNat_ofNat]; omega
  · intro hp; rw [hp] at hltI; have hni : (pcNi 63#8).toNat = 64 := rfl
    unfold weightAddrSpec weightFlatAddr; simp only [hp]
    change (94528#18 + (c.ell.zeroExtend 18 <<< 6) + c.ii.zeroExtend 18).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, hsh6 _ (by omega), he18, hi18]
    simp only [BitVec.toNat_ofNat]; omega
  · intro hp; rw [hp] at hltI hltJ; have hni : (pcNi 68#8).toNat = 172 := rfl; have hnj : (pcNj 68#8 c.pos).toNat = 64 := rfl
    unfold weightAddrSpec weightFlatAddr; simp only [hp]
    change (94848#18 + c.ell.zeroExtend 18 * 11008#18 + (c.ii.zeroExtend 18 <<< 6) + c.jj.zeroExtend 18).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, hsh6 _ (by omega), he18, hi18, hj18]
    simp only [BitVec.toNat_ofNat]; omega
  · intro hp; rw [hp] at hltI hltJ; have hni : (pcNi 72#8).toNat = 172 := rfl; have hnj : (pcNj 72#8 c.pos).toNat = 64 := rfl
    unfold weightAddrSpec weightFlatAddr; simp only [hp]
    change (204928#18 + c.ell.zeroExtend 18 * 11008#18 + (c.ii.zeroExtend 18 <<< 6) + c.jj.zeroExtend 18).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, hsh6 _ (by omega), he18, hi18, hj18]
    simp only [BitVec.toNat_ofNat]; omega
  · intro hp; rw [hp] at hltI hltJ; have hni : (pcNi 85#8).toNat = 64 := rfl; have hnj : (pcNj 85#8 c.pos).toNat = 172 := rfl
    unfold weightAddrSpec weightFlatAddr; simp only [hp]
    change (149888#18 + c.ell.zeroExtend 18 * 11008#18 + c.ii.zeroExtend 18 * 172#18 + c.jj.zeroExtend 18).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, he18, hi18, hj18]
    simp only [BitVec.toNat_ofNat]; omega
  · intro hp; rw [hp] at hltI; have hni : (pcNi 94#8).toNat = 64 := rfl
    have he0 : c.ell = 0#3 := hfinalEll hp
    unfold weightAddrSpec weightFlatAddr; simp only [hp, he0]
    change (259968#18 + ((0#3 : BitVec 3).zeroExtend 18 <<< 6) + c.ii.zeroExtend 18).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, hi18]
    have h0 : ((0#3 : BitVec 3).zeroExtend 18 <<< 6).toNat = 0 := rfl
    rw [h0]
    simp only [BitVec.toNat_ofNat]; omega
  · intro hp; rw [hp] at hltI hltJ; have hni : (pcNi 99#8).toNat = 512 := rfl; have hnj : (pcNj 99#8 c.pos).toNat = 64 := rfl
    unfold weightAddrSpec weightFlatAddr; simp only [hp]
    change ((c.ii.zeroExtend 18 <<< 6) + c.jj.zeroExtend 18).toNat = _
    rw [BitVec.toNat_add, hsh6 _ (by omega), hi18, hj18]; omega

/-! ## 5. Weight & Exp Lane Address/Word Bridges and `age = 1` Read Theorem -/

private theorem weight_lane_spec : ∀ b : Fin 16,
    let l := observerLanes[27 + b.val]'(by rw [observerLanes_size]; omega)
    l.bank = ":weights" ∧ l.offset = 16384 * b.val ∧
    l.ra = wromRaWires.map .wire ∧ l.rd = (weightBankRdWires b.val).map .wire ∧ l.signed = true := by
  native_decide

private theorem bv18_split_toNat (x : BitVec 18) :
    (x.truncate 14).toNat + 16384 * (x.extractLsb' 14 4).toNat = x.toNat := by
  have hlt := x.isLt
  have h1 : (x.truncate 14).toNat = x.toNat % 16384 := by
    rw [BitVec.truncate, BitVec.toNat_setWidth]
  have h2 : (x.extractLsb' 14 4).toNat = x.toNat / 16384 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  omega

theorem weight_laneAddress_eq (W : Array Bit4) (waddr : BitVec 18)
    (kind : RomKind) (ell row col : Nat)
    (hflat : waddr.toNat = weightFlatAddr kind ell row col)
    (hpr : probeTrainedAddressAux (weightFlatAddr kind ell row col) trainedTableGeometry = some (.rom kind ell row col))
    (hra : wireBitsEq W wromRaWires (waddr.truncate 14)) :
    let wb := (waddr.extractLsb' 14 4).toNat
    laneAddress (observerLanes[27 + wb]'(by have := (waddr.extractLsb' 14 4).isLt; rw [observerLanes_size]; omega)) false W =
      some (.rom kind ell row col) := by
  intro wb
  have hwbLt : wb < 16 := (waddr.extractLsb' 14 4).isLt
  rcases weight_lane_spec ⟨wb, hwbLt⟩ with ⟨hbank, hoff, hraEq, _, _⟩
  dsimp only [laneAddress]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [evalProbeWord_of_wireBitsEq W wromRaWires _ (waddr.truncate 14) rfl hraEq hra]
  simp only [Option.map_some, hbank, hoff, probeAddress]
  have hsum : (waddr.truncate 14).toNat + 16384 * wb = weightFlatAddr kind ell row col := by
    rw [← hflat]; exact bv18_split_toNat waddr
  rw [hsum, hpr]

theorem weight_laneWord_eq (W : Array Bit4) (wbank : BitVec 4) (flatIdx : Nat)
    (hw : wireBitsEq W (weightBankRdWires wbank.toNat) (BitVec.ofInt 10 (decodeWeightWord flatIdx))) :
    laneWord (observerLanes[27 + wbank.toNat]'(by have := wbank.isLt; rw [observerLanes_size]; omega)) false W =
      some (decodeWeightWord flatIdx) := by
  rcases weight_lane_spec ⟨wbank.toNat, wbank.isLt⟩ with ⟨_, _, _, hrdEq, hsgn⟩
  have hsz : (weightBankRdWires wbank.toNat).size = 10 := by
    have hall : ∀ b : Fin 16, (weightBankRdWires b.val).size = 10 := by native_decide
    exact hall ⟨wbank.toNat, wbank.isLt⟩
  rw [laneWord_signed_of_wireBitsEq W _ (weightBankRdWires wbank.toNat) _ (by decide) hsz hrdEq hsgn hw]
  have hfits : fitsSigned 10 (decodeWeightWord flatIdx) := by
    have hb := decodeWeightWord_bounds flatIdx; unfold fitsSigned; omega
  rw [bitVec_toInt_ofInt_of_fitsSigned 10 (by decide) _ hfits]

theorem expClamp_toNat_spec (arg0 : BitVec 64) :
    (expIsEndpt arg0 = true → (max 0 (min 4096 arg0.toInt)).toNat = 4096) ∧
    (expIsEndpt arg0 = false →
      (expClampIdx12 arg0).toNat = (max 0 (min 4096 arg0.toInt)).toNat ∧
      (max 0 (min 4096 arg0.toInt)).toNat < 4096) := by
  have hhiNat : (arg0.extractLsb' 13 50).toNat = (arg0.toNat / 2 ^ 13) % 2 ^ 50 := by
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  have hloNat : (arg0.extractLsb' 0 12).toNat = arg0.toNat % 2 ^ 12 := by
    simp [BitVec.extractLsb']
  have h63 : arg0.getLsbD 63 = decide (2 * arg0.toNat ≥ 2 ^ 64) := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    have hlt := arg0.isLt
    by_cases h : 2 * arg0.toNat ≥ 2 ^ 64
    · have hdiv : arg0.toNat / 2 ^ 63 = 1 := by omega
      simp [h, hdiv]
    · have hdiv : arg0.toNat / 2 ^ 63 = 0 := by omega
      simp [h, hdiv]
  have h12 : arg0.getLsbD 12 = decide ((arg0.toNat / 2 ^ 12) % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    have hlt2 := Nat.mod_lt (arg0.toNat / 2 ^ 12) (by omega : 0 < 2)
    generalize (arg0.toNat / 2 ^ 12) % 2 = m at hlt2 ⊢
    match m with | 0 => rfl | 1 => rfl | _ + 2 => omega
  have hne50 : (arg0.extractLsb' 13 50 != 0#50) = decide ((arg0.toNat / 2 ^ 13) % 2 ^ 50 ≠ 0) := by
    cases h : (arg0.extractLsb' 13 50 != 0#50)
    · simp only [bne_eq_false_iff_eq] at h
      have hz : (arg0.toNat / 2 ^ 13) % 2 ^ 50 = 0 := by rw [← hhiNat, h]; rfl
      simp [hz]
    · simp only [bne_iff_ne, ne_eq] at h
      have hnz : (arg0.toNat / 2 ^ 13) % 2 ^ 50 ≠ 0 := by
        intro hz; apply h; apply BitVec.eq_of_toNat_eq; rw [hhiNat, hz]; rfl
      simp [hnz]
  have haLt := arg0.isLt
  by_cases hneg : 2 * arg0.toNat ≥ 2 ^ 64
  · have haNeg : arg0.toInt < 0 := by unfold BitVec.toInt; split <;> omega
    have h63T : arg0.getLsbD 63 = true := by rw [h63]; exact decide_eq_true hneg
    have hendF : expIsEndpt arg0 = false := by unfold expIsEndpt; rw [h63T]; rfl
    have hidx0 : expClampIdx12 arg0 = 0#12 := by unfold expClampIdx12; rw [h63T]; rfl
    refine ⟨fun h => absurd hendF (by rw [h]; decide), fun _ => ?_⟩
    rw [hidx0]; simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega
  · have haVal : arg0.toInt = (arg0.toNat : Int) := by
      unfold BitVec.toInt; split <;> omega
    have h63F : arg0.getLsbD 63 = false := by rw [h63]; exact decide_eq_false hneg
    by_cases hge4096 : 4096 ≤ arg0.toNat
    · have hbitOr : (arg0.getLsbD 12 || (arg0.extractLsb' 13 50 != 0#50)) = true := by
        rw [h12, hne50]
        by_cases hdiv : (arg0.toNat / 2 ^ 13) % 2 ^ 50 ≠ 0
        · simp [hdiv]
        · have : (arg0.toNat / 2 ^ 12) % 2 = 1 := by omega
          simp [this]
      have hendT : expIsEndpt arg0 = true := by unfold expIsEndpt; rw [h63F, hbitOr]; rfl
      refine ⟨fun _ => by omega, fun h => absurd hendT (by rw [h]; decide)⟩
    · have h12F : arg0.getLsbD 12 = false := by
        rw [h12]; have hdiv : (arg0.toNat / 2 ^ 12) % 2 = 0 := by omega
        simp [hdiv]
      have hneF : (arg0.extractLsb' 13 50 != 0#50) = false := by
        rw [hne50]; have hdiv : (arg0.toNat / 2 ^ 13) % 2 ^ 50 = 0 := by omega
        simp [hdiv]
      have hendF : expIsEndpt arg0 = false := by unfold expIsEndpt; rw [h63F, h12F, hneF]; rfl
      have hidxEq : (expClampIdx12 arg0).toNat = arg0.toNat := by
        unfold expClampIdx12; rw [h63F, h12F, hneF]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hloNat]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨fun h => absurd hendF (by rw [h]; decide), fun _ => ?_⟩
      rw [hidxEq]; omega

private theorem lane44_ra_eq : (observerLanes[44]'(by decide)).ra = expIdxWires.map .wire := by native_decide

/-- Exact 47-lane read rows when `live = true` and `c.age = 1#7`:
    - `pc = 1`: single `:weights` row `(emb, 0, tok, ii)` on lane `27 + wbank`
    - `pc = 48` or `pc = 76`: single `:exp` row `(exp, 0, 0, clamp(arg0))` on lane `44` or `45`
    - all other 101 PCs: `[]`! -/
theorem activePhysicalRows_read_age1 (preW postW : Array Bit4)
    (c : CoreCtrlRegs) (tok : BitVec 10) (arg0 : BitVec 64)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (htokLt : (c.pc == 1#8) = true → tok.toNat < 512)
    (_hage1 : c.age = 1#7)
    (hRe : ∀ (k : Nat) (hk : k < 47),
      evalProbeBit preW (observerLanes[k]'(by rw [observerLanes_size]; omega)).re =
        Bit4.ofBool (coreReadLaneRe k c.pc 1#7 (c.ell.getLsbD 2) ((weightAddrSpec c tok).extractLsb' 14 4) (expIsEndpt arg0)))
    (hwRa : c.pc = 1#8 → wireBitsEq preW wromRaWires ((weightAddrSpec c tok).truncate 14))
    (hwRd : c.pc = 1#8 →
      wireBitsEq postW (weightBankRdWires ((weightAddrSpec c tok).extractLsb' 14 4).toNat)
        (BitVec.ofInt 10 (decodeWeightWord (weightAddrSpec c tok).toNat)))
    (heRa : isLutPc c.pc = true → expIsEndpt arg0 = false → wireBitsEq preW expIdxWires (expClampIdx12 arg0))
    (heRd : isLutPc c.pc = true → expIsEndpt arg0 = false →
      wireBitsEq postW expPromOutWires (BitVec.ofNat 32 (decodeExpWord (expClampIdx12 arg0).toNat).toNat)) :
    let wbank := (weightAddrSpec c tok).extractLsb' 14 4
    let expIdx := (max 0 (min 4096 arg0.toInt)).toNat
    activePhysicalRows false preW postW =
      if c.pc == 1#8 then
        [{ bank := ":weights", laneIdx := 27 + wbank.toNat,
           addr := some (.rom .emb 0 tok.toNat c.ii.toNat),
           val := some (netlistRomFn .emb 0 tok.toNat c.ii.toNat) }]
      else if isLutPc c.pc then
        [{ bank := ":exp", laneIdx := if expIsEndpt arg0 then 45 else 44,
           addr := some (.rom .exp 0 0 expIdx),
           val := some (netlistRomFn .exp 0 0 expIdx) }]
      else [] := by
  intro wbank expIdx
  have hnot0 : (1#7 == 0#7) = false := rfl
  have hcrAge1 : ∀ k < 47,
      coreReadLaneRe k c.pc 1#7 (c.ell.getLsbD 2) wbank (expIsEndpt arg0) =
        if k == 44 then isLutPc c.pc && !expIsEndpt arg0
        else if k == 45 then isLutPc c.pc && expIsEndpt arg0
        else if 27 ≤ k && k < 43 then (c.pc == 1#8) && (wbank == BitVec.ofNat 4 (k - 27))
        else false := by
    intro k hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
    | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 43 | 46 => rfl
    | 44 | 45 => simp [coreReadLaneRe]
    | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 =>
      simp [coreReadLaneRe]
    | _ + 47 => omega
  by_cases hpc1 : c.pc = 1#8
  · have hlutF : isLutPc c.pc = false := by rw [hpc1]; rfl
    have hpc1B : (c.pc == 1#8) = true := beq_iff_eq.mpr hpc1
    simp only [hpc1B, ↓reduceIte]
    have hwbLt : wbank.toNat < 16 := wbank.isLt
    let row : ActiveRow :=
      { bank := ":weights", laneIdx := 27 + wbank.toNat,
        addr := some (.rom .emb 0 tok.toNat c.ii.toNat),
        val := some (netlistRomFn .emb 0 tok.toNat c.ii.toNat) }
    have hact := activePhysicalRows_of_spec false preW postW
      (fun k => if k == 27 + wbank.toNat then some row else none) fun k hk => by
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hRe k hk, hcrAge1 k hk, hlutF, hpc1B]
      by_cases hkeq : k = 27 + wbank.toNat
      · subst hkeq
        simp only [beq_self_eq_true, ↓reduceIte]
        have hne44 : (27 + wbank.toNat == 44) = false := by simp [show 27 + wbank.toNat ≠ 44 by omega]
        have hne45 : (27 + wbank.toNat == 45) = false := by simp [show 27 + wbank.toNat ≠ 45 by omega]
        have hge27 : (27 ≤ 27 + wbank.toNat && 27 + wbank.toNat < 43) = true := by simp; omega
        have hbv : BitVec.ofNat 4 (27 + wbank.toNat - 27) = wbank := by
          apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hwbLt]
        refine ⟨by simp only [hne44, hne45, Bool.false_eq_true, ↓reduceIte, hge27, hbv, beq_self_eq_true]; rfl, ?_⟩
        have hflat := (weightAddrSpec_toNat_eq c tok hpcLt hellLt hiiLt hjjLt htokLt (fun h => absurd (hpc1.symm.trans h) (by decide))).1 hpc1
        have hi_eq : (c.ii.zeroExtend 10).toNat = c.ii.toNat := by
          rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.ii.isLt; omega)]
        have hi64 : c.ii.toNat < 64 := by
          have h1 := hiiLt; rw [hpc1] at h1; rw [BitVec.lt_def, hi_eq] at h1; exact h1
        have hpr := probeTrainedAddressAux_weightFlatAddr .emb 0 tok.toNat c.ii.toNat ⟨rfl, htokLt hpc1B, hi64⟩
        have haddr := weight_laneAddress_eq preW (weightAddrSpec c tok) .emb 0 tok.toNat c.ii.toNat hflat hpr (hwRa hpc1)
        have hword := weight_laneWord_eq postW wbank (weightAddrSpec c tok).toNat (hwRd hpc1)
        rw [hflat] at hword
        have hbank := (weight_lane_spec ⟨wbank.toNat, hwbLt⟩).1
        dsimp only [row]
        rw [hbank, haddr, hword]; rfl
      · have hne : (k == 27 + wbank.toNat) = false := beq_false_of_ne hkeq
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        by_cases h44 : k = 44
        · subst h44; rfl
        · by_cases h45 : k = 45
          · subst h45; rfl
          · have h44' : (k == 44) = false := beq_false_of_ne h44
            have h45' : (k == 45) = false := beq_false_of_ne h45
            simp only [h44', h45', Bool.false_eq_true, ↓reduceIte]
            by_cases hr : 27 ≤ k ∧ k < 43
            · have hr' : (27 ≤ k && k < 43) = true := by simp [hr]
              have hneBv : (wbank == BitVec.ofNat 4 (k - 27)) = false := by
                simp only [beq_eq_false_iff_ne, ne_eq]
                intro heq; apply hkeq
                have := congrArg BitVec.toNat heq
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k - 27 < 16)] at this
                omega
              simp only [hr', ↓reduceIte, Bool.true_and, hneBv]; rfl
            · have hr' : (27 ≤ k && k < 43) = false := by simp; omega
              simp only [hr', Bool.false_eq_true, ↓reduceIte]; rfl
    rw [hact, filterMap_range_single 47 (27 + wbank.toNat) (by omega) row]
  · have hpc1F : (c.pc == 1#8) = false := beq_false_of_ne hpc1
    simp only [hpc1F, Bool.false_eq_true, ↓reduceIte]
    by_cases hlut : isLutPc c.pc = true
    · simp only [hlut, ↓reduceIte]
      cases hend : expIsEndpt arg0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases (expClamp_toNat_spec arg0).2 hend with ⟨hidxEq, hidxLt⟩
        let row : ActiveRow :=
          { bank := ":exp", laneIdx := 44,
            addr := some (.rom .exp 0 0 expIdx),
            val := some (netlistRomFn .exp 0 0 expIdx) }
        have hact := activePhysicalRows_of_spec false preW postW
          (fun k => if k == 44 then some row else none) fun k hk => by
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hRe k hk, hcrAge1 k hk, hlut, hpc1F, hend]
          by_cases hk44 : k = 44
          · subst hk44
            simp only [beq_self_eq_true, ↓reduceIte]
            refine ⟨rfl, ?_⟩
            have haddr : laneAddress (observerLanes[44]'(by decide)) false preW = some (.rom .exp 0 0 expIdx) := by
              dsimp only [laneAddress]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [evalProbeWord_of_wireBitsEq preW expIdxWires _ (expClampIdx12 arg0) rfl lane44_ra_eq (heRa hlut hend)]
              simp only [Option.map_some, probeAddress, hidxEq]; rfl
            have hent := exp_rom_entry_valid (expClampIdx12 arg0).toNat (expClampIdx12 arg0).isLt
            have hlt31 : (decodeExpWord (expClampIdx12 arg0).toNat).toNat < 2 ^ 31 := by omega
            have hlt32 : (decodeExpWord (expClampIdx12 arg0).toNat).toNat < 2 ^ 32 := by omega
            have hword : laneWord (observerLanes[44]'(by decide)) false postW = some (netlistRomFn .exp 0 0 expIdx) := by
              rw [lane44_word_eq postW _ (heRd hlut hend)]
              simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt hlt31, netlistRomFn, expIdx]
              rw [← hidxEq, Int.ofNat_eq_natCast, Int.toNat_of_nonneg (decodeExpWord_nonneg _)]
            dsimp only [row]; rw [haddr, hword]; rfl
          · have hne44 : (k == 44) = false := beq_false_of_ne hk44
            simp only [hne44, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
            split <;> first | rfl | (split <;> rfl)
        rw [hact, filterMap_range_single 47 44 (by decide) row]
      · simp only [↓reduceIte]
        have hidx4096 : expIdx = 4096 := (expClamp_toNat_spec arg0).1 hend
        let row : ActiveRow :=
          { bank := ":exp", laneIdx := 45,
            addr := some (.rom .exp 0 0 expIdx),
            val := some (netlistRomFn .exp 0 0 expIdx) }
        have hact := activePhysicalRows_of_spec false preW postW
          (fun k => if k == 45 then some row else none) fun k hk => by
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hRe k hk, hcrAge1 k hk, hlut, hpc1F, hend]
          by_cases hk45 : k = 45
          · subst hk45
            simp only [beq_self_eq_true, ↓reduceIte]
            refine ⟨rfl, ?_⟩
            have haddr : laneAddress (observerLanes[45]'(by decide)) false preW = some (.rom .exp 0 0 expIdx) := by
              rw [hidx4096]; dsimp only [laneAddress]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [show (observerLanes[45]'(by decide)).ra = #[] from rfl, evalProbeWord_empty]; rfl
            have hword : laneWord (observerLanes[45]'(by decide)) false postW = some (netlistRomFn .exp 0 0 expIdx) := by
              rw [lane45_word_eq, hidx4096]; rfl
            dsimp only [row]; rw [haddr, hword]; rfl
          · have hne45 : (k == 45) = false := beq_false_of_ne hk45
            simp only [hne45, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_and]
            split <;> first | rfl | (split <;> rfl)
        rw [hact, filterMap_range_single 47 45 (by decide) row]
    · have hlutF : isLutPc c.pc = false := by cases h : isLutPc c.pc <;> simp_all
      simp only [hlutF, Bool.false_eq_true, ↓reduceIte]
      have hact := activePhysicalRows_of_spec false preW postW (fun _ => none) fun k hk => by
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hRe k hk, hcrAge1 k hk, hlutF, hpc1F]
        simp only [Bool.false_and]
        split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))
      rw [hact, filterMap_range_none]

/-! ## 6. `age = 0` Read Lanes, `orderPhysicalReads` ↔ `firstReads`, & `GhostFetchedInv` -/

abbrev ctrlEnv (c : CoreCtrlRegs) : LoopEnv :=
  { ell := c.ell.toNat, pos := c.pos.toNat, i := c.ii.toNat, j := c.jj.toNat, k := c.kk.toNat }

/-- Exact lane index in `0..46` for each bank name (given `ellHi`, `wbank`, `expEndpt`). -/
def expectedBankLane (ellHi : Bool) (wbank : BitVec 4) (expEndpt : Bool) (bankName : String) : Nat :=
  match bankName with
  | ":token"   => 0  | ":ss"     => 1  | ":den"    => 2  | ":a"      => 3  | ":b"      => 4
  | ":c"       => 5  | ":e"      => 6  | ":best"   => 7  | ":winner" => 8
  | ":x"       => 9  | ":n"      => 10 | ":q"      => 11 | ":k"      => 12 | ":v"      => 13
  | ":out"     => 14 | ":score"  => 15 | ":prob"   => 16 | ":max"    => 17 | ":sum"    => 18
  | ":att"     => 19 | ":gate"   => 20 | ":up"     => 21 | ":logit"  => 22
  | ":kc"      => if ellHi then 24 else 23
  | ":vc"      => if ellHi then 26 else 25
  | ":weights" => 27 + wbank.toNat
  | ":rotary"  => 43
  | ":exp"     => if expEndpt then 45 else 44
  | ":tape"    => 46
  | _          => 0

theorem expectedBankLane_lt47 (ellHi : Bool) (wbank : BitVec 4) (expEndpt : Bool) (b : String) :
    expectedBankLane ellHi wbank expEndpt b < 47 := by
  have hwb : wbank.toNat < 16 := wbank.isLt
  unfold expectedBankLane
  split <;> (try cases ellHi) <;> (try cases expEndpt) <;> (try simp only [Bool.false_eq_true, ↓reduceIte]) <;> omega

/-- Deduplicated list of `age = 0` read lane indices from `(pcInstr pc).args` (in operand order). -/
def dedupList [BEq α] : List α → List α → List α
  | [], _ => []
  | x :: xs, seen =>
    if seen.contains x then dedupList xs seen
    else x :: dedupList xs (x :: seen)

def age0ArgBanks (pc : Nat) : List String :=
  (pcInstr pc).args.filterMap fun
    | .addr ae => some (addrExprBankName ae)
    | _        => none

def age0ActiveLanes (pc : BitVec 8) (ellHi : Bool) (wbank : BitVec 4) : List Nat :=
  (List.range 47).filter fun k => coreReadLaneRe k pc 0#7 ellHi wbank false

/-- Exhaustively verified table check over all `(pc < 104, ellHi, wbank < 16)`:
    1. Every active `age = 0` lane has a distinct `laneBank`.
    2. `orderLaneIndices (rolesOfInstr (pcInstr pc)) (age0ActiveLanes ...)` equals the exact
       deduplicated bank-lane list of `(pcInstr pc).args`!
    3. Every bank in `age0ArgBanks pc` maps via `expectedBankLane` to a lane with that exact `laneBank`
       and `coreReadLaneRe = true` at `age = 0`. -/
private theorem age0_lane_order_table :
    ∀ (p : Fin 104) (ellHi : Bool) (wb : Fin 16),
      let pc := BitVec.ofNat 8 p.val
      let wbank := BitVec.ofNat 4 wb.val
      let ks := age0ActiveLanes pc ellHi wbank
      let expKs := dedupList ((age0ArgBanks p.val).map (expectedBankLane ellHi wbank false)) []
      (ks.map laneBank).Nodup ∧
      orderLaneIndices (rolesOfInstr (pcInstr p.val)) ks = expKs ∧
      (∀ k ∈ ks, coreReadLaneRe k pc 0#7 ellHi wbank false = true) ∧
      (∀ b ∈ age0ArgBanks p.val, laneBank (expectedBankLane ellHi wbank false b) = b) := by
  native_decide

/-- Exact `Addr` read by each lane `k ∈ 0..46` on `age = 0`! -/
def coreReadLaneAddr (c : CoreCtrlRegs) (tok : BitVec 10) (k : Nat) : Addr :=
  match k with
  | 0  => .scalar .token | 1  => .scalar .ss | 2  => .scalar .den | 3  => .scalar .a
  | 4  => .scalar .b     | 5  => .scalar .c  | 6  => .scalar .e   | 7  => .scalar .best
  | 8  => .scalar .winner
  | 9  => .idx1 .x (xRaSpec c).toNat
  | 10 => .idx1 .n (nRaSpec c).toNat
  | 11 => .idx1 .q (qRaSpec c).toNat
  | 12 => .idx1 .k (kRaSpec c).toNat
  | 13 => .idx1 .v (vRaSpec c).toNat
  | 14 => .idx1 .out (outRaSpec c).toNat
  | 15 => .idx2 .score (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat
  | 16 => .idx2 .prob (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat
  | 17 => .idx1 .max (maxRaSpec c).toNat
  | 18 => .idx1 .sum (sumRaSpec c).toNat
  | 19 => .idx1 .att (attRaSpec c).toNat
  | 20 => .idx1 .gate (gateRaSpec c).toNat
  | 21 => .idx1 .up (upRaSpec c).toNat
  | 22 => .idx1 .logit (logitRaSpec c).toNat
  | 23 | 24 => .idx3 .kc c.ell.toNat (c.jj.truncate 7).toNat (((c.ii.extractLsb' 1 2) ++ c.kk).toNat)
  | 25 | 26 => .idx3 .vc c.ell.toNat (c.jj.truncate 7).toNat (((c.ii.extractLsb' 1 2) ++ c.kk).toNat)
  | 43 =>
    let isSin := c.pc == 23#8 || c.pc == 24#8 || c.pc == 31#8 || c.pc == 32#8
    .rom (if isSin then .sin else .cos) 0 c.pos.toNat (c.ii.truncate 2).toNat
  | 46 => .idx1 .tape c.pos.toNat
  | _ =>
    if c.pc == 1#8 then .rom .emb 0 tok.toNat c.ii.toNat
    else if c.pc == 6#8 then .rom .an c.ell.toNat 0 c.ii.toNat
    else if c.pc == 11#8 then .rom .wq c.ell.toNat c.ii.toNat c.jj.toNat
    else if c.pc == 15#8 then .rom .wk c.ell.toNat c.ii.toNat c.jj.toNat
    else if c.pc == 19#8 then .rom .wv c.ell.toNat c.ii.toNat c.jj.toNat
    else if c.pc == 54#8 then .rom .wo c.ell.toNat c.ii.toNat c.jj.toNat
    else if c.pc == 63#8 then .rom .fn c.ell.toNat 0 c.ii.toNat
    else if c.pc == 68#8 then .rom .w1 c.ell.toNat c.ii.toNat c.jj.toNat
    else if c.pc == 72#8 then .rom .w3 c.ell.toNat c.ii.toNat c.jj.toNat
    else if c.pc == 85#8 then .rom .w2 c.ell.toNat c.ii.toNat c.jj.toNat
    else if c.pc == 94#8 then .rom .final 0 0 c.ii.toNat
    else .rom .emb 0 c.ii.toNat c.jj.toNat

/-- Helper: `rotaryRaSpec` splits into `isSin`, `pos`, `ii[1:0]` for `probeAddress ":rotary"`. -/
private theorem rotary_append_div_mod (isSin : Bool) (pos : BitVec 7) (m : BitVec 2) :
    let n := (BitVec.ofBool isSin ++ pos ++ m : BitVec 10).toNat
    (n < 512 ↔ isSin = false) ∧ (n / 4) % 128 = pos.toNat ∧ n % 4 = m.toNat := by
  have hall : ∀ (s : Bool) (p : BitVec 7) (q : BitVec 2),
      let n := (BitVec.ofBool s ++ p ++ q : BitVec 10).toNat
      ((n < 512) = (!s)) ∧ (n / 4) % 128 = p.toNat ∧ n % 4 = q.toNat := by native_decide
  have h := hall isSin pos m
  refine ⟨?_, h.2.1, h.2.2⟩
  cases isSin <;> simp_all

private def tapeRaWires : Array Nat := #[951, 952, 947, 5174, 940, 936, 932]

private theorem laneRa_eq_map_table :
    (observerLanes[9]'(by decide)).ra = xRaWires.map .wire ∧
    (observerLanes[10]'(by decide)).ra = nRaWires.map .wire ∧
    (observerLanes[11]'(by decide)).ra = qRaWires.map .wire ∧
    (observerLanes[12]'(by decide)).ra = kRaWires.map .wire ∧
    (observerLanes[13]'(by decide)).ra = vRaWires.map .wire ∧
    (observerLanes[14]'(by decide)).ra = outRaWires.map .wire ∧
    (observerLanes[15]'(by decide)).ra = scoreRaWires.map .wire ∧
    (observerLanes[16]'(by decide)).ra = probRaWires.map .wire ∧
    (observerLanes[17]'(by decide)).ra = maxRaWires.map .wire ∧
    (observerLanes[18]'(by decide)).ra = sumRaWires.map .wire ∧
    (observerLanes[19]'(by decide)).ra = attRaWires.map .wire ∧
    (observerLanes[20]'(by decide)).ra = gateRaWires.map .wire ∧
    (observerLanes[21]'(by decide)).ra = upRaWires.map .wire ∧
    (observerLanes[22]'(by decide)).ra = logitRaWires.map .wire ∧
    (observerLanes[23]'(by decide)).ra = kcRaWires.map .wire ∧
    (observerLanes[24]'(by decide)).ra = kcRaWires.map .wire ∧
    (observerLanes[25]'(by decide)).ra = vcRaWires.map .wire ∧
    (observerLanes[26]'(by decide)).ra = vcRaWires.map .wire ∧
    (observerLanes[43]'(by decide)).ra = rotaryRaWires.map .wire ∧
    (observerLanes[46]'(by decide)).ra = tapeRaWires.map .wire := by
  native_decide

private theorem laneRd_eq_map_table :
    (observerLanes[0]'(by decide)).rd = tokenRdWires.map .wire ∧
    (observerLanes[1]'(by decide)).rd = ssRdWires.map .wire ∧
    (observerLanes[2]'(by decide)).rd = denRdWires.map .wire ∧
    (observerLanes[3]'(by decide)).rd = aRdWires.map .wire ∧
    (observerLanes[4]'(by decide)).rd = bRdWires.map .wire ∧
    (observerLanes[5]'(by decide)).rd = cRdWires.map .wire ∧
    (observerLanes[6]'(by decide)).rd = eRdWires.map .wire ∧
    (observerLanes[7]'(by decide)).rd = bestRdWires.map .wire ∧
    (observerLanes[8]'(by decide)).rd = winnerRdWires.map .wire ∧
    (observerLanes[9]'(by decide)).rd = xRdWires.map .wire ∧
    (observerLanes[10]'(by decide)).rd = nRdWires.map .wire ∧
    (observerLanes[11]'(by decide)).rd = qRdWires.map .wire ∧
    (observerLanes[12]'(by decide)).rd = kRdWires.map .wire ∧
    (observerLanes[13]'(by decide)).rd = vRdWires.map .wire ∧
    (observerLanes[14]'(by decide)).rd = outRdWires.map .wire ∧
    (observerLanes[15]'(by decide)).rd = scoreRdWires.map .wire ∧
    (observerLanes[16]'(by decide)).rd = probRdWires.map .wire ∧
    (observerLanes[17]'(by decide)).rd = maxRdWires.map .wire ∧
    (observerLanes[18]'(by decide)).rd = sumRdWires.map .wire ∧
    (observerLanes[19]'(by decide)).rd = attRdWires.map .wire ∧
    (observerLanes[20]'(by decide)).rd = gateRdWires.map .wire ∧
    (observerLanes[21]'(by decide)).rd = upRdWires.map .wire ∧
    (observerLanes[22]'(by decide)).rd = logitRdWires.map .wire ∧
    (observerLanes[23]'(by decide)).rd = kc0RdWires.map .wire ∧
    (observerLanes[24]'(by decide)).rd = kc1RdWires.map .wire ∧
    (observerLanes[25]'(by decide)).rd = vc0RdWires.map .wire ∧
    (observerLanes[26]'(by decide)).rd = vc1RdWires.map .wire ∧
    (observerLanes[43]'(by decide)).rd = rotaryRdWires.map .wire ∧
    (observerLanes[46]'(by decide)).rd = tapeRdWires.map .wire := by
  native_decide

private theorem coreCtrlDffs_pos_spec : ∀ j : Fin 7,
    17 + j.val < coreCtrlDffs.size ∧
    (coreCtrlDffs[17 + j.val]'(by show 17 + j.val < 54; omega)).q = tapeRaWires.getD j.val 0 ∧
    (coreCtrlDffs[17 + j.val]'(by show 17 + j.val < 54; omega)).idx = ctrl_pos_dffs.getD j.val 0 := by
  native_decide

private theorem age0_laneAddress_eq_aux (W : Array Bit4) (c : CoreCtrlRegs) (tok : BitVec 10)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (htokLt : (c.pc == 1#8) = true → tok.toNat < 512)
    (hfinalEll : c.pc = 94#8 → c.ell = 0#3)
    (aXR : wireBitsDual W xRaWires (xRaSpec c) (c.pc == 3#8 || c.pc == 6#8 || c.pc == 57#8 || c.pc == 60#8 || c.pc == 63#8 || c.pc == 88#8 || c.pc == 91#8 || c.pc == 94#8))
    (aNR : wireBitsDual W nRaWires (nRaSpec c) (c.pc == 11#8 || c.pc == 15#8 || c.pc == 19#8 || c.pc == 68#8 || c.pc == 72#8 || c.pc == 99#8))
    (aQR : wireBitsDual W qRaWires (qRaSpec c) (c.pc == 11#8 || c.pc == 12#8 || c.pc == 22#8 || c.pc == 23#8 || c.pc == 24#8 || c.pc == 25#8 || c.pc == 43#8))
    (aKR : wireBitsDual W kRaWires (kRaSpec c) (c.pc == 15#8 || c.pc == 16#8 || c.pc == 30#8 || c.pc == 31#8 || c.pc == 32#8 || c.pc == 33#8 || c.pc == 38#8))
    (aVR : wireBitsDual W vRaWires (vRaSpec c) (c.pc == 19#8 || c.pc == 20#8 || c.pc == 39#8))
    (aOutR : wireBitsDual W outRaWires (outRaSpec c) (c.pc == 54#8 || c.pc == 55#8 || c.pc == 57#8 || c.pc == 85#8 || c.pc == 86#8 || c.pc == 88#8))
    (aScR : wireBitsDual W scoreRaWires (scoreRaSpec c) (c.pc == 43#8 || c.pc == 44#8 || c.pc == 46#8 || c.pc == 47#8))
    (aPrR : wireBitsDual W probRaWires (probRaSpec c) (c.pc == 49#8 || c.pc == 51#8))
    (aMaxR : wireBitsDual W maxRaWires (maxRaSpec c) (c.pc == 46#8 || c.pc == 47#8))
    (aSumR : wireBitsDual W sumRaWires (sumRaSpec c) (c.pc == 49#8 || c.pc == 52#8))
    (aAttR : wireBitsDual W attRaWires (attRaSpec c) (c.pc == 51#8 || c.pc == 52#8 || c.pc == 54#8))
    (aGateR : wireBitsDual W gateRaWires (gateRaSpec c) (c.pc == 68#8 || c.pc == 69#8 || c.pc == 75#8 || c.pc == 77#8 || c.pc == 78#8 || c.pc == 85#8))
    (aUpR : wireBitsDual W upRaWires (upRaSpec c) (c.pc == 72#8 || c.pc == 73#8 || c.pc == 78#8))
    (aLogR : wireBitsDual W logitRaWires (logitRaSpec c) (c.pc == 99#8 || c.pc == 100#8 || c.pc == 102#8 || c.pc == 103#8))
    (aKcR : wireBitsDual W kcRaWires (kvRa14Spec c) (c.pc == 43#8))
    (aVcR : wireBitsDual W vcRaWires (kvRa14Spec c) (c.pc == 51#8))
    (aRotR : wireBitsDual W rotaryRaWires (rotaryRaSpec c) (c.pc == 22#8 || c.pc == 23#8 || c.pc == 24#8 || c.pc == 25#8 || c.pc == 30#8 || c.pc == 31#8 || c.pc == 32#8 || c.pc == 33#8))
    (hWromRa : c.pc ≠ 1#8 → isWeightPc c.pc = true → wireBitsEq W wromRaWires ((weightAddrSpec c tok).truncate 14))
    (hPosW : wireBitsEq W tapeRaWires c.pos) :
    let wbank := (weightAddrSpec c tok).extractLsb' 14 4
    ∀ (k : Nat) (hk : k < 47),
      coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) wbank false = true →
      laneAddress (observerLanes[k]'(by rw [observerLanes_size]; omega)) false W =
        some (coreReadLaneAddr c tok k) := by
  intro wbank k hk hact
  have eqOfDual : ∀ {n : Nat} {wids : Array Nat} {v : BitVec n} {flg : Bool},
      wireBitsDual W wids v flg → flg = true → wireBitsEq W wids v := by
    intro n wids v flg hd hf i hi; have h := hd i hi; rw [hf] at h; exact eq_of_ofDual_le h
  rcases laneRa_eq_map_table with ⟨ra9, ra10, ra11, ra12, ra13, ra14, ra15, ra16, ra17, ra18,
    ra19, ra20, ra21, ra22, ra23, ra24, ra25, ra26, ra43, ra46⟩
  have hIdx1 : ∀ {w : Nat} (idx : Nat) (hidx : idx < 47) (bnk : Bank) (wids : Array Nat) (bv : BitVec w),
      let l := observerLanes[idx]'(by rw [observerLanes_size]; omega)
      wids.size = w → l.ra = wids.map .wire → l.offset = 0 →
      (∀ n, probeAddress l.bank (some n) = some (.idx1 bnk n)) →
      wireBitsEq W wids bv →
      laneAddress l false W = some (.idx1 bnk bv.toNat) := by
    intro w idx hidx bnk wids bv l hsz hra hoff hp hw
    dsimp only [laneAddress]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalProbeWord_of_wireBitsEq W wids l.ra bv hsz hra hw, Option.map_some, hoff, Nat.add_zero, hp]
  have hScalar : ∀ (idx : Nat) (hidx : idx < 47) (bnk : Bank),
      let l := observerLanes[idx]'(by rw [observerLanes_size]; omega)
      l.ra = #[] → probeAddress l.bank (some (0 + l.offset)) = some (.scalar bnk) →
      laneAddress l false W = some (.scalar bnk) := by
    intro idx hidx bnk l hra hp
    dsimp only [laneAddress]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hra, evalProbeWord_empty]; exact hp
  by_cases hw : 27 ≤ k ∧ k < 43
  · have hcr : coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) wbank false =
        ((c.pc != 1#8 && isWeightPc c.pc) && (wbank == BitVec.ofNat 4 (k - 27))) := by
      have hcases : k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨
          k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 39 ∨ k = 40 ∨ k = 41 ∨ k = 42 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [coreReadLaneRe]
    rw [hcr] at hact
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hact
    rcases hact with ⟨⟨hne1, hisW⟩, hwbEq⟩
    have hwbNat : k = 27 + wbank.toNat := by
      have := congrArg BitVec.toNat hwbEq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k - 27 < 16)] at this; omega
    have hraW : wireBitsEq W wromRaWires ((weightAddrSpec c tok).truncate 14) := hWromRa hne1 hisW
    have hflats := weightAddrSpec_toNat_eq c tok hpcLt hellLt hiiLt hjjLt htokLt hfinalEll
    have he5 : c.ell.toNat < 5 := hellLt
    have hi_eq : (c.ii.zeroExtend 10).toNat = c.ii.toNat := by
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.ii.isLt; omega)]
    have hj_eq : (c.jj.zeroExtend 10).toNat = c.jj.toNat := by
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.jj.isLt; omega)]
    have hltI : c.ii.toNat < (pcNi c.pc).toNat := by rw [← hi_eq]; exact hiiLt
    have hltJ : c.jj.toNat < (pcNj c.pc c.pos).toNat := by rw [← hj_eq]; exact hjjLt
    have hpcCases : c.pc = 6#8 ∨ c.pc = 11#8 ∨ c.pc = 15#8 ∨ c.pc = 19#8 ∨ c.pc = 54#8 ∨ c.pc = 63#8 ∨
        c.pc = 68#8 ∨ c.pc = 72#8 ∨ c.pc = 85#8 ∨ c.pc = 94#8 ∨ c.pc = 99#8 := by
      revert hisW hne1; generalize c.pc = p; revert p; decide
    subst hwbNat
    have hnotOther : coreReadLaneAddr c tok (27 + wbank.toNat) =
        (if c.pc == 1#8 then .rom .emb 0 tok.toNat c.ii.toNat
         else if c.pc == 6#8 then .rom .an c.ell.toNat 0 c.ii.toNat
         else if c.pc == 11#8 then .rom .wq c.ell.toNat c.ii.toNat c.jj.toNat
         else if c.pc == 15#8 then .rom .wk c.ell.toNat c.ii.toNat c.jj.toNat
         else if c.pc == 19#8 then .rom .wv c.ell.toNat c.ii.toNat c.jj.toNat
         else if c.pc == 54#8 then .rom .wo c.ell.toNat c.ii.toNat c.jj.toNat
         else if c.pc == 63#8 then .rom .fn c.ell.toNat 0 c.ii.toNat
         else if c.pc == 68#8 then .rom .w1 c.ell.toNat c.ii.toNat c.jj.toNat
         else if c.pc == 72#8 then .rom .w3 c.ell.toNat c.ii.toNat c.jj.toNat
         else if c.pc == 85#8 then .rom .w2 c.ell.toNat c.ii.toNat c.jj.toNat
         else if c.pc == 94#8 then .rom .final 0 0 c.ii.toNat
         else .rom .emb 0 c.ii.toNat c.jj.toNat) := by
      have hcases : wbank.toNat = 0 ∨ wbank.toNat = 1 ∨ wbank.toNat = 2 ∨ wbank.toNat = 3 ∨
          wbank.toNat = 4 ∨ wbank.toNat = 5 ∨ wbank.toNat = 6 ∨ wbank.toNat = 7 ∨
          wbank.toNat = 8 ∨ wbank.toNat = 9 ∨ wbank.toNat = 10 ∨ wbank.toNat = 11 ∨
          wbank.toNat = 12 ∨ wbank.toNat = 13 ∨ wbank.toNat = 14 ∨ wbank.toNat = 15 := by have := wbank.isLt; omega
      rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
    rw [hnotOther]
    rcases hpcCases with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · rw [hp] at hltI; have hni : (pcNi 6#8).toNat = 64 := rfl
      have hpr := probeTrainedAddressAux_weightFlatAddr .an c.ell.toNat 0 c.ii.toNat ⟨he5, rfl, by omega⟩
      have h := weight_laneAddress_eq W (weightAddrSpec c tok) .an c.ell.toNat 0 c.ii.toNat (hflats.2.1 hp) hpr hraW
      simp only [hp]; exact h
    · rw [hp] at hltI hltJ; have hni : (pcNi 11#8).toNat = 64 := rfl; have hnj : (pcNj 11#8 c.pos).toNat = 64 := rfl
      have hpr := probeTrainedAddressAux_weightFlatAddr .wq c.ell.toNat c.ii.toNat c.jj.toNat ⟨he5, by omega, by omega⟩
      have h := weight_laneAddress_eq W (weightAddrSpec c tok) .wq c.ell.toNat c.ii.toNat c.jj.toNat (hflats.2.2.1 hp) hpr hraW
      simp only [hp]; exact h
    · rw [hp] at hltI hltJ; have hni : (pcNi 15#8).toNat = 32 := rfl; have hnj : (pcNj 15#8 c.pos).toNat = 64 := rfl
      have hpr := probeTrainedAddressAux_weightFlatAddr .wk c.ell.toNat c.ii.toNat c.jj.toNat ⟨he5, by omega, by omega⟩
      have h := weight_laneAddress_eq W (weightAddrSpec c tok) .wk c.ell.toNat c.ii.toNat c.jj.toNat (hflats.2.2.2.1 hp) hpr hraW
      simp only [hp]; exact h
    · rw [hp] at hltI hltJ; have hni : (pcNi 19#8).toNat = 32 := rfl; have hnj : (pcNj 19#8 c.pos).toNat = 64 := rfl
      have hpr := probeTrainedAddressAux_weightFlatAddr .wv c.ell.toNat c.ii.toNat c.jj.toNat ⟨he5, by omega, by omega⟩
      have h := weight_laneAddress_eq W (weightAddrSpec c tok) .wv c.ell.toNat c.ii.toNat c.jj.toNat (hflats.2.2.2.2.1 hp) hpr hraW
      simp only [hp]; exact h
    · rw [hp] at hltI hltJ; have hni : (pcNi 54#8).toNat = 64 := rfl; have hnj : (pcNj 54#8 c.pos).toNat = 64 := rfl
      have hpr := probeTrainedAddressAux_weightFlatAddr .wo c.ell.toNat c.ii.toNat c.jj.toNat ⟨he5, by omega, by omega⟩
      have h := weight_laneAddress_eq W (weightAddrSpec c tok) .wo c.ell.toNat c.ii.toNat c.jj.toNat (hflats.2.2.2.2.2.1 hp) hpr hraW
      simp only [hp]; exact h
    · rw [hp] at hltI; have hni : (pcNi 63#8).toNat = 64 := rfl
      have hpr := probeTrainedAddressAux_weightFlatAddr .fn c.ell.toNat 0 c.ii.toNat ⟨he5, rfl, by omega⟩
      have h := weight_laneAddress_eq W (weightAddrSpec c tok) .fn c.ell.toNat 0 c.ii.toNat (hflats.2.2.2.2.2.2.1 hp) hpr hraW
      simp only [hp]; exact h
    · rw [hp] at hltI hltJ; have hni : (pcNi 68#8).toNat = 172 := rfl; have hnj : (pcNj 68#8 c.pos).toNat = 64 := rfl
      have hpr := probeTrainedAddressAux_weightFlatAddr .w1 c.ell.toNat c.ii.toNat c.jj.toNat ⟨he5, by omega, by omega⟩
      have h := weight_laneAddress_eq W (weightAddrSpec c tok) .w1 c.ell.toNat c.ii.toNat c.jj.toNat (hflats.2.2.2.2.2.2.2.1 hp) hpr hraW
      simp only [hp]; exact h
    · rw [hp] at hltI hltJ; have hni : (pcNi 72#8).toNat = 172 := rfl; have hnj : (pcNj 72#8 c.pos).toNat = 64 := rfl
      have hpr := probeTrainedAddressAux_weightFlatAddr .w3 c.ell.toNat c.ii.toNat c.jj.toNat ⟨he5, by omega, by omega⟩
      have h := weight_laneAddress_eq W (weightAddrSpec c tok) .w3 c.ell.toNat c.ii.toNat c.jj.toNat (hflats.2.2.2.2.2.2.2.2.1 hp) hpr hraW
      simp only [hp]; exact h
    · rw [hp] at hltI hltJ; have hni : (pcNi 85#8).toNat = 64 := rfl; have hnj : (pcNj 85#8 c.pos).toNat = 172 := rfl
      have hpr := probeTrainedAddressAux_weightFlatAddr .w2 c.ell.toNat c.ii.toNat c.jj.toNat ⟨he5, by omega, by omega⟩
      have h := weight_laneAddress_eq W (weightAddrSpec c tok) .w2 c.ell.toNat c.ii.toNat c.jj.toNat (hflats.2.2.2.2.2.2.2.2.2.1 hp) hpr hraW
      simp only [hp]; exact h
    · rw [hp] at hltI; have hni : (pcNi 94#8).toNat = 64 := rfl
      have hpr := probeTrainedAddressAux_weightFlatAddr .final 0 0 c.ii.toNat ⟨rfl, rfl, by omega⟩
      have h := weight_laneAddress_eq W (weightAddrSpec c tok) .final 0 0 c.ii.toNat (hflats.2.2.2.2.2.2.2.2.2.2.1 hp) hpr hraW
      simp only [hp]; exact h
    · rw [hp] at hltI hltJ; have hni : (pcNi 99#8).toNat = 512 := rfl; have hnj : (pcNj 99#8 c.pos).toNat = 64 := rfl
      have hpr := probeTrainedAddressAux_weightFlatAddr .emb 0 c.ii.toNat c.jj.toNat ⟨rfl, by omega, by omega⟩
      have h := weight_laneAddress_eq W (weightAddrSpec c tok) .emb 0 c.ii.toNat c.jj.toNat (hflats.2.2.2.2.2.2.2.2.2.2.2 hp) hpr hraW
      simp only [hp]; exact h
  · match k with
    | 0 => exact hScalar 0 (by decide) .token rfl rfl
    | 1 => exact hScalar 1 (by decide) .ss rfl rfl
    | 2 => exact hScalar 2 (by decide) .den rfl rfl
    | 3 => exact hScalar 3 (by decide) .a rfl rfl
    | 4 => exact hScalar 4 (by decide) .b rfl rfl
    | 5 => exact hScalar 5 (by decide) .c rfl rfl
    | 6 => exact hScalar 6 (by decide) .e rfl rfl
    | 7 => exact hScalar 7 (by decide) .best rfl rfl
    | 8 => exact hScalar 8 (by decide) .winner rfl rfl
    | 9  => exact hIdx1 9  (by decide) .x xRaWires (xRaSpec c) rfl ra9 rfl (fun _ => rfl) (eqOfDual aXR (by simpa [coreReadLaneRe] using hact))
    | 10 => exact hIdx1 10 (by decide) .n nRaWires (nRaSpec c) rfl ra10 rfl (fun _ => rfl) (eqOfDual aNR (by simpa [coreReadLaneRe] using hact))
    | 11 => exact hIdx1 11 (by decide) .q qRaWires (qRaSpec c) rfl ra11 rfl (fun _ => rfl) (eqOfDual aQR (by simpa [coreReadLaneRe] using hact))
    | 12 => exact hIdx1 12 (by decide) .k kRaWires (kRaSpec c) rfl ra12 rfl (fun _ => rfl) (eqOfDual aKR (by simpa [coreReadLaneRe] using hact))
    | 13 => exact hIdx1 13 (by decide) .v vRaWires (vRaSpec c) rfl ra13 rfl (fun _ => rfl) (eqOfDual aVR (by simpa [coreReadLaneRe] using hact))
    | 14 => exact hIdx1 14 (by decide) .out outRaWires (outRaSpec c) rfl ra14 rfl (fun _ => rfl) (eqOfDual aOutR (by simpa [coreReadLaneRe] using hact))
    | 15 =>
      dsimp only [laneAddress, coreReadLaneAddr]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalProbeWord_of_wireBitsEq W scoreRaWires _ (scoreRaSpec c) rfl ra15 (eqOfDual aScR (by simpa [coreReadLaneRe] using hact))]
      have hdm : ((c.ii.truncate 3) ++ (c.jj.truncate 7) : BitVec 10).toNat / 128 = (c.ii.truncate 3).toNat ∧
          ((c.ii.truncate 3) ++ (c.jj.truncate 7) : BitVec 10).toNat % 128 = (c.jj.truncate 7).toNat := by
        have hall : ∀ (a : BitVec 3) (b : BitVec 7), (a ++ b).toNat / 128 = a.toNat ∧ (a ++ b).toNat % 128 = b.toNat := by native_decide
        exact hall _ _
      simp only [Option.map_some, probeAddress]
      change some (Addr.idx2 .score ((scoreRaSpec c).toNat / 128) ((scoreRaSpec c).toNat % 128)) = _
      unfold scoreRaSpec; rw [hdm.1, hdm.2]
    | 16 =>
      dsimp only [laneAddress, coreReadLaneAddr]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalProbeWord_of_wireBitsEq W probRaWires _ (probRaSpec c) rfl ra16 (eqOfDual aPrR (by simpa [coreReadLaneRe] using hact))]
      have hdm : ((c.ii.truncate 3) ++ (c.jj.truncate 7) : BitVec 10).toNat / 128 = (c.ii.truncate 3).toNat ∧
          ((c.ii.truncate 3) ++ (c.jj.truncate 7) : BitVec 10).toNat % 128 = (c.jj.truncate 7).toNat := by
        have hall : ∀ (a : BitVec 3) (b : BitVec 7), (a ++ b).toNat / 128 = a.toNat ∧ (a ++ b).toNat % 128 = b.toNat := by native_decide
        exact hall _ _
      simp only [Option.map_some, probeAddress]
      change some (Addr.idx2 .prob ((probRaSpec c).toNat / 128) ((probRaSpec c).toNat % 128)) = _
      unfold probRaSpec; rw [hdm.1, hdm.2]
    | 17 => exact hIdx1 17 (by decide) .max maxRaWires (maxRaSpec c) rfl ra17 rfl (fun _ => rfl) (eqOfDual aMaxR (by simpa [coreReadLaneRe] using hact))
    | 18 => exact hIdx1 18 (by decide) .sum sumRaWires (sumRaSpec c) rfl ra18 rfl (fun _ => rfl) (eqOfDual aSumR (by simpa [coreReadLaneRe] using hact))
    | 19 => exact hIdx1 19 (by decide) .att attRaWires (attRaSpec c) rfl ra19 rfl (fun _ => rfl) (eqOfDual aAttR (by simpa [coreReadLaneRe] using hact))
    | 20 => exact hIdx1 20 (by decide) .gate gateRaWires (gateRaSpec c) rfl ra20 rfl (fun _ => rfl) (eqOfDual aGateR (by simpa [coreReadLaneRe] using hact))
    | 21 => exact hIdx1 21 (by decide) .up upRaWires (upRaSpec c) rfl ra21 rfl (fun _ => rfl) (eqOfDual aUpR (by simpa [coreReadLaneRe] using hact))
    | 22 => exact hIdx1 22 (by decide) .logit logitRaWires (logitRaSpec c) rfl ra22 rfl (fun _ => rfl) (eqOfDual aLogR (by simpa [coreReadLaneRe] using hact))
    | 23 =>
      simp only [coreReadLaneRe, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hact
      dsimp only [laneAddress, coreReadLaneAddr]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hkvEq : kvRa14Spec c = (c.ell.truncate 2) ++ (c.jj.truncate 7) ++ ((c.ii.extractLsb' 1 2) ++ c.kk) := by
        unfold kvRa14Spec; bv_decide
      rw [evalProbeWord_of_wireBitsEq W kcRaWires _ (kvRa14Spec c) rfl ra23 (eqOfDual aKcR hact.1)]
      rcases kv_append_div_mod_lo c.ell (c.jj.truncate 7) ((c.ii.extractLsb' 1 2) ++ c.kk) hact.2 with ⟨h1, h2, h3⟩
      simp only [Option.map_some, probeAddress]
      change some (Addr.idx3 .kc ((kvRa14Spec c).toNat / 4096) (((kvRa14Spec c).toNat / 32) % 128) ((kvRa14Spec c).toNat % 32)) = _
      rw [hkvEq, h1, h2, h3]
    | 24 =>
      simp only [coreReadLaneRe, beq_self_eq_true, Bool.true_and, Bool.and_eq_true] at hact
      dsimp only [laneAddress, coreReadLaneAddr]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hkvEq : kvRa14Spec c = (c.ell.truncate 2) ++ (c.jj.truncate 7) ++ ((c.ii.extractLsb' 1 2) ++ c.kk) := by
        unfold kvRa14Spec; bv_decide
      rw [evalProbeWord_of_wireBitsEq W kcRaWires _ (kvRa14Spec c) rfl ra24 (eqOfDual aKcR hact.1)]
      rcases kv_append_div_mod_hi c.ell (c.jj.truncate 7) ((c.ii.extractLsb' 1 2) ++ c.kk) hellLt hact.2 with ⟨h4, h1, h2, h3⟩
      simp only [Option.map_some, probeAddress]
      change some (Addr.idx3 .kc (((kvRa14Spec c).toNat + 16384) / 4096) ((((kvRa14Spec c).toNat + 16384) / 32) % 128) (((kvRa14Spec c).toNat + 16384) % 32)) = _
      rw [hkvEq, h4, h1, h2, h3]
    | 25 =>
      simp only [coreReadLaneRe, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hact
      dsimp only [laneAddress, coreReadLaneAddr]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hkvEq : kvRa14Spec c = (c.ell.truncate 2) ++ (c.jj.truncate 7) ++ ((c.ii.extractLsb' 1 2) ++ c.kk) := by
        unfold kvRa14Spec; bv_decide
      rw [evalProbeWord_of_wireBitsEq W vcRaWires _ (kvRa14Spec c) rfl ra25 (eqOfDual aVcR hact.1)]
      rcases kv_append_div_mod_lo c.ell (c.jj.truncate 7) ((c.ii.extractLsb' 1 2) ++ c.kk) hact.2 with ⟨h1, h2, h3⟩
      simp only [Option.map_some, probeAddress]
      change some (Addr.idx3 .vc ((kvRa14Spec c).toNat / 4096) (((kvRa14Spec c).toNat / 32) % 128) ((kvRa14Spec c).toNat % 32)) = _
      rw [hkvEq, h1, h2, h3]
    | 26 =>
      simp only [coreReadLaneRe, beq_self_eq_true, Bool.true_and, Bool.and_eq_true] at hact
      dsimp only [laneAddress, coreReadLaneAddr]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hkvEq : kvRa14Spec c = (c.ell.truncate 2) ++ (c.jj.truncate 7) ++ ((c.ii.extractLsb' 1 2) ++ c.kk) := by
        unfold kvRa14Spec; bv_decide
      rw [evalProbeWord_of_wireBitsEq W vcRaWires _ (kvRa14Spec c) rfl ra26 (eqOfDual aVcR hact.1)]
      rcases kv_append_div_mod_hi c.ell (c.jj.truncate 7) ((c.ii.extractLsb' 1 2) ++ c.kk) hellLt hact.2 with ⟨h4, h1, h2, h3⟩
      simp only [Option.map_some, probeAddress]
      change some (Addr.idx3 .vc (((kvRa14Spec c).toNat + 16384) / 4096) ((((kvRa14Spec c).toNat + 16384) / 32) % 128) (((kvRa14Spec c).toNat + 16384) % 32)) = _
      rw [hkvEq, h4, h1, h2, h3]
    | 43 =>
      dsimp only [laneAddress, coreReadLaneAddr]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalProbeWord_of_wireBitsEq W rotaryRaWires _ (rotaryRaSpec c) rfl ra43 (eqOfDual aRotR (by simpa [coreReadLaneRe] using hact))]
      rcases rotary_append_div_mod (c.pc == 23#8 || c.pc == 24#8 || c.pc == 31#8 || c.pc == 32#8) c.pos (c.ii.truncate 2) with ⟨hlt512, hdiv, hmod⟩
      simp only [Option.map_some, probeAddress]
      change some (Addr.rom (if (rotaryRaSpec c).toNat < 512 then .cos else .sin) 0 (((rotaryRaSpec c).toNat / 4) % 128) ((rotaryRaSpec c).toNat % 4)) = _
      unfold rotaryRaSpec; rw [hdiv, hmod]
      cases hs : (c.pc == 23#8 || c.pc == 24#8 || c.pc == 31#8 || c.pc == 32#8) <;> simp_all
    | 44 | 45 => simp [coreReadLaneRe] at hact
    | 46 => exact hIdx1 46 (by decide) .tape tapeRaWires c.pos rfl ra46 rfl (fun _ => rfl) hPosW
    | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 => omega
    | _ + 47 => omega

/-- Every active `age = 0` lane's `laneAddress` equals `some (coreReadLaneAddr c tok k)`! -/
theorem age0_laneAddress_eq (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rx permit : Bool) (c : CoreCtrlRegs) (tok : BitVec 10) (tokKnown : Bool)
    (hctrl : CoreCtrlHwState st c)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x = Bit4.ofBool permit)
    (htok : wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) tokenOperandWires tok tokKnown)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hkkLt : c.kk.zeroExtend 10 < pcNk c.pc)
    (htokLt : (c.pc == 1#8) = true → tok.toNat < 512)
    (hfinalEll : c.pc = 94#8 → c.ell = 0#3)
    (hlive : c.busy = true ∧ permit = true ∧ c.fault = false) (hage0 : c.age = 0#7) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let wbank := (weightAddrSpec c tok).extractLsb' 14 4
    ∀ (k : Nat) (hk : k < 47),
      coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) wbank false = true →
      laneAddress (observerLanes[k]'(by rw [observerLanes_size]; omega)) false preW =
        some (coreReadLaneAddr c tok k) := by
  intro preW wbank
  have hAddr := core_lane_addr_equiv st hsh rx c hctrl hpcLt hellLt hiiLt hjjLt hkkLt
  dsimp only at hAddr
  rcases hAddr with ⟨aXR, _, aNR, _, aQR, _, aKR, _, aVR, _, aOutR, _, aScR, _, aPrR, _,
    aMaxR, _, aSumR, _, aAttR, _, aGateR, _, aUpR, _, aLogR, _, aKcR, _, aVcR, _, aRotR⟩
  have hWrom := core_weight_addr_equiv serviceRoms st hsh rx permit c tok tokKnown hctrl hpermit htok
    (fun h => by rw [hage0] at h; simp at h) hpcLt hellLt hiiLt hjjLt htokLt
  have hWromRa : c.pc ≠ 1#8 → isWeightPc c.pc = true → wireBitsEq preW wromRaWires ((weightAddrSpec c tok).truncate 14) := by
    intro hne1 hisW b hb
    have hwreadT : (c.busy && permit && !c.fault &&
        ((c.pc == 1#8 && c.age == 1#7) || (c.pc != 1#8 && isWeightPc c.pc && c.age == 0#7))) = true := by
      rw [hlive.1, hlive.2.1, hlive.2.2, hage0, hisW]; simp [bne_iff_ne, hne1]
    have h := hWrom.2.2.1 b hb; rw [hwreadT] at h; exact eq_of_ofDual_le h
  have hPosW : wireBitsEq preW tapeRaWires c.pos := by
    intro b hb
    rcases coreCtrlDffs_pos_spec ⟨b, hb⟩ with ⟨hsz, hqEq, hiEq⟩
    have hq := dffSpec_q_wire coreCtrlDffs coreCtrlDffs_valid (17 + b) hsz st hsh true rx
    rw [← hqEq, hq, hiEq]; exact hctrl.2.2.2.2.1 b hb
  exact age0_laneAddress_eq_aux preW c tok hpcLt hellLt hiiLt hjjLt htokLt hfinalEll
    aXR aNR aQR aKR aVR aOutR aScR aPrR aMaxR aSumR aAttR aGateR aUpR aLogR aKcR aVcR aRotR
    hWromRa hPosW

/-- Exhaustive structural check of EVERY `.addr ae` in `(pcInstr p).args` across all 104 PCs! -/
private def checkArgAddrMatchesSpec (p : Nat) (ae : AddrExpr) : Bool :=
  let pc := BitVec.ofNat 8 p
  match ae with
  | .scalar bnk =>
    match bnk with
    | .token | .ss | .den | .a | .b | .c | .e | .best | .winner => true
    | _ => false
  | .idx1 .x e => e == .varI
  | .idx1 .n e => e == .varJ
  | .idx1 .q e =>
    if pc == 11#8 || pc == 12#8 then e == .varI
    else if pc == 22#8 || pc == 24#8 then e == .twiceI
    else if pc == 23#8 || pc == 25#8 then e == .oddI
    else e == .qcoordIK
  | .idx1 .k e =>
    if pc == 15#8 || pc == 16#8 || pc == 38#8 then e == .varI
    else if pc == 30#8 || pc == 32#8 then e == .twiceI
    else e == .oddI
  | .idx1 .v e => e == .varI
  | .idx1 .out e =>
    if pc == 54#8 || pc == 55#8 || pc == 57#8 || pc == 85#8 || pc == 86#8 || pc == 88#8 then e == .varI
    else false
  | .idx1 .max e => e == .varI
  | .idx1 .sum e => if pc == 49#8 then e == .varI else e == .headI
  | .idx1 .att e =>
    if pc == 51#8 then e == .qcoordIK
    else if pc == 52#8 then e == .varI
    else e == .varJ
  | .idx1 .gate e => if pc == 85#8 then e == .varJ else e == .varI
  | .idx1 .up e => e == .varI
  | .idx1 .logit e => if pc == 100#8 then e == .const 0 else e == .varI
  | .idx1 .tape e => e == .varPos
  | .idx2 .score e1 e2 => e1 == .varI && e2 == .varJ
  | .idx2 .prob e1 e2 => e1 == .varI && e2 == .varJ
  | .idx3 .kc e1 e2 e3 => e1 == .varEll && e2 == .varJ && e3 == .kvcoordIK && pc == 43#8
  | .idx3 .vc e1 e2 e3 => e1 == .varEll && e2 == .varJ && e3 == .kvcoordIK && pc == 51#8
  | .rom .cos l r col => l == .const 0 && r == .varPos && col == .pairI && (pc == 22#8 || pc == 25#8 || pc == 30#8 || pc == 33#8)
  | .rom .sin l r col => l == .const 0 && r == .varPos && col == .pairI && (pc == 23#8 || pc == 24#8 || pc == 31#8 || pc == 32#8)
  | .rom .an l r col => l == .varEll && r == .const 0 && col == .varI && pc == 6#8
  | .rom .wq l r col => l == .varEll && r == .varI && col == .varJ && pc == 11#8
  | .rom .wk l r col => l == .varEll && r == .varI && col == .varJ && pc == 15#8
  | .rom .wv l r col => l == .varEll && r == .varI && col == .varJ && pc == 19#8
  | .rom .wo l r col => l == .varEll && r == .varI && col == .varJ && pc == 54#8
  | .rom .fn l r col => l == .varEll && r == .const 0 && col == .varI && pc == 63#8
  | .rom .w1 l r col => l == .varEll && r == .varI && col == .varJ && pc == 68#8
  | .rom .w3 l r col => l == .varEll && r == .varI && col == .varJ && pc == 72#8
  | .rom .w2 l r col => l == .varEll && r == .varI && col == .varJ && pc == 85#8
  | .rom .final l r col => l == .varEll && r == .const 0 && col == .varI && pc == 94#8
  | .rom .emb l r col => l == .const 0 && r == .varI && col == .varJ && pc == 99#8
  | _ => false

private theorem all_arg_addrs_match_spec :
    ∀ p : Fin 104, ((pcInstr p.val).args.all fun | .addr ae => checkArgAddrMatchesSpec p.val ae | _ => true) = true := by
  native_decide

private instance : LawfulBEq IdxExpr where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | cases h | (simp [BEq.beq, instBEqIdxExpr.beq, IdxExpr.ctorIdx] at h; exact congrArg _ h)
  rfl {a} := by cases a <;> simp [BEq.beq, instBEqIdxExpr.beq, IdxExpr.ctorIdx]

private instance : LawfulBEq RomKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private instance : LawfulBEq Bank where
  eq_of_beq {b1 b2} h := by cases b1 <;> cases b2 <;> first | rfl | cases h
  rfl {b1} := by cases b1 <;> rfl

private instance : LawfulBEq Op where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private theorem romKind_beq_eq {a b : RomKind} (h : instBEqRomKind.beq a b = true) : a = b := beq_iff_eq.mp h
private theorem bank_beq_eq {b1 b2 : Bank} (h : instBEqBank.beq b1 b2 = true) : b1 = b2 := beq_iff_eq.mp h
private theorem idxExpr_beq_eq {a b : IdxExpr} (h : instBEqIdxExpr.beq a b = true) : a = b := beq_iff_eq.mp h
private theorem romKind_beq_self (a : RomKind) : instBEqRomKind.beq a a = true := beq_self_eq_true a
private theorem bank_beq_self (b1 : Bank) : instBEqBank.beq b1 b1 = true := beq_self_eq_true b1
private theorem idxExpr_beq_self (a : IdxExpr) : instBEqIdxExpr.beq a a = true := beq_self_eq_true a

private instance : LawfulBEq AddrExpr where
  eq_of_beq {a b} h := by
    cases a with
    | rom k1 e1 r1 c1 =>
      cases b with
      | rom k2 e2 r2 c2 =>
        simp only [BEq.beq, instBEqAddrExpr.beq, Bool.and_eq_true] at h
        rw [romKind_beq_eq h.1, idxExpr_beq_eq h.2.1, idxExpr_beq_eq h.2.2.1, idxExpr_beq_eq h.2.2.2]
      | _ => cases h
    | scalar b1 =>
      cases b with
      | scalar b2 => exact congrArg _ (bank_beq_eq h)
      | _ => cases h
    | idx1 b1 i1 =>
      cases b with
      | idx1 b2 i2 =>
        simp only [BEq.beq, instBEqAddrExpr.beq, Bool.and_eq_true] at h
        rw [bank_beq_eq h.1, idxExpr_beq_eq h.2]
      | _ => cases h
    | idx2 b1 i1 j1 =>
      cases b with
      | idx2 b2 i2 j2 =>
        simp only [BEq.beq, instBEqAddrExpr.beq, Bool.and_eq_true] at h
        rw [bank_beq_eq h.1, idxExpr_beq_eq h.2.1, idxExpr_beq_eq h.2.2]
      | _ => cases h
    | idx3 b1 e1 p1 i1 =>
      cases b with
      | idx3 b2 e2 p2 i2 =>
        simp only [BEq.beq, instBEqAddrExpr.beq, Bool.and_eq_true] at h
        rw [bank_beq_eq h.1, idxExpr_beq_eq h.2.1, idxExpr_beq_eq h.2.2.1, idxExpr_beq_eq h.2.2.2]
      | _ => cases h
  rfl {a} := by
    cases a <;> simp [BEq.beq, instBEqAddrExpr.beq, romKind_beq_self, bank_beq_self, idxExpr_beq_self]

private theorem addrExpr_beq_eq {a b : AddrExpr} (h : instBEqAddrExpr.beq a b = true) : a = b := beq_iff_eq.mp h
private theorem addrExpr_beq_self (a : AddrExpr) : instBEqAddrExpr.beq a a = true := beq_self_eq_true a

private instance : LawfulBEq OperandExpr where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | cases h
      | (simp only [BEq.beq, instBEqOperandExpr.beq] at h
         try (exact congrArg _ (addrExpr_beq_eq h))
         try (exact congrArg _ (idxExpr_beq_eq h))
         try (exact congrArg _ (decide_eq_true_eq.mp h)))
  rfl {a} := by
    cases a <;> simp [BEq.beq, instBEqOperandExpr.beq, addrExpr_beq_self, idxExpr_beq_self]

private instance : LawfulBEq Addr where
  eq_of_beq {a b} h := by
    cases a with
    | rom k1 e1 r1 c1 =>
      cases b with
      | rom k2 e2 r2 c2 =>
        simp only [BEq.beq, instBEqAddr.beq, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [romKind_beq_eq h.1, h.2.1, h.2.2.1, h.2.2.2]
      | _ => cases h
    | scalar b1 =>
      cases b with
      | scalar b2 => exact congrArg _ (bank_beq_eq h)
      | _ => cases h
    | idx1 b1 i1 =>
      cases b with
      | idx1 b2 i2 =>
        simp only [BEq.beq, instBEqAddr.beq, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [bank_beq_eq h.1, h.2]
      | _ => cases h
    | idx2 b1 i1 j1 =>
      cases b with
      | idx2 b2 i2 j2 =>
        simp only [BEq.beq, instBEqAddr.beq, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [bank_beq_eq h.1, h.2.1, h.2.2]
      | _ => cases h
    | idx3 b1 e1 p1 i1 =>
      cases b with
      | idx3 b2 e2 p2 i2 =>
        simp only [BEq.beq, instBEqAddr.beq, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [bank_beq_eq h.1, h.2.1, h.2.2.1, h.2.2.2]
      | _ => cases h
  rfl {a} := by
    cases a <;> simp [BEq.beq, instBEqAddr.beq, romKind_beq_self, bank_beq_self]

/-- For EVERY `.addr ae` in `(pcInstr c.pc.toNat).args`, `tpEvalAddr (ctrlEnv c) ae` equals
    `coreReadLaneAddr c tok (expectedBankLane (c.ell.getLsbD 2) wbank false (addrExprBankName ae))`! -/
theorem evalAddr_eq_coreReadLaneAddr (c : CoreCtrlRegs) (tok : BitVec 10)
    (hpcLt : c.pc < 104#8) (_hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hkkLt : c.kk.zeroExtend 10 < pcNk c.pc)
    (hfinalEll : c.pc = 94#8 → c.ell = 0#3) :
    let wbank := (weightAddrSpec c tok).extractLsb' 14 4
    ∀ ae, (.addr ae) ∈ (pcInstr c.pc.toNat).args →
      tpEvalAddr (ctrlEnv c) ae =
        coreReadLaneAddr c tok (expectedBankLane (c.ell.getLsbD 2) wbank false (addrExprBankName ae)) := by
  intro wbank ae hae
  have hchk := List.all_eq_true.mp (all_arg_addrs_match_spec ⟨c.pc.toNat, hpcLt⟩) (.addr ae) hae
  have hpcBv : BitVec.ofNat 8 c.pc.toNat = c.pc := BitVec.eq_of_toNat_eq (by simp)
  have hi_eq : (c.ii.zeroExtend 10).toNat = c.ii.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.ii.isLt; omega)]
  have hj_eq : (c.jj.zeroExtend 10).toNat = c.jj.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.jj.isLt; omega)]
  have hk_eq : (c.kk.zeroExtend 10).toNat = c.kk.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.kk.isLt; omega)]
  have hltI : c.ii.toNat < (pcNi c.pc).toNat := by rw [← hi_eq]; exact hiiLt
  have hltJ : c.jj.toNat < (pcNj c.pc c.pos).toNat := by rw [← hj_eq]; exact hjjLt
  have hltK : c.kk.toNat < (pcNk c.pc).toNat := by rw [← hk_eq]; exact hkkLt
  have htr : ∀ {n : Nat} (m : Nat) (x : BitVec n), x.toNat < 2 ^ m → (x.truncate m).toNat = x.toNat := by
    intro n m x hx; rw [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]
  have hwLane : ∀ (x : BitVec 4), coreReadLaneAddr c tok (27 + x.toNat) =
      (if c.pc == 1#8 then .rom .emb 0 tok.toNat c.ii.toNat
       else if c.pc == 6#8 then .rom .an c.ell.toNat 0 c.ii.toNat
       else if c.pc == 11#8 then .rom .wq c.ell.toNat c.ii.toNat c.jj.toNat
       else if c.pc == 15#8 then .rom .wk c.ell.toNat c.ii.toNat c.jj.toNat
       else if c.pc == 19#8 then .rom .wv c.ell.toNat c.ii.toNat c.jj.toNat
       else if c.pc == 54#8 then .rom .wo c.ell.toNat c.ii.toNat c.jj.toNat
       else if c.pc == 63#8 then .rom .fn c.ell.toNat 0 c.ii.toNat
       else if c.pc == 68#8 then .rom .w1 c.ell.toNat c.ii.toNat c.jj.toNat
       else if c.pc == 72#8 then .rom .w3 c.ell.toNat c.ii.toNat c.jj.toNat
       else if c.pc == 85#8 then .rom .w2 c.ell.toNat c.ii.toNat c.jj.toNat
       else if c.pc == 94#8 then .rom .final 0 0 c.ii.toNat
       else .rom .emb 0 c.ii.toNat c.jj.toNat) := by
    intro x
    have hcases : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨
        x.toNat = 4 ∨ x.toNat = 5 ∨ x.toNat = 6 ∨ x.toNat = 7 ∨
        x.toNat = 8 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨ x.toNat = 11 ∨
        x.toNat = 12 ∨ x.toNat = 13 ∨ x.toNat = 14 ∨ x.toNat = 15 := by have := x.isLt; omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
  have hpcEq : ∀ n : Nat, c.pc.toNat = n → c.pc = BitVec.ofNat 8 n := fun n hn => by rw [← hpcBv, hn]
  have hshl1_6 : ∀ x : BitVec 6, x.toNat < 32 → (x <<< 1).toNat = 2 * x.toNat := by native_decide
  have hshl1p1_6 : ∀ x : BitVec 6, x.toNat < 32 → ((x <<< 1) + 1#6).toNat = 2 * x.toNat + 1 := by native_decide
  have hshl3_6 : ∀ (x : BitVec 6) (y : BitVec 3), x.toNat < 8 → ((x <<< 3) + y.zeroExtend 6).toNat = 8 * x.toNat + y.toNat := by native_decide
  have hshl1_5 : ∀ x : BitVec 5, x.toNat < 16 → (x <<< 1).toNat = 2 * x.toNat := by native_decide
  have hshl1p1_5 : ∀ x : BitVec 5, x.toNat < 16 → ((x <<< 1) + 1#5).toNat = 2 * x.toNat + 1 := by native_decide
  dsimp only [checkArgAddrMatchesSpec] at hchk
  rw [hpcBv] at hchk
  cases ae with
  | scalar bnk => cases bnk <;> first | rfl | cases hchk
  | idx1 bnk e =>
    cases bnk with
    | x =>
      have he : e = .varI := beq_iff_eq.mp hchk; subst he
      have hni : (pcNi c.pc).toNat ≤ 64 := by
        have hP : ∀ p : Fin 104, ((pcInstr p.val).args.contains (.addr (.idx1 .x .varI))) = true → (pcNi (BitVec.ofNat 8 p.val)).toNat ≤ 64 := by native_decide
        have := hP ⟨c.pc.toNat, hpcLt⟩ (List.contains_iff_mem.mpr hae); simpa [hpcBv] using this
      simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, bankNameOfBank, expectedBankLane, coreReadLaneAddr, xRaSpec]
      rw [htr 6 c.ii (by omega)]
    | n =>
      have he : e = .varJ := beq_iff_eq.mp hchk; subst he
      have hnj : (pcNj c.pc c.pos).toNat ≤ 64 := by
        have hP : ∀ p : Fin 104, ((pcInstr p.val).args.contains (.addr (.idx1 .n .varJ))) = true →
            p.val = 11 ∨ p.val = 15 ∨ p.val = 19 ∨ p.val = 68 ∨ p.val = 72 ∨ p.val = 99 := by native_decide
        rcases hP ⟨c.pc.toNat, hpcLt⟩ (List.contains_iff_mem.mpr hae) with h | h | h | h | h | h <;>
          (rw [hpcEq _ h]; simp [pcNj])
      simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, bankNameOfBank, expectedBankLane, coreReadLaneAddr, nRaSpec]
      rw [htr 6 c.jj (by omega)]
    | q =>
      simp only [tpEvalAddr, addrExprBankName, bankNameOfBank, expectedBankLane, coreReadLaneAddr, qRaSpec]
      have hqP : c.pc = 11#8 ∨ c.pc = 12#8 ∨ c.pc = 22#8 ∨ c.pc = 23#8 ∨ c.pc = 24#8 ∨ c.pc = 25#8 ∨ c.pc = 43#8 := by
        have hP : ∀ p : Fin 104, ((pcInstr p.val).args.any fun | .addr (.idx1 .q _) => true | _ => false) = true →
            p.val = 11 ∨ p.val = 12 ∨ p.val = 22 ∨ p.val = 23 ∨ p.val = 24 ∨ p.val = 25 ∨ p.val = 43 := by native_decide
        have hany : ((pcInstr c.pc.toNat).args.any fun | .addr (.idx1 .q _) => true | _ => false) = true :=
          List.any_eq_true.mpr ⟨.addr (.idx1 .q e), hae, rfl⟩
        rcases hP ⟨c.pc.toNat, hpcLt⟩ hany with h | h | h | h | h | h | h <;>
          (have hp := hpcEq _ h; simp [hp])
      rcases hqP with hp | hp | hp | hp | hp | hp | hp <;> rw [hp] at hchk hltI hltJ hltK ⊢
      · have he : e = .varI := beq_iff_eq.mp hchk; subst he
        have hni : (pcNi 11#8).toNat = 64 := rfl
        simp only [tpEvalIdx, ctrlEnv, show (11#8 == 22#8 || 11#8 == 24#8) = false from rfl,
          show (11#8 == 23#8 || 11#8 == 25#8) = false from rfl, show (11#8 == 43#8) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        rw [htr 6 c.ii (by omega)]
      · have he : e = .varI := beq_iff_eq.mp hchk; subst he
        have hni : (pcNi 12#8).toNat = 64 := rfl
        simp only [tpEvalIdx, ctrlEnv, show (12#8 == 22#8 || 12#8 == 24#8) = false from rfl,
          show (12#8 == 23#8 || 12#8 == 25#8) = false from rfl, show (12#8 == 43#8) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        rw [htr 6 c.ii (by omega)]
      · have he : e = .twiceI := beq_iff_eq.mp hchk; subst he
        have hni : (pcNi 22#8).toNat = 32 := rfl; simp only [tpEvalIdx, ctrlEnv]
        have hti : (c.ii.truncate 6).toNat = c.ii.toNat := htr 6 c.ii (by omega)
        simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte]
        rw [hshl1_6 _ (by omega), hti]
      · have he : e = .oddI := beq_iff_eq.mp hchk; subst he
        have hni : (pcNi 23#8).toNat = 32 := rfl; simp only [tpEvalIdx, ctrlEnv]
        have hti : (c.ii.truncate 6).toNat = c.ii.toNat := htr 6 c.ii (by omega)
        simp only [show (23#8 == 22#8) = false from rfl, show (23#8 == 24#8) = false from rfl,
          beq_self_eq_true, Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
        rw [hshl1p1_6 _ (by omega), hti]
      · have he : e = .twiceI := beq_iff_eq.mp hchk; subst he
        have hni : (pcNi 24#8).toNat = 32 := rfl; simp only [tpEvalIdx, ctrlEnv]
        have hti : (c.ii.truncate 6).toNat = c.ii.toNat := htr 6 c.ii (by omega)
        simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte]
        rw [hshl1_6 _ (by omega), hti]
      · have he : e = .oddI := beq_iff_eq.mp hchk; subst he
        have hni : (pcNi 25#8).toNat = 32 := rfl; simp only [tpEvalIdx, ctrlEnv]
        have hti : (c.ii.truncate 6).toNat = c.ii.toNat := htr 6 c.ii (by omega)
        simp only [show (25#8 == 22#8) = false from rfl, show (25#8 == 24#8) = false from rfl,
          beq_self_eq_true, Bool.false_or, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
        rw [hshl1p1_6 _ (by omega), hti]
      · have he : e = .qcoordIK := beq_iff_eq.mp hchk; subst he
        have hni : (pcNi 43#8).toNat = 8 := rfl; have hnk : (pcNk 43#8).toNat = 8 := rfl
        simp only [tpEvalIdx, ctrlEnv]
        have hti : (c.ii.truncate 6).toNat = c.ii.toNat := htr 6 c.ii (by omega)
        simp only [show (43#8 == 22#8) = false from rfl, show (43#8 == 24#8) = false from rfl,
          show (43#8 == 23#8) = false from rfl, show (43#8 == 25#8) = false from rfl,
          beq_self_eq_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        rw [hshl3_6 _ _ (by omega), hti]
    | k =>
      simp only [tpEvalAddr, addrExprBankName, bankNameOfBank, expectedBankLane, coreReadLaneAddr, kRaSpec]
      have hkP : c.pc = 15#8 ∨ c.pc = 16#8 ∨ c.pc = 30#8 ∨ c.pc = 31#8 ∨ c.pc = 32#8 ∨ c.pc = 33#8 ∨ c.pc = 38#8 := by
        have hP : ∀ p : Fin 104, ((pcInstr p.val).args.any fun | .addr (.idx1 .k _) => true | _ => false) = true →
            p.val = 15 ∨ p.val = 16 ∨ p.val = 30 ∨ p.val = 31 ∨ p.val = 32 ∨ p.val = 33 ∨ p.val = 38 := by native_decide
        have hany : ((pcInstr c.pc.toNat).args.any fun | .addr (.idx1 .k _) => true | _ => false) = true :=
          List.any_eq_true.mpr ⟨.addr (.idx1 .k e), hae, rfl⟩
        rcases hP ⟨c.pc.toNat, hpcLt⟩ hany with h | h | h | h | h | h | h <;>
          (have hp := hpcEq _ h; simp [hp])
      rcases hkP with hp | hp | hp | hp | hp | hp | hp <;> rw [hp] at hchk hltI ⊢
      · have he : e = .varI := beq_iff_eq.mp hchk; subst he
        have hni : (pcNi 15#8).toNat = 32 := rfl
        simp only [tpEvalIdx, ctrlEnv, show (15#8 == 30#8 || 15#8 == 32#8) = false from rfl,
          show (15#8 == 31#8 || 15#8 == 33#8) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [htr 5 c.ii (by omega)]
      · have he : e = .varI := beq_iff_eq.mp hchk; subst he
        have hni : (pcNi 16#8).toNat = 32 := rfl
        simp only [tpEvalIdx, ctrlEnv, show (16#8 == 30#8 || 16#8 == 32#8) = false from rfl,
          show (16#8 == 31#8 || 16#8 == 33#8) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [htr 5 c.ii (by omega)]
      · have he : e = .twiceI := beq_iff_eq.mp hchk; subst he
        have hni : (pcNi 30#8).toNat = 16 := rfl; simp only [tpEvalIdx, ctrlEnv]
        have hti : (c.ii.truncate 5).toNat = c.ii.toNat := htr 5 c.ii (by omega)
        simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte]
        rw [hshl1_5 _ (by omega), hti]
      · have he : e = .oddI := beq_iff_eq.mp hchk; subst he
        have hni : (pcNi 31#8).toNat = 16 := rfl; simp only [tpEvalIdx, ctrlEnv]
        have hti : (c.ii.truncate 5).toNat = c.ii.toNat := htr 5 c.ii (by omega)
        simp only [show (31#8 == 30#8) = false from rfl, show (31#8 == 32#8) = false from rfl,
          beq_self_eq_true, Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
        rw [hshl1p1_5 _ (by omega), hti]
      · have he : e = .twiceI := beq_iff_eq.mp hchk; subst he
        have hni : (pcNi 32#8).toNat = 16 := rfl; simp only [tpEvalIdx, ctrlEnv]
        have hti : (c.ii.truncate 5).toNat = c.ii.toNat := htr 5 c.ii (by omega)
        simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte]
        rw [hshl1_5 _ (by omega), hti]
      · have he : e = .oddI := beq_iff_eq.mp hchk; subst he
        have hni : (pcNi 33#8).toNat = 16 := rfl; simp only [tpEvalIdx, ctrlEnv]
        have hti : (c.ii.truncate 5).toNat = c.ii.toNat := htr 5 c.ii (by omega)
        simp only [show (33#8 == 30#8) = false from rfl, show (33#8 == 32#8) = false from rfl,
          beq_self_eq_true, Bool.false_or, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
        rw [hshl1p1_5 _ (by omega), hti]
      · have he : e = .varI := beq_iff_eq.mp hchk; subst he
        have hni : (pcNi 38#8).toNat = 32 := rfl
        simp only [tpEvalIdx, ctrlEnv, show (38#8 == 30#8 || 38#8 == 32#8) = false from rfl,
          show (38#8 == 31#8 || 38#8 == 33#8) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [htr 5 c.ii (by omega)]
    | v =>
      have he : e = .varI := beq_iff_eq.mp hchk; subst he
      have hni : (pcNi c.pc).toNat ≤ 32 := by
        have hP : ∀ p : Fin 104, ((pcInstr p.val).args.contains (.addr (.idx1 .v .varI))) = true → (pcNi (BitVec.ofNat 8 p.val)).toNat ≤ 32 := by native_decide
        have := hP ⟨c.pc.toNat, hpcLt⟩ (List.contains_iff_mem.mpr hae); simpa [hpcBv] using this
      simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, bankNameOfBank, expectedBankLane, coreReadLaneAddr, vRaSpec]
      rw [htr 5 c.ii (by omega)]
    | out =>
      have houtP : (c.pc == 54#8 || c.pc == 55#8 || c.pc == 57#8 || c.pc == 85#8 || c.pc == 86#8 || c.pc == 88#8) = true := by
        cases h : (c.pc == 54#8 || c.pc == 55#8 || c.pc == 57#8 || c.pc == 85#8 || c.pc == 86#8 || c.pc == 88#8)
        · simp [h] at hchk
        · rfl
      simp only [houtP, ↓reduceIte, beq_iff_eq] at hchk; subst hchk
      have hni : (pcNi c.pc).toNat ≤ 64 := by
        revert houtP; generalize c.pc = p; revert p; decide
      simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, bankNameOfBank, expectedBankLane, coreReadLaneAddr, outRaSpec]
      rw [htr 6 c.ii (by omega)]
    | max =>
      have he : e = .varI := beq_iff_eq.mp hchk; subst he
      have hni : (pcNi c.pc).toNat ≤ 8 := by
        have hP : ∀ p : Fin 104, ((pcInstr p.val).args.contains (.addr (.idx1 .max .varI))) = true → (pcNi (BitVec.ofNat 8 p.val)).toNat ≤ 8 := by native_decide
        have := hP ⟨c.pc.toNat, hpcLt⟩ (List.contains_iff_mem.mpr hae); simpa [hpcBv] using this
      simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, bankNameOfBank, expectedBankLane, coreReadLaneAddr, maxRaSpec]
      rw [htr 3 c.ii (by omega)]
    | sum =>
      simp only [tpEvalAddr, addrExprBankName, bankNameOfBank, expectedBankLane, coreReadLaneAddr, sumRaSpec]
      by_cases h49 : c.pc = 49#8
      · rw [h49] at hchk hltI ⊢
        have he : e = .varI := beq_iff_eq.mp hchk; subst he
        have hni : (pcNi 49#8).toNat = 8 := rfl
        simp only [tpEvalIdx, ctrlEnv, show (49#8 == 52#8) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [htr 3 c.ii (by omega)]
      · have h52 : c.pc = 52#8 := by
          have hP : ∀ p : Fin 104, ((pcInstr p.val).args.any fun | .addr (.idx1 .sum _) => true | _ => false) = true →
              p.val = 49 ∨ p.val = 52 := by native_decide
          have hany : ((pcInstr c.pc.toNat).args.any fun | .addr (.idx1 .sum _) => true | _ => false) = true :=
            List.any_eq_true.mpr ⟨.addr (.idx1 .sum e), hae, rfl⟩
          rcases hP ⟨c.pc.toNat, hpcLt⟩ hany with h | h
          · exact absurd (hpcEq 49 h) h49
          · exact hpcEq 52 h
        rw [h52] at hchk hltI ⊢
        have he : e = .headI := beq_iff_eq.mp hchk; subst he
        have hni : (pcNi 52#8).toNat = 64 := rfl
        simp only [tpEvalIdx, ctrlEnv, beq_self_eq_true, ↓reduceIte]
        have hsh : (c.ii.extractLsb' 3 3).toNat = c.ii.toNat / 8 := by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hsh]
    | att =>
      simp only [tpEvalAddr, addrExprBankName, bankNameOfBank, expectedBankLane, coreReadLaneAddr, attRaSpec]
      have hattP : c.pc = 51#8 ∨ c.pc = 52#8 ∨ c.pc = 54#8 := by
        have hP : ∀ p : Fin 104, ((pcInstr p.val).args.any fun | .addr (.idx1 .att _) => true | _ => false) = true →
            p.val = 51 ∨ p.val = 52 ∨ p.val = 54 := by native_decide
        have hany : ((pcInstr c.pc.toNat).args.any fun | .addr (.idx1 .att _) => true | _ => false) = true :=
          List.any_eq_true.mpr ⟨.addr (.idx1 .att e), hae, rfl⟩
        rcases hP ⟨c.pc.toNat, hpcLt⟩ hany with h | h | h <;>
          (have hp := hpcEq _ h; simp [hp])
      rcases hattP with hp | hp | hp <;> rw [hp] at hchk hltI hltJ hltK ⊢
      · have he : e = .qcoordIK := beq_iff_eq.mp hchk; subst he
        have hni : (pcNi 51#8).toNat = 8 := rfl; have hnk : (pcNk 51#8).toNat = 8 := rfl
        simp only [tpEvalIdx, ctrlEnv, beq_self_eq_true, ↓reduceIte]
        have hti : (c.ii.truncate 6).toNat = c.ii.toNat := htr 6 c.ii (by omega)
        rw [hshl3_6 _ _ (by omega), hti]
      · have he : e = .varI := beq_iff_eq.mp hchk; subst he
        have hni : (pcNi 52#8).toNat = 64 := rfl
        simp only [tpEvalIdx, ctrlEnv, show (52#8 == 51#8) = false from rfl, show (52#8 == 54#8) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        rw [htr 6 c.ii (by omega)]
      · have he : e = .varJ := beq_iff_eq.mp hchk; subst he
        have hnj : (pcNj 54#8 c.pos).toNat = 64 := rfl
        simp only [tpEvalIdx, ctrlEnv, show (54#8 == 51#8) = false from rfl, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte]
        rw [htr 6 c.jj (by omega)]
    | gate =>
      simp only [tpEvalAddr, addrExprBankName, bankNameOfBank, expectedBankLane, coreReadLaneAddr, gateRaSpec]
      by_cases h85 : c.pc = 85#8
      · rw [h85] at hchk hltJ ⊢
        have he : e = .varJ := beq_iff_eq.mp hchk; subst he
        have hnj : (pcNj 85#8 c.pos).toNat = 172 := rfl
        simp only [tpEvalIdx, ctrlEnv, beq_self_eq_true, ↓reduceIte]
      · have h85F : (c.pc == 85#8) = false := beq_false_of_ne h85
        simp only [h85F, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hchk ⊢; subst hchk
        have hni : (pcNi c.pc).toNat ≤ 172 := by
          have hP : ∀ p : Fin 104, ((pcInstr p.val).args.contains (.addr (.idx1 .gate .varI))) = true → (pcNi (BitVec.ofNat 8 p.val)).toNat ≤ 172 := by native_decide
          have := hP ⟨c.pc.toNat, hpcLt⟩ (List.contains_iff_mem.mpr hae); simpa [hpcBv] using this
        simp only [tpEvalIdx, ctrlEnv]; rw [htr 8 c.ii (by omega)]
    | up =>
      have he : e = .varI := beq_iff_eq.mp hchk; subst he
      have hni : (pcNi c.pc).toNat ≤ 172 := by
        have hP : ∀ p : Fin 104, ((pcInstr p.val).args.contains (.addr (.idx1 .up .varI))) = true → (pcNi (BitVec.ofNat 8 p.val)).toNat ≤ 172 := by native_decide
        have := hP ⟨c.pc.toNat, hpcLt⟩ (List.contains_iff_mem.mpr hae); simpa [hpcBv] using this
      simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, bankNameOfBank, expectedBankLane, coreReadLaneAddr, upRaSpec]
      rw [htr 8 c.ii (by omega)]
    | logit =>
      simp only [tpEvalAddr, addrExprBankName, bankNameOfBank, expectedBankLane, coreReadLaneAddr, logitRaSpec]
      by_cases h100 : c.pc = 100#8
      · rw [h100] at hchk ⊢
        have he : e = .const 0 := beq_iff_eq.mp hchk; subst he; rfl
      · have h100F : (c.pc == 100#8) = false := beq_false_of_ne h100
        simp only [h100F, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hchk ⊢; subst hchk; rfl
    | tape =>
      have he : e = .varPos := beq_iff_eq.mp hchk; subst he; rfl
    | _ => cases hchk
  | idx2 bnk e1 e2 =>
    cases bnk with
    | score =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨rfl, rfl⟩
      have hni : (pcNi c.pc).toNat ≤ 8 := by
        have hP : ∀ p : Fin 104, ((pcInstr p.val).args.contains (.addr (.idx2 .score .varI .varJ))) = true → (pcNi (BitVec.ofNat 8 p.val)).toNat ≤ 8 := by native_decide
        have := hP ⟨c.pc.toNat, hpcLt⟩ (List.contains_iff_mem.mpr hae); simpa [hpcBv] using this
      have hnj : (pcNj c.pc c.pos).toNat ≤ 128 := by
        have hP : ∀ p : Fin 104, ((pcInstr p.val).args.contains (.addr (.idx2 .score .varI .varJ))) = true →
            p.val = 43 ∨ p.val = 44 ∨ p.val = 46 ∨ p.val = 47 := by native_decide
        rcases hP ⟨c.pc.toNat, hpcLt⟩ (List.contains_iff_mem.mpr hae) with h | h | h | h <;>
          (rw [hpcEq _ h]; simp [pcNj]; have := c.pos.isLt; omega)
      simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, bankNameOfBank, expectedBankLane, coreReadLaneAddr]
      rw [htr 3 c.ii (by omega), htr 7 c.jj (by omega)]
    | prob =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨rfl, rfl⟩
      have hni : (pcNi c.pc).toNat ≤ 8 := by
        have hP : ∀ p : Fin 104, ((pcInstr p.val).args.contains (.addr (.idx2 .prob .varI .varJ))) = true → (pcNi (BitVec.ofNat 8 p.val)).toNat ≤ 8 := by native_decide
        have := hP ⟨c.pc.toNat, hpcLt⟩ (List.contains_iff_mem.mpr hae); simpa [hpcBv] using this
      have hnj : (pcNj c.pc c.pos).toNat ≤ 128 := by
        have hP : ∀ p : Fin 104, ((pcInstr p.val).args.contains (.addr (.idx2 .prob .varI .varJ))) = true →
            p.val = 49 ∨ p.val = 51 := by native_decide
        rcases hP ⟨c.pc.toNat, hpcLt⟩ (List.contains_iff_mem.mpr hae) with h | h <;>
          (rw [hpcEq _ h]; simp [pcNj]; have := c.pos.isLt; omega)
      simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, bankNameOfBank, expectedBankLane, coreReadLaneAddr]
      rw [htr 3 c.ii (by omega), htr 7 c.jj (by omega)]
    | _ => cases hchk
  | idx3 bnk e1 e2 e3 =>
    cases bnk with
    | kc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hp43⟩
      rw [hp43] at hltI hltJ hltK
      have hni : (pcNi 43#8).toNat = 8 := rfl
      have hnj : (pcNj 43#8 c.pos).toNat ≤ 128 := by simp [pcNj]; have := c.pos.isLt; omega
      have hnk : (pcNk 43#8).toNat = 8 := rfl
      simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, bankNameOfBank, expectedBankLane]
      have hkv : ((c.ii.extractLsb' 1 2) ++ c.kk : BitVec 5).toNat = 8 * (c.ii.toNat / 2) + c.kk.toNat := by
        have h1 : ∀ (a : BitVec 2) (b : BitVec 3), (a ++ b : BitVec 5).toNat = 8 * a.toNat + b.toNat := by native_decide
        have h2 : (c.ii.extractLsb' 1 2).toNat = c.ii.toNat / 2 := by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1, h2]
      cases c.ell.getLsbD 2 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [coreReadLaneAddr]; rw [htr 7 c.jj (by omega), hkv]; rfl)
    | vc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hp51⟩
      rw [hp51] at hltI hltJ hltK
      have hni : (pcNi 51#8).toNat = 8 := rfl
      have hnj : (pcNj 51#8 c.pos).toNat ≤ 128 := by simp [pcNj]; have := c.pos.isLt; omega
      have hnk : (pcNk 51#8).toNat = 8 := rfl
      simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, bankNameOfBank, expectedBankLane]
      have hkv : ((c.ii.extractLsb' 1 2) ++ c.kk : BitVec 5).toNat = 8 * (c.ii.toNat / 2) + c.kk.toNat := by
        have h1 : ∀ (a : BitVec 2) (b : BitVec 3), (a ++ b : BitVec 5).toNat = 8 * a.toNat + b.toNat := by native_decide
        have h2 : (c.ii.extractLsb' 1 2).toNat = c.ii.toNat / 2 := by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1, h2]
      cases c.ell.getLsbD 2 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [coreReadLaneAddr]; rw [htr 7 c.jj (by omega), hkv]; rfl)
    | _ => cases hchk
  | rom kind l r col =>
    cases kind with
    | cos =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hpc⟩
      have hnsin : (c.pc == 23#8 || c.pc == 24#8 || c.pc == 31#8 || c.pc == 32#8) = false := by
        revert hpc; generalize c.pc = p; revert p; decide
      simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, expectedBankLane, coreReadLaneAddr, hnsin, Bool.false_eq_true, ↓reduceIte]
      have hmod4 : (c.ii.truncate 2).toNat = c.ii.toNat % 4 := by rw [BitVec.truncate, BitVec.toNat_setWidth]
      rw [hmod4]
    | sin =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hpc⟩
      have hsin : (c.pc == 23#8 || c.pc == 24#8 || c.pc == 31#8 || c.pc == 32#8) = true := by
        revert hpc; generalize c.pc = p; revert p; decide
      simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, expectedBankLane, coreReadLaneAddr, hsin, ↓reduceIte]
      have hmod4 : (c.ii.truncate 2).toNat = c.ii.toNat % 4 := by rw [BitVec.truncate, BitVec.toNat_setWidth]
      rw [hmod4]
    | an => simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hp⟩
            simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, expectedBankLane, hwLane, hp]; rfl
    | wq => simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hp⟩
            simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, expectedBankLane, hwLane, hp]; rfl
    | wk => simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hp⟩
            simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, expectedBankLane, hwLane, hp]; rfl
    | wv => simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hp⟩
            simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, expectedBankLane, hwLane, hp]; rfl
    | wo => simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hp⟩
            simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, expectedBankLane, hwLane, hp]; rfl
    | fn => simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hp⟩
            simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, expectedBankLane, hwLane, hp]; rfl
    | w1 => simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hp⟩
            simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, expectedBankLane, hwLane, hp]; rfl
    | w3 => simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hp⟩
            simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, expectedBankLane, hwLane, hp]; rfl
    | w2 => simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hp⟩
            simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, expectedBankLane, hwLane, hp]; rfl
    | final => simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hp⟩
               simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, expectedBankLane, hwLane, hp, hfinalEll hp]; rfl
    | emb => simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hp⟩
             simp only [tpEvalAddr, tpEvalIdx, ctrlEnv, addrExprBankName, expectedBankLane, hwLane, hp]; rfl
    | exp => cases hchk

/-- Exact 47-lane read value bridge: given `CoreReadLatchesHw W lat` (for any snapshot `W`, used BOTH on `postW`
    at `age = 0` AND on `preW` at `age = 2`), every read lane `k` whose latch is known and matches `ram`
    evaluates `laneWord observerLanes[k] false W` to `some (tpRead (coreReadLaneAddr c tok k) ram netlistRomFn tape)`! -/
theorem laneWord_eq_of_readLatches (W : Array Bit4) (c : CoreCtrlRegs) (ram : RamState)
    (tape : List Nat) (tok : BitVec 10) (wbank : BitVec 4) (lat : CoreReadLatches)
    (hlat : CoreReadLatchesHw W lat)
    (hWromRd : wbank = (weightAddrSpec c tok).extractLsb' 14 4 →
      isWeightPc c.pc = true → c.pc ≠ 1#8 →
      wireBitsEq W (weightBankRdWires wbank.toNat) (BitVec.ofInt 10 (decodeWeightWord (weightAddrSpec c tok).toNat)))
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (_hkkLt : c.kk.zeroExtend 10 < pcNk c.pc)
    (htokLt : (c.pc == 1#8) = true → tok.toNat < 512)
    (hfinalEll : c.pc = 94#8 → c.ell = 0#3)
    (_hposLt : c.pc = 0#8 → c.pos.toNat < tape.length)
    (htapeLt : c.pc = 0#8 → tape.getD c.pos.toNat 0 < 512)
    (hfits : ∀ (k : Nat), k < 27 →
      coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) wbank false = true →
      fitsSigned (addrBits (coreReadLaneAddr c tok k)) (ram (coreReadLaneAddr c tok k)))
    (hlatMatch : ∀ (k : Nat), k < 47 →
      coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) wbank false = true →
      match k with
      | 0  => lat.tokenK = true ∧ lat.token = BitVec.ofInt 10 (ram (.scalar .token))
      | 1  => lat.ssK = true ∧ lat.ss = BitVec.ofInt 48 (ram (.scalar .ss))
      | 2  => lat.denK = true ∧ lat.den = BitVec.ofInt 48 (ram (.scalar .den))
      | 3  => lat.aK = true ∧ lat.a = BitVec.ofInt 64 (ram (.scalar .a))
      | 4  => lat.bK = true ∧ lat.b = BitVec.ofInt 64 (ram (.scalar .b))
      | 5  => lat.cK = true ∧ lat.c = BitVec.ofInt 64 (ram (.scalar .c))
      | 6  => lat.eK = true ∧ lat.e = BitVec.ofInt 32 (ram (.scalar .e))
      | 7  => lat.bestK = true ∧ lat.best = BitVec.ofInt 48 (ram (.scalar .best))
      | 8  => lat.winnerK = true ∧ lat.winner = BitVec.ofInt 10 (ram (.scalar .winner))
      | 9  => lat.xK = true ∧ lat.x = BitVec.ofInt 16 (ram (.idx1 .x (xRaSpec c).toNat))
      | 10 => lat.nK = true ∧ lat.n = BitVec.ofInt 16 (ram (.idx1 .n (nRaSpec c).toNat))
      | 11 => lat.qK = true ∧ lat.q = BitVec.ofInt 40 (ram (.idx1 .q (qRaSpec c).toNat))
      | 12 => lat.kK = true ∧ lat.k = BitVec.ofInt 40 (ram (.idx1 .k (kRaSpec c).toNat))
      | 13 => lat.vK = true ∧ lat.v = BitVec.ofInt 40 (ram (.idx1 .v (vRaSpec c).toNat))
      | 14 => lat.outK = true ∧ lat.out = BitVec.ofInt 40 (ram (.idx1 .out (outRaSpec c).toNat))
      | 15 => lat.scoreK = true ∧ lat.score = BitVec.ofInt 40 (ram (.idx2 .score (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat))
      | 16 => lat.probK = true ∧ lat.prob = BitVec.ofInt 32 (ram (.idx2 .prob (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat))
      | 17 => lat.maxK = true ∧ lat.max_ = BitVec.ofInt 48 (ram (.idx1 .max (maxRaSpec c).toNat))
      | 18 => lat.sumK = true ∧ lat.sum_ = BitVec.ofInt 40 (ram (.idx1 .sum (sumRaSpec c).toNat))
      | 19 => lat.attK = true ∧ lat.att = BitVec.ofInt 56 (ram (.idx1 .att (attRaSpec c).toNat))
      | 20 => lat.gateK = true ∧ lat.gate = BitVec.ofInt 40 (ram (.idx1 .gate (gateRaSpec c).toNat))
      | 21 => lat.upK = true ∧ lat.up = BitVec.ofInt 40 (ram (.idx1 .up (upRaSpec c).toNat))
      | 22 => lat.logitK = true ∧ lat.logit = BitVec.ofInt 40 (ram (.idx1 .logit (logitRaSpec c).toNat))
      | 23 => lat.kc0K = true ∧ lat.kc0 = BitVec.ofInt 16 (ram (.idx3 .kc c.ell.toNat (c.jj.truncate 7).toNat (((c.ii.extractLsb' 1 2) ++ c.kk).toNat)))
      | 24 => lat.kc1K = true ∧ lat.kc1 = BitVec.ofInt 16 (ram (.idx3 .kc c.ell.toNat (c.jj.truncate 7).toNat (((c.ii.extractLsb' 1 2) ++ c.kk).toNat)))
      | 25 => lat.vc0K = true ∧ lat.vc0 = BitVec.ofInt 16 (ram (.idx3 .vc c.ell.toNat (c.jj.truncate 7).toNat (((c.ii.extractLsb' 1 2) ++ c.kk).toNat)))
      | 26 => lat.vc1K = true ∧ lat.vc1 = BitVec.ofInt 16 (ram (.idx3 .vc c.ell.toNat (c.jj.truncate 7).toNat (((c.ii.extractLsb' 1 2) ++ c.kk).toNat)))
      | 43 => lat.rotaryK = true ∧ lat.rotary = BitVec.ofInt 16 (decodeRotaryWord (rotaryRaSpec c).toNat)
      | 46 => lat.tapeK = true ∧ lat.tape = BitVec.ofNat 9 (tape.getD c.pos.toNat 0)
      | _ => True)
    (hwbEq : wbank = (weightAddrSpec c tok).extractLsb' 14 4) :
    ∀ (k : Nat) (hk : k < 47),
      coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) wbank false = true →
      laneWord (observerLanes[k]'(by rw [observerLanes_size]; omega)) false W =
        some (tpRead (coreReadLaneAddr c tok k) ram netlistRomFn tape) := by
  intro k hk hact
  rcases hlat with ⟨htapeW, hTokW, hSsW, hDenW, hAW, hBW, hCW, hEW, hBestW, hWinW,
    hXW, hNW, hQW, hKW, hVW, hOutW, hScW, hPrW, hMaxW, hSumW, hAttW, hGateW, hUpW, hLogW,
    hRotW, hKc0W, hKc1W, hVc0W, hVc1W, _, _, _, _⟩
  rcases laneRd_eq_map_table with ⟨rd0, rd1, rd2, rd3, rd4, rd5, rd6, rd7, rd8, rd9, rd10, rd11,
    rd12, rd13, rd14, rd15, rd16, rd17, rd18, rd19, rd20, rd21, rd22, rd23, rd24, rd25, rd26, rd43, rd46⟩
  have hSigned : ∀ {n : Nat} (idx : Nat) (hidx : idx < 27) (wids : Array Nat) (bv : BitVec n) (kn : Bool) (a : Addr),
      1 ≤ n → wids.size = n → (observerLanes[idx]'(by rw [observerLanes_size]; omega)).rd = wids.map .wire →
      (observerLanes[idx]'(by rw [observerLanes_size]; omega)).signed = true →
      wireBitsDual W wids bv kn → kn = true → bv = BitVec.ofInt n (ram a) → addrBits a = n →
      a = coreReadLaneAddr c tok idx →
      coreReadLaneRe idx c.pc 0#7 (c.ell.getLsbD 2) wbank false = true →
      (∀ t, tpRead a ram netlistRomFn t = ram a) →
      laneWord (observerLanes[idx]'(by rw [observerLanes_size]; omega)) false W = some (tpRead a ram netlistRomFn tape) := by
    intro n idx hidx wids bv kn a hn hsz hrd hsgn hwd hkn hbv hab haeq hre htp
    have hweq : wireBitsEq W wids (BitVec.ofInt n (ram a)) := by
      intro b hb; have h := hwd b hb; rw [hkn, hbv] at h; exact eq_of_ofDual_le h
    rw [laneWord_signed_of_wireBitsEq W _ wids _ hn hsz hrd hsgn hweq, htp]
    have hfit : fitsSigned n (ram a) := by rw [← hab, haeq]; exact hfits idx hidx hre
    rw [bitVec_toInt_ofInt_of_fitsSigned n hn _ hfit]
  have hm := hlatMatch k hk hact
  by_cases hw : 27 ≤ k ∧ k < 43
  · have hcr : coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) wbank false =
        ((c.pc != 1#8 && isWeightPc c.pc) && (wbank == BitVec.ofNat 4 (k - 27))) := by
      have hcases : k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨
          k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 39 ∨ k = 40 ∨ k = 41 ∨ k = 42 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [coreReadLaneRe]
    rw [hcr] at hact
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hact
    rcases hact with ⟨⟨hne1, hisW⟩, hwbK⟩
    have hkEq : k = 27 + wbank.toNat := by
      have := congrArg BitVec.toNat hwbK
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k - 27 < 16)] at this; omega
    subst hkEq
    have hwd := weight_laneWord_eq W wbank (weightAddrSpec c tok).toNat (hWromRd hwbEq hisW hne1)
    rw [hwd]
    have hflats := weightAddrSpec_toNat_eq c tok hpcLt hellLt hiiLt hjjLt htokLt hfinalEll
    have hpcCases : c.pc = 6#8 ∨ c.pc = 11#8 ∨ c.pc = 15#8 ∨ c.pc = 19#8 ∨ c.pc = 54#8 ∨ c.pc = 63#8 ∨
        c.pc = 68#8 ∨ c.pc = 72#8 ∨ c.pc = 85#8 ∨ c.pc = 94#8 ∨ c.pc = 99#8 := by
      revert hisW hne1; generalize c.pc = p; revert p; decide
    have hnotOther : coreReadLaneAddr c tok (27 + wbank.toNat) =
        (if c.pc == 1#8 then .rom .emb 0 tok.toNat c.ii.toNat
         else if c.pc == 6#8 then .rom .an c.ell.toNat 0 c.ii.toNat
         else if c.pc == 11#8 then .rom .wq c.ell.toNat c.ii.toNat c.jj.toNat
         else if c.pc == 15#8 then .rom .wk c.ell.toNat c.ii.toNat c.jj.toNat
         else if c.pc == 19#8 then .rom .wv c.ell.toNat c.ii.toNat c.jj.toNat
         else if c.pc == 54#8 then .rom .wo c.ell.toNat c.ii.toNat c.jj.toNat
         else if c.pc == 63#8 then .rom .fn c.ell.toNat 0 c.ii.toNat
         else if c.pc == 68#8 then .rom .w1 c.ell.toNat c.ii.toNat c.jj.toNat
         else if c.pc == 72#8 then .rom .w3 c.ell.toNat c.ii.toNat c.jj.toNat
         else if c.pc == 85#8 then .rom .w2 c.ell.toNat c.ii.toNat c.jj.toNat
         else if c.pc == 94#8 then .rom .final 0 0 c.ii.toNat
         else .rom .emb 0 c.ii.toNat c.jj.toNat) := by
      have hcases : wbank.toNat = 0 ∨ wbank.toNat = 1 ∨ wbank.toNat = 2 ∨ wbank.toNat = 3 ∨
          wbank.toNat = 4 ∨ wbank.toNat = 5 ∨ wbank.toNat = 6 ∨ wbank.toNat = 7 ∨
          wbank.toNat = 8 ∨ wbank.toNat = 9 ∨ wbank.toNat = 10 ∨ wbank.toNat = 11 ∨
          wbank.toNat = 12 ∨ wbank.toNat = 13 ∨ wbank.toNat = 14 ∨ wbank.toNat = 15 := by have := wbank.isLt; omega
      rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
    rw [hnotOther]
    rcases hpcCases with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · rw [hflats.2.1 hp]; simp [hp, tpRead, netlistRomFn]
    · rw [hflats.2.2.1 hp]; simp [hp, tpRead, netlistRomFn]
    · rw [hflats.2.2.2.1 hp]; simp [hp, tpRead, netlistRomFn]
    · rw [hflats.2.2.2.2.1 hp]; simp [hp, tpRead, netlistRomFn]
    · rw [hflats.2.2.2.2.2.1 hp]; simp [hp, tpRead, netlistRomFn]
    · rw [hflats.2.2.2.2.2.2.1 hp]; simp [hp, tpRead, netlistRomFn]
    · rw [hflats.2.2.2.2.2.2.2.1 hp]; simp [hp, tpRead, netlistRomFn]
    · rw [hflats.2.2.2.2.2.2.2.2.1 hp]; simp [hp, tpRead, netlistRomFn]
    · rw [hflats.2.2.2.2.2.2.2.2.2.1 hp]; simp [hp, tpRead, netlistRomFn]
    · rw [hflats.2.2.2.2.2.2.2.2.2.2.1 hp]; simp [hp, tpRead, netlistRomFn]
    · rw [hflats.2.2.2.2.2.2.2.2.2.2.2 hp]; simp [hp, tpRead, netlistRomFn]
  · revert hk hact hm hw
    match k with
    | 0  => intro _ hact hm _; exact hSigned 0  (by decide) tokenRdWires lat.token lat.tokenK _ (by decide) rfl rd0 rfl hTokW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 1  => intro _ hact hm _; exact hSigned 1  (by decide) ssRdWires lat.ss lat.ssK _ (by decide) rfl rd1 rfl hSsW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 2  => intro _ hact hm _; exact hSigned 2  (by decide) denRdWires lat.den lat.denK _ (by decide) rfl rd2 rfl hDenW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 3  => intro _ hact hm _; exact hSigned 3  (by decide) aRdWires lat.a lat.aK _ (by decide) rfl rd3 rfl hAW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 4  => intro _ hact hm _; exact hSigned 4  (by decide) bRdWires lat.b lat.bK _ (by decide) rfl rd4 rfl hBW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 5  => intro _ hact hm _; exact hSigned 5  (by decide) cRdWires lat.c lat.cK _ (by decide) rfl rd5 rfl hCW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 6  => intro _ hact hm _; exact hSigned 6  (by decide) eRdWires lat.e lat.eK _ (by decide) rfl rd6 rfl hEW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 7  => intro _ hact hm _; exact hSigned 7  (by decide) bestRdWires lat.best lat.bestK _ (by decide) rfl rd7 rfl hBestW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 8  => intro _ hact hm _; exact hSigned 8  (by decide) winnerRdWires lat.winner lat.winnerK _ (by decide) rfl rd8 rfl hWinW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 9  => intro _ hact hm _; exact hSigned 9  (by decide) xRdWires lat.x lat.xK _ (by decide) rfl rd9 rfl hXW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 10 => intro _ hact hm _; exact hSigned 10 (by decide) nRdWires lat.n lat.nK _ (by decide) rfl rd10 rfl hNW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 11 => intro _ hact hm _; exact hSigned 11 (by decide) qRdWires lat.q lat.qK _ (by decide) rfl rd11 rfl hQW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 12 => intro _ hact hm _; exact hSigned 12 (by decide) kRdWires lat.k lat.kK _ (by decide) rfl rd12 rfl hKW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 13 => intro _ hact hm _; exact hSigned 13 (by decide) vRdWires lat.v lat.vK _ (by decide) rfl rd13 rfl hVW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 14 => intro _ hact hm _; exact hSigned 14 (by decide) outRdWires lat.out lat.outK _ (by decide) rfl rd14 rfl hOutW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 15 => intro _ hact hm _; exact hSigned 15 (by decide) scoreRdWires lat.score lat.scoreK _ (by decide) rfl rd15 rfl hScW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 16 => intro _ hact hm _; exact hSigned 16 (by decide) probRdWires lat.prob lat.probK _ (by decide) rfl rd16 rfl hPrW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 17 => intro _ hact hm _; exact hSigned 17 (by decide) maxRdWires lat.max_ lat.maxK _ (by decide) rfl rd17 rfl hMaxW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 18 => intro _ hact hm _; exact hSigned 18 (by decide) sumRdWires lat.sum_ lat.sumK _ (by decide) rfl rd18 rfl hSumW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 19 => intro _ hact hm _; exact hSigned 19 (by decide) attRdWires lat.att lat.attK _ (by decide) rfl rd19 rfl hAttW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 20 => intro _ hact hm _; exact hSigned 20 (by decide) gateRdWires lat.gate lat.gateK _ (by decide) rfl rd20 rfl hGateW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 21 => intro _ hact hm _; exact hSigned 21 (by decide) upRdWires lat.up lat.upK _ (by decide) rfl rd21 rfl hUpW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 22 => intro _ hact hm _; exact hSigned 22 (by decide) logitRdWires lat.logit lat.logitK _ (by decide) rfl rd22 rfl hLogW hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 23 => intro _ hact hm _; exact hSigned 23 (by decide) kc0RdWires lat.kc0 lat.kc0K _ (by decide) rfl rd23 rfl hKc0W hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 24 => intro _ hact hm _; exact hSigned 24 (by decide) kc1RdWires lat.kc1 lat.kc1K _ (by decide) rfl rd24 rfl hKc1W hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 25 => intro _ hact hm _; exact hSigned 25 (by decide) vc0RdWires lat.vc0 lat.vc0K _ (by decide) rfl rd25 rfl hVc0W hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 26 => intro _ hact hm _; exact hSigned 26 (by decide) vc1RdWires lat.vc1 lat.vc1K _ (by decide) rfl rd26 rfl hVc1W hm.1 hm.2 rfl rfl hact (fun _ => rfl)
    | 43 =>
      intro _ _ hm _
      have hweq : wireBitsEq W rotaryRdWires (BitVec.ofInt 16 (decodeRotaryWord (rotaryRaSpec c).toNat)) := by
        intro b hb; have h := hRotW b hb; rw [hm.1, hm.2] at h; exact eq_of_ofDual_le h
      have hlw := laneWord_signed_of_wireBitsEq W (observerLanes[43]'(by decide)) rotaryRdWires _ (by decide) rfl rd43 rfl hweq
      have hrotFit : fitsSigned 16 (decodeRotaryWord (rotaryRaSpec c).toNat) := by
        have := decodeRotaryWord_bounds (rotaryRaSpec c).toNat; unfold fitsSigned; omega
      have hrotToInt : (BitVec.ofInt 16 (decodeRotaryWord (rotaryRaSpec c).toNat)).toInt =
          decodeRotaryWord (rotaryRaSpec c).toNat :=
        bitVec_toInt_ofInt_of_fitsSigned 16 (by decide) _ hrotFit
      refine hlw.trans ((congrArg some hrotToInt).trans ?_)
      change some (decodeRotaryWord (rotaryRaSpec c).toNat) =
        some (netlistRomFn (if (c.pc == 23#8 || c.pc == 24#8 || c.pc == 31#8 || c.pc == 32#8) then .sin else .cos)
          0 c.pos.toNat (c.ii.truncate 2).toNat)
      dsimp only [netlistRomFn]
      have hrot : (rotaryRaSpec c).toNat =
          (if (c.pc == 23#8 || c.pc == 24#8 || c.pc == 31#8 || c.pc == 32#8) then 512 else 0) +
            c.pos.toNat * 4 + (c.ii.truncate 2).toNat := by
        have hall : ∀ (s : Bool) (p : BitVec 7) (q : BitVec 2),
            (BitVec.ofBool s ++ p ++ q : BitVec 10).toNat = (if s then 512 else 0) + p.toNat * 4 + q.toNat := by native_decide
        exact hall _ _ _
      rw [hrot]
      cases (c.pc == 23#8 || c.pc == 24#8 || c.pc == 31#8 || c.pc == 32#8) <;> simp
    | 44 | 45 => intro _ hact _ _; simp [coreReadLaneRe] at hact
    | 46 =>
      intro _ hact hm _
      have hpc0 : c.pc = 0#8 := by simpa [coreReadLaneRe] using hact
      have hweq : wireBitsEq W tapeRdWires (BitVec.ofNat 9 (tape.getD c.pos.toNat 0)) := by
        intro b hb; have h := htapeW b hb; rw [hm.1, hm.2] at h; exact eq_of_ofDual_le h
      rw [laneWord_unsigned_of_wireBitsEq W _ tapeRdWires _ rfl rd46 rfl hweq]
      change some (Int.ofNat (BitVec.ofNat 9 (tape.getD c.pos.toNat 0)).toNat) =
        some (Int.ofNat (tape[c.pos.toNat]?.getD 0))
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (htapeLt hpc0)]
      rfl
    | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 => intro _ _ _ hw; omega
    | _ + 47 => intro hk _ _ _; omega

private theorem filterMap_dedupList_firstReads {α : Type} [BEq α] [LawfulBEq α]
    (g : α → Event) (xs : List α) (seen : List α)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs ++ seen, g x = g y → x = y) :
    (dedupList xs seen).map g = firstReads (xs.map g) (seen.map g) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    simp only [dedupList, List.map_cons, firstReads]
    have hcont : (seen.map g).contains (g x) = seen.contains x := by
      cases hc : seen.contains x
      · simp only [List.contains_eq_mem, decide_eq_false_iff_not] at hc ⊢
        intro hm; rcases List.mem_map.mp hm with ⟨y, hy, hgy⟩
        have hxy : x = y := hinj x (by simp) y (by simp [hy]) hgy.symm
        exact hc (hxy ▸ hy)
      · simp only [List.contains_eq_mem, decide_eq_true_eq] at hc ⊢
        exact List.mem_map_of_mem hc
    rw [hcont]
    cases h : seen.contains x
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
      congr 1
      rw [← List.map_cons]
      exact ih (x :: seen) fun a ha b hb => hinj a (by simp [ha]) b (by
        simp only [List.mem_append, List.mem_cons] at hb ⊢
        rcases hb with h1 | rfl | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h2)
    · simp only [↓reduceIte]
      exact ih seen fun a ha b hb => hinj a (by simp [ha]) b (by
        simp only [List.mem_append, List.mem_cons] at hb ⊢
        rcases hb with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2)

/-- **Full `age = 0` Read Theorem**: on `live = true ∧ c.age = 0#7`:
    1. `orderPhysicalReads` emits the EXACT deduplicated `firstReads` of `tpReads` (so `tpV2EffectsOk = true`!).
    2. The updated `fetched` list contains EVERY `age = 0` operand bank with its exact `laneIdx` and `Addr`! -/
theorem activePhysicalRows_read_age0 (preW postW : Array Bit4)
    (owner : Nat) (c : CoreCtrlRegs) (ram : RamState) (tape : List Nat) (tok : BitVec 10)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hkkLt : c.kk.zeroExtend 10 < pcNk c.pc)
    (hfinalEll : c.pc = 94#8 → c.ell = 0#3)
    (hRe : ∀ (k : Nat) (hk : k < 47),
      evalProbeBit preW (observerLanes[k]'(by rw [observerLanes_size]; omega)).re =
        Bit4.ofBool (coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) ((weightAddrSpec c tok).extractLsb' 14 4) false))
    (hAddr : ∀ (k : Nat) (hk : k < 47),
      coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) ((weightAddrSpec c tok).extractLsb' 14 4) false = true →
      laneAddress (observerLanes[k]'(by rw [observerLanes_size]; omega)) false preW =
        some (coreReadLaneAddr c tok k))
    (hWord : ∀ (k : Nat) (hk : k < 47),
      coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) ((weightAddrSpec c tok).extractLsb' 14 4) false = true →
      laneWord (observerLanes[k]'(by rw [observerLanes_size]; omega)) false postW =
        some (tpRead (coreReadLaneAddr c tok k) ram netlistRomFn tape)) :
    let wbank := (weightAddrSpec c tok).extractLsb' 14 4
    let tx := tpTransaction (pcInstr c.pc.toNat, ctrlEnv c) ram netlistRomFn tape
    let indexed := tx.op == .embed || tx.op == .lut
    let expected := tpReads (if indexed then tx.args.dropLast else tx.args) owner
    let reads := orderPhysicalReads (rolesOfInstr (pcInstr c.pc.toNat)) (activePhysicalRows false preW postW)
    laneRowsToEvents false (some owner) reads = firstReads expected [] ∧
    tpV2EffectsOk expected (laneRowsToEvents false (some owner) reads) = true ∧
    (∀ b ∈ age0ArgBanks c.pc.toNat,
      let laneIdx := expectedBankLane (c.ell.getLsbD 2) wbank false b
      (reads.map fun r => ({ bank := r.bank, laneIdx := r.laneIdx, addr := r.addr : FetchedEntry })).find?
          (fun f => f.bank == b) =
        some { bank := b, laneIdx := laneIdx, addr := some (coreReadLaneAddr c tok laneIdx) }) := by
  intro wbank tx indexed expected reads
  let mkRow : Nat → ActiveRow := fun k =>
    { bank := laneBank k
      laneIdx := k
      addr := some (coreReadLaneAddr c tok k)
      val := some (tpRead (coreReadLaneAddr c tok k) ram netlistRomFn tape) }
  have hact : activePhysicalRows false preW postW =
      (age0ActiveLanes c.pc (c.ell.getLsbD 2) wbank).map mkRow := by
    have hspec := activePhysicalRows_of_spec false preW postW
      (fun k => if coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) wbank false then some (mkRow k) else none)
      fun k hk => by
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hRe k hk]
        cases hre : coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) wbank false
        · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
        · simp only [↓reduceIte]
          refine ⟨rfl, ?_⟩
          have hbk : (observerLanes[k]'(by rw [observerLanes_size]; omega)).bank = laneBank k := by
            unfold laneBank; rw [Array.getElem?_eq_getElem (by rw [observerLanes_size]; omega)]
          dsimp only [mkRow]
          rw [hbk, hAddr k hk hre, hWord k hk hre]
    rw [hspec]
    unfold age0ActiveLanes
    clear hspec
    induction (List.range 47) with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      cases h : coreReadLaneRe a c.pc 0#7 (c.ell.getLsbD 2) wbank false <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
  have htab := age0_lane_order_table ⟨c.pc.toNat, hpcLt⟩ (c.ell.getLsbD 2) ⟨wbank.toNat, wbank.isLt⟩
  have hpcBv : BitVec.ofNat 8 c.pc.toNat = c.pc := BitVec.eq_of_toNat_eq (by simp)
  have hwbBv : BitVec.ofNat 4 wbank.toNat = wbank := BitVec.eq_of_toNat_eq (by simp)
  simp only [hpcBv, hwbBv] at htab
  rcases htab with ⟨hnodup, hord, _, hbankEq⟩
  have hreadsEq : reads =
      (dedupList ((age0ArgBanks c.pc.toNat).map (expectedBankLane (c.ell.getLsbD 2) wbank false)) []).map mkRow := by
    dsimp only [reads]
    rw [hact, orderPhysicalReads_map_eq _ _ mkRow (fun _ _ => rfl) hnodup, hord]
  -- Relate `expected` to `(age0ArgBanks c.pc.toNat).map (fun b => .read owner ...)`!
  have hexpEq : expected =
      ((age0ArgBanks c.pc.toNat).map (expectedBankLane (c.ell.getLsbD 2) wbank false)).map fun k =>
        Event.read owner (coreReadLaneAddr c tok k) (tpRead (coreReadLaneAddr c tok k) ram netlistRomFn tape) := by
    have hdropAux : ∀ (ins : Instr),
        let tx0 := tpTransaction (ins, ctrlEnv c) ram netlistRomFn tape
        (if (tx0.op == .embed || tx0.op == .lut) then tx0.args.dropLast else tx0.args) =
          tpEvalArgs ins.args (ctrlEnv c) ram netlistRomFn tape := by
      intro ⟨op, dst, args⟩
      cases op <;> simp [tpTransaction, List.dropLast_concat]
    have hdrop : (if indexed then tx.args.dropLast else tx.args) =
        tpEvalArgs (pcInstr c.pc.toNat).args (ctrlEnv c) ram netlistRomFn tape :=
      hdropAux (pcInstr c.pc.toNat)
    dsimp only [expected]; rw [hdrop]
    unfold age0ArgBanks tpReads tpEvalArgs
    have hEv := evalAddr_eq_coreReadLaneAddr c tok hpcLt hellLt hiiLt hjjLt hkkLt hfinalEll
    have hgo : ∀ (ops : List OperandExpr),
        (∀ ae, (.addr ae) ∈ ops →
          tpEvalAddr (ctrlEnv c) ae =
            coreReadLaneAddr c tok (expectedBankLane (c.ell.getLsbD 2) wbank false (addrExprBankName ae))) →
        (ops.map fun op => match op with
          | .addr ae => let a := tpEvalAddr (ctrlEnv c) ae; (some a, tpRead a ram netlistRomFn tape)
          | .imm v => (none, v)
          | .idx e => (none, Int.ofNat (tpEvalIdx (ctrlEnv c) e))).filterMap
          (fun (oa, val) => match oa with | none => none | some a => some (Event.read owner a val)) =
        ((ops.filterMap fun | .addr ae => some (addrExprBankName ae) | _ => none).map
          (expectedBankLane (c.ell.getLsbD 2) wbank false)).map fun k =>
            Event.read owner (coreReadLaneAddr c tok k) (tpRead (coreReadLaneAddr c tok k) ram netlistRomFn tape) := by
      intro ops hops
      induction ops with
      | nil => rfl
      | cons op ops ih =>
        cases op with
        | imm v => exact ih (fun ae h => hops ae (by simp [h]))
        | idx e => exact ih (fun ae h => hops ae (by simp [h]))
        | addr ae =>
          simp only [List.map_cons, List.filterMap_cons]
          have ha := hops ae (by simp)
          rw [ha]; congr 1
          exact ih (fun ae' h => hops ae' (by simp [h]))
    exact hgo (pcInstr c.pc.toNat).args hEv
  have hevsEq : laneRowsToEvents false (some owner) reads =
      (dedupList ((age0ArgBanks c.pc.toNat).map (expectedBankLane (c.ell.getLsbD 2) wbank false)) []).map fun k =>
        Event.read owner (coreReadLaneAddr c tok k) (tpRead (coreReadLaneAddr c tok k) ram netlistRomFn tape) := by
    rw [hreadsEq]; unfold laneRowsToEvents; rw [List.map_map]; rfl
  -- Injectivity of `k ↦ Event.read owner (coreReadLaneAddr c tok k) ...` on `age0ArgBanks` lanes:
  -- distinct `k` in `age0ActiveLanes` have distinct `laneBank k` hence distinct `coreReadLaneAddr`!
  have hinj : ∀ k1 ∈ (age0ArgBanks c.pc.toNat).map (expectedBankLane (c.ell.getLsbD 2) wbank false),
      ∀ k2 ∈ (age0ArgBanks c.pc.toNat).map (expectedBankLane (c.ell.getLsbD 2) wbank false) ++ [],
        Event.read owner (coreReadLaneAddr c tok k1) (tpRead (coreReadLaneAddr c tok k1) ram netlistRomFn tape) =
        Event.read owner (coreReadLaneAddr c tok k2) (tpRead (coreReadLaneAddr c tok k2) ram netlistRomFn tape) →
        k1 = k2 := by
    let bankOfAddr : Addr → String := fun
      | .rom .cos _ _ _ | .rom .sin _ _ _ => ":rotary"
      | .rom .exp _ _ _ => ":exp"
      | .rom _ _ _ _ => ":weights"
      | .scalar bnk | .idx1 bnk _ | .idx2 bnk _ _ | .idx3 bnk _ _ _ => bankNameOfBank bnk
    have hlbW : ∀ b : Fin 16, laneBank (27 + b.val) = ":weights" := by native_decide
    have hbankAddr : ∀ (k : Nat), k < 47 → k ≠ 44 → k ≠ 45 →
        bankOfAddr (coreReadLaneAddr c tok k) = laneBank k := by
      intro k hk h44 h45
      by_cases hw : 27 ≤ k ∧ k < 43
      · have hlb : laneBank k = ":weights" := by
          have := hlbW ⟨k - 27, by omega⟩
          rwa [show 27 + (k - 27) = k by omega] at this
        rw [hlb]
        have hcW : coreReadLaneAddr c tok k =
            (if c.pc == 1#8 then .rom .emb 0 tok.toNat c.ii.toNat
             else if c.pc == 6#8 then .rom .an c.ell.toNat 0 c.ii.toNat
             else if c.pc == 11#8 then .rom .wq c.ell.toNat c.ii.toNat c.jj.toNat
             else if c.pc == 15#8 then .rom .wk c.ell.toNat c.ii.toNat c.jj.toNat
             else if c.pc == 19#8 then .rom .wv c.ell.toNat c.ii.toNat c.jj.toNat
             else if c.pc == 54#8 then .rom .wo c.ell.toNat c.ii.toNat c.jj.toNat
             else if c.pc == 63#8 then .rom .fn c.ell.toNat 0 c.ii.toNat
             else if c.pc == 68#8 then .rom .w1 c.ell.toNat c.ii.toNat c.jj.toNat
             else if c.pc == 72#8 then .rom .w3 c.ell.toNat c.ii.toNat c.jj.toNat
             else if c.pc == 85#8 then .rom .w2 c.ell.toNat c.ii.toNat c.jj.toNat
             else if c.pc == 94#8 then .rom .final 0 0 c.ii.toNat
             else .rom .emb 0 c.ii.toNat c.jj.toNat) := by
          have hcases : k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨
              k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 39 ∨ k = 40 ∨ k = 41 ∨ k = 42 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hcW]
        cases (c.pc == 1#8) <;> try rfl
        cases (c.pc == 6#8) <;> try rfl
        cases (c.pc == 11#8) <;> try rfl
        cases (c.pc == 15#8) <;> try rfl
        cases (c.pc == 19#8) <;> try rfl
        cases (c.pc == 54#8) <;> try rfl
        cases (c.pc == 63#8) <;> try rfl
        cases (c.pc == 68#8) <;> try rfl
        cases (c.pc == 72#8) <;> try rfl
        cases (c.pc == 85#8) <;> try rfl
        cases (c.pc == 94#8) <;> rfl
      · match k with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
        | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 46 => rfl
        | 43 =>
          dsimp only [coreReadLaneAddr, bankOfAddr, laneBank]
          cases (c.pc == 23#8 || c.pc == 24#8 || c.pc == 31#8 || c.pc == 32#8) <;> rfl
        | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 => omega
        | 44 => exact absurd rfl h44
        | 45 => exact absurd rfl h45
        | _ + 47 => omega
    intro k1 hk1 k2 hk2 heq
    rw [List.append_nil] at hk2
    rcases List.mem_map.mp hk1 with ⟨b1, hb1, rfl⟩
    rcases List.mem_map.mp hk2 with ⟨b2, hb2, rfl⟩
    injection heq with _ had _
    have hne44 : ∀ b ∈ age0ArgBanks c.pc.toNat,
        expectedBankLane (c.ell.getLsbD 2) wbank false b ≠ 44 ∧
        expectedBankLane (c.ell.getLsbD 2) wbank false b ≠ 45 := by
      intro b hb; have hlb := hbankEq b hb
      have hall : ∀ p : Fin 104, !(age0ArgBanks p.val).contains ":exp" = true := by native_decide
      have hnot := hall ⟨c.pc.toNat, hpcLt⟩
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hnot
      constructor
      · intro h; rw [h] at hlb; change ":exp" = b at hlb; exact hnot (decide_eq_true (hlb.symm ▸ hb))
      · intro h; rw [h] at hlb; change ":exp" = b at hlb; exact hnot (decide_eq_true (hlb.symm ▸ hb))
    have h1 := hbankAddr _ (expectedBankLane_lt47 _ _ _ _) (hne44 b1 hb1).1 (hne44 b1 hb1).2
    have h2 := hbankAddr _ (expectedBankLane_lt47 _ _ _ _) (hne44 b2 hb2).1 (hne44 b2 hb2).2
    rw [hbankEq b1 hb1] at h1; rw [hbankEq b2 hb2] at h2
    have hbeq : b1 = b2 := by rw [← h1, ← h2, had]
    rw [hbeq]
  have hfirst : laneRowsToEvents false (some owner) reads = firstReads expected [] := by
    rw [hevsEq, hexpEq]
    exact filterMap_dedupList_firstReads _ _ [] hinj
  have hbatch : tpV2ReadBatch expected = true := by
    rw [hexpEq]
    clear hexpEq hevsEq hfirst hinj
    induction ((age0ArgBanks c.pc.toNat).map (expectedBankLane (c.ell.getLsbD 2) wbank false)) with
    | nil => rfl
    | cons k ks ih => simp [tpV2ReadBatch, ih]
  refine ⟨hfirst, ?_, ?_⟩
  · rw [hfirst]; exact firstReads_satisfies_tpV2EffectsOk expected hbatch
  · -- Prove `find? (fun f => f.bank == b)` on `reads.map ...`
    intro b hb
    rw [hreadsEq, List.map_map]
    have hmemDedup : expectedBankLane (c.ell.getLsbD 2) wbank false b ∈
        dedupList ((age0ArgBanks c.pc.toNat).map (expectedBankLane (c.ell.getLsbD 2) wbank false)) [] := by
      have hgo : ∀ (xs seen : List Nat) (x : Nat), x ∈ xs → seen.contains x = false → x ∈ dedupList xs seen := by
        intro xs seen x hx hnot
        induction xs generalizing seen with
        | nil => cases hx
        | cons a as ih =>
          simp only [dedupList]
          by_cases hax : a = x
          · subst hax; rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, true_or]
          · have hx' : x ∈ as := by rcases List.mem_cons.mp hx with rfl | h'; exact absurd rfl hax; exact h'
            cases hca : seen.contains a
            · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
              right; exact ih (a :: seen) hx' (by
                rw [List.contains_cons, hnot, Bool.or_false]; exact beq_false_of_ne (Ne.symm hax))
            · simp only [↓reduceIte]; exact ih seen hx' hnot
      exact hgo _ [] _ (List.mem_map_of_mem hb) rfl
    have hfind : ∀ (ks : List Nat),
        (∀ k ∈ ks, ∃ b' ∈ age0ArgBanks c.pc.toNat, k = expectedBankLane (c.ell.getLsbD 2) wbank false b') →
        expectedBankLane (c.ell.getLsbD 2) wbank false b ∈ ks →
        (ks.map fun k => ({ bank := laneBank k, laneIdx := k, addr := some (coreReadLaneAddr c tok k) : FetchedEntry })).find?
            (fun f => f.bank == b) =
          some { bank := b, laneIdx := expectedBankLane (c.ell.getLsbD 2) wbank false b,
                 addr := some (coreReadLaneAddr c tok (expectedBankLane (c.ell.getLsbD 2) wbank false b)) } := by
      intro ks hks hmem
      induction ks with
      | nil => cases hmem
      | cons a as ih =>
        rcases hks a (by simp) with ⟨ba, hba, rfl⟩
        simp only [List.map_cons, List.find?_cons, hbankEq ba hba]
        by_cases hbab : ba = b
        · subst hbab; simp
        · have hne : (ba == b) = false := beq_false_of_ne hbab
          simp only [hne]
          have hmem' : expectedBankLane (c.ell.getLsbD 2) wbank false b ∈ as := by
            rcases List.mem_cons.mp hmem with heq | h'
            · have h1 := congrArg laneBank heq
              rw [hbankEq b hb, hbankEq ba hba] at h1
              exact absurd h1.symm hbab
            · exact h'
          exact ih (fun k hk => hks k (by simp [hk])) hmem'
    have hsub : ∀ (xs seen : List Nat) (k : Nat), k ∈ dedupList xs seen → k ∈ xs := by
      intro xs seen k hk
      induction xs generalizing seen with
      | nil => cases hk
      | cons a as ih =>
        simp only [dedupList] at hk
        split at hk
        · exact List.mem_cons_of_mem a (ih seen hk)
        · rcases List.mem_cons.mp hk with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (ih (a :: seen) h')
    exact hfind _ (fun k hk => by
      rcases List.mem_map.mp (hsub _ [] k hk) with ⟨b', hb', rfl⟩
      exact ⟨b', hb', rfl⟩) hmemDedup

/-! ## 7. `GhostFetchedInv` & `observedIssueArgs` Equivalence at `age = 2` -/

/-- Exact invariant on `ghost.fetched` during an active instruction (`age ∈ {1, 2}`):
    every operand bank fetched so far appears in `ghost.fetched` with its exact physical lane and `Addr`! -/
def GhostFetchedInv (c : CoreCtrlRegs) (tok : BitVec 10) (arg0 : BitVec 64)
    (fetched : List FetchedEntry) : Prop :=
  let wbank := (weightAddrSpec c tok).extractLsb' 14 4
  let expEndpt := expIsEndpt arg0
  let expIdx := (max 0 (min 4096 arg0.toInt)).toNat
  ∀ b : String,
    (.bank b) ∈ rolesOfInstr (pcInstr c.pc.toNat) →
    (c.age = 1#7 → ¬((c.pc = 1#8 ∧ b = ":weights") ∨ (isLutPc c.pc = true ∧ b = ":exp"))) →
    let laneIdx := expectedBankLane (c.ell.getLsbD 2) wbank expEndpt b
    let addr := if b == ":exp" then Addr.rom .exp 0 0 expIdx else coreReadLaneAddr c tok laneIdx
    fetched.find? (fun f => f.bank == b) = some { bank := b, laneIdx := laneIdx, addr := some addr }

/-- `observedIssueArgs` at `age = 2` recovers `some tx.args` for ALL 104 PCs! -/
theorem observedIssueArgs_eq (preW : Array Bit4) (c : CoreCtrlRegs) (ram : RamState)
    (tape : List Nat) (tok : BitVec 10) (arg0 : BitVec 64) (fetched : List FetchedEntry)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hkkLt : c.kk.zeroExtend 10 < pcNk c.pc)
    (hfinalEll : c.pc = 94#8 → c.ell = 0#3)
    (hage2 : c.age = 2#7)
    (hghost : GhostFetchedInv c tok arg0 fetched)
    (htokEq : c.pc = 1#8 → (ram (.scalar .token)).toNat = tok.toNat)
    (harg0Eq : isLutPc c.pc = true → ram (.scalar .a) = arg0.toInt)
    (hWord0 : ∀ b ∈ age0ArgBanks c.pc.toNat,
      let laneIdx := expectedBankLane (c.ell.getLsbD 2) ((weightAddrSpec c tok).extractLsb' 14 4) (expIsEndpt arg0) b
      laneWord (observerLanes[laneIdx]'(by rw [observerLanes_size]; exact expectedBankLane_lt47 _ _ _ _)) false preW =
        some (tpRead (coreReadLaneAddr c tok laneIdx) ram netlistRomFn tape))
    (hWordEmb : c.pc = 1#8 →
      let laneIdx := 27 + ((weightAddrSpec c tok).extractLsb' 14 4).toNat
      laneWord (observerLanes[laneIdx]'(by have := ((weightAddrSpec c tok).extractLsb' 14 4).isLt; rw [observerLanes_size]; omega)) false preW =
        some (netlistRomFn .emb 0 tok.toNat c.ii.toNat))
    (hWordExp : isLutPc c.pc = true →
      let laneIdx := if expIsEndpt arg0 then 45 else 44
      laneWord (observerLanes[laneIdx]'(by dsimp only [laneIdx]; rw [observerLanes_size]; cases expIsEndpt arg0 <;> simp)) false preW =
        some (netlistRomFn .exp 0 0 (max 0 (min 4096 arg0.toInt)).toNat)) :
    observedIssueArgs (rolesOfInstr (pcInstr c.pc.toNat)) fetched (some c.ii.toNat) preW =
      some (tpTransaction (pcInstr c.pc.toNat, ctrlEnv c) ram netlistRomFn tape).args := by
  have hEv := evalAddr_eq_coreReadLaneAddr c tok hpcLt hellLt hiiLt hjjLt hkkLt hfinalEll
  have hnoOtherIdx : ∀ op ∈ (pcInstr c.pc.toNat).args, ∀ e, op = .idx e → e = .varI := by
    have hall : ∀ p : Fin 104, ((pcInstr p.val).args.all fun | .idx .varI => true | .idx _ => false | _ => true) = true := by
      native_decide
    intro op hop e heq
    have h1 := List.all_eq_true.mp (hall ⟨c.pc.toNat, hpcLt⟩) op hop
    rw [heq] at h1
    cases e <;> simp at h1 ⊢
  have hnoExpInArgs : ∀ ae, (.addr ae) ∈ (pcInstr c.pc.toNat).args → addrExprBankName ae ≠ ":exp" := by
    have hall : ∀ p : Fin 104, ((pcInstr p.val).args.all fun | .addr ae => addrExprBankName ae != ":exp" | _ => true) = true := by
      native_decide
    intro ae hae
    have h1 := List.all_eq_true.mp (hall ⟨c.pc.toNat, hpcLt⟩) (.addr ae) hae
    simpa [bne_iff_ne] using h1
  have hmapM_cons : ∀ {α β : Type} (f : α → Option β) (x : α) (xs : List α) (y : β) (ys : List β),
      f x = some y → xs.mapM f = some ys → (x :: xs).mapM f = some (y :: ys) := by
    intro α β f x xs y ys hx hxs; simp [List.mapM_cons, hx, hxs]
  let evalRole : ObserverRole → Option (Option Addr × Int) := fun role =>
    match role with
    | .imm v => some (none, v)
    | .idxI => (some c.ii.toNat).map fun i => (none, Int.ofNat i)
    | .bank b =>
      match fetched.find? (fun f => f.bank == b) with
      | none => none
      | some f =>
        match f.addr, observerLanes[f.laneIdx]? with
        | some addr, some lane => (laneWord lane false preW).map fun v => (some addr, v)
        | _, _ => none
  have hbase : ∀ (ops : List OperandExpr),
      (∀ op ∈ ops, op ∈ (pcInstr c.pc.toNat).args) →
      (ops.map fun
        | .addr ae => ObserverRole.bank (addrExprBankName ae)
        | .imm v => .imm v
        | .idx .varI => .idxI
        | .idx _ => .imm 0).mapM evalRole =
      some (tpEvalArgs ops (ctrlEnv c) ram netlistRomFn tape) := by
    intro ops hops
    induction ops with
    | nil => rfl
    | cons op rest ih =>
      have hmem : op ∈ (pcInstr c.pc.toNat).args := hops op (by simp)
      cases op with
      | imm v =>
        exact hmapM_cons _ _ _ (none, v) _ rfl (ih (fun x hx => hops x (by simp [hx])))
      | idx e =>
        have heI : e = .varI := hnoOtherIdx (.idx e) hmem e rfl
        subst heI
        exact hmapM_cons _ _ _ (none, Int.ofNat c.ii.toNat) _ rfl (ih (fun x hx => hops x (by simp [hx])))
      | addr ae =>
        have hroleIn : ObserverRole.bank (addrExprBankName ae) ∈ rolesOfInstr (pcInstr c.pc.toNat) := by
          unfold rolesOfInstr
          have h1 : ObserverRole.bank (addrExprBankName ae) ∈ (pcInstr c.pc.toNat).args.map fun
              | .addr ae => ObserverRole.bank (addrExprBankName ae)
              | .imm v => .imm v
              | .idx .varI => .idxI
              | .idx _ => .imm 0 := List.mem_map_of_mem hmem
          cases (pcInstr c.pc.toNat).op
          all_goals try exact h1
          all_goals exact List.mem_append_left _ h1
        have hf := hghost (addrExprBankName ae) hroleIn (fun h => by rw [hage2] at h; cases h)
        have hneExp : (addrExprBankName ae == ":exp") = false := beq_false_of_ne (hnoExpInArgs ae hmem)
        simp only [hneExp, Bool.false_eq_true, ↓reduceIte] at hf
        have hlaneSame : expectedBankLane (c.ell.getLsbD 2) ((weightAddrSpec c tok).extractLsb' 14 4) (expIsEndpt arg0) (addrExprBankName ae) =
            expectedBankLane (c.ell.getLsbD 2) ((weightAddrSpec c tok).extractLsb' 14 4) false (addrExprBankName ae) := by
          have hne := hnoExpInArgs ae hmem
          unfold expectedBankLane; split <;> first | rfl | contradiction
        have hbMem : addrExprBankName ae ∈ age0ArgBanks c.pc.toNat := by
          unfold age0ArgBanks; exact List.mem_filterMap.mpr ⟨.addr ae, hmem, rfl⟩
        have hw := hWord0 (addrExprBankName ae) hbMem
        have hlt := expectedBankLane_lt47 (c.ell.getLsbD 2) ((weightAddrSpec c tok).extractLsb' 14 4) (expIsEndpt arg0) (addrExprBankName ae)
        have hfx : (match fetched.find? (fun f => f.bank == addrExprBankName ae) with
            | none => none
            | some f =>
              match f.addr, observerLanes[f.laneIdx]? with
              | some addr, some lane => (laneWord lane false preW).map fun v => (some addr, v)
              | _, _ => none) =
            some (some (tpEvalAddr (ctrlEnv c) ae), tpRead (tpEvalAddr (ctrlEnv c) ae) ram netlistRomFn tape) := by
          rw [hf]; dsimp only
          rw [Array.getElem?_eq_getElem (by rw [observerLanes_size]; exact hlt)]
          dsimp only
          rw [hw]
          simp only [Option.map_some, hlaneSame, ← hEv ae hmem]
        exact hmapM_cons _ _ _ _ _ hfx (ih (fun x hx => hops x (by simp [hx])))
  unfold observedIssueArgs rolesOfInstr tpTransaction
  have hmapM_append : ∀ {α β : Type} (f : α → Option β) (xs ys : List α) (a b : List β),
      xs.mapM f = some a → ys.mapM f = some b → (xs ++ ys).mapM f = some (a ++ b) := by
    intro α β f xs ys a b hx hy
    induction xs generalizing a with
    | nil => cases hx; simpa using hy
    | cons x xs ih =>
      simp only [List.cons_append, List.mapM_cons, bind, pure] at hx ⊢
      cases hfx : f x with
      | none => rw [hfx] at hx; cases hx
      | some v =>
        rw [hfx] at hx
        cases hxs : xs.mapM f with
        | none => rw [hxs] at hx; cases hx
        | some vs =>
          rw [hxs] at hx; injection hx with ha; subst ha
          rw [ih vs hxs]; rfl
  have hb := hbase (pcInstr c.pc.toNat).args (fun _ h => h)
  cases hop : (pcInstr c.pc.toNat).op
  all_goals try (dsimp only; rw [hop]; exact hb)
  · -- `.embed` (`pc = 1`)
    have hpc1 : c.pc = 1#8 := by
      have hall : ∀ p : Fin 104, (pcInstr p.val).op = .embed → p.val = 1 := by native_decide
      exact BitVec.eq_of_toNat_eq (hall ⟨c.pc.toNat, hpcLt⟩ hop)
    have hroleW : ObserverRole.bank ":weights" ∈ rolesOfInstr (pcInstr c.pc.toNat) := by
      unfold rolesOfInstr; rw [hop]; simp
    have hf := hghost ":weights" hroleW (fun h => by rw [hage2] at h; cases h)
    have hlt := expectedBankLane_lt47 (c.ell.getLsbD 2) ((weightAddrSpec c tok).extractLsb' 14 4) (expIsEndpt arg0) ":weights"
    have hwbAddr : coreReadLaneAddr c tok (expectedBankLane (c.ell.getLsbD 2) ((weightAddrSpec c tok).extractLsb' 14 4) (expIsEndpt arg0) ":weights") =
        .rom .emb 0 tok.toNat c.ii.toNat := by
      dsimp only [expectedBankLane]
      have hcases : ((weightAddrSpec c tok).extractLsb' 14 4).toNat = 0 ∨
          ((weightAddrSpec c tok).extractLsb' 14 4).toNat = 1 ∨
          ((weightAddrSpec c tok).extractLsb' 14 4).toNat = 2 ∨
          ((weightAddrSpec c tok).extractLsb' 14 4).toNat = 3 ∨
          ((weightAddrSpec c tok).extractLsb' 14 4).toNat = 4 ∨
          ((weightAddrSpec c tok).extractLsb' 14 4).toNat = 5 ∨
          ((weightAddrSpec c tok).extractLsb' 14 4).toNat = 6 ∨
          ((weightAddrSpec c tok).extractLsb' 14 4).toNat = 7 ∨
          ((weightAddrSpec c tok).extractLsb' 14 4).toNat = 8 ∨
          ((weightAddrSpec c tok).extractLsb' 14 4).toNat = 9 ∨
          ((weightAddrSpec c tok).extractLsb' 14 4).toNat = 10 ∨
          ((weightAddrSpec c tok).extractLsb' 14 4).toNat = 11 ∨
          ((weightAddrSpec c tok).extractLsb' 14 4).toNat = 12 ∨
          ((weightAddrSpec c tok).extractLsb' 14 4).toNat = 13 ∨
          ((weightAddrSpec c tok).extractLsb' 14 4).toNat = 14 ∨
          ((weightAddrSpec c tok).extractLsb' 14 4).toNat = 15 := by have := ((weightAddrSpec c tok).extractLsb' 14 4).isLt; omega
      rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> simp [coreReadLaneAddr, hpc1]
    have hfxW : evalRole (ObserverRole.bank ":weights") =
        some (some (Addr.rom .emb 0 tok.toNat c.ii.toNat), netlistRomFn .emb 0 tok.toNat c.ii.toNat) := by
      dsimp only [evalRole]; rw [hf]; dsimp only
      rw [Array.getElem?_eq_getElem (by rw [observerLanes_size]; exact hlt)]; dsimp only
      rw [hwbAddr]
      have hwe := hWordEmb hpc1; dsimp only at hwe
      exact congrArg (Option.map fun v => (some (Addr.rom .emb 0 tok.toNat c.ii.toNat), v)) hwe
    have htail : [ObserverRole.bank ":weights"].mapM evalRole =
        some [(some (Addr.rom .emb 0 tok.toNat c.ii.toNat), netlistRomFn .emb 0 tok.toNat c.ii.toNat)] :=
      hmapM_cons evalRole _ [] _ [] hfxW rfl
    have hpc1Nat : c.pc.toNat = 1 := by rw [hpc1]; rfl
    have hargs1 : tpEvalArgs (pcInstr c.pc.toNat).args (ctrlEnv c) ram netlistRomFn tape =
        [(some (.scalar .token), ram (.scalar .token)), (none, Int.ofNat c.ii.toNat)] := by
      rw [hpc1Nat]; rfl
    dsimp only; rw [hop]; dsimp only
    refine (hmapM_append evalRole _ _ _ _ hb htail).trans ?_
    simp only [hargs1, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
      htokEq hpc1, tpRead]; rfl
  · -- `.lut` (`pc = 48` or `pc = 76`)
    have hlut : isLutPc c.pc = true := by
      have hall : ∀ p : Fin 104, (pcInstr p.val).op = .lut → isLutPc (BitVec.ofNat 8 p.val) = true := by native_decide
      have hb : BitVec.ofNat 8 c.pc.toNat = c.pc := BitVec.eq_of_toNat_eq (by simp)
      simpa [hb] using hall ⟨c.pc.toNat, hpcLt⟩ hop
    have hroleE : ObserverRole.bank ":exp" ∈ rolesOfInstr (pcInstr c.pc.toNat) := by
      unfold rolesOfInstr; rw [hop]; simp
    have hf := hghost ":exp" hroleE (fun h => by rw [hage2] at h; cases h)
    have hlt := expectedBankLane_lt47 (c.ell.getLsbD 2) ((weightAddrSpec c tok).extractLsb' 14 4) (expIsEndpt arg0) ":exp"
    have hfxE : evalRole (ObserverRole.bank ":exp") =
        some (some (Addr.rom .exp 0 0 (max 0 (min 4096 arg0.toInt)).toNat),
              netlistRomFn .exp 0 0 (max 0 (min 4096 arg0.toInt)).toNat) := by
      dsimp only [evalRole]; rw [hf]; dsimp only
      rw [Array.getElem?_eq_getElem (by rw [observerLanes_size]; exact hlt)]; dsimp only
      have hwe := hWordExp hlut; dsimp only at hwe
      exact congrArg (Option.map fun v => (some (Addr.rom .exp 0 0 (max 0 (min 4096 arg0.toInt)).toNat), v)) hwe
    have htail : [ObserverRole.bank ":exp"].mapM evalRole =
        some [(some (Addr.rom .exp 0 0 (max 0 (min 4096 arg0.toInt)).toNat),
               netlistRomFn .exp 0 0 (max 0 (min 4096 arg0.toInt)).toNat)] :=
      hmapM_cons evalRole _ [] _ [] hfxE rfl
    have hargsL : tpEvalArgs (pcInstr c.pc.toNat).args (ctrlEnv c) ram netlistRomFn tape =
        [(some (.scalar .a), ram (.scalar .a))] := by
      have hcases : c.pc.toNat = 48 ∨ c.pc.toNat = 76 := by
        have hall : ∀ p : Fin 104, isLutPc (BitVec.ofNat 8 p.val) = true → p.val = 48 ∨ p.val = 76 := by native_decide
        have hb : BitVec.ofNat 8 c.pc.toNat = c.pc := BitVec.eq_of_toNat_eq (by simp)
        exact hall ⟨c.pc.toNat, hpcLt⟩ (by simpa [hb] using hlut)
      rcases hcases with h | h <;> rw [h] <;> rfl
    dsimp only; rw [hop]; dsimp only
    refine (hmapM_append evalRole _ _ _ _ hb htail).trans ?_
    simp only [hargsL, List.getD, List.getElem?_cons_zero, Option.getD, harg0Eq hlut, tpRead]

end Stories260k.Proof.CoreObserverReads
