/-
  Post-reset issue-payload authentication (`authenticateIssuePayload_eq`) across all 5
  execution classes (`.fast`, `.general`, `.trained`, `.root`, `.divider`) and the
  complete post-reset 47-lane + issue-payload board observer theorem
  (`observeBoardEdge_postReset_matches`) directly on `serviceNetlist`.
-/

import Std.Tactic.BVDecide
import Stories260k.Proof.CoreObserverReads
import Stories260k.Proof.MulUnit
import Stories260k.Proof.DivUnit
import Stories260k.Proof.RootUnit
import Stories260k.Proof.CoreDatapathSimple
import Stories260k.Proof.CoreDatapathDiv

namespace Stories260k.Proof.CoreObserver

open Stories260k Stories260k.Primitives Stories260k.Netlist Stories260k.Spec
open Stories260k.Generated.Service Stories260k.Generated.ObserverContacts Stories260k.Generated.RomData
open Stories260k.Observer
open Stories260k.Proof.ConeEngine Stories260k.Proof.ArithCommon Stories260k.Proof.ArithCones
open Stories260k.Proof.ServiceCones Stories260k.Proof.RomBinding
open Stories260k.Proof.CoreControl Stories260k.Proof.CorePlan Stories260k.Proof.CoreRanges
open Stories260k.Proof.CoreDatapathCones Stories260k.Proof.CoreDatapathMux
open Stories260k.Proof.CoreDatapathOps Stories260k.Proof.CoreDatapathSimple
open Stories260k.Proof.CoreDatapathDiv Stories260k.Proof.CoreDatapathMem
open Stories260k.Proof.MulUnit Stories260k.Proof.DivUnit Stories260k.Proof.RootUnit
open Stories260k.Proof.ExpUnit Stories260k.Proof.ServiceWrapper
open Stories260k.Proof.CoreObserverCommon Stories260k.Proof.CoreObserverReads

/-! ## 1. UART TX Post-Edge Observation & Pin-Lookup Helpers -/

private theorem svcTxCone_34_lt : 34 < svcTxConeCells.size := by native_decide
private theorem svcTxCone_34_eq : svcTxConeCells[34]'svcTxCone_34_lt = .lut2 0xb 3 8103 58 :=
  combCellBeq_eq (by native_decide : combCellBeq (svcTxConeCells[34]'svcTxCone_34_lt) (.lut2 0xb 3 8103 58) = true)
private theorem svcTxDffs_97_lt : 97 < svcTxDffs.size := by native_decide
private theorem svcTxDffs_97_eq : svcTxDffs[97]'svcTxDffs_97_lt =
    { idx := 1786, kind := .dffce, q := 58, d := 8120, ce := 8123, ctrl := 278 } := by native_decide
private theorem svcTxDffs_95_lt : 95 < svcTxDffs.size := by native_decide
private theorem svcTxDffs_95_eq : svcTxDffs[95]'svcTxDffs_95_lt =
    { idx := 1784, kind := .dffpe, q := 8103, d := 8088, ce := 8065, ctrl := 278 } := by native_decide

/-- Wire `3` (`uart_tx`) is driven solely by `.lut2 0xb 3 8103 58` from `tx_shift_dffs[0]` (`8103`)
    and `tx_busy_dff` (`58`) — independent of `rx`, `core`, or any other state! -/
theorem uartTx_wire_of_svcTxHw (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rx : Bool) (s : SvcTxRegs) (hSvc : SvcTxHwState st s) :
    (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD wire_uart_tx_d .x =
      Bit4.ofBool (!s.txBusy || s.txShift.getLsbD 0) := by
  have hCone := checkConeCells_sound serviceNetlist svcTxConeIndices svcTxConeCells
    serviceNetlist_ssa svcTxConeValid st (seedAll serviceNetlist st (svcInputs true rx)) (seedAll_size _ _ _)
  have hCell := hCone 34 svcTxCone_34_lt
  rw [svcTxCone_34_eq] at hCell
  have hTxB : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 58 .x =
      Bit4.ofBool s.txBusy := by
    have hq := dffSpec_q_wire svcTxDffs svcTxDffs_valid 97 svcTxDffs_97_lt st hsh true rx
    rw [svcTxDffs_97_eq] at hq
    exact hq.trans hSvc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTxS0 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 8103 .x =
      Bit4.ofBool (s.txShift.getLsbD 0) := by
    have hq := dffSpec_q_wire svcTxDffs svcTxDffs_valid 95 svcTxDffs_95_lt st hsh true rx
    rw [svcTxDffs_95_eq] at hq
    exact hq.trans (hSvc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 (by omega))
  change (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 3 .x = _
  simp only [CombCellEq] at hCell
  rw [hCell, hTxS0, hTxB]
  cases s.txBusy <;> cases s.txShift.getLsbD 0 <;> rfl

theorem observedUartTx_of_svcTxHw (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rx : Bool) (s : SvcTxRegs) (hSvc : SvcTxHwState st s) :
    observedUartTx (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) =
      some (!s.txBusy || s.txShift.getLsbD 0) := by
  unfold observedUartTx
  rw [uartTx_wire_of_svcTxHw st hsh rx s hSvc]
  cases (!s.txBusy || s.txShift.getLsbD 0) <;> rfl

/-- Generic sign-extended wire-vector `evalProbeWord` lemma. -/
theorem evalProbeWord_sext {n m : Nat} (W : Array Bit4) (wids : Array Nat) (bits : Array ProbeBit)
    (bv : BitVec n) (hn : 0 < n) (_hnm : n ≤ m)
    (hsz : bits.size = m)
    (hmap : ∀ k (hk : k < m), bits[k]'(by omega) = .wire (wids.getD (min k (n - 1)) 0))
    (hw : wireBitsEq W wids bv) :
    evalProbeWord W bits = some (bv.signExtend m).toNat := by
  apply evalProbeWord_of_bits
  · rw [hsz]; exact (bv.signExtend m).isLt
  · intro k hk
    have hkm : k < m := by omega
    rw [hmap k hkm, evalProbeBit, ← BitVec.getLsbD, BitVec.getLsbD_signExtend]
    simp only [hkm, decide_true, Bool.true_and]
    by_cases hkn : k < n
    · have hmin : min k (n - 1) = k := by omega
      rw [hmin, hw k hkn]
      simp [hkn]
    · have hmin : min k (n - 1) = n - 1 := by omega
      rw [hmin, hw (n - 1) (by omega), BitVec.msb_eq_getLsbD_last]
      simp [hkn]

/-- Generic `evalProbeWord` for a `BitVec n` appended with a constant `0` high bit (or a wire equal to `.zero`). -/
theorem evalProbeWord_append_zero {n : Nat} (W : Array Bit4) (wids : Array Nat) (bits : Array ProbeBit)
    (bv : BitVec n) (hi : ProbeBit)
    (hsz : bits.size = n + 1)
    (hlo : ∀ k (hk : k < n), bits[k]'(by omega) = .wire (wids.getD k 0))
    (hhi : bits[n]'(by omega) = hi)
    (hhi0 : evalProbeBit W hi = .zero)
    (hw : wireBitsEq W wids bv) :
    evalProbeWord W bits = some bv.toNat := by
  apply evalProbeWord_of_bits
  · rw [hsz]
    have h1 : bv.toNat < 2 ^ n := bv.isLt
    have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · intro k hk
    have hk1 : k < n + 1 := by omega
    by_cases hkn : k < n
    · rw [hlo k hkn, evalProbeBit, hw k hkn, BitVec.getLsbD]
    · have hkeq : k = n := by omega
      subst hkeq
      rw [hhi, hhi0, Nat.testBit_lt_two_pow bv.isLt]
      rfl

/-- Generic `evalProbeWord` when every bit evaluates to `.one` (`some ((1 <<< n) - 1)`). -/
theorem evalProbeWord_all_one (W : Array Bit4) (bits : Array ProbeBit)
    (h : ∀ k (hk : k < bits.size), evalProbeBit W bits[k] = .one) :
    evalProbeWord W bits = some ((1 <<< bits.size) - 1) := by
  apply evalProbeWord_of_bits
  · simp only [Nat.shiftLeft_eq, Nat.one_mul]
    have := Nat.two_pow_pos bits.size; omega
  · intro k hk
    rw [h k hk, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    simp [hk]; rfl

/-- Generic `evalProbeWord` when every bit evaluates to `.zero` (`some 0`). -/
theorem evalProbeWord_all_zero (W : Array Bit4) (bits : Array ProbeBit)
    (h : ∀ k (hk : k < bits.size), evalProbeBit W bits[k] = .zero) :
    evalProbeWord W bits = some 0 := by
  apply evalProbeWord_of_bits
  · exact Nat.two_pow_pos _
  · intro k hk
    rw [h k hk, Nat.zero_testBit]; rfl

/-- Lookup helper: when `findContact physicalIssuePins name = some bits`, evaluate `issuedConnectedWord`. -/
theorem issuedConnectedWord_eq_eval (name : String) {bits : Array ProbeBit}
    (h : findContact physicalIssuePins name = some bits) (W : Array Bit4) :
    issuedConnectedWord name W = evalProbeWord W bits := by
  unfold issuedConnectedWord; rw [h]

theorem issuedPinWord_eq_eval (name : String) {bits : Array ProbeBit}
    (h : findContact physicalIssuePins ("formal/" ++ name) = some bits) (W : Array Bit4) :
    issuedPinWord name W = evalProbeWord W bits := by
  unfold issuedPinWord issuedConnectedWord; rw [h]

private instance : LawfulBEq ProbeBit where
  eq_of_beq {a b} h := by
    induction a generalizing b with
    | const v => cases b <;> simp [BEq.beq, instBEqProbeBit.beq] at h ⊢; exact h
    | wire w => cases b <;> simp [BEq.beq, instBEqProbeBit.beq] at h ⊢; exact h
    | and x y ihx ihy => cases b <;> simp [BEq.beq, instBEqProbeBit.beq] at h ⊢; exact ⟨ihx h.1, ihy h.2⟩
  rfl {a} := by
    induction a with
    | const _ | wire _ => simp [BEq.beq, instBEqProbeBit.beq]
    | and _ _ ih1 ih2 => simp only [BEq.beq, instBEqProbeBit.beq, Bool.and_eq_true]; exact ⟨ih1, ih2⟩

/-- Exact wire-array match checks for all issue pins (discharged once by `native_decide`). -/
private def checkPinEqWires (name : String) (wids : Array Nat) : Bool :=
  match findContact physicalIssuePins name with
  | some bits => bits == wids.map .wire
  | none => false

private theorem pinEqWires_sound (name : String) (wids : Array Nat)
    (h : checkPinEqWires name wids = true) :
    findContact physicalIssuePins name = some (wids.map .wire) := by
  unfold checkPinEqWires at h
  cases hf : findContact physicalIssuePins name with
  | none => rw [hf] at h; cases h
  | some bits =>
    rw [hf] at h
    have heq : bits = wids.map .wire := beq_iff_eq.mp h
    rw [heq]

/-- Evaluates any `physicalIssuePins` entry matching `wids.map .wire`. -/
theorem eval_issuedConnected_of_wires {n : Nat} (name : String) (wids : Array Nat)
    (hchk : checkPinEqWires name wids = true) (hsz : wids.size = n)
    (W : Array Bit4) (bv : BitVec n) (hw : wireBitsEq W wids bv) :
    issuedConnectedWord name W = some bv.toNat := by
  rw [issuedConnectedWord_eq_eval name (pinEqWires_sound name wids hchk)]
  exact evalProbeWord_of_wireBitsEq W wids (wids.map .wire) bv hsz rfl hw

theorem eval_issuedPin_of_wires {n : Nat} (name : String) (wids : Array Nat)
    (hchk : checkPinEqWires ("formal/" ++ name) wids = true) (hsz : wids.size = n)
    (W : Array Bit4) (bv : BitVec n) (hw : wireBitsEq W wids bv) :
    issuedPinWord name W = some bv.toNat :=
  eval_issuedConnected_of_wires ("formal/" ++ name) wids hchk hsz W bv hw

private def checkPinSextWires (name : String) (wids : Array Nat) (n m : Nat) : Bool :=
  match findContact physicalIssuePins name with
  | some bits =>
    bits.size == m &&
    (List.range m).all fun k => bits.getD k (.const false) == .wire (wids.getD (min k (n - 1)) 0)
  | none => false

private theorem eval_issuedConnected_sext {n m : Nat} (name : String) (wids : Array Nat)
    (hchk : checkPinSextWires name wids n m = true) (hn : 0 < n) (hnm : n ≤ m)
    (W : Array Bit4) (bv : BitVec n) (hw : wireBitsEq W wids bv) :
    issuedConnectedWord name W = some (bv.signExtend m).toNat := by
  unfold checkPinSextWires at hchk
  cases hf : findContact physicalIssuePins name with
  | none => rw [hf] at hchk; cases hchk
  | some bits =>
    rw [hf] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
    rcases hchk with ⟨hsz, hall⟩
    rw [issuedConnectedWord_eq_eval name hf]
    apply evalProbeWord_sext W wids bits bv hn hnm hsz _ hw
    intro k hk
    have h1 := hall k (List.mem_range.mpr hk)
    simpa [Array.getD, show k < bits.size by omega] using h1

/-- Check that every element of a pin array is either `.const b` or `.wire w1` or `.wire w2`. -/
private def checkPinConstOrWires (name : String) (m : Nat) (b : Bool) (w1 w2 : WireId) : Bool :=
  match findContact physicalIssuePins name with
  | some bits =>
    bits.size == m &&
    bits.toList.all fun p => p == .const b || p == .wire w1 || p == .wire w2
  | none => false

private theorem eval_issuedConnected_all_one (name : String) (m : Nat) (w1 w2 : WireId)
    (hchk : checkPinConstOrWires name m true w1 w2 = true)
    (W : Array Bit4) (h1 : W.getD w1 .x = .one) (h2 : W.getD w2 .x = .one) :
    issuedConnectedWord name W = some ((1 <<< m) - 1) := by
  unfold checkPinConstOrWires at hchk
  cases hf : findContact physicalIssuePins name with
  | none => rw [hf] at hchk; cases hchk
  | some bits =>
    rw [hf] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
    rcases hchk with ⟨hsz, hall⟩
    rw [issuedConnectedWord_eq_eval name hf, ← hsz]
    apply evalProbeWord_all_one
    intro k hk
    have hmem := hall bits[k] (Array.mem_toList_iff.mpr (Array.getElem_mem hk))
    simp only [Bool.or_eq_true, beq_iff_eq] at hmem
    rcases hmem with (hEq | hEq) | hEq <;> rw [hEq]
    · rfl
    · exact h1
    · exact h2

private theorem eval_issuedConnected_all_zero (name : String) (m : Nat) (w1 w2 : WireId)
    (hchk : checkPinConstOrWires name m false w1 w2 = true)
    (W : Array Bit4) (h1 : W.getD w1 .x = .zero) (h2 : W.getD w2 .x = .zero) :
    issuedConnectedWord name W = some 0 := by
  unfold checkPinConstOrWires at hchk
  cases hf : findContact physicalIssuePins name with
  | none => rw [hf] at hchk; cases hchk
  | some bits =>
    rw [hf] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
    rcases hchk with ⟨hsz, hall⟩
    rw [issuedConnectedWord_eq_eval name hf]
    apply evalProbeWord_all_zero
    intro k hk
    have hmem := hall bits[k] (Array.mem_toList_iff.mpr (Array.getElem_mem hk))
    simp only [Bool.or_eq_true, beq_iff_eq] at hmem
    rcases hmem with (hEq | hEq) | hEq <;> rw [hEq]
    · rfl
    · exact h1
    · exact h2

/-- Explicit Q-wire arrays for `acc-Q`, `root/radicand_shift_q/Q`, `divider/dividend_shift_q/Q`, `divider/divisor_q/Q`
    (verified against `serviceNetlist.dffs` via `checkDffIdxsQ` without unfolding `serviceNetlist`!). -/
def mulAccQWires : Array Nat :=
  #[5657, 5661, 5665, 5669, 5673, 5677, 5681, 5685, 5689, 5693, 5697, 5701, 5705, 5709, 5713, 5717,
    5721, 5725, 5729, 5733, 5737, 5741, 5745, 5749, 5753, 5757, 5761, 5765, 5769, 5773, 5777, 5781,
    5785, 5789, 5793, 5797, 5801, 5805, 5809, 5813, 5817, 5821, 5825, 5829, 5833, 5837, 5841, 5845,
    5849, 5853, 5857, 5861, 5865, 5869, 5873, 5877, 5881, 5885, 5889, 5893, 5897, 5901, 5905, 5909]

def rootRadQWiresObs : Array Nat :=
  #[7663, 7665, 7667, 7669, 7671, 7673, 7675, 7677, 7679, 7681, 7683, 7685, 7687, 7689, 7691, 7693,
    7695, 7697, 7699, 7701, 7703, 7705, 7707, 7709, 7711, 7713, 7715, 7717, 7719, 7721, 7723, 7725,
    7727, 7729, 7731, 7733, 7735, 7737, 7739, 7741, 7743, 7745, 7747, 7878, 7584, 7583]

def divDividQWiresObs : Array Nat :=
  #[6744, 6745, 6475, 6477, 6747, 6481, 6483, 6485, 6487, 6489, 6491, 6752, 6753, 6754, 6500, 6502,
    6504, 6506, 6508, 6510, 6512, 6514, 6516, 6518, 6520, 6522, 6524, 6526, 6528, 6530, 6532, 6534,
    6536, 6538, 6540, 6542, 6544, 6546, 6548, 6550, 7216, 6554, 6556, 6558, 6560, 6562, 6564, 6566,
    6568, 6570, 6572, 6574, 6576, 6578, 6580, 6582, 6584, 6586, 6588, 6590, 6592, 6594, 6596, 6430]

def divDivisQWiresObs : Array Nat :=
  #[6923, 7057, 7055, 7058, 7106, 7108, 7109, 7110, 7102, 7082, 7079, 7084, 7062, 7060, 7008, 7067,
    7099, 7098, 7069, 7091, 7086, 7088, 7087, 7111, 7066, 7064, 7063, 6945, 6947, 6950, 7028, 7026,
    7029, 7032, 6959, 6957, 6961, 6965, 7038, 7036, 7034, 7040, 6973, 6971, 7052, 7050, 7048, 7046,
    6984, 6986, 6975, 7042, 7045, 6995, 6993, 6991, 6989, 6998, 6910, 6908, 6913, 6911, 6815, 6915]

def simpleQWiresObs : Array Nat :=
  #[5416, 5417, 5418, 5419, 5420, 5421, 5422, 5423, 5424, 5425, 5426, 5427, 5428, 5429, 5430, 5431,
    5432, 5433, 5434, 5435, 5436, 5437, 5438, 2775, 2773, 2771, 2769, 2767, 2765, 2763, 2761, 2759,
    2757, 2755, 2753, 2751, 2749, 2747, 2745, 2743, 2741, 2739, 2737, 2735, 2733, 2731, 2729, 2727,
    2725, 2723, 2721, 2719, 2717, 2715, 2713, 2711, 2709, 2707, 2705, 2703, 2701, 2699, 2697, 2695]

/-- Generic bridge from `dffBitsEq st dffIdxs bv` to `wireBitsEq (evalCombAll serviceNetlist st ...) qWires bv`
    using a verified `DffPinSpec` array! -/
def checkDffIdxsQ (specs : Array DffPinSpec) (idxs qWires : Array Nat) : Bool :=
  idxs.size == qWires.size &&
  (List.range idxs.size).all fun k =>
    let idx := idxs.getD k 0
    let q := qWires.getD k 0
    specs.toList.any fun sp => sp.idx == idx && sp.q == q

theorem wireBitsEq_of_dffBitsEq_specs {n : Nat} (specs : Array DffPinSpec)
    (hVal : checkDffSpecs serviceNetlist specs = true)
    (idxs qWires : Array Nat) (hchk : checkDffIdxsQ specs idxs qWires = true)
    (hsz : idxs.size = n)
    (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (bv : BitVec n) (hdff : dffBitsEq st idxs bv) :
    wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) qWires bv := by
  unfold checkDffIdxsQ at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨_, hall⟩
  intro k hk
  have h1 := hall k (List.mem_range.mpr (by omega))
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with ⟨sp, hmem, hidx, hq⟩
  rcases List.getElem_of_mem hmem with ⟨j, hj, hspEq⟩
  have hjArr : j < specs.size := by simpa using hj
  have hqw := dffSpec_q_wire specs hVal j hjArr st hsh rst rx
  have hsp : specs[j]'hjArr = sp := by simpa using hspEq
  rw [hsp, hq, hidx] at hqw
  exact hqw.trans (hdff k hk)

theorem simpleQ_wires_eq (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (v : BitVec 64) (h : dffBitsDual st (simpleValDffs.map (·.idx)) v true) :
    wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      simpleQWiresObs v := by
  have hdff : dffBitsEq st (simpleValDffs.map (·.idx)) v := fun k hk => eq_of_ofDual_le (h k hk)
  exact wireBitsEq_of_dffBitsEq_specs simpleValDffs simpleValDffs_valid (simpleValDffs.map (·.idx))
    simpleQWiresObs (by native_decide) (by native_decide) st hsh rst rx v hdff

/-- `combineSelectionGood` holds whenever wires `5399` and `2530` match `!isMsubPc` and `isMsubPc`. -/
theorem combineSelectionGood_eq (preW : Array Bit4) (op : Op)
    (h5399 : preW.getD 5399 .x = Bit4.ofBool (op != .msub))
    (h2530 : preW.getD 2530 .x = Bit4.ofBool (op == .msub)) :
    combineSelectionGood op preW = true := by
  have hsel : combineContact "select" preW = some (if op != .msub then (1 <<< 64) - 1 else 0) := by
    have hf : findContact multiplyPolarityContacts "select" = some (Array.replicate 64 (.wire 5399)) := by decide
    unfold combineContact; rw [hf]
    exact evalProbeWord_rep_wire preW 64 5399 (op != .msub) h5399
  have hcar : combineContact "carry" preW = some (if op == .msub then 1 else 0) := by
    have hf : findContact multiplyPolarityContacts "carry" = some #[.wire 2530] := by decide
    unfold combineContact; rw [hf]
    exact evalProbeWord_single_wire preW 2530 (op == .msub) h2530
  have hsnet : combineContact "select-net" preW = some (if op != .msub then 1 else 0) := by
    have hf : findContact multiplyPolarityContacts "select-net" = some #[.wire 5399] := by decide
    unfold combineContact; rw [hf]
    exact evalProbeWord_single_wire preW 5399 (op != .msub) h5399
  have hcnet : combineContact "carry-net" preW = some (if op == .msub then 1 else 0) := by
    have hf : findContact multiplyPolarityContacts "carry-net" = some #[.wire 2530] := by decide
    unfold combineContact; rw [hf]
    exact evalProbeWord_single_wire preW 2530 (op == .msub) h2530
  unfold combineSelectionGood
  rw [hsel, hcar, hsnet, hcnet]
  cases op <;> rfl

/-! ## 2. Signed / Unsigned Payload Arithmetic Lemmas -/

private theorem logheadNat_of_nonneg_lt (w : Nat) (v : Int) (h0 : 0 ≤ v) (hlt : v < Int.ofNat (2 ^ w)) :
    logheadNat w v = v.toNat := by
  rw [logheadNat_eq_bv_toNat, BitVec.toNat_ofInt]
  have hm : v % ((2 ^ w : Nat) : Int) = v := Int.emod_eq_of_lt h0 hlt
  rw [hm]

private theorem logextInt_logheadNat_of_fitsSigned (w : Nat) (hw : 0 < w) (v : Int) (hf : fitsSigned w v) :
    logextInt w (logheadNat w v) = v := by
  rw [logheadNat_eq_bv_toNat]
  exact logextInt_of_fitsSigned w hw v hf

private theorem bitVec_toInt_bmod_self {w : Nat} (x : BitVec w) (hw : 0 < w) :
    x.toInt.bmod (2 ^ w) = x.toInt := by
  have hge : -((2 ^ (w - 1) : Nat) : Int) ≤ x.toInt := BitVec.le_toInt x
  have hlt : x.toInt < ((2 ^ (w - 1) : Nat) : Int) := BitVec.toInt_lt (x := x)
  have hpow : (2 ^ w : Nat) = 2 * 2 ^ (w - 1) := by
    cases w with | zero => omega | succ n => simp [Nat.pow_succ]; omega
  rw [Int.bmod_def]
  have hhalf : (((2 ^ w : Nat) : Int) + 1) / 2 = ((2 ^ (w - 1) : Nat) : Int) := by omega
  rw [hhalf]
  by_cases h0 : 0 ≤ x.toInt
  · rw [Int.emod_eq_of_lt h0 (by omega)]
    split <;> omega
  · have hm : x.toInt % ((2 ^ w : Nat) : Int) = x.toInt + ((2 ^ w : Nat) : Int) := by
      have h := Int.emod_eq_of_lt (a := x.toInt + ((2 ^ w : Nat) : Int)) (b := ((2 ^ w : Nat) : Int)) (by omega) (by omega)
      rwa [Int.add_emod_right] at h
    rw [hm]
    split <;> omega

private theorem bitVec_getLsbD_63_eq_decide_lt_zero (x : BitVec 64) :
    x.getLsbD 63 = decide (x.toInt < 0) := by
  have h1 : x.getLsbD 63 = x.msb := (BitVec.msb_eq_getLsbD_last x).symm
  rw [h1, BitVec.msb_eq_decide]
  unfold BitVec.toInt
  have hlt := x.isLt
  have h64 : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := by decide
  by_cases hge : 2 ^ 63 ≤ x.toNat
  · have hnot : ¬(2 * x.toNat < 2 ^ 64) := by omega
    simp only [hge, decide_true, hnot, ↓reduceIte]
    symm; apply decide_eq_true
    have : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
    omega
  · have hlt2 : 2 * x.toNat < 2 ^ 64 := by omega
    simp only [hge, decide_false, hlt2, ↓reduceIte]
    symm; apply decide_eq_false; omega

private theorem bitVec_ofInt_sub (w : Nat) (a b : Int) :
    BitVec.ofInt w (a - b) = BitVec.ofInt w a - BitVec.ofInt w b := by
  have hsub : BitVec.ofInt w a - BitVec.ofInt w b = BitVec.ofInt w a + (-BitVec.ofInt w b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_neg]
    rw [Nat.add_mod_mod, Nat.add_comm]
  rw [hsub, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, ← Int.sub_eq_add_neg]

private theorem logheadNat_extractLsb_lo (n k : Nat) (hkn : k ≤ n) (v : Int) :
    logheadNat k v = ((BitVec.ofInt n v).extractLsb' 0 k).toNat := by
  rw [logheadNat_eq_bv_toNat]
  have h1 : (BitVec.ofInt n v).extractLsb' 0 k = BitVec.ofInt k v := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    have hpow : ((2 ^ k : Nat) : Int) ∣ ((2 ^ n : Nat) : Int) := by
      exact_mod_cast Nat.pow_dvd_pow 2 hkn
    have hpos_n : (0 : Int) ≤ v % ((2 ^ n : Nat) : Int) :=
      Int.emod_nonneg v (by exact_mod_cast Nat.ne_of_gt (Nat.two_pow_pos n))
    have hpos_k : (0 : Int) ≤ v % ((2 ^ k : Nat) : Int) :=
      Int.emod_nonneg v (by exact_mod_cast Nat.ne_of_gt (Nat.two_pow_pos k))
    have heq : (v % ((2 ^ n : Nat) : Int)) % ((2 ^ k : Nat) : Int) = v % ((2 ^ k : Nat) : Int) :=
      Int.emod_emod_of_dvd v hpow
    have hto1 : (((v % ((2 ^ n : Nat) : Int)).toNat % 2 ^ k : Nat) : Int) =
        (v % ((2 ^ n : Nat) : Int)) % ((2 ^ k : Nat) : Int) := by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hpos_n]
    have hto2 : (((v % ((2 ^ k : Nat) : Int)).toNat : Nat) : Int) = v % ((2 ^ k : Nat) : Int) :=
      Int.toNat_of_nonneg hpos_k
    omega
  rw [h1]

/-- Exact 47-bit split (`26` low unsigned bits + `21` high signed bits) for `general` multiply payload. -/
theorem mul47_split_arith (v : Int) (hf : fitsSigned 47 v) :
    let bv := BitVec.ofInt 47 v
    logheadNat 26 v = (bv.extractLsb' 0 26).toNat ∧
    logheadNat 21 (logtailInt 26 v) = (bv.extractLsb' 26 21).toNat ∧
    logheadNat 27 (logextInt 21 (logheadNat 21 (logtailInt 26 v))) = ((bv.extractLsb' 26 21).signExtend 27).toNat ∧
    logextInt 47 (logheadNat 26 v + (1 <<< 26) * logheadNat 21 (logtailInt 26 v)) = v := by
  intro bv
  have hlo : logheadNat 26 v = (bv.extractLsb' 0 26).toNat := logheadNat_extractLsb_lo 47 26 (by omega) v
  have h26 : Int.ofNat (1 <<< 26) = (67108864 : Int) := by decide
  have h46 : ((2 ^ 46 : Nat) : Int) = 70368744177664 := by decide
  have h47 : ((2 ^ 47 : Nat) : Int) = 140737488355328 := by decide
  have h21 : ((2 ^ 21 : Nat) : Int) = 2097152 := by decide
  have h20 : ((2 ^ 20 : Nat) : Int) = 1048576 := by decide
  have hvlt : -(70368744177664 : Int) ≤ v ∧ v < 70368744177664 := by
    unfold fitsSigned at hf; rw [show (2 ^ (47 - 1) : Nat) = 70368744177664 by decide] at hf; exact hf
  have hed : v = 67108864 * (v.ediv 67108864) + v.emod 67108864 := by
    change v = 67108864 * (v / 67108864) + v % 67108864; omega
  have hem0 : 0 ≤ v.emod 67108864 := Int.emod_nonneg v (by omega)
  have hem1 : v.emod 67108864 < 67108864 := Int.emod_lt_of_pos v (by omega)
  have htailFits : fitsSigned 21 (logtailInt 26 v) := by
    unfold fitsSigned logtailInt
    rw [h26, show (2 ^ (21 - 1) : Nat) = 1048576 by decide]
    omega
  have hhi : logheadNat 21 (logtailInt 26 v) = (bv.extractLsb' 26 21).toNat := by
    rw [logheadNat_eq_bv_toNat]
    have hbvToNat : bv.toNat = (v % ((2 ^ 47 : Nat) : Int)).toNat := BitVec.toNat_ofInt (n := 47) v
    have hsh : (bv.extractLsb' 26 21).toNat = bv.toNat / 2 ^ 26 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      have hlt := bv.isLt
      exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))
    rw [hsh, hbvToNat, BitVec.toNat_ofInt]
    unfold logtailInt
    rw [h26, h47, h21]
    by_cases hv0 : 0 ≤ v
    · have hm47 : v % (140737488355328 : Int) = v := Int.emod_eq_of_lt hv0 (by omega)
      have hm21 : (v.ediv 67108864) % (2097152 : Int) = v.ediv 67108864 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm47, hm21]
      have hnn : 0 ≤ v.ediv 67108864 := by omega
      have hvn : v = Int.ofNat v.toNat := (Int.toNat_of_nonneg hv0).symm
      have hqn : v.ediv 67108864 = Int.ofNat (v.ediv 67108864).toNat := (Int.toNat_of_nonneg hnn).symm
      have hrn : v.emod 67108864 = Int.ofNat (v.emod 67108864).toNat := (Int.toNat_of_nonneg hem0).symm
      omega
    · have hm47 : v % (140737488355328 : Int) = v + 140737488355328 := by
        have h := Int.emod_eq_of_lt (a := v + 140737488355328) (b := 140737488355328) (by omega) (by omega)
        rwa [Int.add_emod_right] at h
      have hm21 : (v.ediv 67108864) % (2097152 : Int) = v.ediv 67108864 + 2097152 := by
        have h := Int.emod_eq_of_lt (a := v.ediv 67108864 + 2097152) (b := 2097152) (by omega) (by omega)
        rwa [Int.add_emod_right] at h
      rw [hm47, hm21]
      have h1 : 0 ≤ v + 140737488355328 := by omega
      have h2 : 0 ≤ v.ediv 67108864 + 2097152 := by omega
      have hvn := Int.toNat_of_nonneg h1
      have hqn := Int.toNat_of_nonneg h2
      have hrn := Int.toNat_of_nonneg hem0
      omega
  have hhiExt : logextInt 21 (logheadNat 21 (logtailInt 26 v)) = logtailInt 26 v :=
    logextInt_logheadNat_of_fitsSigned 21 (by omega) _ htailFits
  have hhi27 : logheadNat 27 (logextInt 21 (logheadNat 21 (logtailInt 26 v))) =
      ((bv.extractLsb' 26 21).signExtend 27).toNat := by
    rw [hhiExt, logheadNat_eq_bv_toNat]
    have hbvEq : BitVec.ofInt 21 (logtailInt 26 v) = bv.extractLsb' 26 21 :=
      BitVec.eq_of_toNat_eq (by rw [← logheadNat_eq_bv_toNat, hhi])
    have htoInt : (bv.extractLsb' 26 21).toInt = logtailInt 26 v := by
      rw [← hbvEq]; exact bitVec_toInt_ofInt_of_fitsSigned 21 (by omega) _ htailFits
    have hsext : (bv.extractLsb' 26 21).signExtend 27 = BitVec.ofInt 27 (bv.extractLsb' 26 21).toInt := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend, show min 27 21 = 21 by decide, bitVec_toInt_bmod_self _ (by omega)]
      have hf27 : fitsSigned 27 (bv.extractLsb' 26 21).toInt :=
        fitsSigned_mono (by omega) (by omega) (htoInt ▸ htailFits)
      exact (bitVec_toInt_ofInt_of_fitsSigned 27 (by omega) _ hf27).symm
    rw [hsext, htoInt]
  have hrecomb : logheadNat 26 v + (1 <<< 26) * logheadNat 21 (logtailInt 26 v) = bv.toNat := by
    rw [hlo, hhi]
    have hloEq : (bv.extractLsb' 0 26).toNat = bv.toNat % 2 ^ 26 := by
      simp [BitVec.extractLsb']
    have hhiEq : (bv.extractLsb' 26 21).toNat = bv.toNat / 2 ^ 26 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      have hlt := bv.isLt
      exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))
    rw [hloEq, hhiEq, Nat.shiftLeft_eq, Nat.one_mul]
    have := Nat.div_add_mod bv.toNat (2 ^ 26)
    omega
  refine ⟨hlo, hhi, hhi27, ?_⟩
  rw [hrecomb]
  exact logextInt_of_fitsSigned 47 (by omega) v hf

/-- Generic signed extension identity for payload checks (`33→36`, `10→27`, `16→18`). -/
theorem signExtend_payload_arith (w1 w2 : Nat) (h1 : 0 < w1) (hle : w1 ≤ w2)
    (v : Int) (hf : fitsSigned w1 v) :
    logextInt w1 (logheadNat w1 v) = v ∧
    logheadNat w2 (logextInt w1 (logheadNat w1 v)) = ((BitVec.ofInt w1 v).signExtend w2).toNat ∧
    logextInt w2 (logheadNat w2 (logextInt w1 (logheadNat w1 v))) = v := by
  have he1 : logextInt w1 (logheadNat w1 v) = v := logextInt_logheadNat_of_fitsSigned w1 h1 v hf
  have hf2 : fitsSigned w2 v := fitsSigned_mono hle h1 hf
  have hsext : (BitVec.ofInt w1 v).signExtend w2 = BitVec.ofInt w2 v := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend, Nat.min_eq_right hle, bitVec_toInt_bmod_self _ h1,
        bitVec_toInt_ofInt_of_fitsSigned w1 h1 v hf,
        bitVec_toInt_ofInt_of_fitsSigned w2 (by omega) v hf2]
  refine ⟨he1, ?_, ?_⟩
  · rw [he1, logheadNat_eq_bv_toNat, hsext]
  · rw [he1]; exact logextInt_logheadNat_of_fitsSigned w2 (by omega) v hf2

theorem root_payload_arith (a : Int) (h0 : 0 ≤ a) (hlt : a < 35184372088832) :
    Int.ofNat (logheadNat 45 a) = a ∧
    ((0#1 ++ (BitVec.ofInt 64 a).extractLsb' 0 45) : BitVec 46).toNat = logheadNat 45 a := by
  have h1 : logheadNat 45 a = a.toNat := logheadNat_of_nonneg_lt 45 a h0 (by simpa using hlt)
  refine ⟨by rw [h1]; exact Int.toNat_of_nonneg h0, ?_⟩
  rw [BitVec.toNat_append]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  exact (logheadNat_extractLsb_lo 64 45 (by omega) a).symm

theorem div_payload_arith (a b : Int) (ha : a.natAbs < 2 ^ 63) (hb0 : 0 < b) (hb1 : b < 2 ^ 63) :
    let bvA := BitVec.ofInt 64 a
    let bvB := BitVec.ofInt 64 b
    let negBit : Nat := if a < 0 then 1 else 0
    let dbzBit : Nat := if logheadNat 64 b == 0 then 1 else 0
    bvA.getLsbD 63 = decide (a < 0) ∧
    (if bvA.getLsbD 63 then -bvA else bvA).toNat = logheadNat 64 (Int.ofNat a.natAbs) ∧
    bvB.toNat = logheadNat 64 b ∧
    (bvB == 0#64) = false ∧
    dbzBit = 0 ∧
    (if negBit == 1 then -Int.ofNat (logheadNat 64 (Int.ofNat a.natAbs))
     else Int.ofNat (logheadNat 64 (Int.ofNat a.natAbs))) = a ∧
    Int.ofNat (logheadNat 64 b) = b := by
  intro bvA bvB negBit dbzBit
  have hfa : fitsSigned 64 a := fitsSigned_of_natAbs_le (by simpa using ha)
  have htoIntA : bvA.toInt = a := bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) a hfa
  have hmsb : bvA.getLsbD 63 = decide (a < 0) := by
    rw [bitVec_getLsbD_63_eq_decide_lt_zero, htoIntA]
  have habsHead : logheadNat 64 (Int.ofNat a.natAbs) = a.natAbs :=
    logheadNat_of_nonneg_lt 64 (Int.ofNat a.natAbs) (Int.natCast_nonneg _) (by simp only [Int.ofNat_eq_natCast]; omega)
  have hbHead : logheadNat 64 b = b.toNat :=
    logheadNat_of_nonneg_lt 64 b (by omega) (by simp only [Int.ofNat_eq_natCast]; omega)
  have habsBv : (if bvA.getLsbD 63 then -bvA else bvA).toNat = a.natAbs := by
    rw [hmsb]
    by_cases hneg : a < 0
    · simp only [hneg, decide_true, ↓reduceIte]
      have hnegEq : -bvA = BitVec.ofInt 64 (-a) := by
        apply BitVec.eq_of_toInt_eq
        have hfna : fitsSigned 64 (-a) := fitsSigned_of_natAbs_le (by rw [Int.natAbs_neg]; exact ha)
        rw [BitVec.toInt_neg, htoIntA, bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) (-a) hfna]
        rw [Int.bmod_def]
        have h63 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
        have haLt : a.natAbs < 9223372036854775808 := by omega
        have hmod' : -a % (18446744073709551616 : Int) = -a := Int.emod_eq_of_lt (by omega) (by omega)
        rw [show ((2 ^ 64 : Nat) : Int) = 18446744073709551616 from by decide, hmod']
        split <;> omega
      rw [hnegEq, ← logheadNat_eq_bv_toNat, logheadNat_of_nonneg_lt 64 (-a) (by omega) (by simp only [Int.ofNat_eq_natCast]; omega)]
      omega
    · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [← logheadNat_eq_bv_toNat, logheadNat_of_nonneg_lt 64 a (by omega) (by simp only [Int.ofNat_eq_natCast]; omega)]
      omega
  have hbvB : bvB.toNat = logheadNat 64 b := (logheadNat_eq_bv_toNat 64 b).symm
  have hbnz : (bvB == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h0
    have := congrArg BitVec.toNat h0
    rw [hbvB, hbHead] at this; simp at this; omega
  have hdbz0 : dbzBit = 0 := by
    dsimp only [dbzBit]; rw [hbHead]
    have : (b.toNat == 0) = false := beq_false_of_ne (by omega)
    rw [this]; rfl
  refine ⟨hmsb, by rw [habsHead]; exact habsBv, hbvB, hbnz, hdbz0, ?_, ?_⟩
  · dsimp only [negBit]; rw [habsHead]
    by_cases hneg : a < 0 <;> simp [hneg] <;> omega
  · rw [hbHead]; exact Int.toNat_of_nonneg (by omega)

/-- Every fast PC's `dpSimpleSpec` equals `fastExpectedWord tx.op a b c d`! -/
theorem dpSimpleSpec_toNat_eq_fastExpected (pc : BitVec 8) (hfast : CoreDatapathSimple.isFastPc pc = true)
    (ii : BitVec 9) (wq : BitVec 10) (expEndpt : Bool) (expRom : BitVec 31) (win : BitVec 10)
    (tx : Transaction) (written : Addr → Bool)
    (hop : tx.op = (pcInstr pc.toNat).op)
    (hStepOk : CoreStepOk pc.toNat written tx)
    (a0 a1 : BitVec 64)
    (ha0 : a0 = BitVec.ofInt 64 (argVal 0 tx.args))
    (ha1 : opArity tx.op ≥ 2 → a1 = BitVec.ofInt 64 (argVal 1 tx.args))
    (hemb : pc = 1#8 → wq.toInt = argVal 2 tx.args)
    (hlut : isLutPc pc = true → (if expEndpt then 121 else expRom.toNat) = (argVal 1 tx.args).toNat ∧
            1 ≤ argVal 1 tx.args ∧ argVal 1 tx.args ≤ 1073741824)
    (hss77 : pc = 77#8 → argVal 2 tx.args = 1073741824)
    (hwin102 : pc = 102#8 → argVal 2 tx.args = Int.ofNat ii.toNat ∧ win.toInt = argVal 3 tx.args) :
    (dpSimpleSpec pc a0 a1 wq expEndpt expRom ii win).toNat =
      fastExpectedWord tx.op (argVal 0 tx.args) (argVal 1 tx.args) (argVal 2 tx.args) (argVal 3 tx.args) := by
  have hpcLt : pc.toNat < 104 := by
    unfold CoreDatapathSimple.isFastPc at hfast
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
    exact hfast.1.1.1
  have hbv : BitVec.ofNat 8 pc.toNat = pc := BitVec.eq_of_toNat_eq (by simp)
  have hOpMatch :
      (pc == 1#8) = (tx.op == .embed) ∧
      (pc == 48#8 || pc == 76#8) = (tx.op == .lut) ∧
      (pc == 49#8 || pc == 57#8 || pc == 80#8 || pc == 88#8) = (tx.op == .add) ∧
      (pc == 47#8) = (tx.op == .sub) ∧
      (pc == 75#8) = (tx.op == .abs) ∧
      (pc == 9#8 || pc == 13#8 || pc == 17#8 || pc == 21#8 || pc == 28#8 || pc == 29#8 ||
       pc == 36#8 || pc == 37#8 || pc == 56#8 || pc == 58#8 || pc == 66#8 || pc == 70#8 ||
       pc == 74#8 || pc == 83#8 || pc == 87#8 || pc == 89#8 || pc == 97#8) = (tx.op == .sat) ∧
      (pc == 46#8 || pc == 103#8) = (tx.op == .max) ∧
      (pc == 77#8) = (tx.op == .signSelect) ∧
      (pc == 102#8) = (tx.op == .winner) ∧
      (tx.op = .embed ∨ tx.op = .lut ∨ tx.op = .add ∨ tx.op = .sub ∨ tx.op = .abs ∨
       tx.op = .sat ∨ tx.op = .max ∨ tx.op = .signSelect ∨ tx.op = .winner ∨ tx.op = .copy) := by
    have hall : ∀ p : Fin 104,
        let pc := BitVec.ofNat 8 p.val
        CoreDatapathSimple.isFastPc pc = true →
        let op := (pcInstr p.val).op
        ((pc == 1#8) == (op == .embed)) &&
        ((pc == 48#8 || pc == 76#8) == (op == .lut)) &&
        ((pc == 49#8 || pc == 57#8 || pc == 80#8 || pc == 88#8) == (op == .add)) &&
        ((pc == 47#8) == (op == .sub)) &&
        ((pc == 75#8) == (op == .abs)) &&
        ((pc == 9#8 || pc == 13#8 || pc == 17#8 || pc == 21#8 || pc == 28#8 || pc == 29#8 ||
          pc == 36#8 || pc == 37#8 || pc == 56#8 || pc == 58#8 || pc == 66#8 || pc == 70#8 ||
          pc == 74#8 || pc == 83#8 || pc == 87#8 || pc == 89#8 || pc == 97#8) == (op == .sat)) &&
        ((pc == 46#8 || pc == 103#8) == (op == .max)) &&
        ((pc == 77#8) == (op == .signSelect)) &&
        ((pc == 102#8) == (op == .winner)) &&
        (op == .embed || op == .lut || op == .add || op == .sub || op == .abs ||
         op == .sat || op == .max || op == .signSelect || op == .winner || op == .copy) = true := by
      native_decide
    have h1 := hall ⟨pc.toNat, hpcLt⟩ (by simpa [hbv] using hfast)
    simp only [hbv, ← hop, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩, m7⟩, m8⟩, m9⟩, m10⟩
    refine ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, ?_⟩
    cases ho' : tx.op <;> simp [ho'] at m10 ⊢
  rcases hOpMatch with ⟨mEmb, mLut, mAdd, mSub, mAbs, mSat, mMax, mSS, mWin, hOps⟩
  rcases hStepOk with ⟨_, _, hOpOk⟩
  have hdpEq : dpSimpleSpec pc a0 a1 wq expEndpt expRom ii win =
      if tx.op == .embed then wq.signExtend 64
      else if tx.op == .lut then (if expEndpt then 121#31 else expRom).zeroExtend 64
      else if tx.op == .add then a0 + a1
      else if tx.op == .sub then a0 - a1
      else if tx.op == .abs then (if a0.getLsbD 63 then -a0 else a0)
      else if tx.op == .sat then
        (if BitVec.slt a0 (BitVec.ofInt 64 (-32768)) then BitVec.ofInt 64 (-32768)
         else if BitVec.slt 32767#64 a0 then 32767#64 else a0)
      else if tx.op == .max then (if BitVec.slt a1 a0 then a0 else a1)
      else if tx.op == .signSelect then (if a0.getLsbD 63 then a1 else 1073741824#64)
      else if tx.op == .winner then (if BitVec.slt a1 a0 then ii.zeroExtend 64 else win.signExtend 64)
      else a0 := by
    unfold dpSimpleSpec
    rw [mEmb, mLut, mAdd, mSub, mAbs, mSat, mMax, mSS, mWin]
  rw [hdpEq]
  rcases hOps with ho | ho | ho | ho | ho | ho | ho | ho | ho | ho <;> rw [ho] at hOpOk ⊢
  · -- `.embed`
    have hpc1 : pc = 1#8 := beq_iff_eq.mp (by rw [mEmb, ho]; rfl)
    have hsext : wq.signExtend 64 = BitVec.ofInt 64 (argVal 2 tx.args) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend, show min 64 10 = 10 by decide, bitVec_toInt_bmod_self _ (by omega), hemb hpc1]
      have hf64 : fitsSigned 64 (argVal 2 tx.args) := by
        have h1 : fitsSigned 10 wq.toInt := by
          unfold fitsSigned; have := BitVec.le_toInt wq; have := BitVec.toInt_lt (x := wq); omega
        rw [hemb hpc1] at h1
        exact fitsSigned_mono (by omega) (by omega) h1
      exact (bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) _ hf64).symm
    simp only [beq_self_eq_true, ↓reduceIte, fastExpectedWord, hsext, logheadNat_eq_bv_toNat]
  · -- `.lut`
    have hlutPc : isLutPc pc = true := by
      have h1 : (pc == 48#8 || pc == 76#8) = true := by rw [mLut, ho]; rfl
      exact h1
    rcases hlut hlutPc with ⟨hvEq, hb1, hb2⟩
    simp only [show (Op.lut == Op.embed) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, fastExpectedWord]
    rw [logheadNat_of_nonneg_lt 64 _ (by omega) (by simp only [Int.ofNat_eq_natCast]; omega), ← hvEq]
    cases expEndpt
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zeroExtend, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans expRom.isLt (by decide))
    · simp [BitVec.zeroExtend]
  · -- `.add`
    simp only [show (Op.add == Op.embed) = false from rfl, show (Op.add == Op.lut) = false from rfl,
               beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, fastExpectedWord, tpValue,
               List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, logheadNat_eq_bv_toNat]
    rw [ha0, ha1 (by rw [ho]; decide), ← BitVec.ofInt_add]
  · -- `.sub`
    simp only [show (Op.sub == Op.embed) = false from rfl, show (Op.sub == Op.lut) = false from rfl,
               show (Op.sub == Op.add) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
               fastExpectedWord, tpValue, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
               Option.getD, logheadNat_eq_bv_toNat]
    rw [ha0, ha1 (by rw [ho]; decide), ← bitVec_ofInt_sub]
  · -- `.abs`
    have hdiv := div_payload_arith (argVal 0 tx.args) 1 hOpOk.2 (by omega) (by omega)
    simp only [show (Op.abs == Op.embed) = false from rfl, show (Op.abs == Op.lut) = false from rfl,
               show (Op.abs == Op.add) = false from rfl, show (Op.abs == Op.sub) = false from rfl,
               beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, fastExpectedWord, tpValue,
               List.getD, List.getElem?_cons_zero, Option.getD]
    rw [ha0, hdiv.2.1]
  · -- `.sat`
    have ha0Int : a0.toInt = argVal 0 tx.args := by
      rw [ha0]; exact bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) _ hOpOk
    have hlt1 : BitVec.slt a0 (BitVec.ofInt 64 (-32768)) = decide (argVal 0 tx.args < -32768) := by
      rw [BitVec.slt_eq_decide, ha0Int]; rfl
    have hlt2 : BitVec.slt 32767#64 a0 = decide (32767 < argVal 0 tx.args) := by
      rw [BitVec.slt_eq_decide, ha0Int]; rfl
    simp only [show (Op.sat == Op.embed) = false from rfl, show (Op.sat == Op.lut) = false from rfl,
               show (Op.sat == Op.add) = false from rfl, show (Op.sat == Op.sub) = false from rfl,
               show (Op.sat == Op.abs) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
               hlt1, hlt2, fastExpectedWord, tpValue, List.getD, List.getElem?_cons_zero, Option.getD,
               logheadNat_eq_bv_toNat]
    by_cases h1 : argVal 0 tx.args < -32768
    · simp only [h1, decide_true, ↓reduceIte]; congr 2; omega
    · by_cases h2 : 32767 < argVal 0 tx.args
      · simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
        have : max (-32768) (min 32767 (argVal 0 tx.args)) = 32767 := by omega
        rw [this]; rfl
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, ha0]
        congr 2; omega
  · -- `.max`
    have ha0Int : a0.toInt = argVal 0 tx.args := by
      rw [ha0]; exact bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) _ hOpOk.1
    have ha1Int : a1.toInt = argVal 1 tx.args := by
      rw [ha1 (by rw [ho]; decide)]; exact bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) _ hOpOk.2
    have hlt : BitVec.slt a1 a0 = decide (argVal 1 tx.args < argVal 0 tx.args) := by
      rw [BitVec.slt_eq_decide, ha0Int, ha1Int]
    simp only [show (Op.max == Op.embed) = false from rfl, show (Op.max == Op.lut) = false from rfl,
               show (Op.max == Op.add) = false from rfl, show (Op.max == Op.sub) = false from rfl,
               show (Op.max == Op.abs) = false from rfl, show (Op.max == Op.sat) = false from rfl,
               beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hlt, fastExpectedWord, tpValue,
               List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, logheadNat_eq_bv_toNat]
    by_cases h : argVal 1 tx.args < argVal 0 tx.args
    · simp only [h, decide_true, ↓reduceIte, ha0]; congr 2; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ha1 (by rw [ho]; decide)]; congr 2; omega
  · -- `.signSelect`
    have hpc77 : pc = 77#8 := beq_iff_eq.mp (by rw [mSS, ho]; rfl)
    have ha0Int : a0.toInt = argVal 0 tx.args := by
      rw [ha0]; exact bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) _ hOpOk.1
    have hmsb : a0.getLsbD 63 = decide (argVal 0 tx.args < 0) := by
      rw [bitVec_getLsbD_63_eq_decide_lt_zero, ha0Int]
    simp only [show (Op.signSelect == Op.embed) = false from rfl, show (Op.signSelect == Op.lut) = false from rfl,
               show (Op.signSelect == Op.add) = false from rfl, show (Op.signSelect == Op.sub) = false from rfl,
               show (Op.signSelect == Op.abs) = false from rfl, show (Op.signSelect == Op.sat) = false from rfl,
               show (Op.signSelect == Op.max) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
               hmsb, fastExpectedWord, tpValue, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
               Option.getD, hss77 hpc77, logheadNat_eq_bv_toNat]
    by_cases h : argVal 0 tx.args < 0
    · simp [h, ha1 (by rw [ho]; decide)]
    · simp [h]
  · -- `.winner`
    have hpc102 : pc = 102#8 := beq_iff_eq.mp (by rw [mWin, ho]; rfl)
    have ha0Int : a0.toInt = argVal 0 tx.args := by
      rw [ha0]; exact bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) _ hOpOk.1
    have ha1Int : a1.toInt = argVal 1 tx.args := by
      rw [ha1 (by rw [ho]; decide)]; exact bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) _ hOpOk.2.1
    have hlt : BitVec.slt a1 a0 = decide (argVal 1 tx.args < argVal 0 tx.args) := by
      rw [BitVec.slt_eq_decide, ha0Int, ha1Int]
    rcases hwin102 hpc102 with ⟨hiiEq, hwinEq⟩
    have hwinSext : win.signExtend 64 = BitVec.ofInt 64 (argVal 3 tx.args) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend, show min 64 10 = 10 by decide, bitVec_toInt_bmod_self _ (by omega), hwinEq]
      have hf : fitsSigned 64 (argVal 3 tx.args) := fitsSigned_of_natAbs_le (by omega)
      exact (bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) _ hf).symm
    have hiiExt : ii.zeroExtend 64 = BitVec.ofInt 64 (argVal 2 tx.args) := by
      apply BitVec.eq_of_toNat_eq
      rw [hiiEq, ← logheadNat_eq_bv_toNat]
      have hhead : logheadNat 64 (Int.ofNat ii.toNat) = ii.toNat := by
        have h1 := logheadNat_of_nonneg_lt 64 (Int.ofNat ii.toNat) (Int.natCast_nonneg _)
          (by have := ii.isLt; simp only [Int.ofNat_eq_natCast]; omega)
        simpa using h1
      rw [hhead]
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans ii.isLt (by decide))
    simp only [show (Op.winner == Op.embed) = false from rfl, show (Op.winner == Op.lut) = false from rfl,
               show (Op.winner == Op.add) = false from rfl, show (Op.winner == Op.sub) = false from rfl,
               show (Op.winner == Op.abs) = false from rfl, show (Op.winner == Op.sat) = false from rfl,
               show (Op.winner == Op.max) = false from rfl, show (Op.winner == Op.signSelect) = false from rfl,
               beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hlt, fastExpectedWord, tpValue,
               List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, logheadNat_eq_bv_toNat]
    by_cases h : argVal 0 tx.args > argVal 1 tx.args
    · simp [h, hiiExt]
    · simp [h, hwinSext]
  · -- `.copy`
    simp only [show (Op.copy == Op.embed) = false from rfl, show (Op.copy == Op.lut) = false from rfl,
               show (Op.copy == Op.add) = false from rfl, show (Op.copy == Op.sub) = false from rfl,
               show (Op.copy == Op.abs) = false from rfl, show (Op.copy == Op.sat) = false from rfl,
               show (Op.copy == Op.max) = false from rfl, show (Op.copy == Op.signSelect) = false from rfl,
               show (Op.copy == Op.winner) = false from rfl, Bool.false_eq_true, ↓reduceIte,
               fastExpectedWord, tpValue, List.getD, List.getElem?_cons_zero, Option.getD, ha0,
               logheadNat_eq_bv_toNat]

/-! ## 3. Complete Issue-Payload Authentication (`authenticateIssuePayload_eq`) -/

theorem classRecognizesOp_pcIssueClass (pc : BitVec 8) (hpc : pc < 104#8) :
    classRecognizesOp (pcIssueClass pc) (pcInstr pc.toNat).op = true := by
  have hall : ∀ p : Fin 104,
      classRecognizesOp (pcIssueClass (BitVec.ofNat 8 p.val)) (pcInstr p.val).op = true := by
    native_decide
  have hbv : BitVec.ofNat 8 pc.toNat = pc := BitVec.eq_of_toNat_eq (by simp)
  simpa [hbv] using hall ⟨pc.toNat, hpc⟩

private theorem list_getD_eq_argVal (args : List (Option Addr × Int)) (k : Nat) :
    (args.getD k (none, 0)).2 = argVal k args := by
  induction k generalizing args with
  | zero => cases args <;> rfl
  | succ k ih =>
    cases args with
    | nil => rfl
    | cons _ xs => simpa [List.getD, argVal] using ih xs

private theorem checkTerminalAliases_cons (p : String × Bool) (ps : List (String × Bool))
    (pre post : Array Bit4) :
    checkTerminalAliases (p :: ps) pre post =
      ((match issuedConnectedWord p.1 (if p.2 then post else pre),
              issuedPinWord p.1 (if p.2 then post else pre) with
        | some w, some f => w == f
        | _, _ => false) && checkTerminalAliases ps pre post) := rfl

private theorem alias_pair_eq (name : String) (snap : Array Bit4) (v : Nat)
    (h1 : issuedConnectedWord name snap = some v)
    (h2 : issuedPinWord name snap = some v) :
    (match issuedConnectedWord name snap, issuedPinWord name snap with
     | some w, some f => w == f
     | _, _ => false) = true := by
  rw [h1, h2]; exact beq_self_eq_true v

private theorem pin_mult89052A_connected (W : Array Bit4) (bv : BitVec 26)
    (hw : wireBitsEq W dpMulALoWires bv) :
    issuedConnectedWord "mult_89052_0_s/A" W = some bv.toNat := by
  have hchk : (match findContact physicalIssuePins "mult_89052_0_s/A" with
    | some bits =>
      bits.size == 27 &&
      (List.range 26).all (fun k => bits.getD k (.const false) == .wire (dpMulALoWires.getD k 0)) &&
      bits.getD 26 (.const true) == .const false
    | none => false) = true := by native_decide
  cases hf : findContact physicalIssuePins "mult_89052_0_s/A" with
  | none => rw [hf] at hchk; cases hchk
  | some bits =>
    rw [hf] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
    rcases hchk with ⟨⟨hsz, hall⟩, h26⟩
    rw [issuedConnectedWord_eq_eval "mult_89052_0_s/A" hf]
    apply evalProbeWord_append_zero W dpMulALoWires bits bv (.const false) hsz
    · intro k hk; have h1 := hall k (List.mem_range.mpr hk); simpa [Array.getD, show k < bits.size by omega] using h1
    · simpa [Array.getD, show 26 < bits.size by omega] using h26
    · rfl
    · exact hw

private theorem pin_mult89052A_formal (W : Array Bit4) (bv : BitVec 26)
    (h1241 : W.getD 1241 .x = .zero)
    (hw : wireBitsEq W dpMulALoWires bv) :
    issuedPinWord "mult_89052_0_s/A" W = some bv.toNat := by
  have hchk : (match findContact physicalIssuePins "formal/mult_89052_0_s/A" with
    | some bits =>
      bits.size == 27 &&
      (List.range 26).all (fun k => bits.getD k (.const false) == .wire (dpMulALoWires.getD k 0)) &&
      bits.getD 26 (.const true) == .wire 1241
    | none => false) = true := by native_decide
  cases hf : findContact physicalIssuePins "formal/mult_89052_0_s/A" with
  | none => rw [hf] at hchk; cases hchk
  | some bits =>
    rw [hf] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
    rcases hchk with ⟨⟨hsz, hall⟩, h26⟩
    rw [issuedPinWord_eq_eval "mult_89052_0_s/A" hf]
    apply evalProbeWord_append_zero W dpMulALoWires bits bv (.wire 1241) hsz
    · intro k hk; have h1 := hall k (List.mem_range.mpr hk); simpa [Array.getD, show k < bits.size by omega] using h1
    · simpa [Array.getD, show 26 < bits.size by omega] using h26
    · exact h1241
    · exact hw

private theorem slowPinFieldGood_of_vals (base : String) (width expected : Nat) (pre post : Array Bit4)
    (hDC : issuedConnectedWord (base ++ "/D") pre = some expected)
    (hDF : issuedPinWord (base ++ "/D") pre = some expected)
    (hQC : issuedConnectedWord (base ++ "/Q") post = some expected)
    (hQF : issuedPinWord (base ++ "/Q") post = some expected)
    (hCEC : issuedConnectedWord (base ++ "/CE") pre = some ((1 <<< width) - 1))
    (hCEF : issuedPinWord (base ++ "/CE") pre = some ((1 <<< width) - 1))
    (hCLC : issuedConnectedWord (base ++ "/CLEAR") pre = some 0)
    (hCLF : issuedPinWord (base ++ "/CLEAR") pre = some 0) :
    slowPinFieldGood base width expected pre post = true := by
  unfold slowPinFieldGood
  simp only [checkTerminalAliases, List.all_cons, List.all_nil, Bool.and_true, ↓reduceIte,
             Bool.false_eq_true, hDC, hDF, hQC, hQF, hCEC, hCEF, hCLC, hCLF, beq_self_eq_true]

/-- **Full Issue-Payload Authentication Theorem (ALL 5 classes, ALL 104 PCs)**,
    abstracted over wire snapshots `(preW, postW)`. -/
theorem authenticateIssuePayload_eq (preW postW : Array Bit4)
    (pc : BitVec 8) (hpcLt : pc < 104#8)
    (tx : Transaction) (written : Addr → Bool)
    (hop : tx.op = (pcInstr pc.toNat).op)
    (hStepOk : CoreStepOk pc.toNat written tx)
    (a0Bv a1Bv : BitVec 64)
    (ha0Val : a0Bv = BitVec.ofInt 64 (argVal 0 tx.args))
    (ha1Val : opArity tx.op ≥ 2 → a1Bv = BitVec.ofInt 64 (argVal 1 tx.args))
    (ha0W : wireBitsEq preW dpArg0Wires a0Bv)
    (ha1W : wireBitsEq preW dpArg1Wires a1Bv)
    -- `.fast`
    (hFast : pcIssueClass pc = .fast →
      ∃ simpBv : BitVec 64,
        simpBv.toNat = fastExpectedWord tx.op (argVal 0 tx.args) (argVal 1 tx.args) (argVal 2 tx.args) (argVal 3 tx.args) ∧
        wireBitsEq preW simpleDWires simpBv ∧
        wireBitsEq postW simpleQWiresObs simpBv ∧
        (tx.op = .embed → fitsSigned 64 (argVal 2 tx.args)) ∧
        (tx.op = .lut → 1 ≤ argVal 1 tx.args ∧ argVal 1 tx.args ≤ 1073741824))
    -- `.general`
    (hGen : pcIssueClass pc = .general →
      let isMul := tx.op == .mul
      let startBv : BitVec 64 := if isMul then 0#64 else a0Bv
      let genA := if isMul then argVal 0 tx.args else argVal 1 tx.args
      let genB := if isMul then argVal 1 tx.args else argVal 2 tx.args
      preW.getD 5399 .x = Bit4.ofBool (tx.op != .msub) ∧
      preW.getD 2530 .x = Bit4.ofBool (tx.op == .msub) ∧
      preW.getD 766 .x = .one ∧
      preW.getD 5181 .x = Bit4.ofBool isMul ∧
      preW.getD 1241 .x = .zero ∧
      wireBitsEq postW mulAccQWires startBv ∧
      wireBitsEq preW dpMulALoWires ((BitVec.ofInt 47 genA).extractLsb' 0 26) ∧
      wireBitsEq preW dpMulAHiWires ((BitVec.ofInt 47 genA).extractLsb' 26 21) ∧
      wireBitsEq preW dpMulBWires (BitVec.ofInt 33 genB))
    -- `.trained`
    (hTr : pcIssueClass pc = .trained →
      preW.getD 5399 .x = .one ∧
      preW.getD 2530 .x = .zero ∧
      preW.getD 766 .x = .one ∧
      preW.getD 5181 .x = .zero ∧
      wireBitsEq postW mulAccQWires a0Bv ∧
      wireBitsEq preW dpW10BWires (BitVec.ofInt 16 (argVal 2 tx.args)))
    -- `.root`
    (hRt : pcIssueClass pc = .root →
      preW.getD 7879 .x = .one ∧
      preW.getD 7906 .x = .one ∧
      preW.getD 278 .x = .zero ∧
      wireBitsEq preW dpRootRadDWires (0#1 ++ a0Bv.extractLsb' 0 45) ∧
      wireBitsEq postW rootRadQWiresObs (0#1 ++ a0Bv.extractLsb' 0 45))
    -- `.divider`
    (hDv : pcIssueClass pc = .divider →
      preW.getD 7334 .x = .one ∧
      preW.getD 6431 .x = .one ∧
      preW.getD 7387 .x = .one ∧
      preW.getD 278 .x = .zero ∧
      preW.getD 7336 .x = Bit4.ofBool (a0Bv.getLsbD 63) ∧
      postW.getD 6347 .x = Bit4.ofBool (a0Bv.getLsbD 63) ∧
      preW.getD 6597 .x = Bit4.ofBool (a1Bv == 0#64) ∧
      postW.getD 7119 .x = Bit4.ofBool (a1Bv == 0#64) ∧
      wireBitsEq preW dpDivDividendDWires (if a0Bv.getLsbD 63 then -a0Bv else a0Bv) ∧
      wireBitsEq postW divDividQWiresObs (if a0Bv.getLsbD 63 then -a0Bv else a0Bv) ∧
      wireBitsEq preW dpDivDivisorDWires a1Bv ∧
      wireBitsEq postW divDivisQWiresObs a1Bv) :
    authenticateIssuePayload (pcIssueClass pc) tx.op tx.args preW postW = true := by
  -- 1. Common `abOk` proof
  have hA0C : issuedConnectedWord "native-arg0" preW = some a0Bv.toNat :=
    eval_issuedConnected_of_wires "native-arg0" dpArg0Wires (by native_decide) rfl preW a0Bv ha0W
  have hA0F : issuedPinWord "native-arg0" preW = some a0Bv.toNat :=
    eval_issuedPin_of_wires "native-arg0" dpArg0Wires (by native_decide) rfl preW a0Bv ha0W
  have hSA0F : issuedPinWord "sub-native-arg0" preW = some a0Bv.toNat :=
    eval_issuedPin_of_wires "sub-native-arg0" dpArg0Wires (by native_decide) rfl preW a0Bv ha0W
  have hA1C : issuedConnectedWord "native-arg1" preW = some a1Bv.toNat :=
    eval_issuedConnected_of_wires "native-arg1" dpArg1Wires (by native_decide) rfl preW a1Bv ha1W
  have hA1F : issuedPinWord "native-arg1" preW = some a1Bv.toNat :=
    eval_issuedPin_of_wires "native-arg1" dpArg1Wires (by native_decide) rfl preW a1Bv ha1W
  have hSA1F : issuedPinWord "sub-native-arg1" preW = some a1Bv.toNat :=
    eval_issuedPin_of_wires "sub-native-arg1" dpArg1Wires (by native_decide) rfl preW a1Bv ha1W
  have ha0Head : a0Bv.toNat = logheadNat 64 (argVal 0 tx.args) := by
    rw [ha0Val, logheadNat_eq_bv_toNat]
  have habOk :
      (issuedPinWord "native-arg0" preW == some (logheadNat 64 (argVal 0 tx.args)) &&
       (decide (opArity tx.op < 2) || issuedPinWord "native-arg1" preW == some (logheadNat 64 (argVal 1 tx.args))) &&
       checkTerminalAliases [("native-arg0", false), ("native-arg1", false)] preW postW &&
       (issuedPinWord "native-arg0" preW == issuedPinWord "sub-native-arg0" preW) &&
       (issuedPinWord "native-arg1" preW == issuedPinWord "sub-native-arg1" preW)) = true := by
    have hAli : checkTerminalAliases [("native-arg0", false), ("native-arg1", false)] preW postW = true := by
      simp only [checkTerminalAliases, List.all_cons, List.all_nil, Bool.false_eq_true, ↓reduceIte,
                 hA0C, hA0F, hA1C, hA1F, beq_self_eq_true, Bool.and_true]
    have hB : (decide (opArity tx.op < 2) || issuedPinWord "native-arg1" preW == some (logheadNat 64 (argVal 1 tx.args))) = true := by
      by_cases hlt : opArity tx.op < 2
      · simp [hlt]
      · have hge : opArity tx.op ≥ 2 := by omega
        rw [hA1F, ha1Val hge, logheadNat_eq_bv_toNat]; simp
    rw [hAli, hB, hA0F, hSA0F, hA1F, hSA1F, ha0Head]
    simp
  unfold authenticateIssuePayload
  simp only [list_getD_eq_argVal, habOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases hStepOk with ⟨_, _, hOpOk⟩
  -- 2. Dispatch by `pcIssueClass pc`
  cases hcls : pcIssueClass pc with
  | unobserved s =>
    have hrec := classRecognizesOp_pcIssueClass pc hpcLt
    rw [hcls] at hrec; cases hrec
  | fast =>
    rcases hFast hcls with ⟨simpBv, hSimpNat, hSimpDW, hSimpQW, hEmbFits, hLutBnd⟩
    have hSDC : issuedConnectedWord "simple-D" preW = some simpBv.toNat :=
      eval_issuedConnected_of_wires "simple-D" simpleDWires (by native_decide) rfl preW simpBv hSimpDW
    have hSDF : issuedPinWord "simple-D" preW = some simpBv.toNat :=
      eval_issuedPin_of_wires "simple-D" simpleDWires (by native_decide) rfl preW simpBv hSimpDW
    have hSQC : issuedConnectedWord "simple-Q" postW = some simpBv.toNat :=
      eval_issuedConnected_of_wires "simple-Q" simpleQWiresObs (by native_decide) rfl postW simpBv hSimpQW
    have hSQF : issuedPinWord "simple-Q" postW = some simpBv.toNat :=
      eval_issuedPin_of_wires "simple-Q" simpleQWiresObs (by native_decide) rfl postW simpBv hSimpQW
    have hAli : checkTerminalAliases fastTerminalFields preW postW = true := by
      unfold fastTerminalFields
      simp only [checkTerminalAliases, List.all_cons, List.all_nil, Bool.false_eq_true, ↓reduceIte,
                 hSDC, hSDF, hSQC, hSQF, beq_self_eq_true, Bool.and_true]
    dsimp only
    rw [hAli, hSDF, hSQF, hSimpNat]
    simp only [beq_self_eq_true, Bool.true_and, Bool.and_true]
    cases hop' : tx.op with
    | embed =>
      dsimp only [fastExpectedWord]
      have hf := hEmbFits hop'
      rw [logextInt_logheadNat_of_fitsSigned 64 (by omega) _ hf]
      exact beq_self_eq_true _
    | lut =>
      dsimp only [fastExpectedWord]
      rcases hLutBnd hop' with ⟨hb1, hb2⟩
      rw [logheadNat_of_nonneg_lt 64 _ (by omega) (by simp only [Int.ofNat_eq_natCast]; omega)]
      exact beq_self_eq_true _
    | _ => rfl
  | general =>
    rcases hGen hcls with ⟨h5399, h2530, h766, h5181, h1241, hAccQW, hALoW, hAHiW, hBW⟩
    have hrec := classRecognizesOp_pcIssueClass pc hpcLt
    rw [hcls, ← hop] at hrec
    have hopGen : tx.op = .mul ∨ tx.op = .mac ∨ tx.op = .msub := by
      revert hrec; cases tx.op <;> decide
    have hComb := combineSelectionGood_eq preW tx.op h5399 h2530
    have hAE_C : issuedConnectedWord "acc-enable" preW = some 1 := by
      have hf : findContact physicalIssuePins "acc-enable" = some #[.wire 766] := by native_decide
      rw [issuedConnectedWord_eq_eval "acc-enable" hf]; exact evalProbeWord_single_wire preW 766 true h766
    have hAE_F : issuedPinWord "acc-enable" preW = some 1 := by
      have hf : findContact physicalIssuePins "formal/acc-enable" = some #[.wire 766] := by native_decide
      rw [issuedPinWord_eq_eval "acc-enable" hf]; exact evalProbeWord_single_wire preW 766 true h766
    have hAR_C : issuedConnectedWord "acc-reset" preW = some (if tx.op == .mul then 1 else 0) := by
      have hf : findContact physicalIssuePins "acc-reset" = some #[.wire 5181] := by native_decide
      rw [issuedConnectedWord_eq_eval "acc-reset" hf]; exact evalProbeWord_single_wire preW 5181 (tx.op == .mul) h5181
    have hAR_F : issuedPinWord "acc-reset" preW = some (if tx.op == .mul then 1 else 0) := by
      have hf : findContact physicalIssuePins "formal/acc-reset" = some #[.wire 5181] := by native_decide
      rw [issuedPinWord_eq_eval "acc-reset" hf]; exact evalProbeWord_single_wire preW 5181 (tx.op == .mul) h5181
    have hAD_C : issuedConnectedWord "acc-D" preW = some a0Bv.toNat :=
      eval_issuedConnected_of_wires "acc-D" dpArg0Wires (by native_decide) rfl preW a0Bv ha0W
    have hAD_F : issuedPinWord "acc-D" preW = some a0Bv.toNat :=
      eval_issuedPin_of_wires "acc-D" dpArg0Wires (by native_decide) rfl preW a0Bv ha0W
    let startBv : BitVec 64 := if tx.op == .mul then 0#64 else a0Bv
    have hAQ_C : issuedConnectedWord "acc-Q" postW = some startBv.toNat :=
      eval_issuedConnected_of_wires "acc-Q" mulAccQWires (by native_decide) (by native_decide) postW startBv hAccQW
    have hAQ_F : issuedPinWord "acc-Q" postW = some startBv.toNat :=
      eval_issuedPin_of_wires "acc-Q" mulAccQWires (by native_decide) (by native_decide) postW startBv hAccQW
    let genA := if tx.op == .mul then argVal 0 tx.args else argVal 1 tx.args
    let genB := if tx.op == .mul then argVal 1 tx.args else argVal 2 tx.args
    have hA52_C := pin_mult89052A_connected preW ((BitVec.ofInt 47 genA).extractLsb' 0 26) hALoW
    have hA52_F := pin_mult89052A_formal preW ((BitVec.ofInt 47 genA).extractLsb' 0 26) h1241 hALoW
    have hA53_C : issuedConnectedWord "mult_89053_0_s/A" preW = some (((BitVec.ofInt 47 genA).extractLsb' 26 21).signExtend 27).toNat :=
      eval_issuedConnected_sext "mult_89053_0_s/A" dpMulAHiWires (by native_decide) (by omega) (by omega) preW _ hAHiW
    have hA53_F : issuedPinWord "mult_89053_0_s/A" preW = some (((BitVec.ofInt 47 genA).extractLsb' 26 21).signExtend 27).toNat :=
      eval_issuedConnected_sext "formal/mult_89053_0_s/A" dpMulAHiWires (by native_decide) (by omega) (by omega) preW _ hAHiW
    have hB52_C : issuedConnectedWord "mult_89052_0_s/B" preW = some ((BitVec.ofInt 33 genB).signExtend 36).toNat :=
      eval_issuedConnected_sext "mult_89052_0_s/B" dpMulBWires (by native_decide) (by omega) (by omega) preW _ hBW
    have hB52_F : issuedPinWord "mult_89052_0_s/B" preW = some ((BitVec.ofInt 33 genB).signExtend 36).toNat :=
      eval_issuedConnected_sext "formal/mult_89052_0_s/B" dpMulBWires (by native_decide) (by omega) (by omega) preW _ hBW
    have hB53_C : issuedConnectedWord "mult_89053_0_s/B" preW = some ((BitVec.ofInt 33 genB).signExtend 36).toNat :=
      eval_issuedConnected_sext "mult_89053_0_s/B" dpMulBWires (by native_decide) (by omega) (by omega) preW _ hBW
    have hB53_F : issuedPinWord "mult_89053_0_s/B" preW = some ((BitVec.ofInt 33 genB).signExtend 36).toNat :=
      eval_issuedConnected_sext "formal/mult_89053_0_s/B" dpMulBWires (by native_decide) (by omega) (by omega) preW _ hBW
    have hAli : checkTerminalAliases (multTerminalFields ++ generalTerminalFields) preW postW = true := by
      unfold multTerminalFields generalTerminalFields
      simp only [List.cons_append, List.nil_append, checkTerminalAliases, List.all_cons, List.all_nil,
                 Bool.false_eq_true, ↓reduceIte, hAE_C, hAE_F, hAR_C, hAR_F, hAD_C, hAD_F, hAQ_C, hAQ_F,
                 hA52_C, hA52_F, hA53_C, hA53_F, hB52_C, hB52_F, hB53_C, hB53_F, beq_self_eq_true, Bool.and_true]
    have hFitsAB : fitsSigned 47 genA ∧ fitsSigned 33 genB ∧ ((tx.op == .mul) = false → fitsSigned 64 (argVal 0 tx.args)) := by
      dsimp only [genA, genB]
      rcases hopGen with ho | ho | ho <;> rw [ho] at hOpOk ⊢
      · exact ⟨hOpOk.1, hOpOk.2.1, fun h => by cases h⟩
      · exact ⟨hOpOk.2.1, hOpOk.2.2.1, fun _ => hOpOk.1⟩
      · exact ⟨hOpOk.2.1, hOpOk.2.2.1, fun _ => hOpOk.1⟩
    have hSplit := mul47_split_arith genA hFitsAB.1
    have hBAr := signExtend_payload_arith 33 36 (by omega) (by omega) genB hFitsAB.2.1
    have hStartNat : startBv.toNat = if tx.op == .mul then 0 else logheadNat 64 (argVal 0 tx.args) := by
      dsimp only [startBv]; cases (tx.op == .mul)
      · exact ha0Head
      · rfl
    dsimp only
    rw [hComb, hAli, hAE_F, hAR_F, hAD_F, hAQ_F, hA52_F, hA53_F, hB52_F, hB53_F,
        hStartNat, ha0Head]
    change (true && true && (some 1 == some 1) &&
      (some (if tx.op == .mul then 1 else 0) == some (if tx.op == .mul then 1 else 0)) &&
      ((tx.op == .mul) || (some (logheadNat 64 (argVal 0 tx.args)) == some (if (tx.op == .mul) = true then 0 else logheadNat 64 (argVal 0 tx.args)))) &&
      (some (if tx.op == .mul then 0 else logheadNat 64 (argVal 0 tx.args)) == some (if tx.op == .mul then 0 else logheadNat 64 (argVal 0 tx.args))) &&
      (some ((BitVec.ofInt 47 genA).extractLsb' 0 26).toNat == some (logheadNat 26 genA)) &&
      (some (((BitVec.ofInt 47 genA).extractLsb' 26 21).signExtend 27).toNat == some (logheadNat 27 (logextInt 21 (logheadNat 21 (logtailInt 26 genA))))) &&
      (some ((BitVec.ofInt 33 genB).signExtend 36).toNat == some (logheadNat 36 (logextInt 33 (logheadNat 33 genB)))) &&
      (some ((BitVec.ofInt 33 genB).signExtend 36).toNat == some (logheadNat 36 (logextInt 33 (logheadNat 33 genB)))) &&
      (if (tx.op == .mul) = true then
        logextInt 47 (logheadNat 26 genA + (1 <<< 26) * logheadNat 21 (logtailInt 26 genA)) == genA &&
        logextInt 33 (logheadNat 33 genB) == genB
       else
        logextInt 64 (if (tx.op == .mul) = true then 0 else logheadNat 64 (argVal 0 tx.args)) == argVal 0 tx.args &&
        logextInt 47 (logheadNat 26 genA + (1 <<< 26) * logheadNat 21 (logtailInt 26 genA)) == genA &&
        logextInt 33 (logheadNat 33 genB) == genB)) = true
    rw [hSplit.1, hSplit.2.2.1, hBAr.2.1]
    simp only [beq_self_eq_true, Bool.true_and]
    cases hm : (tx.op == .mul)
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
      rw [logextInt_logheadNat_of_fitsSigned 64 (by omega) _ (hFitsAB.2.2 hm),
          ← hSplit.1, hSplit.2.2.2, hBAr.1]
      simp
    · simp only [Bool.true_or, ↓reduceIte, Bool.true_and]
      rw [← hSplit.1, hSplit.2.2.2, hBAr.1]
      simp
  | trained =>
    rcases hTr hcls with ⟨h5399, h2530, h766, h5181, hAccQW, hW10BW⟩
    have hrec := classRecognizesOp_pcIssueClass pc hpcLt
    rw [hcls, ← hop] at hrec
    have hopMac : tx.op = .mac := beq_iff_eq.mp hrec
    have hw10Pc : isW10Pc (BitVec.ofNat 8 pc.toNat) = true := by
      have hall : ∀ p : Fin 104, pcIssueClass (BitVec.ofNat 8 p.val) = .trained →
          isW10Pc (BitVec.ofNat 8 p.val) = true := by native_decide
      have hbv : BitVec.ofNat 8 pc.toNat = pc := BitVec.eq_of_toNat_eq (by simp)
      exact hall ⟨pc.toNat, hpcLt⟩ (by simpa [hbv] using hcls)
    rw [hopMac] at hOpOk
    rcases hOpOk with ⟨hf64a, _, _, _, hw10Fits⟩
    rcases hw10Fits hw10Pc with ⟨hf10b, hf16c⟩
    have hComb := combineSelectionGood_eq preW tx.op (by rw [hopMac]; exact h5399) (by rw [hopMac]; exact h2530)
    have hAE_C : issuedConnectedWord "acc-enable" preW = some 1 := by
      have hf : findContact physicalIssuePins "acc-enable" = some #[.wire 766] := by native_decide
      rw [issuedConnectedWord_eq_eval "acc-enable" hf]; exact evalProbeWord_single_wire preW 766 true h766
    have hAE_F : issuedPinWord "acc-enable" preW = some 1 := by
      have hf : findContact physicalIssuePins "formal/acc-enable" = some #[.wire 766] := by native_decide
      rw [issuedPinWord_eq_eval "acc-enable" hf]; exact evalProbeWord_single_wire preW 766 true h766
    have hAR_C : issuedConnectedWord "acc-reset" preW = some 0 := by
      have hf : findContact physicalIssuePins "acc-reset" = some #[.wire 5181] := by native_decide
      rw [issuedConnectedWord_eq_eval "acc-reset" hf]; exact evalProbeWord_single_wire preW 5181 false h5181
    have hAR_F : issuedPinWord "acc-reset" preW = some 0 := by
      have hf : findContact physicalIssuePins "formal/acc-reset" = some #[.wire 5181] := by native_decide
      rw [issuedPinWord_eq_eval "acc-reset" hf]; exact evalProbeWord_single_wire preW 5181 false h5181
    have hAD_C : issuedConnectedWord "acc-D" preW = some a0Bv.toNat :=
      eval_issuedConnected_of_wires "acc-D" dpArg0Wires (by native_decide) rfl preW a0Bv ha0W
    have hAD_F : issuedPinWord "acc-D" preW = some a0Bv.toNat :=
      eval_issuedPin_of_wires "acc-D" dpArg0Wires (by native_decide) rfl preW a0Bv ha0W
    have hAQ_C : issuedConnectedWord "acc-Q" postW = some a0Bv.toNat :=
      eval_issuedConnected_of_wires "acc-Q" mulAccQWires (by native_decide) (by native_decide) postW a0Bv hAccQW
    have hAQ_F : issuedPinWord "acc-Q" postW = some a0Bv.toNat :=
      eval_issuedPin_of_wires "acc-Q" mulAccQWires (by native_decide) (by native_decide) postW a0Bv hAccQW
    have ha1Lo10 : wireBitsEq preW dpArg1Wires (BitVec.ofInt 10 (argVal 1 tx.args)) := by
      intro k hk
      rw [ha1W k (by omega), ha1Val (by rw [hopMac]; decide)]
      congr 1
      have h1 := logheadNat_extractLsb_lo 64 10 (by omega) (argVal 1 tx.args)
      rw [logheadNat_eq_bv_toNat] at h1
      have hbvEq : (BitVec.ofInt 64 (argVal 1 tx.args)).extractLsb' 0 10 = BitVec.ofInt 10 (argVal 1 tx.args) :=
        BitVec.eq_of_toNat_eq h1.symm
      rw [← hbvEq, BitVec.getLsbD_extractLsb']; simp [hk]
    have hWA_C : issuedConnectedWord "w10/u_direct_signed/w10_product_0_s/A" preW =
        some ((BitVec.ofInt 10 (argVal 1 tx.args)).signExtend 27).toNat :=
      eval_issuedConnected_sext "w10/u_direct_signed/w10_product_0_s/A" dpArg1Wires (by native_decide) (by omega) (by omega) preW _ ha1Lo10
    have hWA_F : issuedPinWord "w10/u_direct_signed/w10_product_0_s/A" preW =
        some ((BitVec.ofInt 10 (argVal 1 tx.args)).signExtend 27).toNat :=
      eval_issuedConnected_sext "formal/w10/u_direct_signed/w10_product_0_s/A" dpArg1Wires (by native_decide) (by omega) (by omega) preW _ ha1Lo10
    have hWB_C : issuedConnectedWord "w10/u_direct_signed/w10_product_0_s/B" preW =
        some ((BitVec.ofInt 16 (argVal 2 tx.args)).signExtend 18).toNat :=
      eval_issuedConnected_sext "w10/u_direct_signed/w10_product_0_s/B" dpW10BWires (by native_decide) (by omega) (by omega) preW _ hW10BW
    have hWB_F : issuedPinWord "w10/u_direct_signed/w10_product_0_s/B" preW =
        some ((BitVec.ofInt 16 (argVal 2 tx.args)).signExtend 18).toNat :=
      eval_issuedConnected_sext "formal/w10/u_direct_signed/w10_product_0_s/B" dpW10BWires (by native_decide) (by omega) (by omega) preW _ hW10BW
    have hAli : checkTerminalAliases (multTerminalFields ++ trainedTerminalFields) preW postW = true := by
      unfold multTerminalFields trainedTerminalFields
      simp only [List.cons_append, List.nil_append, checkTerminalAliases, List.all_cons, List.all_nil,
                 Bool.false_eq_true, ↓reduceIte, hAE_C, hAE_F, hAR_C, hAR_F, hAD_C, hAD_F, hAQ_C, hAQ_F,
                 hWA_C, hWA_F, hWB_C, hWB_F, beq_self_eq_true, Bool.and_true]
    have hBAr := signExtend_payload_arith 10 27 (by omega) (by omega) (argVal 1 tx.args) hf10b
    have hCAr := signExtend_payload_arith 16 18 (by omega) (by omega) (argVal 2 tx.args) hf16c
    dsimp only
    rw [hComb, hAli, hAE_F, hAR_F, hAD_F, hAQ_F, hWA_F, hWB_F, ha0Head,
        hBAr.2.2, hCAr.2.2, hBAr.2.1, hCAr.2.1,
        logextInt_logheadNat_of_fitsSigned 64 (by omega) _ hf64a, hopMac]
    simp
  | root =>
    rcases hRt hcls with ⟨h7879, h7906, h278, hRadDW, hRadQW⟩
    have hrec := classRecognizesOp_pcIssueClass pc hpcLt
    rw [hcls, ← hop] at hrec
    have hopRt : tx.op = .isqrt := beq_iff_eq.mp hrec
    rw [hopRt] at hOpOk
    have hAr := root_payload_arith (argVal 0 tx.args) hOpOk.1 hOpOk.2
    have hNat : ((0#1 ++ a0Bv.extractLsb' 0 45) : BitVec 46).toNat = logheadNat 45 (argVal 0 tx.args) := by
      rw [ha0Val]; exact hAr.2
    have hDC : issuedConnectedWord "root/radicand_shift_q/D" preW = some (logheadNat 45 (argVal 0 tx.args)) := by
      rw [← hNat]; exact eval_issuedConnected_of_wires "root/radicand_shift_q/D" dpRootRadDWires (by native_decide) rfl preW _ hRadDW
    have hDF : issuedPinWord "root/radicand_shift_q/D" preW = some (logheadNat 45 (argVal 0 tx.args)) := by
      rw [← hNat]; exact eval_issuedPin_of_wires "root/radicand_shift_q/D" dpRootRadDWires (by native_decide) rfl preW _ hRadDW
    have hQC : issuedConnectedWord "root/radicand_shift_q/Q" postW = some (logheadNat 45 (argVal 0 tx.args)) := by
      rw [← hNat]; exact eval_issuedConnected_of_wires "root/radicand_shift_q/Q" rootRadQWiresObs (by native_decide) (by native_decide) postW _ hRadQW
    have hQF : issuedPinWord "root/radicand_shift_q/Q" postW = some (logheadNat 45 (argVal 0 tx.args)) := by
      rw [← hNat]; exact eval_issuedPin_of_wires "root/radicand_shift_q/Q" rootRadQWiresObs (by native_decide) (by native_decide) postW _ hRadQW
    have hCEC : issuedConnectedWord "root/radicand_shift_q/CE" preW = some ((1 <<< 46) - 1) :=
      eval_issuedConnected_all_one "root/radicand_shift_q/CE" 46 7879 7906 (by native_decide) preW h7879 h7906
    have hCEF : issuedPinWord "root/radicand_shift_q/CE" preW = some ((1 <<< 46) - 1) :=
      eval_issuedConnected_all_one "formal/root/radicand_shift_q/CE" 46 7879 7906 (by native_decide) preW h7879 h7906
    have hCLC : issuedConnectedWord "root/radicand_shift_q/CLEAR" preW = some 0 :=
      eval_issuedConnected_all_zero "root/radicand_shift_q/CLEAR" 46 278 278 (by native_decide) preW h278 h278
    have hCLF : issuedPinWord "root/radicand_shift_q/CLEAR" preW = some 0 :=
      eval_issuedConnected_all_zero "formal/root/radicand_shift_q/CLEAR" 46 278 278 (by native_decide) preW h278 h278
    have hSlow := slowPinFieldGood_of_vals "root/radicand_shift_q" 46 (logheadNat 45 (argVal 0 tx.args))
      preW postW hDC hDF hQC hQF hCEC hCEF hCLC hCLF
    simp only [hSlow, hAr.1, beq_self_eq_true, Bool.and_self]
  | divider =>
    rcases hDv hcls with ⟨h7334, h6431, h7387, h278, h7336, h6347, h6597, h7119, hDDW, hDQW, hSDW, hSQW⟩
    have hrec := classRecognizesOp_pcIssueClass pc hpcLt
    rw [hcls, ← hop] at hrec
    have hopDv : tx.op = .div := beq_iff_eq.mp hrec
    rw [hopDv] at hOpOk
    have ha1Eq : a1Bv = BitVec.ofInt 64 (argVal 1 tx.args) := ha1Val (by rw [hopDv]; decide)
    have hAr := div_payload_arith (argVal 0 tx.args) (argVal 1 tx.args) hOpOk.1 hOpOk.2.1 hOpOk.2.2.1
    rcases hAr with ⟨hmsb, habsNat, hbNat, hbnz, hdbz0, hReA, hReB⟩
    have hNegBit : (if a0Bv.getLsbD 63 then 1 else 0) = if argVal 0 tx.args < 0 then 1 else 0 := by
      rw [ha0Val, hmsb]; by_cases h : argVal 0 tx.args < 0 <;> simp [h]
    have hDbzBit : (if (a1Bv == 0#64) then 1 else 0) = if logheadNat 64 (argVal 1 tx.args) == 0 then 1 else 0 := by
      rw [ha1Eq, hbnz, hdbz0]; rfl
    have hAbsNatEq : (if a0Bv.getLsbD 63 then -a0Bv else a0Bv).toNat =
        logheadNat 64 (Int.ofNat (argVal 0 tx.args).natAbs) := by
      rw [ha0Val]; exact habsNat
    have hBNatEq : a1Bv.toNat = logheadNat 64 (argVal 1 tx.args) := by
      rw [ha1Eq]; exact hbNat
    -- 1. dividend_shift_q
    have hS1 : slowPinFieldGood "divider/dividend_shift_q" 64
        (logheadNat 64 (Int.ofNat (argVal 0 tx.args).natAbs)) preW postW = true :=
      slowPinFieldGood_of_vals _ 64 _ preW postW
        (by rw [← hAbsNatEq]; exact eval_issuedConnected_of_wires "divider/dividend_shift_q/D" dpDivDividendDWires (by native_decide) rfl preW _ hDDW)
        (by rw [← hAbsNatEq]; exact eval_issuedPin_of_wires "divider/dividend_shift_q/D" dpDivDividendDWires (by native_decide) rfl preW _ hDDW)
        (by rw [← hAbsNatEq]; exact eval_issuedConnected_of_wires "divider/dividend_shift_q/Q" divDividQWiresObs (by native_decide) (by native_decide) postW _ hDQW)
        (by rw [← hAbsNatEq]; exact eval_issuedPin_of_wires "divider/dividend_shift_q/Q" divDividQWiresObs (by native_decide) (by native_decide) postW _ hDQW)
        (eval_issuedConnected_all_one "divider/dividend_shift_q/CE" 64 7334 7334 (by native_decide) preW h7334 h7334)
        (eval_issuedConnected_all_one "formal/divider/dividend_shift_q/CE" 64 7334 7334 (by native_decide) preW h7334 h7334)
        (eval_issuedConnected_all_zero "divider/dividend_shift_q/CLEAR" 64 278 278 (by native_decide) preW h278 h278)
        (eval_issuedConnected_all_zero "formal/divider/dividend_shift_q/CLEAR" 64 278 278 (by native_decide) preW h278 h278)
    -- 2. divisor_q
    have hS2 : slowPinFieldGood "divider/divisor_q" 64 (logheadNat 64 (argVal 1 tx.args)) preW postW = true :=
      slowPinFieldGood_of_vals _ 64 _ preW postW
        (by rw [← hBNatEq]; exact eval_issuedConnected_of_wires "divider/divisor_q/D" dpDivDivisorDWires (by native_decide) rfl preW _ hSDW)
        (by rw [← hBNatEq]; exact eval_issuedPin_of_wires "divider/divisor_q/D" dpDivDivisorDWires (by native_decide) rfl preW _ hSDW)
        (by rw [← hBNatEq]; exact eval_issuedConnected_of_wires "divider/divisor_q/Q" divDivisQWiresObs (by native_decide) (by native_decide) postW _ hSQW)
        (by rw [← hBNatEq]; exact eval_issuedPin_of_wires "divider/divisor_q/Q" divDivisQWiresObs (by native_decide) (by native_decide) postW _ hSQW)
        (eval_issuedConnected_all_one "divider/divisor_q/CE" 64 6431 7387 (by native_decide) preW h6431 h7387)
        (eval_issuedConnected_all_one "formal/divider/divisor_q/CE" 64 6431 7387 (by native_decide) preW h6431 h7387)
        (eval_issuedConnected_all_zero "divider/divisor_q/CLEAR" 64 278 278 (by native_decide) preW h278 h278)
        (eval_issuedConnected_all_zero "formal/divider/divisor_q/CLEAR" 64 278 278 (by native_decide) preW h278 h278)
    -- 3. negative_q
    have hS3 : slowPinFieldGood "divider/negative_q" 1 (if argVal 0 tx.args < 0 then 1 else 0) preW postW = true :=
      slowPinFieldGood_of_vals _ 1 _ preW postW
        (by rw [← hNegBit]; have hf : findContact physicalIssuePins "divider/negative_q/D" = some #[.wire 7336] := by native_decide
            exact (issuedConnectedWord_eq_eval "divider/negative_q/D" hf preW).trans (evalProbeWord_single_wire preW 7336 _ h7336))
        (by rw [← hNegBit]; have hf : findContact physicalIssuePins "formal/divider/negative_q/D" = some #[.wire 7336] := by native_decide
            exact (issuedPinWord_eq_eval "divider/negative_q/D" hf preW).trans (evalProbeWord_single_wire preW 7336 _ h7336))
        (by rw [← hNegBit]; have hf : findContact physicalIssuePins "divider/negative_q/Q" = some #[.wire 6347] := by native_decide
            exact (issuedConnectedWord_eq_eval "divider/negative_q/Q" hf postW).trans (evalProbeWord_single_wire postW 6347 _ h6347))
        (by rw [← hNegBit]; have hf : findContact physicalIssuePins "formal/divider/negative_q/Q" = some #[.wire 6347] := by native_decide
            exact (issuedPinWord_eq_eval "divider/negative_q/Q" hf postW).trans (evalProbeWord_single_wire postW 6347 _ h6347))
        (eval_issuedConnected_all_one "divider/negative_q/CE" 1 7387 7387 (by native_decide) preW h7387 h7387)
        (eval_issuedConnected_all_one "formal/divider/negative_q/CE" 1 7387 7387 (by native_decide) preW h7387 h7387)
        (eval_issuedConnected_all_zero "divider/negative_q/CLEAR" 1 278 278 (by native_decide) preW h278 h278)
        (eval_issuedConnected_all_zero "formal/divider/negative_q/CLEAR" 1 278 278 (by native_decide) preW h278 h278)
    -- 4. divide_by_zero_q
    have hS4 : slowPinFieldGood "divider/divide_by_zero_q" 1
        (if logheadNat 64 (argVal 1 tx.args) == 0 then 1 else 0) preW postW = true :=
      slowPinFieldGood_of_vals _ 1 _ preW postW
        (by rw [← hDbzBit]; have hf : findContact physicalIssuePins "divider/divide_by_zero_q/D" = some #[.wire 6597] := by native_decide
            exact (issuedConnectedWord_eq_eval "divider/divide_by_zero_q/D" hf preW).trans (evalProbeWord_single_wire preW 6597 _ h6597))
        (by rw [← hDbzBit]; have hf : findContact physicalIssuePins "formal/divider/divide_by_zero_q/D" = some #[.wire 6597] := by native_decide
            exact (issuedPinWord_eq_eval "divider/divide_by_zero_q/D" hf preW).trans (evalProbeWord_single_wire preW 6597 _ h6597))
        (by rw [← hDbzBit]; have hf : findContact physicalIssuePins "divider/divide_by_zero_q/Q" = some #[.wire 7119] := by native_decide
            exact (issuedConnectedWord_eq_eval "divider/divide_by_zero_q/Q" hf postW).trans (evalProbeWord_single_wire postW 7119 _ h7119))
        (by rw [← hDbzBit]; have hf : findContact physicalIssuePins "formal/divider/divide_by_zero_q/Q" = some #[.wire 7119] := by native_decide
            exact (issuedPinWord_eq_eval "divider/divide_by_zero_q/Q" hf postW).trans (evalProbeWord_single_wire postW 7119 _ h7119))
        (eval_issuedConnected_all_one "divider/divide_by_zero_q/CE" 1 6431 6431 (by native_decide) preW h6431 h6431)
        (eval_issuedConnected_all_one "formal/divider/divide_by_zero_q/CE" 1 6431 6431 (by native_decide) preW h6431 h6431)
        (eval_issuedConnected_all_zero "divider/divide_by_zero_q/CLEAR" 1 278 278 (by native_decide) preW h278 h278)
        (eval_issuedConnected_all_zero "formal/divider/divide_by_zero_q/CLEAR" 1 278 278 (by native_decide) preW h278 h278)
    dsimp only
    rw [hS1, hS2, hS3, hS4, hReA, hReB]
    simp

/-! ## 4. Complete Post-Reset `observeBoardEdge` Master Theorem -/

/-- Exact post-reset `observeBoardEdge` assembly theorem (abstract over `preW postW : Array Bit4`):
    given all verified pre/post wire observations, proves:
    1. `rec.uartTx = some txBit`
    2. `rec.events` matches the exact ordered concatenation of clear / read / issue / write / winner / tape events
    3. `nextGhost` matches the exact ghost transition (`release → empty`, `start → {some edge, []}`, else updated `fetched`). -/
theorem observeBoardEdge_postReset_aux (preW postW : Array Bit4) (edge : Nat) (ghost : ObserverGhost)
    (permit done respond busyPre busyPost txBit : Bool)
    (c : CoreCtrlRegs) (hpcLt : c.pc < 104#8) (_hellLt : c.ell < 5#3)
    (reads coreWrites tapeWrites : List ActiveRow)
    (classes : List IssueClass)
    (winVal : BitVec 9)
    -- Control contacts
    (hRst : controlSample ":rst" preW = some 1)
    (hPerm : controlSample ":permit" preW = some (if permit then 1 else 0))
    (hDone : controlSample ":done" preW = some (if done then 1 else 0))
    (hResp : controlSample ":respond" preW = some (if respond then 1 else 0))
    (hBPre : controlSample ":busy" preW = some (if busyPre then 1 else 0))
    (hBPost : controlSample ":busy" postW = some (if busyPost then 1 else 0))
    (hPc : controlSample ":pc" preW = some c.pc.toNat)
    (hAge : controlSample ":age" preW = some c.age.toNat)
    (hEll : controlSample ":ell" preW = some c.ell.toNat)
    (hI : controlSample ":i" preW = some c.ii.toNat)
    (hJ : controlSample ":j" preW = some c.jj.toNat)
    (hK : controlSample ":k" preW = some c.kk.toNat)
    (hPos : controlSample ":pos" preW = some c.pos.toNat)
    (hWin : done = true → controlSample ":winner" preW = some winVal.toNat)
    (hTx : observedUartTx postW = some txBit)
    -- Lanes, issue classes, strobes
    (hReads : orderPhysicalReads (rolesOfInstr (pcInstr c.pc.toNat)) (activePhysicalRows false preW postW) = reads)
    (hCoreW : (activePhysicalRows true preW postW).filter (fun r => r.bank != ":tape") = coreWrites)
    (hTapeW : (activePhysicalRows true preW postW).filter (fun r => r.bank == ":tape") = tapeWrites)
    (hClasses : observedIssueClasses preW postW = classes)
    (hStrobes : checkTerminalAliases physicalStrobeFields preW postW = true)
    -- Issue event evaluation (when `classes ≠ []`)
    (issueEvs : List Event)
    (hIssueEvs : issueClassesToEvents classes ghost.owner (some c.pc.toNat) (some c.ell.toNat)
      (some c.ii.toNat) (some c.jj.toNat) (some c.kk.toNat) (some c.pos.toNat) ghost.fetched preW postW = issueEvs) :
    let rec_ := (observeBoardEdge preW postW edge ghost).1
    let ghost' := (observeBoardEdge preW postW edge ghost).2
    let clrEvs : List Event := if permit then [] else [.invalidate edge]
    let readEvs := laneRowsToEvents false ghost.owner reads
    let writeEvs := laneRowsToEvents true ghost.owner coreWrites
    let winEvs : List Event :=
      if done && (!tapeWrites.isEmpty || respond) then
        match ghost.owner with
        | some o => [.read o (.scalar .winner) (Int.ofNat winVal.toNat)]
        | none => [.invalid "unobserved-winner"]
      else []
    let tapeEvs := laneRowsToEvents true (if done then ghost.owner else some edge) tapeWrites
    rec_ = { uartTx := some txBit
             events := clrEvs ++ readEvs ++ issueEvs ++ writeEvs ++ winEvs ++ tapeEvs } ∧
    ghost' =
      (if !permit || done then ObserverGhost.empty
       else if !busyPre && busyPost then { owner := some edge, fetched := [] }
       else { owner := ghost.owner
              fetched := (if c.age == 0#7 then [] else ghost.fetched) ++
                reads.map fun r => { bank := r.bank, laneIdx := r.laneIdx, addr := r.addr } }) := by
  have hDec : hwDecodePc c.pc.toNat = some ((pcInstr c.pc.toNat).op, rolesOfInstr (pcInstr c.pc.toNat)) :=
    hwDecodePc_eq_pcInstr c.pc.toNat hpcLt
  have hStart : ((some (if busyPre then 1 else 0) == some 0) && (some (if busyPost then 1 else 0) == some 1)) =
      (!busyPre && busyPost) := by
    cases busyPre <;> cases busyPost <;> rfl
  have hDoneEq : (some (if done then 1 else 0) == some 1) = done := by cases done <;> rfl
  have hRespEq : (some (if respond then 1 else 0) == some 1) = respond := by cases respond <;> rfl
  have hRel : ((some 1 == some 0) || (some (if permit then 1 else 0) == some 0) || done) = (!permit || done) := by
    cases permit <;> cases done <;> rfl
  have hAge0 : (some c.age.toNat == some 0) = (c.age == 0#7) := by
    cases h : (c.age == 0#7)
    · have hne : c.age.toNat ≠ 0 := fun h0 => by
        have : c.age = 0#7 := BitVec.eq_of_toNat_eq (by simpa using h0)
        simp [this] at h
      simp [hne]
    · have heq : c.age = 0#7 := beq_iff_eq.mp h
      rw [heq]; rfl
  have hClr : (match (some (if permit then 1 else 0) : Option Nat) with
      | some 0 => [Event.invalidate edge]
      | some 1 => []
      | _ => [.invalid "unobserved-clear"]) = if permit then [] else [.invalidate edge] := by
    cases permit <;> rfl
  have hWinEv :
      (if done && (!tapeWrites.isEmpty || respond) then
        match ghost.owner, controlSample ":winner" preW with
        | some o, some w => [Event.read o (.scalar .winner) (Int.ofNat w)]
        | _, _ => [.invalid "unobserved-winner"]
       else []) =
      (if done && (!tapeWrites.isEmpty || respond) then
        match ghost.owner with
        | some o => [.read o (.scalar .winner) (Int.ofNat winVal.toNat)]
        | none => [.invalid "unobserved-winner"]
       else []) := by
    cases hd : done
    · rfl
    · simp only [Bool.true_and, hWin hd]
      cases (!tapeWrites.isEmpty || respond) <;> cases ghost.owner <;> rfl
  unfold observeBoardEdge
  simp only [hRst, hPerm, hDone, hResp, hBPre, hBPost, hPc, hAge, hEll, hI, hJ, hK, hPos, hTx,
             Option.bind_some, hDec, hReads, hCoreW, hTapeW, hClasses, hStrobes, hIssueEvs,
             hStart, hDoneEq, hRespEq, hAge0, ↓reduceIte, List.nil_append, List.append_nil]
  refine ⟨?_, ?_⟩
  · congr 1
    cases permit <;> cases done
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, hWin rfl]
      cases (!tapeWrites.isEmpty || respond) <;> cases ghost.owner <;> rfl
    · rfl
    · simp only [↓reduceIte, Bool.true_and, hWin rfl]
      cases (!tapeWrites.isEmpty || respond) <;> cases ghost.owner <;> rfl
  · rw [hRel]

/-- Helper for `issueClassesToEvents` when `classes = []` (non-issue cycle). -/
theorem issueClassesToEvents_nil (owner : Option Nat) (pcOpt ellOpt iOpt jOpt kOpt posOpt : Option Nat)
    (fetched : List FetchedEntry) (preW postW : Array Bit4) :
    issueClassesToEvents [] owner pcOpt ellOpt iOpt jOpt kOpt posOpt fetched preW postW = [] := rfl

/-- Helper for `issueClassesToEvents` when `classes = [pcIssueClass c.pc]` (active issue cycle at `age = 2`). -/
theorem issueClassesToEvents_single (preW postW : Array Bit4)
    (c : CoreCtrlRegs) (o : Nat) (fetched : List FetchedEntry)
    (tx : Transaction)
    (hpcLt : c.pc < 104#8)
    (hop : tx.op = (pcInstr c.pc.toNat).op)
    (hDst : hwRecoverPhysicalDestination c.pc.toNat c.ell.toNat c.ii.toNat c.jj.toNat c.kk.toNat c.pos.toNat
              (pcInstr c.pc.toNat).op preW = some tx.dst)
    (hArgs : observedIssueArgs (rolesOfInstr (pcInstr c.pc.toNat)) fetched (some c.ii.toNat) preW = some tx.args)
    (hAuth : authenticateIssuePayload (pcIssueClass c.pc) tx.op tx.args preW postW = true) :
    issueClassesToEvents [pcIssueClass c.pc] (some o) (some c.pc.toNat) (some c.ell.toNat)
      (some c.ii.toNat) (some c.jj.toNat) (some c.kk.toNat) (some c.pos.toNat) fetched preW postW =
      [.issue o tx.op tx.args tx.dst] := by
  have hDec : hwDecodePc c.pc.toNat = some ((pcInstr c.pc.toNat).op, rolesOfInstr (pcInstr c.pc.toNat)) :=
    hwDecodePc_eq_pcInstr c.pc.toNat hpcLt
  have hRec : classRecognizesOp (pcIssueClass c.pc) tx.op = true := by
    rw [hop]; exact classRecognizesOp_pcIssueClass c.pc hpcLt
  rw [← hop] at hDec hDst
  unfold issueClassesToEvents
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind,
             hDec, hDst, List.flatMap_cons, List.flatMap_nil, List.append_nil, hRec, Bool.not_true, hArgs, hAuth]

end Stories260k.Proof.CoreObserver
