/-
  Refinement from the gate-level `RxRegs` / `SvcTxRegs` / `tape_ram` (`SDPX9B`)
  equivalence proved in `ServiceWrapper.lean` to the reference specification
  `Spec.Service` (`tpRx`, `tpCrc`, `tpPacket`, `tpKind`, `tpToken`, `tpTxPin`,
  `tpTxAdvance`, `tpDispatch`, `tpReset`).
-/

import Stories260k.Proof.ServiceWrapper
import Stories260k.Proof.AssertedReset

namespace Stories260k.Proof.ServiceRefinement

open Stories260k
open Stories260k.Primitives
open Stories260k.Netlist
open Stories260k.Spec
open Stories260k.Generated.Service
open Stories260k.Generated.RomData
open Stories260k.Proof.Monotonicity
open Stories260k.Proof.AssertedReset
open Stories260k.Proof.ConeEngine
open Stories260k.Proof.ServiceCones
open Stories260k.Proof.ServiceWrapper

/-! ## Part 1: Reset State Establishment (Arbitrary 4-State Cold Power-Up → `rxReset` / `svcTxReset`) -/

def rxReset : RxRegs :=
  { state := 0#2, counter := 0#8, bitIdx := 0#3, shift := 0#8,
    byteOut := 0#8, byteValid := false, sync := true, rxMeta := true }

def svcTxReset : SvcTxRegs :=
  { rxIndex := 0#3, txIndex := 0#3, sending := false,
    length := 0#8, cached := 0#7, opcode := 0#8, lowByte := 0#8, highByte := 0#8, checksum := 0#8,
    rkind := 0#5, rlow := 0#8, rhigh := false, rcrc := 0#8,
    txBusy := false, txBit := 0#4, txCnt := 0#8, txShift := 0x1FF#9 }

/-- Check a single DFF index equals a concrete `Bool` in `st`. -/
private def checkDffBit (st : CircuitState) (idx : Nat) (v : Bool) : Bool :=
  st.dffs.getD idx .x == Bit4.ofBool v

private def checkDffBits (st : CircuitState) (idxs : Array Nat) {n : Nat} (bv : BitVec n) : Bool :=
  (Array.ofFn (n := n) fun k => st.dffs.getD (idxs.getD k.val 0) .x == Bit4.ofBool (bv.getLsbD k.val)).all id

private theorem bit4_beq_true {a b : Bit4} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem dffBitsEq_of_check_mono {s1 s2 : CircuitState} (hle : StateLe s1 s2)
    (idxs : Array Nat) {n : Nat} (bv : BitVec n) (h : checkDffBits s1 idxs bv = true) :
    dffBitsEq s2 idxs bv := by
  unfold checkDffBits at h
  intro k hk
  have h1 := Array.all_eq_true.mp h k (by simpa using hk)
  simp only [Array.getElem_ofFn, id_eq] at h1
  have hEq : s1.dffs.getD (idxs.getD k 0) .x = Bit4.ofBool (bv.getLsbD k) := bit4_beq_true h1
  have hLe := arrayLe_getD hle.1 (idxs.getD k 0)
  rw [hEq] at hLe
  cases hb : bv.getLsbD k with
  | false => rw [hb] at hLe; exact Bit4.eq_of_zero_le hLe
  | true  => rw [hb] at hLe; exact Bit4.eq_of_one_le hLe

private theorem dffBit_of_check_mono {s1 s2 : CircuitState} (hle : StateLe s1 s2)
    (idx : Nat) (v : Bool) (h : checkDffBit s1 idx v = true) :
    s2.dffs.getD idx .x = Bit4.ofBool v := by
  unfold checkDffBit at h
  have hEq : s1.dffs.getD idx .x = Bit4.ofBool v := bit4_beq_true h
  have hLe := arrayLe_getD hle.1 idx
  rw [hEq] at hLe
  cases v with
  | false => exact Bit4.eq_of_zero_le hLe
  | true  => exact Bit4.eq_of_one_le hLe

private def checkRxSvcTxReset (st : CircuitState) : Bool :=
  checkDffBit st rx_meta_dff true &&
  checkDffBit st rx_sync_dff true &&
  checkDffBit st rx_valid_dff false &&
  checkDffBits st rx_state_dffs 0#2 &&
  checkDffBits st rx_bit_dffs 0#3 &&
  checkDffBits st rx_cnt_dffs 0#8 &&
  checkDffBits st rx_shift_dffs 0#8 &&
  checkDffBits st rx_byte_dffs 0#8 &&
  checkDffBits st svc_rxidx_dffs 0#3 &&
  checkDffBits st svc_txidx_dffs 0#3 &&
  checkDffBit st svc_sending_dff false &&
  checkDffBits st svc_length_dffs 0#8 &&
  checkDffBits st svc_cached_dffs 0#7 &&
  checkDffBits st svc_opcode_dffs 0#8 &&
  checkDffBits st svc_low_dffs 0#8 &&
  checkDffBits st svc_high_dffs 0#8 &&
  checkDffBits st svc_cksum_dffs 0#8 &&
  checkDffBits st svc_rkind_dffs 0#5 &&
  checkDffBits st svc_rlow_dffs 0#8 &&
  checkDffBit st svc_rhigh_dff false &&
  checkDffBits st svc_rcrc_dffs 0#8 &&
  checkDffBit st tx_busy_dff false &&
  checkDffBits st tx_bit_dffs 0#4 &&
  checkDffBits st tx_cnt_dffs 0#8 &&
  checkDffBits st tx_shift_dffs 0x1FF#9

private theorem allX_rxSvcTx_reset_holds (rx : Bool) :
    checkRxSvcTxReset (evalObservedRise serviceNetlist serviceRoms (allXState serviceNetlist) (svcInputs false rx)).1 = true := by
  cases rx <;> native_decide

private theorem checkRxSvcTxReset_sound {s1 s2 : CircuitState}
    (h : checkRxSvcTxReset s1 = true) (hle : StateLe s1 s2) :
    RxHwState s2 rxReset ∧ SvcTxHwState s2 svcTxReset := by
  unfold checkRxSvcTxReset at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩,
    h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩,
    h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨⟨dffBit_of_check_mono hle _ _ h1, dffBit_of_check_mono hle _ _ h2,
          dffBit_of_check_mono hle _ _ h3, dffBitsEq_of_check_mono hle _ _ h4,
          dffBitsEq_of_check_mono hle _ _ h5, dffBitsEq_of_check_mono hle _ _ h6,
          dffBitsEq_of_check_mono hle _ _ h7, dffBitsEq_of_check_mono hle _ _ h8⟩,
         ⟨dffBitsEq_of_check_mono hle _ _ h9, dffBitsEq_of_check_mono hle _ _ h10,
          dffBit_of_check_mono hle _ _ h11, dffBitsEq_of_check_mono hle _ _ h12,
          dffBitsEq_of_check_mono hle _ _ h13, dffBitsEq_of_check_mono hle _ _ h14,
          dffBitsEq_of_check_mono hle _ _ h15, dffBitsEq_of_check_mono hle _ _ h16,
          dffBitsEq_of_check_mono hle _ _ h17, dffBitsEq_of_check_mono hle _ _ h18,
          dffBitsEq_of_check_mono hle _ _ h19, dffBit_of_check_mono hle _ _ h20,
          dffBitsEq_of_check_mono hle _ _ h21, dffBit_of_check_mono hle _ _ h22,
          dffBitsEq_of_check_mono hle _ _ h23, dffBitsEq_of_check_mono hle _ _ h24,
          dffBitsEq_of_check_mono hle _ _ h25⟩⟩

/-- **Asserted Reset Establishes `RxHwState` and `SvcTxHwState`** from ANY arbitrary
    4-state cold power-up state `powerup` (`StateShape serviceNetlist powerup`)! -/
theorem rxSvcTx_reset_establishes (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup)
    (rx : Bool) :
    let st1 := (evalObservedRise serviceNetlist serviceRoms powerup (svcInputs false rx)).1
    RxHwState st1 rxReset ∧ SvcTxHwState st1 svcTxReset := by
  have hmono := (evalObservedRise_mono serviceNetlist serviceNetlist_dsp_wf serviceRoms
    (allXState_le serviceNetlist powerup hsh) hsh (svcInputs false rx)).1
  exact checkRxSvcTxReset_sound (allX_rxSvcTx_reset_holds rx) hmono

/-! ## Part 2: `RxRegs` Refinement to `Spec.RxState` (`tpRx`) -/

def rxModeOfBv : BitVec 2 → RxMode
  | 0#2 => .idle
  | 1#2 => .start
  | 2#2 => .data
  | _   => .stop

/-- Refinement invariant between 32-DFF `RxRegs` and abstract `Spec.RxState`. -/
def RxRefines (r : RxRegs) (sp : RxState) : Prop :=
  r.rxMeta = sp.rxMeta ∧
  r.sync = sp.sync ∧
  rxModeOfBv r.state = sp.mode ∧
  (sp.mode ≠ .idle → r.counter.toNat = sp.left) ∧
  (sp.mode = .data → r.bitIdx.toNat = sp.bit ∧ sp.bit < 8 ∧
    (∀ j < sp.bit, r.shift.getLsbD j = sp.data.testBit j) ∧ sp.data < (1 <<< sp.bit)) ∧
  (sp.mode = .stop → r.shift.toNat = sp.data ∧ sp.data < 256) ∧
  (r.byteValid = sp.byte.isSome) ∧
  (∀ b, sp.byte = some b → r.byteOut.toNat = b ∧ b < 256)

theorem rxReset_refines : RxRefines rxReset tpRxReset := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, rfl, ?_⟩
  · intro h; exact absurd rfl h
  · intro h; cases h
  · intro h; cases h
  · intro b hb; cases hb

theorem rxStep_refines (rxPin : Bool) {r : RxRegs} {sp : RxState} (h : RxRefines r sp) :
    RxRefines (rxStep rxPin r) (tpRx rxPin sp) := by
  have hSub1 : ∀ (c : BitVec 8), c ≠ 0#8 → (c - 1#8).toNat = c.toNat - 1 := by
    intro c hc
    have hne : c.toNat ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq (by simpa using hz))
    have hlt : c.toNat < 256 := c.isLt
    rw [BitVec.toNat_sub]; simp; omega
  have hBitPowAdd : ∀ (d k j : Nat), d < 2 ^ k →
      (d + 2 ^ k).testBit j = if j = k then true else d.testBit j := by
    intro d k j hlt
    rw [Nat.testBit, Nat.testBit]
    by_cases hjk : j = k
    · subst hjk
      have hdiv : (d + 2 ^ j) / 2 ^ j = 1 := by
        rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt]
      simp [Nat.shiftRight_eq_div_pow, hdiv]
    · by_cases hltj : j < k
      · have h2 : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
        have hdiv : (d + 2 ^ k) / 2 ^ j = d / 2 ^ j + 2 ^ (k - j) := by
          rw [h2, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
        have heven : 2 ^ (k - j) % 2 = 0 := by
          have hk1 : k - j = (k - j - 1) + 1 := by omega
          rw [hk1, Nat.pow_succ]; omega
        simp only [hjk, ↓reduceIte, Nat.shiftRight_eq_div_pow, hdiv]
        have hmod : (d / 2 ^ j + 2 ^ (k - j)) % 2 = (d / 2 ^ j) % 2 := by omega
        simp [hmod]
      · have hgt : k < j := by omega
        have h2 : 2 ^ k + 2 ^ k ≤ 2 ^ j := by
          have : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
          rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : d + 2 ^ k < 2 ^ j := by omega
        have h0 : d < 2 ^ j := by omega
        simp [hjk, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h0]
  rcases r with ⟨state, counter, bitIdx, shift, byteOut, byteValid, sync, rxMeta⟩
  rcases sp with ⟨spMeta, spSync, spMode, spLeft, spBit, spData, spByte⟩
  rcases h with ⟨hMeta, hSync, hMode, hCnt, hData, hStop, hVal, hByte⟩
  dsimp only at hMeta hSync hMode hCnt hData hStop hVal hByte
  subst hMeta; subst hSync
  unfold rxStep tpRx
  match state with
  | 0#2 =>
    have hM : spMode = .idle := by simpa [rxModeOfBv] using hMode.symm
    subst hM
    cases sync <;> simp [rxModeOfBv, RxRefines, tpBitClocks]
  | 1#2 =>
    have hM : spMode = .start := by simpa [rxModeOfBv] using hMode.symm
    subst hM
    have hL := hCnt (by decide)
    by_cases hc : counter = 0#8
    · subst hc
      have hL0 : spLeft = 0 := by simpa using hL.symm
      subst hL0
      cases sync
      · simp only [show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
                   bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Nat.lt_irrefl]
        unfold RxRefines; dsimp only
        refine ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => ⟨rfl, by omega, fun _ hj => by omega, by decide⟩,
                (fun h => by cases h), rfl, (fun _ h => by cases h)⟩
      · simp [RxRefines, rxModeOfBv]
    · have hcn : (counter != 0#8) = true := by simp [hc]
      have hLpos : 0 < spLeft := by
        have hne : counter.toNat ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq (by simpa using hz))
        omega
      simp only [show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
                 Bool.false_eq_true, hcn, ↓reduceIte, hLpos]
      unfold RxRefines; dsimp only
      refine ⟨rfl, rfl, rfl, (fun _ => by rw [hSub1 counter hc, hL]),
              (fun h => by cases h), (fun h => by cases h), rfl, (fun _ h => by cases h)⟩
  | 2#2 =>
    have hM : spMode = .data := by simpa [rxModeOfBv] using hMode.symm
    subst hM
    have hL := hCnt (by decide)
    rcases hData rfl with ⟨hBit, hBitLt, hShBits, hDataLt⟩
    by_cases hc : counter = 0#8
    · subst hc
      have hL0 : spLeft = 0 := by simpa using hL.symm
      subst hL0
      let mask : BitVec 8 := (1#8) <<< bitIdx.zeroExtend 8
      let nextShift : BitVec 8 := if sync then shift ||| mask else shift &&& ~~~mask
      let nextData := spData + if sync then 1 <<< spBit else 0
      have hNextBits : ∀ j < spBit + 1, nextShift.getLsbD j = nextData.testBit j := by
        intro j hj
        have hj8 : j < 8 := by omega
        have hbitEq : (bitIdx.zeroExtend 8).toNat = spBit := by
          have h1 : (bitIdx.zeroExtend 8).toNat = bitIdx.toNat % 256 := BitVec.toNat_setWidth _ _
          have h2 : bitIdx.toNat < 8 := bitIdx.isLt
          omega
        have hmaskBit : mask.getLsbD j = decide (j = spBit) := by
          have h64 : ∀ (bi : BitVec 3) (k : Fin 8),
              ((1#8) <<< bi.zeroExtend 8).getLsbD k.val = decide (k.val = bi.toNat) := by decide
          simpa [mask, hBit] using h64 bitIdx ⟨j, hj8⟩
        have hndBit : nextData.testBit j = if j = spBit then sync else spData.testBit j := by
          dsimp only [nextData]
          have hlt2 : spData < 2 ^ spBit := by simpa [Nat.shiftLeft_eq] using hDataLt
          cases sync
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            by_cases hje : j = spBit
            · subst hje; simp only [↓reduceIte]; exact Nat.testBit_lt_two_pow hlt2
            · simp [hje]
          · simp only [↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
            exact hBitPowAdd spData spBit j hlt2
        rw [hndBit]
        dsimp only [nextShift]
        by_cases hje : j = spBit
        · subst hje
          cases sync <;> simp [hmaskBit, hj8]
        · have hmj : mask[j] = false := by
            change mask.getLsbD j = false; rw [hmaskBit]; simp [hje]
          have hsj : shift[j] = spData.testBit j := by
            change shift.getLsbD j = spData.testBit j; exact hShBits j (by omega)
          cases sync <;> simp [hje, hj8, hmj, hsj]
      have hNextLt : nextData < 1 <<< (spBit + 1) := by
        dsimp only [nextData]
        cases sync <;> simp [Nat.shiftLeft_eq, Nat.pow_succ] at hDataLt ⊢ <;> omega
      by_cases hb7 : bitIdx = 7#3
      · subst hb7
        have hsp7 : spBit = 7 := by simpa using hBit.symm
        subst hsp7
        simp only [show (2#2 == 0#2) = false from rfl, show (2#2 == 1#2) = false from rfl,
                   show (2#2 == 2#2) = true from rfl, bne_self_eq_false, Bool.false_eq_true,
                   ↓reduceIte, beq_self_eq_true, Nat.lt_irrefl]
        unfold RxRefines; dsimp only
        refine ⟨rfl, rfl, rfl, fun _ => rfl, (fun h => by cases h), ?_, rfl, (fun _ h => by cases h)⟩
        intro _
        have hEqNat : nextShift.toNat = nextData := by
          apply Nat.eq_of_testBit_eq; intro t
          by_cases ht : t < 8
          · rw [BitVec.testBit_toNat]; exact hNextBits t ht
          · have h1 : nextShift.toNat < 2 ^ 8 := nextShift.isLt
            have h2 : nextData < 2 ^ 8 := by simpa [Nat.shiftLeft_eq] using hNextLt
            have hlt1 : nextShift.toNat < 2 ^ t := Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
            have hlt2 : nextData < 2 ^ t := Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega))
            rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
        exact ⟨hEqNat, by simpa [nextData, Nat.shiftLeft_eq] using hNextLt⟩
      · have hbn7 : (bitIdx == 7#3) = false := by simp [hb7]
        have hspNe : spBit ≠ 7 := fun h7 => hb7 (BitVec.eq_of_toNat_eq (by simp [hBit, h7]))
        have hspNe7 : (spBit == 7) = false := by simp [hspNe]
        simp only [show (2#2 == 0#2) = false from rfl, show (2#2 == 1#2) = false from rfl,
                   show (2#2 == 2#2) = true from rfl, bne_self_eq_false, Bool.false_eq_true,
                   ↓reduceIte, hbn7, hspNe7, Nat.lt_irrefl]
        unfold RxRefines; dsimp only
        refine ⟨rfl, rfl, rfl, fun _ => rfl, ?_, (fun h => by cases h), rfl, (fun _ h => by cases h)⟩
        intro _
        refine ⟨?_, by omega, hNextBits, hNextLt⟩
        rw [BitVec.toNat_add]; simp [hBit]; omega
    · have hcn : (counter != 0#8) = true := by simp [hc]
      have hLpos : 0 < spLeft := by
        have hne : counter.toNat ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq (by simpa using hz))
        omega
      simp only [show (2#2 == 0#2) = false from rfl, show (2#2 == 1#2) = false from rfl,
                 show (2#2 == 2#2) = true from rfl, Bool.false_eq_true, hcn, ↓reduceIte, hLpos]
      unfold RxRefines; dsimp only
      refine ⟨rfl, rfl, rfl, (fun _ => by rw [hSub1 counter hc, hL]),
              (fun _ => ⟨hBit, hBitLt, hShBits, hDataLt⟩), (fun h => by cases h), rfl, (fun _ h => by cases h)⟩
  | 3#2 =>
    have hM : spMode = .stop := by simpa [rxModeOfBv] using hMode.symm
    subst hM
    have hL := hCnt (by decide)
    rcases hStop rfl with ⟨hShNat, hDataLt⟩
    by_cases hc : counter = 0#8
    · subst hc
      have hL0 : spLeft = 0 := by simpa using hL.symm
      subst hL0
      cases sync
      · simp [RxRefines, rxModeOfBv]
      · simp only [show (3#2 == 0#2) = false from rfl, show (3#2 == 1#2) = false from rfl,
                   show (3#2 == 2#2) = false from rfl, bne_self_eq_false, Bool.false_eq_true,
                   ↓reduceIte, Nat.lt_irrefl]
        unfold RxRefines; dsimp only
        refine ⟨rfl, rfl, rfl, (fun h => absurd rfl h), (fun h => by cases h), (fun h => by cases h), rfl, ?_⟩
        intro b hb
        simp only [Option.some.injEq] at hb; subst hb
        exact ⟨hShNat, hDataLt⟩
    · have hcn : (counter != 0#8) = true := by simp [hc]
      have hLpos : 0 < spLeft := by
        have hne : counter.toNat ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq (by simpa using hz))
        omega
      simp only [show (3#2 == 0#2) = false from rfl, show (3#2 == 1#2) = false from rfl,
                 show (3#2 == 2#2) = false from rfl, Bool.false_eq_true, hcn, ↓reduceIte, hLpos]
      unfold RxRefines; dsimp only
      refine ⟨rfl, rfl, rfl, (fun _ => by rw [hSub1 counter hc, hL]),
              (fun h => by cases h), (fun _ => ⟨hShNat, hDataLt⟩), rfl, (fun _ h => by cases h)⟩

/-! ## Part 3: CRC-8 Equivalence (`crc8ByteBv` = `Spec.tpCrcBits 8`) -/

private theorem crc8StepBv_toNat (c : BitVec 8) :
    (crc8StepBv c).toNat =
      let shifted := (c.toNat <<< 1) &&& 255
      if c.toNat.testBit 7 then shifted ^^^ 7 else shifted := by
  have hsh : (c <<< 1).toNat = (c.toNat <<< 1) &&& 255 := by
    rw [BitVec.toNat_shiftLeft]
    change (c.toNat <<< 1) % 256 = (c.toNat <<< 1) &&& (2 ^ 8 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have hbit : c.getLsbD 7 = c.toNat.testBit 7 := (BitVec.testBit_toNat c (i := 7)).symm
  unfold crc8StepBv
  dsimp only
  rw [hbit]
  cases c.toNat.testBit 7
  · simp [hsh]
  · simp only [↓reduceIte, BitVec.toNat_xor, BitVec.toNat_ofNat, hsh]

theorem crc8ByteBv_toNat (crc b : BitVec 8) :
    (crc8ByteBv crc b).toNat = tpCrcBits 8 (crc.toNat ^^^ b.toNat) := by
  unfold crc8ByteBv
  simp only [tpCrcBits, crc8StepBv_toNat, BitVec.toNat_xor]

theorem crc8_list_step (bytes : List Nat) (b : Nat) (hb : b < 256) (crc : BitVec 8)
    (hc : crc.toNat = tpCrc bytes 0) :
    (crc8ByteBv crc (BitVec.ofNat 8 b)).toNat = tpCrc (bytes ++ [b]) 0 := by
  unfold tpCrc
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [crc8ByteBv_toNat, hc]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  rfl

/-! ## Part 4: `tape_ram` (`SDPX9B`) Memory Correspondence -/

/-- `tape_ram` (`st.sdpx9bs[0]`) stores `tape[a]` (9-bit binary) at every address `0 ≤ a < tape.length`.
    Note `tape.length ≤ 129` (indices `0..128`), because `STEP` at `length = 128` writes index `128`. -/
def TapeRamRefines (sb : Sdpx9bState) (tape : List Nat) : Prop :=
  sb.mem.size = 18432 ∧ sb.bpReg.size = 9 ∧
  tape.length ≤ 129 ∧
  (∀ a (ha : a < tape.length), tape[a] < 512 ∧
    ∀ b < 9, sb.mem.getD (a * 9 + b) .x = Bit4.ofBool (tape[a].testBit b))

theorem tapeRam_reset_refines (sb : Sdpx9bState) (hm : sb.mem.size = 18432) (hbp : sb.bpReg.size = 9) :
    TapeRamRefines sb [] :=
  ⟨hm, hbp, by decide, fun _ ha => by simp at ha⟩

/-- Verify `serviceNetlist.sdpx9bs[0]` (`tape_ram`) has the exact expected wire connections. -/
private def checkTapeRamPins : Bool :=
  serviceNetlist.sdpx9bs.size == 1 &&
  let s := serviceNetlist.sdpx9bs.getD 0 default
  s.cea == 35 && s.ceb == 5188 && s.rst == 182 &&
  s.ada == #[182, 182, 182, 180, 179, 185, 188, 191, 194, 197, 98, 182, 182, 182] &&
  s.adb == #[182, 182, 182, 951, 952, 947, 5174, 940, 936, 932, 182, 182, 182, 182] &&
  s.di  == #[32, 29, 26, 23, 20, 17, 14, 11, 8] &&
  s.dout == #[4789, 3977, 5035, 4779, 3938, 3919, 5031, 4770, 4762]

theorem checkTapeRamPins_valid : checkTapeRamPins = true := by native_decide

/-! ## Part 5: `SvcTxRegs` Refinement to `Spec.ServiceState` (`tpTxPin`, `tpTxAdvance`, `tpPacket`, `tpDispatch`) -/

/-- Exact 5-byte frame stored across `(rkind, rlow, rhigh, rcrc)` when `sending = true`. -/
def hwReplyBytes (s : SvcTxRegs) : List Nat :=
  let rk := (rkindExpand s.rkind).toNat
  let rl := s.rlow.toNat
  let rh := if s.rhigh then 1 else 0
  let head := [0x5A, rk, rl, rh]
  head ++ [tpCrc head 0]

/-- Relation between TX hardware registers `(sending, txIndex, txBusy, txBit, txCnt, txShift)`
    and `Spec.ServiceState.tx : Option TxState`. -/
def TxRefines (s : SvcTxRegs) (tx : Option TxState) : Prop :=
  match tx with
  | none => s.sending = false ∧ s.txBusy = false
  | some t =>
    s.sending = true ∧
    1 ≤ s.txIndex.toNat ∧ s.txIndex.toNat ≤ 5 ∧
    t.bytes = (hwReplyBytes s).drop (s.txIndex.toNat - 1) ∧
    (s.txIndex.toNat ≥ 2 → s.rcrc.toNat = tpCrc [0x5A, (rkindExpand s.rkind).toNat, s.rlow.toNat, if s.rhigh then 1 else 0] 0) ∧
    (if t.clock == 10 * tpBitClocks then
       s.txBusy = false
     else
       s.txBusy = true ∧
       t.clock < 10 * tpBitClocks ∧
       s.txBit.toNat = t.clock / tpBitClocks ∧
       s.txCnt.toNat = tpBitClocks - 1 - (t.clock % tpBitClocks) ∧
       let b := t.bytes.getD 0 0
       let bit := s.txBit.toNat
       (∀ k < 9, s.txShift.getLsbD k =
         let pos := bit + k
         if pos == 0 then false
         else if pos ≤ 8 then b.testBit (pos - 1)
         else true))

theorem txRefines_uartTx {s : SvcTxRegs} {tx : Option TxState} (h : TxRefines s tx) :
    ((!s.txBusy) || s.txShift.getLsbD 0) = tpTxPin tx := by
  cases tx with
  | none =>
    rcases h with ⟨_, hnb⟩
    simp [hnb, tpTxPin]
  | some t =>
    rcases h with ⟨_, hidx1, hidx5, hbytes, _, hclk⟩
    have hne : t.bytes ≠ [] := by
      rw [hbytes]; intro hempty
      have hlen := congrArg List.length hempty
      simp [hwReplyBytes] at hlen; omega
    cases hbl : t.bytes with
    | nil => exact absurd hbl hne
    | cons b bs =>
      unfold tpTxPin
      dsimp only
      rw [hbl]
      by_cases h10 : t.clock = 10 * tpBitClocks
      · rw [h10] at hclk ⊢
        simp only [beq_self_eq_true, ↓reduceIte] at hclk
        simp [hclk, tpBitClocks]
      · have hne10 : (t.clock == 10 * tpBitClocks) = false := by simp [h10]
        rw [hne10] at hclk
        simp only [Bool.false_eq_true, ↓reduceIte] at hclk
        rcases hclk with ⟨hbusy, _, hbit, _, hsh⟩
        have h0 := hsh 0 (by omega)
        simp only [hbl, List.getD_cons_zero, Nat.add_zero] at h0
        simp only [hbusy, Bool.not_true, Bool.false_or, h0, hbit]

/-- Full service-wrapper + TX + `tape_ram` refinement invariant. -/
def SvcTxRefines (s : SvcTxRegs) (sb : Sdpx9bState) (sp : ServiceState) : Prop :=
  TapeRamRefines sb sp.tape ∧
  TxRefines s sp.tx ∧
  s.length.toNat = sp.tape.length ∧
  s.cached.toNat = sp.cached % 128 ∧
  (sp.cached = 0 ∨ sp.cached < sp.tape.length) ∧
  s.rxIndex.toNat = sp.partial_.length ∧
  sp.partial_.length ≤ 4 ∧
  (∀ x ∈ sp.partial_, x < 256) ∧
  (sp.partial_.length ≥ 1 → sp.partial_.getD 0 0 = 0xA5 ∧ s.checksum.toNat = tpCrc sp.partial_ 0) ∧
  (sp.partial_.length ≥ 2 → s.opcode.toNat = sp.partial_.getD 1 0) ∧
  (sp.partial_.length ≥ 3 → s.lowByte.toNat = sp.partial_.getD 2 0) ∧
  (sp.partial_.length ≥ 4 → s.highByte.toNat = sp.partial_.getD 3 0)

theorem svcTxRefines_cached_eq {s : SvcTxRegs} {sb : Sdpx9bState} {sp : ServiceState}
    (h : SvcTxRefines s sb sp) (hle : sp.tape.length ≤ 128) :
    s.cached.toNat = sp.cached := by
  rcases h with ⟨_, _, _, hcMod, hcLt, _⟩
  have : sp.cached < 128 := by rcases hcLt with h0 | hlt <;> omega
  rw [hcMod, Nat.mod_eq_of_lt this]

theorem svcTxReset_refines (sb : Sdpx9bState) (hm : sb.mem.size = 18432) (hbp : sb.bpReg.size = 9) :
    SvcTxRefines svcTxReset sb tpReset := by
  refine ⟨tapeRam_reset_refines sb hm hbp, ⟨rfl, rfl⟩, rfl, rfl, Or.inl rfl,
          rfl, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro h; simp [tpReset] at h
  · intro h; simp [tpReset] at h
  · intro h; simp [tpReset] at h
  · intro h; simp [tpReset] at h

/-! ## Part 6: `TxRefines` Step Preservation (`tpTxAdvance` & `tpReply`) -/

theorem rkindExpand_compress_valid (k : BitVec 8)
    (hk : k = 0x80#8 ∨ k = 0x81#8 ∨ k = 0x82#8 ∨ k = 0xC0#8 ∨ k = 0xC1#8 ∨ k = 0xC2#8 ∨ k = 0xCF#8) :
    rkindExpand (rkindCompress k) = k := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem txShift_load_bits (b : BitVec 8) (k : Nat) (hk : k < 9) :
    ((b ++ 0#1 : BitVec 9)).getLsbD k =
      if k == 0 then false else if k ≤ 8 then b.toNat.testBit (k - 1) else true := by
  cases k with
  | zero => rw [BitVec.getLsbD_append]; rfl
  | succ k' =>
    have hk8 : k' < 8 := by omega
    simp only [BitVec.getLsbD_append, show ¬(k' + 1 < 1) by omega, Bool.false_eq_true,
               ↓reduceIte, Nat.add_sub_cancel, show (k' + 1 == 0) = false from rfl,
               show k' + 1 ≤ 8 by omega]
    exact (BitVec.testBit_toNat b).symm

private theorem txShift_shift_bits (sh : BitVec 9) (bit : Nat) (b : Nat)
    (hsh : ∀ k < 9, sh.getLsbD k =
      if bit + k == 0 then false else if bit + k ≤ 8 then b.testBit (bit + k - 1) else true)
    (k : Nat) (hk : k < 9) :
    ((sh >>> 1) ||| 0x100#9).getLsbD k =
      if (bit + 1) + k == 0 then false else if (bit + 1) + k ≤ 8 then b.testBit ((bit + 1) + k - 1) else true := by
  by_cases hk8 : k = 8
  · subst hk8
    have hpos : ¬((bit + 1) + 8 ≤ 8) := by omega
    simp [hpos, show ((bit + 1) + 8 == 0) = false from by simp]
  · have hkLt8 : k < 8 := by omega
    have h0 : (0x100#9 : BitVec 9).getLsbD k = false := by
      have h8 : ∀ (i : Fin 8), (0x100#9 : BitVec 9).getLsbD i.val = false := by decide
      exact h8 ⟨k, hkLt8⟩
    have h1 : ((sh >>> 1) ||| 0x100#9).getLsbD k = sh.getLsbD (k + 1) := by
      rw [BitVec.getLsbD_or, h0, Bool.or_false, BitVec.getLsbD_ushiftRight, Nat.add_comm]
    rw [h1, hsh (k + 1) (by omega)]
    have hadd : bit + (k + 1) = (bit + 1) + k := by omega
    rw [hadd]

/-- When `sp.tx = some t` (so `s.sending = true` and `coreDone = false`), one step of
    `svcTxStep` preserves `TxRefines` against `tpTxAdvance (some t)`! -/
theorem txRefines_advance_sending {s : SvcTxRegs} {t : TxState}
    (htx : TxRefines s (some t))
    (rxValid : Bool) (rxByte : BitVec 8) (coreBusy : Bool) (coreWinner : BitVec 9) :
    TxRefines (svcTxStep s rxValid rxByte coreBusy false coreWinner) (tpTxAdvance (some t)) := by
  rcases htx with ⟨hSend, hIdx1, hIdx5, hBytes, hCrc, hClk⟩
  -- Because s.sending = true and coreDone = false, byteIn = false, packet = false, clear = false, respond = false!
  have hHeadLen : (hwReplyBytes s).length = 5 := by simp [hwReplyBytes]
  have hBytesNe : t.bytes ≠ [] := by
    rw [hBytes]; intro heq
    have := congrArg List.length heq; simp [hwReplyBytes] at this; omega
  have hCrc4 : (crc8ByteBv (crc8ByteBv (crc8ByteBv (crc8ByteBv 0#8 0x5A#8) (rkindExpand s.rkind)) s.rlow)
        (0#7 ++ BitVec.ofBool s.rhigh)).toNat =
      tpCrc [0x5A, (rkindExpand s.rkind).toNat, s.rlow.toNat, if s.rhigh then 1 else 0] 0 := by
    have h0 : (0#8 : BitVec 8).toNat = tpCrc [] 0 := rfl
    have h1 := crc8_list_step [] 0x5A (by decide) 0#8 h0
    have h2 := crc8_list_step [0x5A] (rkindExpand s.rkind).toNat (rkindExpand s.rkind).isLt _ h1
    have h3 := crc8_list_step [0x5A, (rkindExpand s.rkind).toNat] s.rlow.toNat s.rlow.isLt _ h2
    have h4 := crc8_list_step [0x5A, (rkindExpand s.rkind).toNat, s.rlow.toNat]
      (if s.rhigh then 1 else 0) (by cases s.rhigh <;> decide) _ h3
    have hrk : BitVec.ofNat 8 (rkindExpand s.rkind).toNat = rkindExpand s.rkind :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rkindExpand s.rkind).isLt])
    have hrl : BitVec.ofNat 8 s.rlow.toNat = s.rlow :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s.rlow.isLt])
    have hrh : BitVec.ofNat 8 (if s.rhigh then 1 else 0) = (0#7 ++ BitVec.ofBool s.rhigh) := by
      cases s.rhigh <;> decide
    rw [hrk, hrl, hrh] at h4
    exact h4
  cases hbl : t.bytes with
  | nil => exact absurd hbl hBytesNe
  | cons curB restB =>
    unfold tpTxAdvance
    dsimp only
    rw [hbl]
    by_cases hEnd : t.clock = 10 * tpBitClocks
    · -- End of current byte (t.clock == 2340): s.txBusy = false (txReady = true)
      rw [hEnd] at hClk
      simp only [beq_self_eq_true, ↓reduceIte] at hClk
      have hNotLt : ¬(t.clock < 10 * tpBitClocks) := by omega
      simp only [hNotLt, ↓reduceIte]
      by_cases hIdxEq5 : s.txIndex = 5#3
      · -- 5th byte done -> sending becomes false, tx becomes none!
        have hDrop4 : restB = [] := by
          have h1 : curB :: restB = (hwReplyBytes s).drop 4 := by
            rw [← hbl, hBytes, hIdxEq5]; rfl
          have hlen := congrArg List.length h1
          simp [hHeadLen] at hlen
          exact hlen
        rw [hDrop4]
        simp only [hSend, hClk, hIdxEq5, TxRefines, Bool.not_true, Bool.and_false,
                   Bool.false_and, Bool.false_or, Bool.or_false, Bool.not_false, Bool.true_and,
                   beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
        exact ⟨trivial, by decide⟩
      · -- txIndex ∈ {1, 2, 3, 4}: load next byte!
        have hIdxLt5 : s.txIndex.toNat < 5 := by
          have hne : s.txIndex.toNat ≠ 5 := fun h5 => hIdxEq5 (BitVec.eq_of_toNat_eq (by simpa using h5))
          omega
        have hRestNe : restB ≠ [] := by
          intro hnil
          have hlen := congrArg List.length (hbl.symm.trans hBytes)
          simp [hnil, hHeadLen] at hlen; omega
        cases hrl : restB with
        | nil => exact absurd hrl hRestNe
        | cons nextB restB' =>
          have hIdxLt5Bv : decide (s.txIndex < 5#3) = true := by
            simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat]; omega
          have hIdxNe5Bv : (s.txIndex != 5#3) = true := by simp [hIdxEq5]
          have hIdxEq5F : (s.txIndex == 5#3) = false := by simp [hIdxEq5]
          have hIdxNext : (s.txIndex + 1#3).toNat = s.txIndex.toNat + 1 := by
            rw [BitVec.toNat_add]; simp; omega
          have hDropNext : nextB :: restB' = (hwReplyBytes s).drop s.txIndex.toNat := by
            have h1 : (curB :: nextB :: restB') = (hwReplyBytes s).drop (s.txIndex.toNat - 1) := by
              rw [← hrl, ← hbl, hBytes]
            have h2 := congrArg List.tail h1
            simp only [List.tail_cons, List.tail_drop] at h2
            rwa [show s.txIndex.toNat - 1 + 1 = s.txIndex.toNat by omega] at h2
          -- Show the selected byte equals nextB
          let txSel : BitVec 8 :=
            if s.txIndex == 1#3 then rkindExpand s.rkind
            else if s.txIndex == 2#3 then s.rlow
            else if s.txIndex == 3#3 then (0#7 ++ BitVec.ofBool s.rhigh)
            else if s.txIndex == 4#3 then s.rcrc
            else 0#8
          have hSelEq : txSel.toNat = nextB := by
            have hidxCases : s.txIndex = 1#3 ∨ s.txIndex = 2#3 ∨ s.txIndex = 3#3 ∨ s.txIndex = 4#3 := by
              have : s.txIndex.toNat = 1 ∨ s.txIndex.toNat = 2 ∨ s.txIndex.toNat = 3 ∨ s.txIndex.toNat = 4 := by omega
              rcases this with h | h | h | h
              · left; exact BitVec.eq_of_toNat_eq (by simpa using h)
              · right; left; exact BitVec.eq_of_toNat_eq (by simpa using h)
              · right; right; left; exact BitVec.eq_of_toNat_eq (by simpa using h)
              · right; right; right; exact BitVec.eq_of_toNat_eq (by simpa using h)
            rcases hidxCases with h | h | h | h
            · rw [h] at hDropNext; simp [hwReplyBytes] at hDropNext; simp [txSel, h, hDropNext.1]
            · rw [h] at hDropNext; simp [hwReplyBytes] at hDropNext; simp [txSel, h, hDropNext.1]
            · rw [h] at hDropNext; simp [hwReplyBytes] at hDropNext
              cases hr : s.rhigh <;> simp [txSel, h, hr, hDropNext.1]
            · rw [h] at hDropNext; simp [hwReplyBytes] at hDropNext
              have hc4 := hCrc (by rw [h]; decide)
              simp [txSel, h, hc4, hDropNext.1]
          unfold TxRefines svcTxStep
          simp only [hSend, hClk, Bool.not_true, Bool.and_false, Bool.false_and, Bool.not_false,
                     Bool.true_and, Bool.false_or, Bool.or_false, hIdxLt5Bv, hIdxNe5Bv, hIdxEq5F,
                     ↓reduceIte, Bool.false_eq_true, show (0 == 10 * tpBitClocks) = false from rfl]
          refine ⟨trivial, by omega, by omega, ?_, ?_, by decide, by decide, rfl, rfl, ?_⟩
          · rw [hIdxNext, Nat.add_sub_cancel]; exact hDropNext
          · intro _
            by_cases h1 : s.txIndex = 1#3
            · simp only [h1, beq_self_eq_true, ↓reduceIte]; exact hCrc4
            · have hne1 : (s.txIndex == 1#3) = false := by simp [h1]
              have hge2 : s.txIndex.toNat ≥ 2 := by
                have : s.txIndex.toNat ≠ 1 := fun h' => h1 (BitVec.eq_of_toNat_eq (by simpa using h'))
                omega
              simp only [hne1, Bool.false_eq_true, ↓reduceIte]
              exact hCrc hge2
          · intro k hk
            simp only [List.getD_cons_zero]
            have hb := txShift_load_bits txSel k hk
            rw [hSelEq] at hb
            simpa [txSel] using hb
    · -- Mid-byte (t.clock < 10 * tpBitClocks): s.txBusy = true
      have hneEnd : (t.clock == 10 * tpBitClocks) = false := by simp [hEnd]
      rw [hneEnd] at hClk
      simp only [Bool.false_eq_true, ↓reduceIte] at hClk
      rcases hClk with ⟨hBusy, hClkLt, hBit, hCnt, hSh⟩
      simp only [hClkLt, ↓reduceIte]
      have hCrcNext : (s.txIndex.toNat ≥ 2 →
          (if s.txIndex == 1#3 then
            crc8ByteBv (crc8ByteBv (crc8ByteBv (crc8ByteBv 0#8 0x5A#8) (rkindExpand s.rkind)) s.rlow)
              (0#7 ++ BitVec.ofBool s.rhigh)
           else s.rcrc).toNat =
          tpCrc [0x5A, (rkindExpand s.rkind).toNat, s.rlow.toNat, if s.rhigh then 1 else 0] 0) := by
        intro hge2
        have hne1 : (s.txIndex == 1#3) = false := by
          have : s.txIndex ≠ 1#3 := fun h1 => by rw [h1] at hge2; simp at hge2
          simp [this]
        simp only [hne1, Bool.false_eq_true, ↓reduceIte]
        exact hCrc hge2
      by_cases hCnt0 : s.txCnt = 0#8
      · -- End of current bit period (t.clock % 234 == 233)
        have hMod233 : t.clock % tpBitClocks = tpBitClocks - 1 := by
          rw [hCnt0] at hCnt; simp [tpBitClocks] at hCnt ⊢; omega
        by_cases hBit9 : s.txBit = 9#4
        · -- Finishing stop bit -> next clock = 10 * 234, txBusy becomes false!
          have hClkNext : t.clock + 1 = 10 * tpBitClocks := by
            rw [hBit9] at hBit; simp [tpBitClocks] at hBit hMod233 ⊢; omega
          unfold TxRefines svcTxStep
          simp only [hSend, hBusy, hCnt0, hBit9, Bool.not_true, Bool.and_false, Bool.false_and,
                     Bool.or_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                     hClkNext, beq_self_eq_true]
          exact ⟨trivial, hIdx1, hIdx5, by rwa [← hbl], hCrcNext, trivial⟩
        · -- Advance to next bit (txBit + 1, txCnt := 233, shift right with 1 at MSB)
          have hBitLt9 : s.txBit.toNat < 9 := by
            have hle9 : t.clock / tpBitClocks ≤ 9 := by simp [tpBitClocks] at hClkLt ⊢; omega
            have hne9 : s.txBit.toNat ≠ 9 := fun h9 => hBit9 (BitVec.eq_of_toNat_eq (by simpa using h9))
            omega
          have hClkNextLt : t.clock + 1 < 10 * tpBitClocks := by
            simp [tpBitClocks] at hBit hMod233 hBitLt9 ⊢; omega
          have hNe10 : (t.clock + 1 == 10 * tpBitClocks) = false := by
            have : t.clock + 1 ≠ 10 * tpBitClocks := by omega
            simp [this]
          have hBitNe9Bv : (s.txBit != 9#4) = true := by simp [hBit9]
          have hBitEq9Bv : (s.txBit == 9#4) = false := by simp [hBit9]
          unfold TxRefines svcTxStep
          simp only [hSend, hBusy, hCnt0, hBitNe9Bv, hBitEq9Bv, Bool.not_true, Bool.and_false,
                     Bool.false_and, Bool.or_false, bne_self_eq_false,
                     Bool.false_eq_true, ↓reduceIte, hNe10]
          refine ⟨trivial, hIdx1, hIdx5, by rwa [← hbl], hCrcNext, trivial, hClkNextLt, ?_, ?_, ?_⟩
          · rw [BitVec.toNat_add]; simp [tpBitClocks] at hBit hMod233 hBitLt9 ⊢; omega
          · simp [tpBitClocks] at hMod233 ⊢; omega
          · intro k hk
            simp only [List.getD_cons_zero]
            have hNextBit : (s.txBit + 1#4).toNat = s.txBit.toNat + 1 := by
              rw [BitVec.toNat_add]; simp; omega
            rw [hNextBit]
            have hShCur : ∀ k' < 9, s.txShift.getLsbD k' =
                if s.txBit.toNat + k' == 0 then false
                else if s.txBit.toNat + k' ≤ 8 then curB.testBit (s.txBit.toNat + k' - 1) else true := by
              intro k' hk'; simpa [hbl] using hSh k' hk'
            exact txShift_shift_bits s.txShift s.txBit.toNat curB hShCur k hk
      · -- Mid-bit (s.txCnt > 0): decrement txCnt, keep txBit & txShift
        have hCntNe0 : (s.txCnt != 0#8) = true := by simp [hCnt0]
        have hCntPos : s.txCnt.toNat > 0 := by
          have : s.txCnt.toNat ≠ 0 := fun h0 => hCnt0 (BitVec.eq_of_toNat_eq (by simpa using h0))
          omega
        have hModLt : t.clock % tpBitClocks < tpBitClocks - 1 := by
          simp [tpBitClocks] at hCnt hCntPos ⊢; omega
        have hClkNextLt : t.clock + 1 < 10 * tpBitClocks := by
          simp [tpBitClocks] at hClkLt hModLt ⊢; omega
        have hNe10 : (t.clock + 1 == 10 * tpBitClocks) = false := by
          have : t.clock + 1 ≠ 10 * tpBitClocks := by omega
          simp [this]
        have hSub1 : (s.txCnt - 1#8).toNat = s.txCnt.toNat - 1 := by
          have hlt : s.txCnt.toNat < 256 := s.txCnt.isLt
          rw [BitVec.toNat_sub]; simp; omega
        unfold TxRefines svcTxStep
        simp only [hSend, hBusy, hCntNe0, Bool.not_true, Bool.and_false, Bool.false_and,
                   Bool.or_false, Bool.false_eq_true, ↓reduceIte, hNe10]
        refine ⟨trivial, hIdx1, hIdx5, by rwa [← hbl], hCrcNext, trivial, hClkNextLt, ?_, ?_, ?_⟩
        · simp [tpBitClocks] at hBit hModLt ⊢; omega
        · rw [hSub1]; simp [tpBitClocks] at hCnt hModLt ⊢; omega
        · intro k hk; simpa [hbl] using hSh k hk

/-- When `sp.tx = none` (so `s.sending = false ∧ s.txBusy = false`) and `respond = true`,
    `svcTxStep` initiates `tpReply kindByte.toNat respTok.toNat`! -/
theorem txRefines_start_reply {s : SvcTxRegs} (hIdle : TxRefines s none)
    (rxValid : Bool) (rxByte : BitVec 8) (coreBusy coreDone : Bool) (coreWinner : BitVec 9)
    (hResp : (svcCombEval s rxValid rxByte coreBusy coreDone coreWinner).respond = true)
    (hNoClearDone : coreDone = true → (svcCombEval s rxValid rxByte coreBusy coreDone coreWinner).permit = true) :
    let out := svcCombEval s rxValid rxByte coreBusy coreDone coreWinner
    let clear := !out.permit
    let wellFormed := (s.checksum == rxByte) && ((s.highByte &&& 0xF0#8) == 0#8) && (s.opcode ≤ 2#8)
    let kindByte : BitVec 8 :=
      if clear then 0x82#8
      else if coreDone then 0x81#8
      else if !wellFormed then 0xCF#8
      else if out.appendOk then 0x80#8
      else 0xC0#8 ||| s.opcode
    let tok : Nat := if coreDone then coreWinner.toNat else 0
    TxRefines (svcTxStep s rxValid rxByte coreBusy coreDone coreWinner)
      (some { bytes := tpFrame 0x5A kindByte.toNat tok, clock := 0 }) := by
  rcases hIdle with ⟨hSend, hBusy⟩
  have hKindValid :
      let out := svcCombEval s rxValid rxByte coreBusy coreDone coreWinner
      let clear := !out.permit
      let wellFormed := (s.checksum == rxByte) && ((s.highByte &&& 0xF0#8) == 0#8) && (s.opcode ≤ 2#8)
      let k : BitVec 8 :=
        if clear then 0x82#8 else if coreDone then 0x81#8 else if !wellFormed then 0xCF#8
        else if out.appendOk then 0x80#8 else 0xC0#8 ||| s.opcode
      rkindExpand (rkindCompress k) = k := by
    dsimp only
    split
    · decide
    · split
      · decide
      · split
        · decide
        · split
          · decide
          · rename_i hwf _
            have hop : s.opcode ≤ 2#8 := by
              by_cases h : s.opcode ≤ 2#8
              · exact h
              · exact absurd (by simp [h]) hwf
            have hopCases : s.opcode = 0#8 ∨ s.opcode = 1#8 ∨ s.opcode = 2#8 := by
              have hle : s.opcode.toNat ≤ 2 := by simpa [BitVec.le_def] using hop
              have : s.opcode.toNat = 0 ∨ s.opcode.toNat = 1 ∨ s.opcode.toNat = 2 := by omega
              rcases this with h | h | h
              · left; exact BitVec.eq_of_toNat_eq (by simpa using h)
              · right; left; exact BitVec.eq_of_toNat_eq (by simpa using h)
              · right; right; exact BitVec.eq_of_toNat_eq (by simpa using h)
            rcases hopCases with h | h | h <;> simp [h] <;> decide
  have _ := hNoClearDone
  unfold TxRefines svcTxStep
  simp only [hSend, Bool.not_false, Bool.and_true, Bool.not_not] at hResp hKindValid
  dsimp only at hResp hKindValid ⊢
  simp only [hSend, hBusy, Bool.not_false, Bool.and_true, Bool.not_not, hResp, Bool.true_or, ↓reduceIte,
             show (0 == 10 * tpBitClocks) = false from rfl]
  refine ⟨trivial, by decide, by decide, ?_, (fun h => by simp at h), trivial, by decide, rfl, rfl, ?_⟩
  · -- Show tpFrame 0x5A kindByte.toNat tok = hwReplyBytes s'
    have hLow : ((if coreDone = true then coreWinner else 0#9).truncate 8).toNat =
        (if coreDone = true then coreWinner.toNat else 0) % 256 := by
      cases coreDone <;> simp [BitVec.truncate, BitVec.toNat_setWidth]
    have hHigh : (if (if coreDone = true then coreWinner else 0#9).getLsbD 8 = true then 1 else 0) =
        (if coreDone = true then coreWinner.toNat else 0) / 256 := by
      cases coreDone
      · simp
      · simp only [↓reduceIte]
        have hlt : coreWinner.toNat < 512 := coreWinner.isLt
        have hbit : coreWinner.getLsbD 8 = coreWinner.toNat.testBit 8 := (BitVec.testBit_toNat coreWinner (i := 8)).symm
        rw [hbit, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : coreWinner.toNat / 2 ^ 8 = 0 ∨ coreWinner.toNat / 2 ^ 8 = 1 := by omega
        rcases hdiv with h | h <;> simp [h]
    have hHeadEq : ∀ (k1 k2 : Nat) (l1 l2 h1 h2 : Nat), k1 = k2 → l1 = l2 → h1 = h2 →
        let a := [90, k1, l1, h1]; let b := [90, k2, l2, h2]
        a ++ [tpCrc a 0] = (b ++ [tpCrc b 0]).drop (1 - 1) := by
      intro k1 k2 l1 l2 h1 h2 hk hl hh; subst hk; subst hl; subst hh; rfl
    exact hHeadEq _ _ _ _ _ _ (congrArg BitVec.toNat hKindValid.symm) hLow.symm hHigh.symm
  · intro k hk
    have h0 : ∀ a b, (tpFrame 90 a b).getD 0 0 = 90 := fun _ _ => rfl
    rw [h0]
    simpa using txShift_load_bits 0x5A#8 k hk

/-! ## Part 7: `tape_ram` (`SDPX9B`) Step Refinement -/

theorem sdpbWriteRangeAux_size (mem : Array Bit4) (base : Nat) (di : Array Bit4) (diOff k rem : Nat) :
    (sdpbWriteRangeAux mem base di diOff k rem).size = mem.size := by
  induction rem generalizing mem k with
  | zero => rfl
  | succ r ih =>
    unfold sdpbWriteRangeAux
    rw [ih]
    split <;> simp

theorem sdpbWriteRange_size (mem : Array Bit4) (base : Nat) (di : Array Bit4) (diOff count : Nat) :
    (sdpbWriteRange mem base di diOff count).size = mem.size :=
  sdpbWriteRangeAux_size mem base di diOff 0 count

theorem sdpbWriteRangeAux_getD (mem : Array Bit4) (base : Nat) (di : Array Bit4) (diOff k rem idx : Nat)
    (hidx : idx < mem.size) :
    (sdpbWriteRangeAux mem base di diOff k rem).getD idx .x =
      if base + k ≤ idx ∧ idx < base + k + rem then di.getD (diOff + (idx - base)) .x
      else mem.getD idx .x := by
  induction rem generalizing mem k with
  | zero =>
    unfold sdpbWriteRangeAux
    have hnot : ¬(base + k ≤ idx ∧ idx < base + k + 0) := by omega
    simp only [hnot, ↓reduceIte]
  | succ r ih =>
    unfold sdpbWriteRangeAux
    have hsz : (if base + k < mem.size then mem.set! (base + k) (di.getD (diOff + k) .x) else mem).size = mem.size := by
      split <;> simp
    rw [ih _ (k + 1) (by omega)]
    by_cases hhi : base + (k + 1) ≤ idx ∧ idx < base + (k + 1) + r
    · have h1 : base + k ≤ idx ∧ idx < base + k + (r + 1) := by omega
      simp [hhi, h1]
    · by_cases heq : idx = base + k
      · subst heq
        have h1 : base + k ≤ base + k ∧ base + k < base + k + (r + 1) := by omega
        simp only [hhi, h1, ↓reduceIte, hidx, Nat.add_sub_cancel_left]
        simp [Array.getD, hidx]
      · have h1 : ¬(base + k ≤ idx ∧ idx < base + k + (r + 1)) := by omega
        simp only [hhi, h1, ↓reduceIte]
        split
        · simp [Array.getD, hidx, Ne.symm heq]
        · rfl

theorem sdpbWriteRange_getD (mem : Array Bit4) (base : Nat) (di : Array Bit4) (diOff count idx : Nat)
    (hidx : idx < mem.size) :
    (sdpbWriteRange mem base di diOff count).getD idx .x =
      if base ≤ idx ∧ idx < base + count then di.getD (diOff + (idx - base)) .x
      else mem.getD idx .x := by
  simpa [sdpbWriteRange] using sdpbWriteRangeAux_getD mem base di diOff 0 count idx hidx

private theorem bitsToOptionNatAux_ofBool_step (arr : Array Bit4) (i acc : Nat) (b : Bool)
    (hi : i < arr.size) (h : arr[i] = Bit4.ofBool b) :
    Bit4.bitsToOptionNatAux arr i acc =
      Bit4.bitsToOptionNatAux arr (i + 1) (if b then acc ||| (1 <<< i) else acc) := by
  rw [Bit4.bitsToOptionNatAux]; simp only [hi, ↓reduceDIte, h]; cases b <;> rfl

private theorem bitsToOptionNatAux_zero_step (arr : Array Bit4) (i acc : Nat)
    (hi : i < arr.size) (h : arr[i] = .zero) :
    Bit4.bitsToOptionNatAux arr i acc = Bit4.bitsToOptionNatAux arr (i + 1) acc := by
  rw [Bit4.bitsToOptionNatAux]; simp only [hi, ↓reduceDIte, h]

private theorem bitsToOptionNatAux_done (arr : Array Bit4) (i acc : Nat) (hi : ¬(i < arr.size)) :
    Bit4.bitsToOptionNatAux arr i acc = some acc := by
  rw [Bit4.bitsToOptionNatAux]; simp only [hi, ↓reduceDIte]

private theorem bitsToOptionNat_array8_zeroPad3 (bv : BitVec 8) :
    Bit4.bitsToOptionNat
      #[Bit4.ofBool (bv.getLsbD 0), Bit4.ofBool (bv.getLsbD 1), Bit4.ofBool (bv.getLsbD 2),
        Bit4.ofBool (bv.getLsbD 3), Bit4.ofBool (bv.getLsbD 4), Bit4.ofBool (bv.getLsbD 5),
        Bit4.ofBool (bv.getLsbD 6), Bit4.ofBool (bv.getLsbD 7), .zero, .zero, .zero] =
    some bv.toNat := by
  unfold Bit4.bitsToOptionNat
  rw [bitsToOptionNatAux_ofBool_step _ 0 _ (bv.getLsbD 0) (by simp) rfl]
  rw [bitsToOptionNatAux_ofBool_step _ 1 _ (bv.getLsbD 1) (by simp) rfl]
  rw [bitsToOptionNatAux_ofBool_step _ 2 _ (bv.getLsbD 2) (by simp) rfl]
  rw [bitsToOptionNatAux_ofBool_step _ 3 _ (bv.getLsbD 3) (by simp) rfl]
  rw [bitsToOptionNatAux_ofBool_step _ 4 _ (bv.getLsbD 4) (by simp) rfl]
  rw [bitsToOptionNatAux_ofBool_step _ 5 _ (bv.getLsbD 5) (by simp) rfl]
  rw [bitsToOptionNatAux_ofBool_step _ 6 _ (bv.getLsbD 6) (by simp) rfl]
  rw [bitsToOptionNatAux_ofBool_step _ 7 _ (bv.getLsbD 7) (by simp) rfl]
  rw [bitsToOptionNatAux_zero_step _ 8 _ (by simp) rfl]
  rw [bitsToOptionNatAux_zero_step _ 9 _ (by simp) rfl]
  rw [bitsToOptionNatAux_zero_step _ 10 _ (by simp) rfl]
  rw [bitsToOptionNatAux_done _ 11 _ (by simp)]
  congr 1
  have h256 : ∀ (x : BitVec 8),
      (let a0 := if x.getLsbD 0 then 0 ||| 1 <<< 0 else 0
       let a1 := if x.getLsbD 1 then a0 ||| 1 <<< 1 else a0
       let a2 := if x.getLsbD 2 then a1 ||| 1 <<< 2 else a1
       let a3 := if x.getLsbD 3 then a2 ||| 1 <<< 3 else a2
       let a4 := if x.getLsbD 4 then a3 ||| 1 <<< 4 else a3
       let a5 := if x.getLsbD 5 then a4 ||| 1 <<< 5 else a4
       let a6 := if x.getLsbD 6 then a5 ||| 1 <<< 6 else a5
       if x.getLsbD 7 then a6 ||| 1 <<< 7 else a6) = x.toNat := by decide
  exact h256 bv

private theorem bitsToOptionNat_array7_zeroPad4 (bv : BitVec 7) :
    Bit4.bitsToOptionNat
      #[Bit4.ofBool (bv.getLsbD 0), Bit4.ofBool (bv.getLsbD 1), Bit4.ofBool (bv.getLsbD 2),
        Bit4.ofBool (bv.getLsbD 3), Bit4.ofBool (bv.getLsbD 4), Bit4.ofBool (bv.getLsbD 5),
        Bit4.ofBool (bv.getLsbD 6), .zero, .zero, .zero, .zero] =
    some bv.toNat := by
  unfold Bit4.bitsToOptionNat
  rw [bitsToOptionNatAux_ofBool_step _ 0 _ (bv.getLsbD 0) (by simp) rfl]
  rw [bitsToOptionNatAux_ofBool_step _ 1 _ (bv.getLsbD 1) (by simp) rfl]
  rw [bitsToOptionNatAux_ofBool_step _ 2 _ (bv.getLsbD 2) (by simp) rfl]
  rw [bitsToOptionNatAux_ofBool_step _ 3 _ (bv.getLsbD 3) (by simp) rfl]
  rw [bitsToOptionNatAux_ofBool_step _ 4 _ (bv.getLsbD 4) (by simp) rfl]
  rw [bitsToOptionNatAux_ofBool_step _ 5 _ (bv.getLsbD 5) (by simp) rfl]
  rw [bitsToOptionNatAux_ofBool_step _ 6 _ (bv.getLsbD 6) (by simp) rfl]
  rw [bitsToOptionNatAux_zero_step _ 7 _ (by simp) rfl]
  rw [bitsToOptionNatAux_zero_step _ 8 _ (by simp) rfl]
  rw [bitsToOptionNatAux_zero_step _ 9 _ (by simp) rfl]
  rw [bitsToOptionNatAux_zero_step _ 10 _ (by simp) rfl]
  rw [bitsToOptionNatAux_done _ 11 _ (by simp)]
  congr 1
  have h128 : ∀ (x : BitVec 7),
      (let a0 := if x.getLsbD 0 then 0 ||| 1 <<< 0 else 0
       let a1 := if x.getLsbD 1 then a0 ||| 1 <<< 1 else a0
       let a2 := if x.getLsbD 2 then a1 ||| 1 <<< 2 else a1
       let a3 := if x.getLsbD 3 then a2 ||| 1 <<< 3 else a2
       let a4 := if x.getLsbD 4 then a3 ||| 1 <<< 4 else a3
       let a5 := if x.getLsbD 5 then a4 ||| 1 <<< 5 else a4
       if x.getLsbD 6 then a5 ||| 1 <<< 6 else a5) = x.toNat := by decide
  exact h128 bv

/-- Pure step theorem for `sdpx9bNext` on `tape_ram` (`SDPX9B`, `rst = 0`).
    Covers both memory writes (appending `wData` at `tape.length` when `tapeWe = true`)
    and synchronous Port-B reads (`tape[tapeAddr]` into `bpReg` when `tapeRead = true`). -/
theorem tapeRam_sdpx9bNext_refines (sb : Sdpx9bState) (tape : List Nat)
    (htape : TapeRamRefines sb tape)
    (tapeWe tapeRead : Bool) (wAddr : BitVec 8) (rAddr : BitVec 7) (wData : BitVec 9)
    (hWAddr : tapeWe = true → wAddr.toNat = tape.length ∧ tape.length < 129)
    (hRAddr : tapeRead = true → rAddr.toNat < tape.length) :
    let ada : Array Bit4 :=
      #[.zero, .zero, .zero,
        Bit4.ofBool (wAddr.getLsbD 0), Bit4.ofBool (wAddr.getLsbD 1), Bit4.ofBool (wAddr.getLsbD 2),
        Bit4.ofBool (wAddr.getLsbD 3), Bit4.ofBool (wAddr.getLsbD 4), Bit4.ofBool (wAddr.getLsbD 5),
        Bit4.ofBool (wAddr.getLsbD 6), Bit4.ofBool (wAddr.getLsbD 7), .zero, .zero, .zero]
    let adb : Array Bit4 :=
      #[.zero, .zero, .zero,
        Bit4.ofBool (rAddr.getLsbD 0), Bit4.ofBool (rAddr.getLsbD 1), Bit4.ofBool (rAddr.getLsbD 2),
        Bit4.ofBool (rAddr.getLsbD 3), Bit4.ofBool (rAddr.getLsbD 4), Bit4.ofBool (rAddr.getLsbD 5),
        Bit4.ofBool (rAddr.getLsbD 6), .zero, .zero, .zero, .zero]
    let di : Array Bit4 :=
      #[Bit4.ofBool (wData.getLsbD 0), Bit4.ofBool (wData.getLsbD 1), Bit4.ofBool (wData.getLsbD 2),
        Bit4.ofBool (wData.getLsbD 3), Bit4.ofBool (wData.getLsbD 4), Bit4.ofBool (wData.getLsbD 5),
        Bit4.ofBool (wData.getLsbD 6), Bit4.ofBool (wData.getLsbD 7), Bit4.ofBool (wData.getLsbD 8)]
    let sb' := sdpx9bNext sb (Bit4.ofBool tapeWe) (Bit4.ofBool tapeRead) .zero ada adb di
    TapeRamRefines sb' (if tapeWe then tape ++ [wData.toNat] else tape) ∧
    (tapeRead = true → ∀ b < 9,
      sb'.bpReg.getD b .x = Bit4.ofBool ((tape.getD rAddr.toNat 0).testBit b)) := by
  rcases htape with ⟨hMemSz, hBpSz, hLen, hSlots⟩
  dsimp only
  have hBpSz' : (sdpx9bNext sb (Bit4.ofBool tapeWe) (Bit4.ofBool tapeRead) .zero
      #[.zero, .zero, .zero,
        Bit4.ofBool (wAddr.getLsbD 0), Bit4.ofBool (wAddr.getLsbD 1), Bit4.ofBool (wAddr.getLsbD 2),
        Bit4.ofBool (wAddr.getLsbD 3), Bit4.ofBool (wAddr.getLsbD 4), Bit4.ofBool (wAddr.getLsbD 5),
        Bit4.ofBool (wAddr.getLsbD 6), Bit4.ofBool (wAddr.getLsbD 7), .zero, .zero, .zero]
      #[.zero, .zero, .zero,
        Bit4.ofBool (rAddr.getLsbD 0), Bit4.ofBool (rAddr.getLsbD 1), Bit4.ofBool (rAddr.getLsbD 2),
        Bit4.ofBool (rAddr.getLsbD 3), Bit4.ofBool (rAddr.getLsbD 4), Bit4.ofBool (rAddr.getLsbD 5),
        Bit4.ofBool (rAddr.getLsbD 6), .zero, .zero, .zero, .zero]
      #[Bit4.ofBool (wData.getLsbD 0), Bit4.ofBool (wData.getLsbD 1), Bit4.ofBool (wData.getLsbD 2),
        Bit4.ofBool (wData.getLsbD 3), Bit4.ofBool (wData.getLsbD 4), Bit4.ofBool (wData.getLsbD 5),
        Bit4.ofBool (wData.getLsbD 6), Bit4.ofBool (wData.getLsbD 7), Bit4.ofBool (wData.getLsbD 8)]).bpReg.size = 9 := by
    unfold sdpx9bNext
    cases tapeRead
    · simpa [Bit4.ofBool] using hBpSz
    · have hex : (#[.zero, .zero, .zero,
        Bit4.ofBool (rAddr.getLsbD 0), Bit4.ofBool (rAddr.getLsbD 1), Bit4.ofBool (rAddr.getLsbD 2),
        Bit4.ofBool (rAddr.getLsbD 3), Bit4.ofBool (rAddr.getLsbD 4), Bit4.ofBool (rAddr.getLsbD 5),
        Bit4.ofBool (rAddr.getLsbD 6), .zero, .zero, .zero, .zero] : Array Bit4).extract 3 14 =
        #[Bit4.ofBool (rAddr.getLsbD 0), Bit4.ofBool (rAddr.getLsbD 1), Bit4.ofBool (rAddr.getLsbD 2),
          Bit4.ofBool (rAddr.getLsbD 3), Bit4.ofBool (rAddr.getLsbD 4), Bit4.ofBool (rAddr.getLsbD 5),
          Bit4.ofBool (rAddr.getLsbD 6), .zero, .zero, .zero, .zero] := rfl
      rw [show Bit4.ofBool true = .one from rfl]
      dsimp only
      rw [hex, bitsToOptionNat_array7_zeroPad4]
      simp
  constructor
  · cases tapeWe
    · -- No write: mem unchanged!
      refine ⟨hMemSz, hBpSz', hLen, hSlots⟩
    · -- Write wData at tape.length
      rcases hWAddr rfl with ⟨hWA, hLt129⟩
      have hexA : (#[.zero, .zero, .zero,
        Bit4.ofBool (wAddr.getLsbD 0), Bit4.ofBool (wAddr.getLsbD 1), Bit4.ofBool (wAddr.getLsbD 2),
        Bit4.ofBool (wAddr.getLsbD 3), Bit4.ofBool (wAddr.getLsbD 4), Bit4.ofBool (wAddr.getLsbD 5),
        Bit4.ofBool (wAddr.getLsbD 6), Bit4.ofBool (wAddr.getLsbD 7), .zero, .zero, .zero] : Array Bit4).extract 3 14 =
        #[Bit4.ofBool (wAddr.getLsbD 0), Bit4.ofBool (wAddr.getLsbD 1), Bit4.ofBool (wAddr.getLsbD 2),
          Bit4.ofBool (wAddr.getLsbD 3), Bit4.ofBool (wAddr.getLsbD 4), Bit4.ofBool (wAddr.getLsbD 5),
          Bit4.ofBool (wAddr.getLsbD 6), Bit4.ofBool (wAddr.getLsbD 7), .zero, .zero, .zero] := rfl
      have hMemEq : (sdpx9bNext sb (Bit4.ofBool true) (Bit4.ofBool tapeRead) .zero
          #[.zero, .zero, .zero,
            Bit4.ofBool (wAddr.getLsbD 0), Bit4.ofBool (wAddr.getLsbD 1), Bit4.ofBool (wAddr.getLsbD 2),
            Bit4.ofBool (wAddr.getLsbD 3), Bit4.ofBool (wAddr.getLsbD 4), Bit4.ofBool (wAddr.getLsbD 5),
            Bit4.ofBool (wAddr.getLsbD 6), Bit4.ofBool (wAddr.getLsbD 7), .zero, .zero, .zero]
          #[.zero, .zero, .zero,
            Bit4.ofBool (rAddr.getLsbD 0), Bit4.ofBool (rAddr.getLsbD 1), Bit4.ofBool (rAddr.getLsbD 2),
            Bit4.ofBool (rAddr.getLsbD 3), Bit4.ofBool (rAddr.getLsbD 4), Bit4.ofBool (rAddr.getLsbD 5),
            Bit4.ofBool (rAddr.getLsbD 6), .zero, .zero, .zero, .zero]
          #[Bit4.ofBool (wData.getLsbD 0), Bit4.ofBool (wData.getLsbD 1), Bit4.ofBool (wData.getLsbD 2),
            Bit4.ofBool (wData.getLsbD 3), Bit4.ofBool (wData.getLsbD 4), Bit4.ofBool (wData.getLsbD 5),
            Bit4.ofBool (wData.getLsbD 6), Bit4.ofBool (wData.getLsbD 7), Bit4.ofBool (wData.getLsbD 8)]).mem =
          sdpbWriteRange sb.mem (tape.length * 9)
            #[Bit4.ofBool (wData.getLsbD 0), Bit4.ofBool (wData.getLsbD 1), Bit4.ofBool (wData.getLsbD 2),
              Bit4.ofBool (wData.getLsbD 3), Bit4.ofBool (wData.getLsbD 4), Bit4.ofBool (wData.getLsbD 5),
              Bit4.ofBool (wData.getLsbD 6), Bit4.ofBool (wData.getLsbD 7), Bit4.ofBool (wData.getLsbD 8)] 0 9 := by
        unfold sdpx9bNext
        dsimp only
        rw [hexA, bitsToOptionNat_array8_zeroPad3, hWA]
        rfl
      simp only [↓reduceIte]
      refine ⟨by rw [hMemEq, sdpbWriteRange_size, hMemSz], hBpSz', by simp; omega, ?_⟩
      intro a ha
      rw [hMemEq]
      by_cases hlt : a < tape.length
      · have hget : (tape ++ [wData.toNat])[a] = tape[a] := List.getElem_append_left hlt
        refine ⟨by rw [hget]; exact (hSlots a hlt).1, ?_⟩
        intro b hb
        rw [hget, sdpbWriteRange_getD _ _ _ _ _ _ (by omega)]
        have hnot : ¬(tape.length * 9 ≤ a * 9 + b ∧ a * 9 + b < tape.length * 9 + 9) := by omega
        simp only [hnot, ↓reduceIte]
        exact (hSlots a hlt).2 b hb
      · have haEq : a = tape.length := by simp at ha; omega
        subst haEq
        have hget : (tape ++ [wData.toNat])[tape.length] = wData.toNat := by
          rw [List.getElem_append_right (Nat.le_refl _)]; simp
        refine ⟨by rw [hget]; exact wData.isLt, ?_⟩
        intro b hb
        rw [hget, sdpbWriteRange_getD _ _ _ _ _ _ (by omega)]
        have hin : tape.length * 9 ≤ tape.length * 9 + b ∧ tape.length * 9 + b < tape.length * 9 + 9 := by omega
        simp only [hin, and_self, ↓reduceIte, Nat.add_sub_cancel_left, Nat.zero_add]
        have hdi : (#[Bit4.ofBool (wData.getLsbD 0), Bit4.ofBool (wData.getLsbD 1), Bit4.ofBool (wData.getLsbD 2),
              Bit4.ofBool (wData.getLsbD 3), Bit4.ofBool (wData.getLsbD 4), Bit4.ofBool (wData.getLsbD 5),
              Bit4.ofBool (wData.getLsbD 6), Bit4.ofBool (wData.getLsbD 7), Bit4.ofBool (wData.getLsbD 8)] : Array Bit4).getD b .x =
            Bit4.ofBool (wData.getLsbD b) := by
          match b with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
          | b + 9 => omega
        rw [hdi, BitVec.testBit_toNat]
  · -- Port B read
    intro hRd b hb
    subst hRd
    have hRaLt := hRAddr rfl
    have hexB : (#[.zero, .zero, .zero,
      Bit4.ofBool (rAddr.getLsbD 0), Bit4.ofBool (rAddr.getLsbD 1), Bit4.ofBool (rAddr.getLsbD 2),
      Bit4.ofBool (rAddr.getLsbD 3), Bit4.ofBool (rAddr.getLsbD 4), Bit4.ofBool (rAddr.getLsbD 5),
      Bit4.ofBool (rAddr.getLsbD 6), .zero, .zero, .zero, .zero] : Array Bit4).extract 3 14 =
      #[Bit4.ofBool (rAddr.getLsbD 0), Bit4.ofBool (rAddr.getLsbD 1), Bit4.ofBool (rAddr.getLsbD 2),
        Bit4.ofBool (rAddr.getLsbD 3), Bit4.ofBool (rAddr.getLsbD 4), Bit4.ofBool (rAddr.getLsbD 5),
        Bit4.ofBool (rAddr.getLsbD 6), .zero, .zero, .zero, .zero] := rfl
    unfold sdpx9bNext
    rw [show Bit4.ofBool true = .one from rfl]
    dsimp only
    rw [hexB, bitsToOptionNat_array7_zeroPad4]
    have hof : (Array.ofFn (n := 9) fun i => sb.mem.getD (rAddr.toNat * 9 + i.val) .x).getD b .x =
        sb.mem.getD (rAddr.toNat * 9 + b) .x := by
      simp [Array.getD, hb]
    rw [hof]
    have hg : tape.getD rAddr.toNat 0 = tape[rAddr.toNat] := by simp [List.getD, hRaLt]
    rw [hg]
    exact (hSlots rAddr.toNat hRaLt).2 b hb

/-! ## Part 8: Service-Wrapper Packet Parser & Dispatch Refinement (`tpPacket`, `tpKind`, `tpToken`, `tpDispatch`) -/

private theorem partial_bytes_match {s : SvcTxRegs} {sb : Sdpx9bState} {sp : ServiceState}
    (h : SvcTxRefines s sb sp) (h4 : sp.partial_.length = 4) (b : Nat) :
    let frame := sp.partial_ ++ [b]
    frame.getD 0 0 = 0xA5 ∧
    frame.getD 1 0 = s.opcode.toNat ∧
    frame.getD 2 0 = s.lowByte.toNat ∧
    frame.getD 3 0 = s.highByte.toNat ∧
    frame.getD 4 0 = b ∧
    frame.take 4 = sp.partial_ ∧
    tpCrc (frame.take 4) 0 = s.checksum.toNat := by
  rcases h with ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4p⟩
  have htake : (sp.partial_ ++ [b]).take 4 = sp.partial_ := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hg0 : (sp.partial_ ++ [b]).getD 0 0 = sp.partial_.getD 0 0 := by
    unfold List.getD; rw [List.getElem?_append_left (by omega)]
  have hg1 : (sp.partial_ ++ [b]).getD 1 0 = sp.partial_.getD 1 0 := by
    unfold List.getD; rw [List.getElem?_append_left (by omega)]
  have hg2 : (sp.partial_ ++ [b]).getD 2 0 = sp.partial_.getD 2 0 := by
    unfold List.getD; rw [List.getElem?_append_left (by omega)]
  have hg3 : (sp.partial_ ++ [b]).getD 3 0 = sp.partial_.getD 3 0 := by
    unfold List.getD; rw [List.getElem?_append_left (by omega)]
  have hg4 : (sp.partial_ ++ [b]).getD 4 0 = b := by
    unfold List.getD; rw [List.getElem?_append_right (by omega), h4]; rfl
  exact ⟨hg0.trans (h1 (by omega)).1, hg1.trans (h2 (by omega)).symm,
         hg2.trans (h3 (by omega)).symm, hg3.trans (h4p (by omega)).symm,
         hg4, htake, by rw [htake]; exact (h1 (by omega)).2.symm⟩

/-- Exact correspondence between hardware packet/command combinational signals (`svcCombEval`)
    and `Spec.tpPacket`, `Spec.tpKind`, `Spec.tpToken` when `sp.tx = none`! -/
theorem svcComb_matches_spec {s : SvcTxRegs} {sb : Sdpx9bState} {sp : ServiceState}
    (hSvc : SvcTxRefines s sb sp) (hTxNone : sp.tx = none)
    {r : RxRegs} (hRx : RxRefines r sp.rx)
    (coreBusy coreDone : Bool) (coreWinner : BitVec 9)
    (hDoneBusy : coreDone = true → coreBusy = true) :
    let out := svcCombEval s r.byteValid r.byteOut coreBusy coreDone coreWinner
    let pkt := (tpPacket sp.rx.byte sp.partial_).1
    let op := tpKind pkt
    let tok := tpToken pkt
    (out.permit = !(op == some .clear && tok == 0)) ∧
    (out.appendOk = (op == some .append && !coreBusy && tok < 512 && sp.tape.length < 128)) ∧
    (out.start = (op == some .step && !coreBusy && tok == 0 && !sp.tape.isEmpty && sp.tape.length ≤ 128)) ∧
    (out.appendOk = true → out.tapeWData.toNat = tok) ∧
    (out.start = true → out.lastPos.toNat = sp.tape.length - 1 ∧ s.cached.toNat = sp.cached) := by
  have hTxN := hSvc.2.1; rw [hTxNone] at hTxN
  rcases hTxN with ⟨hSend, _⟩
  have hLen := hSvc.2.2.1
  have hRxIdx := hSvc.2.2.2.2.2.1
  have hPartLe := hSvc.2.2.2.2.2.2.1
  have hRxV := hRx.2.2.2.2.2.2.1
  have hRxB := hRx.2.2.2.2.2.2.2
  cases hByte : sp.rx.byte with
  | none =>
    have hrv : r.byteValid = false := by rw [hRxV, hByte]; rfl
    simp [hSend, hrv, tpPacket, tpKind, tpToken]
  | some b =>
    have hrv : r.byteValid = true := by rw [hRxV, hByte]; rfl
    rcases hRxB b hByte with ⟨hByteEq, hBLt⟩
    by_cases h4 : sp.partial_.length = 4
    · have hIdx4 : s.rxIndex = 4#3 := BitVec.eq_of_toNat_eq (by rw [hRxIdx, h4]; rfl)
      have hNotEmpty : sp.partial_.isEmpty = false := by
        cases hp : sp.partial_ with | nil => simp [hp] at h4 | cons _ _ => rfl
      have hPkt : (tpPacket (some b) sp.partial_).1 = some (sp.partial_ ++ [b]) := by
        simp [tpPacket, hNotEmpty, h4]
      rcases partial_bytes_match hSvc h4 b with ⟨_, hb1, hb2, hb3, hb4, htake, hcrc⟩
      -- Helper equalities for wellFormed, argZero, argLt512, tok
      have hHiMask : ((s.highByte &&& 0xF0#8) == 0#8) = decide (s.highByte.toNat ≤ 15) := by
        have h256 : ∀ (x : BitVec 8), ((x &&& 0xF0#8) == 0#8) = decide (x.toNat ≤ 15) := by decide
        exact h256 s.highByte
      have hArg0 : (((s.highByte &&& 0x0F#8) == 0#8) && (s.lowByte == 0#8)) =
          decide (s.highByte.toNat % 16 = 0 ∧ s.lowByte.toNat = 0) := by
        have h1 : ∀ (x : BitVec 8), ((x &&& 0x0F#8) == 0#8) = decide (x.toNat % 16 = 0) := by decide
        have h2 : ∀ (y : BitVec 8), (y == 0#8) = decide (y.toNat = 0) := by decide
        rw [h1, h2]
        by_cases ha : s.highByte.toNat % 16 = 0 <;> by_cases hb : s.lowByte.toNat = 0 <;> simp [ha, hb]
      have hArgLt : ((s.highByte &&& 0x0E#8) == 0#8) = decide (s.highByte.toNat % 16 < 2) := by
        have h1 : ∀ (x : BitVec 8), ((x &&& 0x0E#8) == 0#8) = decide (x.toNat % 16 < 2) := by decide
        exact h1 s.highByte
      have hCrcEq : (s.checksum == r.byteOut) = decide (s.checksum.toNat = b) := by
        rw [← hByteEq]; cases h : (s.checksum == r.byteOut)
        · simp only [beq_eq_false_iff_ne] at h
          have : s.checksum.toNat ≠ r.byteOut.toNat := fun he => h (BitVec.eq_of_toNat_eq he)
          simp [this]
        · simp only [beq_iff_eq] at h; simp [h]
      have hOpLe : decide (s.opcode ≤ 2#8) = decide (s.opcode.toNat ≤ 2) := by
        simp [BitVec.le_def]
      have hLenLt : decide (s.length < 128#8) = decide (sp.tape.length < 128) := by
        simp [BitVec.lt_def, hLen]
      have hLenLe : decide (s.length ≤ 128#8) = decide (sp.tape.length ≤ 128) := by
        simp [BitVec.le_def, hLen]
      have hLenNe0 : (s.length != 0#8) = !sp.tape.isEmpty := by
        cases ht : sp.tape with
        | nil =>
          have : s.length = 0#8 := BitVec.eq_of_toNat_eq (by rw [hLen, ht]; rfl)
          simp [this]
        | cons _ _ =>
          have : s.length ≠ 0#8 := fun h0 => by rw [h0] at hLen; simp [ht] at hLen
          have hb : (s.length == 0#8) = false := beq_eq_false_iff_ne.mpr this
          simp [bne, hb]
      have hTokEq : tpToken (some (sp.partial_ ++ [b])) = s.lowByte.toNat + 256 * s.highByte.toNat := by
        unfold tpToken; dsimp only; rw [hb2, hb3]
      have hWF :
          ((s.checksum == r.byteOut) && ((s.highByte &&& 0xF0#8) == 0#8) && decide (s.opcode ≤ 2#8)) =
          !(tpCrc ((sp.partial_ ++ [b]).take 4) 0 != (sp.partial_ ++ [b]).getD 4 0 ||
            decide ((sp.partial_ ++ [b]).getD 3 0 > 15) ||
            decide ((sp.partial_ ++ [b]).getD 1 0 > 2)) := by
        rw [hCrcEq, hHiMask, hOpLe, hcrc, hb4, hb3, hb1]
        by_cases hc : s.checksum.toNat = b <;> by_cases hh : s.highByte.toNat ≤ 15 <;>
          by_cases ho : s.opcode.toNat ≤ 2 <;> simp [hc, hh, ho, show ¬(s.highByte.toNat > 15) ↔ s.highByte.toNat ≤ 15 by omega,
            show ¬(s.opcode.toNat > 2) ↔ s.opcode.toNat ≤ 2 by omega] <;> omega
      have hOp0 : (s.opcode == 0#8) = decide (s.opcode.toNat = 0) := by
        have h : ∀ (x : BitVec 8), (x == 0#8) = decide (x.toNat = 0) := by decide
        exact h s.opcode
      have hOp1 : (s.opcode == 1#8) = decide (s.opcode.toNat = 1) := by
        have h : ∀ (x : BitVec 8), (x == 1#8) = decide (x.toNat = 1) := by decide
        exact h s.opcode
      have hOp2 : (s.opcode == 2#8) = decide (s.opcode.toNat = 2) := by
        have h : ∀ (x : BitVec 8), (x == 2#8) = decide (x.toNat = 2) := by decide
        exact h s.opcode
      dsimp only
      rw [hPkt]
      -- Now match each of the 5 conjuncts cleanly!
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- permit = !(op == some .clear && tok == 0)
        simp only [hSend, hrv, hIdx4, Bool.not_false, Bool.and_true, beq_self_eq_true,
                   hWF, hOp2, hArg0, tpKind, hTokEq]
        rw [hb1, hb3, hb4, hcrc]
        by_cases hwf : s.checksum.toNat = b ∧ s.highByte.toNat ≤ 15 ∧ s.opcode.toNat ≤ 2
        · rcases hwf with ⟨hc, hh, ho⟩
          have hcond : (s.checksum.toNat != b || decide (s.highByte.toNat > 15) || decide (s.opcode.toNat > 2)) = false := by
            have h1 : ¬(s.highByte.toNat > 15) := by omega
            have h2 : ¬(s.opcode.toNat > 2) := by omega
            simp [hc, h1, h2]
          simp only [hcond, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          have hoCases : s.opcode.toNat = 0 ∨ s.opcode.toNat = 1 ∨ s.opcode.toNat = 2 := by omega
          rcases hoCases with h0 | h1 | h2
          · simp only [h0, show decide (0 = 2) = false from rfl, Bool.false_and]
            have hm : (some CmdKind.append == some CmdKind.clear) = false := rfl
            simp [hm]
          · simp only [h1, show decide (1 = 2) = false from rfl, Bool.false_and]
            have hm : (some CmdKind.step == some CmdKind.clear) = false := rfl
            simp [hm]
          · simp only [h2, decide_true, Bool.true_and]
            have heqC : (some CmdKind.clear == some CmdKind.clear) = true := rfl
            rw [heqC]; simp only [Bool.true_and]
            have : (s.highByte.toNat % 16 = 0 ∧ s.lowByte.toNat = 0) ↔ (s.lowByte.toNat + 256 * s.highByte.toNat = 0) := by omega
            by_cases hz : s.lowByte.toNat + 256 * s.highByte.toNat = 0
            · have hz' := this.mpr hz
              rw [decide_eq_true hz', beq_iff_eq.mpr hz]
            · have hz' : ¬(s.highByte.toNat % 16 = 0 ∧ s.lowByte.toNat = 0) := fun h => hz (this.mp h)
              have hne : (s.lowByte.toNat + 256 * s.highByte.toNat == 0) = false := beq_eq_false_iff_ne.mpr hz
              rw [decide_eq_false hz', hne]
        · have hcond : (s.checksum.toNat != b || decide (s.highByte.toNat > 15) || decide (s.opcode.toNat > 2)) = true := by
            by_cases hc : s.checksum.toNat = b
            · by_cases hh : s.highByte.toNat ≤ 15
              · have ho : s.opcode.toNat > 2 := by omega
                simp [ho]
              · have hh' : s.highByte.toNat > 15 := by omega
                simp [hh']
            · simp [hc]
          simp only [hcond, Bool.not_true, ↓reduceIte]
          have hm : (some CmdKind.malformed == some CmdKind.clear) = false := rfl
          simp [hm]
      · -- appendOk
        simp only [hSend, hrv, hIdx4, Bool.not_false, Bool.and_true, beq_self_eq_true,
                   hWF, hOp0, hArgLt, hLenLt, tpKind, hTokEq]
        rw [hb1, hb3, hb4, hcrc]
        by_cases hwf : s.checksum.toNat = b ∧ s.highByte.toNat ≤ 15 ∧ s.opcode.toNat ≤ 2
        · rcases hwf with ⟨hc, hh, ho⟩
          have hcond : (s.checksum.toNat != b || decide (s.highByte.toNat > 15) || decide (s.opcode.toNat > 2)) = false := by
            have h1 : ¬(s.highByte.toNat > 15) := by omega
            have h2 : ¬(s.opcode.toNat > 2) := by omega
            simp [hc, h1, h2]
          simp only [hcond, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          have hoCases : s.opcode.toNat = 0 ∨ s.opcode.toNat = 1 ∨ s.opcode.toNat = 2 := by omega
          rcases hoCases with h0 | h1 | h2
          · simp only [h0, decide_true, Bool.and_true]
            have heqA : (some CmdKind.append == some CmdKind.append) = true := rfl
            rw [heqA]; simp only [Bool.true_and]
            have hlt : s.lowByte.toNat < 256 := s.lowByte.isLt
            have : (s.highByte.toNat % 16 < 2) ↔ (s.lowByte.toNat + 256 * s.highByte.toNat < 512) := by omega
            by_cases ha : s.lowByte.toNat + 256 * s.highByte.toNat < 512
            · have ha' := this.mpr ha; simp [ha, ha']
            · have ha' : ¬(s.highByte.toNat % 16 < 2) := fun h => ha (this.mp h)
              simp [ha, ha']
          · simp only [h1, show decide (1 = 0) = false from rfl, Bool.and_false, Bool.false_and]
            have hm : (some CmdKind.step == some CmdKind.append) = false := rfl
            simp [hm]
          · simp only [h2, show decide (2 = 0) = false from rfl, Bool.and_false, Bool.false_and]
            have hm : (some CmdKind.clear == some CmdKind.append) = false := rfl
            simp [hm]
        · have hcond : (s.checksum.toNat != b || decide (s.highByte.toNat > 15) || decide (s.opcode.toNat > 2)) = true := by
            by_cases hc : s.checksum.toNat = b
            · by_cases hh : s.highByte.toNat ≤ 15
              · have ho : s.opcode.toNat > 2 := by omega
                simp [ho]
              · have hh' : s.highByte.toNat > 15 := by omega
                simp [hh']
            · simp [hc]
          simp only [hcond, Bool.not_true, Bool.and_false, Bool.false_and, ↓reduceIte]
          have hm : (some CmdKind.malformed == some CmdKind.append) = false := rfl
          simp [hm]
      · -- start
        simp only [hSend, hrv, hIdx4, Bool.not_false, Bool.and_true, beq_self_eq_true,
                   hWF, hOp1, hArg0, hLenNe0, hLenLe, tpKind, hTokEq]
        rw [hb1, hb3, hb4, hcrc]
        by_cases hwf : s.checksum.toNat = b ∧ s.highByte.toNat ≤ 15 ∧ s.opcode.toNat ≤ 2
        · rcases hwf with ⟨hc, hh, ho⟩
          have hcond : (s.checksum.toNat != b || decide (s.highByte.toNat > 15) || decide (s.opcode.toNat > 2)) = false := by
            have h1 : ¬(s.highByte.toNat > 15) := by omega
            have h2 : ¬(s.opcode.toNat > 2) := by omega
            simp [hc, h1, h2]
          simp only [hcond, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          have hoCases : s.opcode.toNat = 0 ∨ s.opcode.toNat = 1 ∨ s.opcode.toNat = 2 := by omega
          rcases hoCases with h0 | h1 | h2
          · simp only [h0, show decide (0 = 1) = false from rfl, Bool.and_false, Bool.false_and]
            have hm : (some CmdKind.append == some CmdKind.step) = false := rfl
            simp [hm]
          · simp only [h1, decide_true, Bool.and_true]
            have heqS : (some CmdKind.step == some CmdKind.step) = true := rfl
            rw [heqS]; simp only [Bool.true_and]
            have : (s.highByte.toNat % 16 = 0 ∧ s.lowByte.toNat = 0) ↔ (s.lowByte.toNat + 256 * s.highByte.toNat = 0) := by omega
            by_cases hz : s.lowByte.toNat + 256 * s.highByte.toNat = 0
            · have hz' := this.mpr hz
              rw [decide_eq_true hz', beq_iff_eq.mpr hz]
            · have hz' : ¬(s.highByte.toNat % 16 = 0 ∧ s.lowByte.toNat = 0) := fun h => hz (this.mp h)
              have hne : (s.lowByte.toNat + 256 * s.highByte.toNat == 0) = false := beq_eq_false_iff_ne.mpr hz
              rw [decide_eq_false hz', hne]
          · simp only [h2, show decide (2 = 1) = false from rfl, Bool.and_false, Bool.false_and]
            have hm : (some CmdKind.clear == some CmdKind.step) = false := rfl
            simp [hm]
        · have hcond : (s.checksum.toNat != b || decide (s.highByte.toNat > 15) || decide (s.opcode.toNat > 2)) = true := by
            by_cases hc : s.checksum.toNat = b
            · by_cases hh : s.highByte.toNat ≤ 15
              · have ho : s.opcode.toNat > 2 := by omega
                simp [ho]
              · have hh' : s.highByte.toNat > 15 := by omega
                simp [hh']
            · simp [hc]
          simp only [hcond, Bool.not_true, Bool.and_false, Bool.false_and, ↓reduceIte]
          have hm : (some CmdKind.malformed == some CmdKind.step) = false := rfl
          simp [hm]
      · -- appendOk = true → tapeWData.toNat = tok (since !coreBusy → coreDone = false)
        intro hApp
        simp only [hSend, hrv, hIdx4, Bool.not_false, Bool.and_true, beq_self_eq_true,
                   hHiMask, hArgLt] at hApp
        have hNotBusy : coreBusy = false := by
          cases coreBusy <;> simp at hApp ⊢
        have hNotDone : coreDone = false := by
          cases hd : coreDone
          · rfl
          · have := hDoneBusy hd; rw [hNotBusy] at this; cases this
        have hHiLe15 : s.highByte.toNat ≤ 15 := by
          by_cases hle : s.highByte.toNat ≤ 15
          · exact hle
          · have hf : decide (s.highByte.toNat ≤ 15) = false := by simp [hle]
            simp [hf] at hApp
        have hHiLt2 : s.highByte.toNat % 16 < 2 := by
          by_cases hlt : s.highByte.toNat % 16 < 2
          · exact hlt
          · have hf : decide (s.highByte.toNat % 16 < 2) = false := by simp [hlt]
            simp [hf] at hApp
        have hHi01 : s.highByte.toNat = 0 ∨ s.highByte.toNat = 1 := by omega
        simp only [hNotDone, Bool.false_eq_true, ↓reduceIte, hTokEq]
        rw [BitVec.toNat_append]
        have hLowLt : s.lowByte.toNat < 256 := s.lowByte.isLt
        rcases hHi01 with h0 | h1
        · have hb0 : s.highByte.getLsbD 0 = false := by
            rw [← BitVec.testBit_toNat, h0]; rfl
          rw [hb0]; simp [h0]
        · have hb1 : s.highByte.getLsbD 0 = true := by
            rw [← BitVec.testBit_toNat, h1]; rfl
          rw [hb1]
          have hor : (256 ||| s.lowByte.toNat) = 256 + s.lowByte.toNat := by
            have h256 : ∀ (x : BitVec 8), (256 ||| x.toNat) = 256 + x.toNat := by decide
            exact h256 s.lowByte
          simp only [BitVec.toNat_ofBool, Bool.toNat_true, show 1 <<< 8 = 256 from rfl, hor, h1]
          omega
      · -- start = true → lastPos = length - 1 ∧ cached = sp.cached
        intro hSt
        simp only [hSend, hrv, hIdx4, Bool.not_false, Bool.and_true, beq_self_eq_true,
                   hLenNe0, hLenLe] at hSt ⊢
        have hNeEmpty : sp.tape.isEmpty = false := by
          cases ht : sp.tape.isEmpty <;> simp [ht] at hSt ⊢
        have hLe128 : sp.tape.length ≤ 128 := by
          by_cases hle : sp.tape.length ≤ 128
          · exact hle
          · have hf : decide (sp.tape.length ≤ 128) = false := by simp [hle]
            simp [hf] at hSt
        have hPos : sp.tape.length ≥ 1 := by
          cases ht : sp.tape with | nil => simp [ht] at hNeEmpty | cons _ _ => simp
        constructor
        · rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub, hLen]
          simp; omega
        · exact svcTxRefines_cached_eq hSvc hLe128
    · -- sp.partial_.length < 4: packet = false!
      have hIdxNe4 : (s.rxIndex == 4#3) = false := by
        have : s.rxIndex ≠ 4#3 := fun hEq => h4 (by rw [← hRxIdx, hEq]; rfl)
        simp [this]
      have hPktNone : (tpPacket (some b) sp.partial_).1 = none := by
        unfold tpPacket
        dsimp only
        split
        · rfl
        · have : (sp.partial_.length == 4) = false := by simp [h4]
          simp [this]
      dsimp only
      rw [hPktNone]
      simp [hSend, hrv, hIdxNe4, tpKind, tpToken]

/-- Direct link from `stepSeqEdge serviceNetlist` to `sdpx9bNext` on `tape_ram` (`sdpx9bs[0]`)
    without unfolding `serviceNetlist` in the kernel! -/
theorem sdpx9b0_step_eq (st : CircuitState) (preW : Array Bit4) :
    (stepSeqEdge serviceNetlist serviceRoms st preW false).sdpx9bs.getD 0 sdpx9bAllX =
      sdpx9bNext (st.sdpx9bs.getD 0 sdpx9bAllX)
        (preW.getD 35 .x) (preW.getD 5188 .x) (preW.getD 182 .x)
        (getWires preW #[182, 182, 182, 180, 179, 185, 188, 191, 194, 197, 98, 182, 182, 182])
        (getWires preW #[182, 182, 182, 951, 952, 947, 5174, 940, 936, 932, 182, 182, 182, 182])
        (getWires preW #[32, 29, 26, 23, 20, 17, 14, 11, 8]) := by
  have hchk : ∀ (net : Netlist),
      (net.sdpx9bs.size == 1 &&
       let s := net.sdpx9bs.getD 0 default
       s.cea == 35 && s.ceb == 5188 && s.rst == 182 &&
       s.ada == #[182, 182, 182, 180, 179, 185, 188, 191, 194, 197, 98, 182, 182, 182] &&
       s.adb == #[182, 182, 182, 951, 952, 947, 5174, 940, 936, 932, 182, 182, 182, 182] &&
       s.di  == #[32, 29, 26, 23, 20, 17, 14, 11, 8] &&
       s.dout == #[4789, 3977, 5035, 4779, 3938, 3919, 5031, 4770, 4762]) = true →
      (stepSeqEdge net serviceRoms st preW false).sdpx9bs.getD 0 sdpx9bAllX =
        sdpx9bNext (st.sdpx9bs.getD 0 sdpx9bAllX)
          (preW.getD 35 .x) (preW.getD 5188 .x) (preW.getD 182 .x)
          (getWires preW #[182, 182, 182, 180, 179, 185, 188, 191, 194, 197, 98, 182, 182, 182])
          (getWires preW #[182, 182, 182, 951, 952, 947, 5174, 940, 936, 932, 182, 182, 182, 182])
          (getWires preW #[32, 29, 26, 23, 20, 17, 14, 11, 8]) := by
    intro net h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hsz : net.sdpx9bs.size = 1 := h.1
    rcases h.2 with ⟨⟨⟨⟨⟨⟨hcea, hceb⟩, hrst⟩, hada⟩, hadb⟩, hdi⟩, _⟩
    have h0lt : 0 < net.sdpx9bs.size := by omega
    unfold stepSeqEdge
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hidx : net.sdpx9bs[(⟨0, h0lt⟩ : Fin net.sdpx9bs.size)]! = net.sdpx9bs.getD 0 default := by
      simp [Array.getD, h0lt]
    rw [Array.getD]
    simp only [Array.size_ofFn, h0lt, ↓reduceDIte]
    have hof : (Array.ofFn (n := net.sdpx9bs.size) fun i =>
        let s := net.sdpx9bs[i]!
        let sb := st.sdpx9bs.getD i.val sdpx9bAllX
        sdpx9bNext sb (preW.getD s.cea .x) (preW.getD s.ceb .x) (preW.getD s.rst .x)
          (getWires preW s.ada) (getWires preW s.adb) (getWires preW s.di))[0]'(by rw [Array.size_ofFn]; exact h0lt) =
        let s := net.sdpx9bs[(⟨0, h0lt⟩ : Fin net.sdpx9bs.size)]!
        sdpx9bNext (st.sdpx9bs.getD 0 sdpx9bAllX) (preW.getD s.cea .x) (preW.getD s.ceb .x) (preW.getD s.rst .x)
          (getWires preW s.ada) (getWires preW s.adb) (getWires preW s.di) :=
      Array.getElem_ofFn ..
    exact hof.trans (by dsimp only; rw [hidx, hcea, hceb, hrst, hada, hadb, hdi])
  exact hchk serviceNetlist checkTapeRamPins_valid

/-- Direct link from `st.sdpx9bs[0].bpReg` to `tape_ram`'s 9 `dout` wires (`#[4789, 3977, ..., 4762]`). -/
theorem sdpx9b0_dout_eq (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool) :
    ∀ k < 9,
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD
        ((#[4789, 3977, 5035, 4779, 3938, 3919, 5031, 4770, 4762] : Array Nat).getD k 0) .x =
        (st.sdpx9bs.getD 0 sdpx9bAllX).bpReg.getD k .x := by
  have hchk : ∀ (net : Netlist),
      (net.sdpx9bs.size == 1 &&
       let s := net.sdpx9bs.getD 0 default
       s.cea == 35 && s.ceb == 5188 && s.rst == 182 &&
       s.ada == #[182, 182, 182, 180, 179, 185, 188, 191, 194, 197, 98, 182, 182, 182] &&
       s.adb == #[182, 182, 182, 951, 952, 947, 5174, 940, 936, 932, 182, 182, 182, 182] &&
       s.di  == #[32, 29, 26, 23, 20, 17, 14, 11, 8] &&
       s.dout == #[4789, 3977, 5035, 4779, 3938, 3919, 5031, 4770, 4762]) = true →
      0 < net.sdpx9bs.size ∧ (net.sdpx9bs.getD 0 default).dout = #[4789, 3977, 5035, 4779, 3938, 3919, 5031, 4770, 4762] := by
    intro net h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨by omega, h.2.2⟩
  rcases hchk serviceNetlist checkTapeRamPins_valid with ⟨h0lt, hdout⟩
  have hget : serviceNetlist.sdpx9bs.getD 0 default = serviceNetlist.sdpx9bs[0]'h0lt := by simp [Array.getD, h0lt]
  rw [hget] at hdout
  intro k hk
  have hseed := (service_seed_wires st hsh rst rx).2.2.2.2.2.2 0 h0lt k (by rw [hdout]; exact hk) hk
  have hElem : (serviceNetlist.sdpx9bs[0]'h0lt).dout[k]'(by rw [hdout]; exact hk) =
      (#[4789, 3977, 5035, 4779, 3938, 3919, 5031, 4770, 4762] : Array Nat).getD k 0 := by
    simp [hdout, Array.getD, hk]
  rwa [hElem] at hseed

/-- Partial-packet register invariants preserved whenever `sp.tx = none` and `respond = false`. -/
def PartialRefines (s : SvcTxRegs) (partial_ : List Nat) : Prop :=
  s.rxIndex.toNat = partial_.length ∧
  partial_.length ≤ 4 ∧
  (∀ x ∈ partial_, x < 256) ∧
  (partial_.length ≥ 1 → partial_.getD 0 0 = 0xA5 ∧ s.checksum.toNat = tpCrc partial_ 0) ∧
  (partial_.length ≥ 2 → s.opcode.toNat = partial_.getD 1 0) ∧
  (partial_.length ≥ 3 → s.lowByte.toNat = partial_.getD 2 0) ∧
  (partial_.length ≥ 4 → s.highByte.toNat = partial_.getD 3 0)

theorem partialRefines_nil {s : SvcTxRegs} (h0 : s.rxIndex = 0#3) :
    PartialRefines s [] :=
  ⟨by rw [h0]; rfl, by decide, (fun _ h => by cases h),
   (fun h => by simp at h), (fun h => by simp at h),
   (fun h => by simp at h), (fun h => by simp at h)⟩

theorem partialStep_refines {s : SvcTxRegs} {partial_ : List Nat}
    (hp : PartialRefines s partial_)
    (hSend : s.sending = false)
    {r : RxRegs} {rxSp : RxState} (hRx : RxRefines r rxSp)
    (coreBusy coreDone : Bool) (coreWinner : BitVec 9)
    (hNoResp : (svcCombEval s r.byteValid r.byteOut coreBusy coreDone coreWinner).respond = false) :
    PartialRefines (svcTxStep s r.byteValid r.byteOut coreBusy coreDone coreWinner)
      (tpPacket rxSp.byte partial_).2 := by
  rcases hp with ⟨hIdx, hLen, hLt256, h1, h2, h3, h4⟩
  have hRxV := hRx.2.2.2.2.2.2.1
  have hRxB := hRx.2.2.2.2.2.2.2
  cases hByte : rxSp.byte with
  | none =>
    have hrv : r.byteValid = false := by rw [hRxV, hByte]; rfl
    unfold PartialRefines svcTxStep
    simp only [hSend, hrv, Bool.false_and, Bool.not_false, Bool.and_true, ↓reduceIte,
               Bool.false_eq_true, show (false || coreDone || false) = coreDone from by simp] at hNoResp ⊢
    simp only [hNoResp, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hIdx, hLen, hLt256, h1, h2, h3, h4⟩
  | some b =>
    have hrv : r.byteValid = true := by rw [hRxV, hByte]; rfl
    rcases hRxB b hByte with ⟨hByteEq, hBLt⟩
    have hByteOfNat : BitVec.ofNat 8 b = r.byteOut :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBLt, hByteEq])
    have hLenCases : partial_.length = 0 ∨ partial_.length = 1 ∨ partial_.length = 2 ∨
                     partial_.length = 3 ∨ partial_.length = 4 := by omega
    have hStepRx : (svcTxStep s r.byteValid r.byteOut coreBusy coreDone coreWinner).rxIndex =
        if s.rxIndex == 0#3 then (if r.byteOut == 0xA5#8 then 1#3 else 0#3)
        else if s.rxIndex == 1#3 then 2#3
        else if s.rxIndex == 2#3 then 3#3
        else if s.rxIndex == 3#3 then 4#3
        else 0#3 := by
      rw [hrv] at hNoResp ⊢
      have hr : (true && !s.sending && s.rxIndex == 4#3 &&
          (s.checksum == r.byteOut && s.highByte &&& 0xF0#8 == 0#8 && decide (s.opcode ≤ 2#8)) &&
          s.opcode == 2#8 && (s.highByte &&& 0x0F#8 == 0#8 && s.lowByte == 0#8) || coreDone ||
          true && !s.sending && s.rxIndex == 4#3 && !coreBusy &&
          !(true && !s.sending && s.rxIndex == 4#3 && !coreBusy &&
            (s.checksum == r.byteOut && s.highByte &&& 0xF0#8 == 0#8 && decide (s.opcode ≤ 2#8)) &&
            s.opcode == 1#8 && (s.highByte &&& 0x0F#8 == 0#8 && s.lowByte == 0#8) &&
            s.length != 0#8 && decide (s.length ≤ 128#8))) = false := hNoResp
      unfold svcTxStep; dsimp only
      rw [hr]
      simp only [hSend, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hLenCases with hl0 | hl1 | hl2 | hl3 | hl4
    · -- length = 0: partial_ = []
      have hNil : partial_ = [] := List.eq_nil_of_length_eq_zero hl0
      subst hNil
      have hIdx0 : s.rxIndex = 0#3 := BitVec.eq_of_toNat_eq (by rw [hIdx]; rfl)
      by_cases hA5 : b = 0xA5
      · subst hA5
        have hOutA5 : r.byteOut = 0xA5#8 := BitVec.eq_of_toNat_eq (by rw [hByteEq]; rfl)
        have hP2 : (tpPacket (some 0xA5) []).2 = [0xA5] := by simp [tpPacket]
        rw [hP2]
        refine ⟨by rw [hStepRx, hIdx0, hOutA5]; rfl, by decide, by simp, ?_,
                (fun h => by simp at h), (fun h => by simp at h), (fun h => by simp at h)⟩
        intro _
        refine ⟨rfl, ?_⟩
        unfold svcTxStep; simp only [hSend, hrv, hIdx0, hOutA5, Bool.not_false, Bool.and_true,
          Bool.not_true, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
        decide
      · have hOutNe : (r.byteOut == 0xA5#8) = false := by
          have : r.byteOut ≠ 0xA5#8 := fun h => hA5 (by rw [← hByteEq, h]; rfl)
          exact beq_eq_false_iff_ne.mpr this
        have hbNe : (b != 0xA5) = true := by simp [bne, beq_eq_false_iff_ne.mpr hA5]
        have hP2 : (tpPacket (some b) []).2 = [] := by simp [tpPacket, hbNe]
        rw [hP2]
        exact partialRefines_nil (by rw [hStepRx, hIdx0, hOutNe]; rfl)
    · -- length = 1
      have hIdx1 : s.rxIndex = 1#3 := BitVec.eq_of_toNat_eq (by rw [hIdx, hl1]; rfl)
      have hNE : partial_.isEmpty = false := by cases hp : partial_ with | nil => simp [hp] at hl1 | cons _ _ => rfl
      have hP2 : (tpPacket (some b) partial_).2 = partial_ ++ [b] := by simp [tpPacket, hNE, hl1]
      rw [hP2]
      refine ⟨by rw [hStepRx, hIdx1]; simp [hl1], by simp [hl1], ?_, ?_, ?_,
              (fun h => by simp [hl1] at h), (fun h => by simp [hl1] at h)⟩
      · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl; exact hLt256 x hx; exact hBLt
      · intro _
        constructor
        · unfold List.getD; rw [List.getElem?_append_left (by omega)]; exact (h1 (by omega)).1
        · unfold svcTxStep
          simp only [hSend, hrv, hIdx1, Bool.not_false, Bool.and_true, Bool.not_true,
                     show (1#3 == 0#3) = false from rfl, beq_self_eq_true, Bool.true_or, ↓reduceIte, Bool.false_eq_true]
          rw [← hByteOfNat]
          exact crc8_list_step partial_ b hBLt s.checksum (h1 (by omega)).2
      · intro _
        unfold svcTxStep
        simp only [hSend, hrv, hIdx1, Bool.not_false, Bool.and_true, beq_self_eq_true, ↓reduceIte]
        unfold List.getD; rw [List.getElem?_append_right (by omega), hl1]; exact hByteEq
    · -- length = 2
      have hIdx2 : s.rxIndex = 2#3 := BitVec.eq_of_toNat_eq (by rw [hIdx, hl2]; rfl)
      have hNE : partial_.isEmpty = false := by cases hp : partial_ with | nil => simp [hp] at hl2 | cons _ _ => rfl
      have hP2 : (tpPacket (some b) partial_).2 = partial_ ++ [b] := by simp [tpPacket, hNE, hl2]
      rw [hP2]
      refine ⟨by rw [hStepRx, hIdx2]; simp [hl2], by simp [hl2], ?_, ?_, ?_, ?_,
              (fun h => by simp [hl2] at h)⟩
      · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl; exact hLt256 x hx; exact hBLt
      · intro _
        constructor
        · unfold List.getD; rw [List.getElem?_append_left (by omega)]; exact (h1 (by omega)).1
        · unfold svcTxStep
          simp only [hSend, hrv, hIdx2, Bool.not_false, Bool.and_true, Bool.not_true,
                     show (2#3 == 0#3) = false from rfl, show (2#3 == 1#3) = false from rfl,
                     beq_self_eq_true, Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true]
          rw [← hByteOfNat]
          exact crc8_list_step partial_ b hBLt s.checksum (h1 (by omega)).2
      · intro _
        unfold svcTxStep
        simp only [hSend, hrv, hIdx2, Bool.not_false, Bool.and_true,
                   show (2#3 == 1#3) = false from rfl]
        unfold List.getD; rw [List.getElem?_append_left (by omega)]; exact h2 (by omega)
      · intro _
        unfold svcTxStep
        simp only [hSend, hrv, hIdx2, Bool.not_false, Bool.and_true, beq_self_eq_true, ↓reduceIte]
        unfold List.getD; rw [List.getElem?_append_right (by omega), hl2]; exact hByteEq
    · -- length = 3
      have hIdx3 : s.rxIndex = 3#3 := BitVec.eq_of_toNat_eq (by rw [hIdx, hl3]; rfl)
      have hNE : partial_.isEmpty = false := by cases hp : partial_ with | nil => simp [hp] at hl3 | cons _ _ => rfl
      have hP2 : (tpPacket (some b) partial_).2 = partial_ ++ [b] := by simp [tpPacket, hNE, hl3]
      rw [hP2]
      refine ⟨by rw [hStepRx, hIdx3]; simp [hl3], by simp [hl3], ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl; exact hLt256 x hx; exact hBLt
      · intro _
        constructor
        · unfold List.getD; rw [List.getElem?_append_left (by omega)]; exact (h1 (by omega)).1
        · unfold svcTxStep
          simp only [hSend, hrv, hIdx3, Bool.not_false, Bool.and_true, Bool.not_true,
                     show (3#3 == 0#3) = false from rfl, show (3#3 == 1#3) = false from rfl,
                     show (3#3 == 2#3) = false from rfl, beq_self_eq_true, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
          rw [← hByteOfNat]
          exact crc8_list_step partial_ b hBLt s.checksum (h1 (by omega)).2
      · intro _
        unfold svcTxStep
        simp only [hSend, hrv, hIdx3, Bool.not_false, Bool.and_true,
                   show (3#3 == 1#3) = false from rfl]
        unfold List.getD; rw [List.getElem?_append_left (by omega)]; exact h2 (by omega)
      · intro _
        unfold svcTxStep
        simp only [hSend, hrv, hIdx3, Bool.not_false, Bool.and_true,
                   show (3#3 == 2#3) = false from rfl]
        unfold List.getD; rw [List.getElem?_append_left (by omega)]; exact h3 (by omega)
      · intro _
        unfold svcTxStep
        simp only [hSend, hrv, hIdx3, Bool.not_false, Bool.and_true, beq_self_eq_true, ↓reduceIte]
        unfold List.getD; rw [List.getElem?_append_right (by omega), hl3]; exact hByteEq
    · -- length = 4: partial_' = [], rxIndex' = 0
      have hIdx4 : s.rxIndex = 4#3 := BitVec.eq_of_toNat_eq (by rw [hIdx, hl4]; rfl)
      have hNE : partial_.isEmpty = false := by cases hp : partial_ with | nil => simp [hp] at hl4 | cons _ _ => rfl
      have hP2 : (tpPacket (some b) partial_).2 = [] := by simp [tpPacket, hNE, hl4]
      rw [hP2]
      exact partialRefines_nil (by rw [hStepRx, hIdx4]; rfl)

/-- Helper: extract `PartialRefines` from `SvcTxRefines`. -/
theorem svcTxRefines_partial {s : SvcTxRegs} {sb : Sdpx9bState} {sp : ServiceState}
    (h : SvcTxRefines s sb sp) : PartialRefines s sp.partial_ :=
  h.2.2.2.2.2

/-- **Case 1 (Sending TX frame)**: when `sp.tx = some t` (so `s.sending = true` and `coreDone = false`),
    `svcTxStep` preserves `SvcTxRefines` against `{ s1 with tx := tpTxAdvance s1.tx }`! -/
theorem svcTxStep_refines_sending {s : SvcTxRegs} {sb sb' : Sdpx9bState} {sp : ServiceState} {t : TxState}
    (hSvc : SvcTxRefines s sb sp) (hTx : sp.tx = some t)
    (hSb' : TapeRamRefines sb' sp.tape)
    (rxValid : Bool) (rxByte : BitVec 8) (coreBusy : Bool) (coreWinner : BitVec 9) (rx' : RxState) :
    SvcTxRefines (svcTxStep s rxValid rxByte coreBusy false coreWinner) sb'
      { sp with rx := rx', tx := tpTxAdvance (some t) } := by
  have hTxR := hSvc.2.1; rw [hTx] at hTxR
  have hSend : s.sending = true := hTxR.1
  have hTx' := txRefines_advance_sending hTxR rxValid rxByte coreBusy coreWinner
  have hUnch :
      let s' := svcTxStep s rxValid rxByte coreBusy false coreWinner
      s'.length = s.length ∧ s'.cached = s.cached ∧ s'.rxIndex = s.rxIndex ∧
      s'.opcode = s.opcode ∧ s'.lowByte = s.lowByte ∧ s'.highByte = s.highByte ∧
      s'.checksum = s.checksum := by
    unfold svcTxStep
    simp [hSend]
  rcases hUnch with ⟨hL, hC, hRI, hOp, hLo, hHi, hCs⟩
  rcases hSvc with ⟨_, _, hLen, hCMod, hCLt, hIdx, hPLe, hPLt, h1, h2, h3, h4⟩
  exact ⟨hSb', hTx', by rw [hL, hLen], by rw [hC, hCMod], hCLt,
         by rw [hRI, hIdx], hPLe, hPLt,
         fun h => by rw [hCs]; exact h1 h,
         fun h => by rw [hOp]; exact h2 h,
         fun h => by rw [hLo]; exact h3 h,
         fun h => by rw [hHi]; exact h4 h⟩

private theorem txRefines_start_reply_of_kind {s : SvcTxRegs} (hIdle : TxRefines s none)
    (rxValid : Bool) (rxByte : BitVec 8) (coreBusy coreDone : Bool) (coreWinner : BitVec 9)
    (hResp : (svcCombEval s rxValid rxByte coreBusy coreDone coreWinner).respond = true)
    (hNoClearDone : coreDone = true → (svcCombEval s rxValid rxByte coreBusy coreDone coreWinner).permit = true)
    (c wf app : Bool) (op : BitVec 8) (k tok : Nat)
    (hc : (!(svcCombEval s rxValid rxByte coreBusy coreDone coreWinner).permit) = c)
    (hwf : ((s.checksum == rxByte) && ((s.highByte &&& 0xF0#8) == 0#8) && (s.opcode ≤ 2#8)) = wf)
    (happ : (svcCombEval s rxValid rxByte coreBusy coreDone coreWinner).appendOk = app)
    (hop : s.opcode = op)
    (hk : (if c then 0x82#8 else if coreDone then 0x81#8 else if !wf then 0xCF#8
           else if app then 0x80#8 else 0xC0#8 ||| op).toNat = k)
    (htok : (if coreDone then coreWinner.toNat else 0) = tok) :
    TxRefines (svcTxStep s rxValid rxByte coreBusy coreDone coreWinner)
      (some { bytes := tpFrame 0x5A k tok, clock := 0 }) := by
  have h := txRefines_start_reply hIdle rxValid rxByte coreBusy coreDone coreWinner hResp hNoClearDone
  have hfn : ∀ (c1 c2 wf1 wf2 app1 app2 : Bool) (op1 op2 : BitVec 8),
      c1 = c2 → wf1 = wf2 → app1 = app2 → op1 = op2 →
      (if c1 then 0x82#8 else if coreDone then 0x81#8 else if !wf1 then 0xCF#8
       else if app1 then 0x80#8 else 0xC0#8 ||| op1).toNat =
      (if c2 then 0x82#8 else if coreDone then 0x81#8 else if !wf2 then 0xCF#8
       else if app2 then 0x80#8 else 0xC0#8 ||| op2).toNat := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
  dsimp only at h
  rw [hfn _ c _ wf _ app _ op hc hwf happ hop, hk, htok] at h
  exact h

private theorem not_eq_false_imp {b : Bool} (h : (!b) = false) : b = true := by
  cases b <;> simp at h ⊢

private theorem not_eq_true_imp {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp at h ⊢

/-- **Case 2 (CLEAR `tok = 0`)**: when `sp.tx = none` and `out.permit = false` (so `clear = true`,
    `coreDone = false`), `svcTxStep` refines `tpReply 0x82 0 { tpReset with rx := rx' }`! -/
theorem svcTxStep_refines_clear {s : SvcTxRegs} {sb sb' : Sdpx9bState} {sp : ServiceState}
    (hSvc : SvcTxRefines s sb sp) (hTx : sp.tx = none)
    (hMemSz : sb'.mem.size = 18432) (hBpSz : sb'.bpReg.size = 9)
    (rxValid : Bool) (rxByte : BitVec 8) (coreBusy : Bool) (coreWinner : BitVec 9) (rx' : RxState)
    (hClear : (svcCombEval s rxValid rxByte coreBusy false coreWinner).permit = false) :
    SvcTxRefines (svcTxStep s rxValid rxByte coreBusy false coreWinner) sb'
      (tpReply 0x82 0 { tpReset with rx := rx' }) := by
  have hTxN := hSvc.2.1; rw [hTx] at hTxN
  have hc : (rxValid && !s.sending && s.rxIndex == 4#3 &&
      (s.checksum == rxByte && s.highByte &&& 240#8 == 0#8 && decide (s.opcode ≤ 2#8)) &&
      s.opcode == 2#8 && (s.highByte &&& 15#8 == 0#8 && s.lowByte == 0#8)) = true :=
    not_eq_false_imp hClear
  have hResp : (svcCombEval s rxValid rxByte coreBusy false coreWinner).respond = true := by
    change (_ || false || _) = true; rw [hc]; rfl
  have hTx' := txRefines_start_reply_of_kind hTxN rxValid rxByte coreBusy false coreWinner hResp
    (fun h => by cases h) true _ _ s.opcode 0x82 0
    (by rw [hClear]; rfl) rfl rfl rfl rfl rfl
  have hRegs :
      let s' := svcTxStep s rxValid rxByte coreBusy false coreWinner
      s'.length = 0#8 ∧ s'.cached = 0#7 ∧ s'.rxIndex = 0#3 := by
    unfold svcTxStep; dsimp only; rw [hc]; simp
  rcases hRegs with ⟨hL, hC, hRI⟩
  exact ⟨tapeRam_reset_refines sb' hMemSz hBpSz, hTx',
         by rw [hL]; rfl, by rw [hC]; rfl, Or.inl rfl, partialRefines_nil hRI⟩

/-- **Case 3 (`coreDone = true`)**: when `sp.tx = none`, `permit = true` (no clear), and `coreDone = true`
    (with `sp.tape.length ≤ 128`), `svcTxStep` refines `tpReply 0x81 coreWinner.toNat { sp' with cached := sp.tape.length, tape := sp.tape ++ [coreWinner.toNat] }`! -/
theorem svcTxStep_refines_coreDone {s : SvcTxRegs} {sb sb' : Sdpx9bState} {sp spNext : ServiceState}
    (hSvc : SvcTxRefines s sb sp) (hTx : sp.tx = none)
    (hTapeLe : sp.tape.length ≤ 128)
    (rxValid : Bool) (rxByte : BitVec 8) (coreBusy : Bool) (coreWinner : BitVec 9)
    (hPerm : (svcCombEval s rxValid rxByte coreBusy true coreWinner).permit = true)
    (hSb' : TapeRamRefines sb' (sp.tape ++ [coreWinner.toNat]))
    (hSpNext : spNext.tape = sp.tape ++ [coreWinner.toNat] ∧ spNext.cached = sp.tape.length ∧
               spNext.partial_ = [] ∧ spNext.tx = some { bytes := tpFrame 0x5A 0x81 coreWinner.toNat, clock := 0 }) :
    SvcTxRefines (svcTxStep s rxValid rxByte coreBusy true coreWinner) sb' spNext := by
  have hTxN := hSvc.2.1; rw [hTx] at hTxN
  have hcf : (rxValid && !s.sending && s.rxIndex == 4#3 &&
      (s.checksum == rxByte && s.highByte &&& 240#8 == 0#8 && decide (s.opcode ≤ 2#8)) &&
      s.opcode == 2#8 && (s.highByte &&& 15#8 == 0#8 && s.lowByte == 0#8)) = false :=
    not_eq_true_imp hPerm
  have hResp : (svcCombEval s rxValid rxByte coreBusy true coreWinner).respond = true := by
    change (_ || true || _) = true; simp
  have hTx' := txRefines_start_reply_of_kind hTxN rxValid rxByte coreBusy true coreWinner hResp
    (fun _ => hPerm) false _ _ s.opcode 0x81 coreWinner.toNat
    (by rw [hPerm]; rfl) rfl rfl rfl rfl rfl
  have hRegs :
      let s' := svcTxStep s rxValid rxByte coreBusy true coreWinner
      s'.length = s.length + 1#8 ∧ s'.cached = s.length.truncate 7 ∧ s'.rxIndex = 0#3 := by
    unfold svcTxStep; dsimp only; rw [hcf]; simp
  rcases hRegs with ⟨hL, hC, hRI⟩
  rcases hSpNext with ⟨hSpTape, hSpCached, hSpPart, hSpTx⟩
  have hLenEq : (s.length + 1#8).toNat = sp.tape.length + 1 := by
    rw [BitVec.toNat_add, hSvc.2.2.1]; simp; omega
  have hCMod : (s.length.truncate 7).toNat = sp.tape.length % 128 := by
    rw [BitVec.truncate, BitVec.toNat_setWidth, hSvc.2.2.1]
  exact ⟨by rw [hSpTape]; exact hSb', by rw [hSpTx]; exact hTx',
         by rw [hL, hSpTape, List.length_append]; exact hLenEq,
         by rw [hC, hSpCached]; exact hCMod,
         Or.inr (by rw [hSpTape, hSpCached]; simp),
         by rw [hSpPart]; exact partialRefines_nil hRI⟩

/-- **Case 4 (`coreBusy = true`, `coreDone = false`, `permit = true`)**:
    service wrapper leaves `tape/cached/tx` unchanged and updates only `partial_`! -/
theorem svcTxStep_refines_coreBusy {s : SvcTxRegs} {sb sb' : Sdpx9bState} {sp spNext : ServiceState}
    (hSvc : SvcTxRefines s sb sp) (hTx : sp.tx = none)
    {r : RxRegs} (hRx : RxRefines r sp.rx)
    (coreWinner : BitVec 9)
    (hPerm : (svcCombEval s r.byteValid r.byteOut true false coreWinner).permit = true)
    (hSb' : TapeRamRefines sb' sp.tape)
    (hSpNext : spNext.tape = sp.tape ∧ spNext.cached = sp.cached ∧
               spNext.partial_ = (tpPacket sp.rx.byte sp.partial_).2 ∧ spNext.tx = none) :
    SvcTxRefines (svcTxStep s r.byteValid r.byteOut true false coreWinner) sb' spNext := by
  have hTxN := hSvc.2.1; rw [hTx] at hTxN
  rcases hTxN with ⟨hSend, hTxBusy⟩
  have hcf : (r.byteValid && !s.sending && s.rxIndex == 4#3 &&
      (s.checksum == r.byteOut && s.highByte &&& 240#8 == 0#8 && decide (s.opcode ≤ 2#8)) &&
      s.opcode == 2#8 && (s.highByte &&& 15#8 == 0#8 && s.lowByte == 0#8)) = false :=
    not_eq_true_imp hPerm
  have hRespF : (svcCombEval s r.byteValid r.byteOut true false coreWinner).respond = false := by
    change (_ || false || _) = false; rw [hcf]; simp
  have hPart' := partialStep_refines (svcTxRefines_partial hSvc) hSend hRx true false coreWinner hRespF
  have hRegs :
      let s' := svcTxStep s r.byteValid r.byteOut true false coreWinner
      s'.length = s.length ∧ s'.cached = s.cached ∧ s'.sending = false ∧ s'.txBusy = false := by
    unfold svcTxStep; dsimp only; rw [hcf]; simp [hSend, hTxBusy]
  rcases hRegs with ⟨hL, hC, hS', hB'⟩
  rcases hSpNext with ⟨hSpTape, hSpCached, hSpPart, hSpTx⟩
  exact ⟨by rw [hSpTape]; exact hSb', by rw [hSpTx]; exact ⟨hS', hB'⟩,
         by rw [hL, hSpTape]; exact hSvc.2.2.1,
         by rw [hC, hSpCached]; exact hSvc.2.2.2.1,
         by rw [hSpTape, hSpCached]; exact hSvc.2.2.2.2.1,
         by rw [hSpPart]; exact hPart'⟩

/-- **Case 5 (`coreBusy = false`, `coreDone = false`, `permit = true`)**:
    covers ALL idle dispatch branches (`none`, `malformed`, `append` ok/err, `step` start/err, `clear` err)! -/
theorem svcTxStep_refines_idle {s : SvcTxRegs} {sb sb' : Sdpx9bState} {sp : ServiceState}
    (hSvc : SvcTxRefines s sb sp) (hTx : sp.tx = none) (hPlan : sp.plan = [])
    {r : RxRegs} (hRx : RxRefines r sp.rx)
    (coreWinner : BitVec 9) (rx' : RxState) (rom : RomFn) (edge : Nat)
    (hPerm : (svcCombEval s r.byteValid r.byteOut false false coreWinner).permit = true)
    (hSb' : TapeRamRefines sb'
      (if (svcCombEval s r.byteValid r.byteOut false false coreWinner).appendOk
       then sp.tape ++ [(svcCombEval s r.byteValid r.byteOut false false coreWinner).tapeWData.toNat]
       else sp.tape)) :
    let (pkt, partial_') := tpPacket sp.rx.byte sp.partial_
    let (sp', _, _) := tpDispatch rom pkt edge { sp with rx := rx', partial_ := partial_' }
    SvcTxRefines (svcTxStep s r.byteValid r.byteOut false false coreWinner) sb' sp' := by
  have hTxN := hSvc.2.1; rw [hTx] at hTxN
  rcases hTxN with ⟨hSend, hTxBusy⟩
  have hComb := svcComb_matches_spec hSvc hTx hRx false false coreWinner (fun h => by cases h)
  rcases hComb with ⟨hPermEq, hAppEq, hStartEq, hWData, _⟩
  have hClearF : (!((svcCombEval s r.byteValid r.byteOut false false coreWinner).permit)) = false := by
    rw [hPerm]; rfl
  have hClearRaw : (r.byteValid && !s.sending && s.rxIndex == 4#3 &&
      (s.checksum == r.byteOut && s.highByte &&& 240#8 == 0#8 && decide (s.opcode ≤ 2#8)) &&
      s.opcode == 2#8 && (s.highByte &&& 15#8 == 0#8 && s.lowByte == 0#8)) = false :=
    not_eq_true_imp hPerm
  dsimp only
  cases hPkt : (tpPacket sp.rx.byte sp.partial_).1 with
  | none =>
    have hAppF : (svcCombEval s r.byteValid r.byteOut false false coreWinner).appendOk = false := by
      rw [hAppEq, hPkt]; rfl
    have hPktRaw : (r.byteValid && !s.sending && s.rxIndex == 4#3) = false := by
      cases hb : sp.rx.byte with
      | none =>
        have hrv : r.byteValid = false := by rw [hRx.2.2.2.2.2.2.1, hb]; rfl
        simp [hrv]
      | some b =>
        have hne4 : sp.partial_.length ≠ 4 := by
          intro h4
          have hNE : sp.partial_.isEmpty = false := by
            cases hp : sp.partial_ with | nil => simp [hp] at h4 | cons _ _ => rfl
          simp [tpPacket, hb, hNE, h4] at hPkt
        have hidxNe : (s.rxIndex == 4#3) = false :=
          beq_eq_false_iff_ne.mpr (fun he => hne4 (by rw [← hSvc.2.2.2.2.2.1, he]; rfl))
        simp [hidxNe]
    have hRespF : (svcCombEval s r.byteValid r.byteOut false false coreWinner).respond = false := by
      change (_ || false || _) = false; rw [hClearRaw, hPktRaw]; simp
    have hPart' := partialStep_refines (svcTxRefines_partial hSvc) hSend hRx false false coreWinner hRespF
    have hRegs :
        let s' := svcTxStep s r.byteValid r.byteOut false false coreWinner
        s'.length = s.length ∧ s'.cached = s.cached ∧ s'.sending = false ∧ s'.txBusy = false := by
      unfold svcTxStep; dsimp only; rw [hClearRaw, hPktRaw]; simp [hSend, hTxBusy]
    rcases hRegs with ⟨hL, hC, hS', hB'⟩
    rw [hAppF] at hSb'; simp only [Bool.false_eq_true, ↓reduceIte] at hSb'
    simp only [tpDispatch, tpKind, hPlan, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hSb', by rw [hTx]; exact ⟨hS', hB'⟩,
           by rw [hL]; exact hSvc.2.2.1,
           by rw [hC]; exact hSvc.2.2.2.1,
           hSvc.2.2.2.2.1, hPart'⟩
  | some fs =>
    have hFsEq : ∃ b, sp.rx.byte = some b ∧ sp.partial_.length = 4 ∧ fs = sp.partial_ ++ [b] := by
      cases hb : sp.rx.byte with
      | none => simp [tpPacket, hb] at hPkt
      | some b =>
        rw [hb] at hPkt
        dsimp only [tpPacket] at hPkt
        by_cases h1 : sp.partial_.isEmpty && b != 0xA5
        · simp [h1] at hPkt
        · by_cases h4 : sp.partial_.length = 4
          · simp only [h1, h4, beq_self_eq_true, ↓reduceIte] at hPkt
            exact ⟨b, rfl, h4, (Option.some.inj hPkt).symm⟩
          · have h4f : (sp.partial_.length == 4) = false := beq_eq_false_iff_ne.mpr h4
            simp [h1, h4f] at hPkt
    rcases hFsEq with ⟨b, hByte, h4, hFs⟩
    have hrv : r.byteValid = true := by rw [hRx.2.2.2.2.2.2.1, hByte]; rfl
    have hIdx4 : s.rxIndex = 4#3 := BitVec.eq_of_toNat_eq (by rw [hSvc.2.2.2.2.2.1, h4]; rfl)
    have hPacketT : (r.byteValid && !s.sending && s.rxIndex == 4#3) = true := by simp [hrv, hSend, hIdx4]
    have hByteEq := (hRx.2.2.2.2.2.2.2 b hByte).1
    rcases partial_bytes_match hSvc h4 b with ⟨_, hb1, hb2, hb3, hb4, _, hcrc⟩
    have hWfMatch :
        ((s.checksum == r.byteOut) && ((s.highByte &&& 0xF0#8) == 0#8) && decide (s.opcode ≤ 2#8)) =
        !(tpKind (some fs) == some .malformed) := by
      have hHiMask : ((s.highByte &&& 0xF0#8) == 0#8) = decide (s.highByte.toNat ≤ 15) := by
        have h256 : ∀ (x : BitVec 8), ((x &&& 0xF0#8) == 0#8) = decide (x.toNat ≤ 15) := by decide
        exact h256 s.highByte
      have hCrcEq : (s.checksum == r.byteOut) = decide (s.checksum.toNat = b) := by
        rw [← hByteEq]; cases h : (s.checksum == r.byteOut)
        · simp only [beq_eq_false_iff_ne] at h
          have : s.checksum.toNat ≠ r.byteOut.toNat := fun he => h (BitVec.eq_of_toNat_eq he)
          simp [this]
        · simp only [beq_iff_eq] at h; simp [h]
      have hOpLe : decide (s.opcode ≤ 2#8) = decide (s.opcode.toNat ≤ 2) := by simp [BitVec.le_def]
      rw [hCrcEq, hHiMask, hOpLe, hFs]
      unfold tpKind; dsimp only; rw [hb1, hb3, hb4, hcrc]
      by_cases hwf : s.checksum.toNat = b ∧ s.highByte.toNat ≤ 15 ∧ s.opcode.toNat ≤ 2
      · rcases hwf with ⟨hc, hh, ho⟩
        have hcond : (s.checksum.toNat != b || decide (s.highByte.toNat > 15) || decide (s.opcode.toNat > 2)) = false := by
          have h1 : ¬(s.highByte.toNat > 15) := by omega
          have h2 : ¬(s.opcode.toNat > 2) := by omega
          simp [hc, h1, h2]
        rw [hcond]
        simp only [hc, hh, ho, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        have hoCases : s.opcode.toNat = 0 ∨ s.opcode.toNat = 1 ∨ s.opcode.toNat = 2 := by omega
        rcases hoCases with h0 | h1 | h2
        · rw [h0]; rfl
        · rw [h1]; rfl
        · rw [h2]; rfl
      · have hcond : (s.checksum.toNat != b || decide (s.highByte.toNat > 15) || decide (s.opcode.toNat > 2)) = true := by
          by_cases hc : s.checksum.toNat = b
          · by_cases hh : s.highByte.toNat ≤ 15
            · have ho : s.opcode.toNat > 2 := by omega
              simp [ho]
            · have hh' : s.highByte.toNat > 15 := by omega
              simp [hh']
          · simp [hc]
        have hF : (decide (s.checksum.toNat = b) && decide (s.highByte.toNat ≤ 15) && decide (s.opcode.toNat ≤ 2)) = false := by
          by_cases hc : s.checksum.toNat = b <;> by_cases hh : s.highByte.toNat ≤ 15 <;>
            by_cases ho : s.opcode.toNat ≤ 2 <;> simp [hc, hh, ho] at hwf ⊢
        rw [hF, hcond]; rfl
    cases hOp : tpKind (some fs) with
    | none =>
      unfold tpKind at hOp; dsimp only at hOp
      split at hOp
      · cases hOp
      · split at hOp <;> cases hOp
    | some k =>
      cases k with
      | malformed =>
        have hWfF : ((s.checksum == r.byteOut) && ((s.highByte &&& 0xF0#8) == 0#8) && decide (s.opcode ≤ 2#8)) = false := by
          rw [hWfMatch, hOp]; rfl
        have hAppF : (svcCombEval s r.byteValid r.byteOut false false coreWinner).appendOk = false := by
          rw [hAppEq, hPkt, hOp]; rfl
        have hResp : (svcCombEval s r.byteValid r.byteOut false false coreWinner).respond = true := by
          change (_ || false || _) = true; rw [hPacketT]; simp [hWfF]
        have hTx' := txRefines_start_reply_of_kind ⟨hSend, hTxBusy⟩ r.byteValid r.byteOut false false coreWinner hResp
          (fun h => by cases h) false false false s.opcode 0xCF 0
          hClearF hWfF hAppF rfl rfl rfl
        have hRegs :
            let s' := svcTxStep s r.byteValid r.byteOut false false coreWinner
            s'.length = s.length ∧ s'.cached = s.cached ∧ s'.rxIndex = 0#3 := by
          unfold svcTxStep; dsimp only; rw [hClearRaw, hPacketT]; simp [hWfF]
        rcases hRegs with ⟨hL, hC, hRI⟩
        rw [hAppF] at hSb'; simp only [Bool.false_eq_true, ↓reduceIte] at hSb'
        simp only [tpDispatch, hOp, hPlan, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, tpReply]
        exact ⟨hSb', hTx', by rw [hL]; exact hSvc.2.2.1, by rw [hC]; exact hSvc.2.2.2.1,
               hSvc.2.2.2.2.1, partialRefines_nil hRI⟩
      | clear =>
        have hTokNe0 : tpToken (some fs) ≠ 0 := by
          rw [hPkt, hOp] at hPermEq
          intro hz; rw [hz] at hPermEq
          have : (some CmdKind.clear == some CmdKind.clear && (0 == 0)) = true := rfl
          rw [this] at hPermEq; rw [hPerm] at hPermEq; cases hPermEq
        have hTokEq0F : (tpToken (some fs) == 0) = false := beq_eq_false_iff_ne.mpr hTokNe0
        have hWfT : ((s.checksum == r.byteOut) && ((s.highByte &&& 0xF0#8) == 0#8) && decide (s.opcode ≤ 2#8)) = true := by
          rw [hWfMatch, hOp]; rfl
        have hOp2 : s.opcode = 2#8 := by
          have hle2 : s.opcode.toNat ≤ 2 := by
            have h2 : decide (s.opcode ≤ 2#8) = true := by
              cases h : decide (s.opcode ≤ 2#8) <;> simp [h] at hWfT ⊢
            simpa [BitVec.le_def] using h2
          rw [hFs] at hOp; unfold tpKind at hOp; dsimp only at hOp; rw [hb1] at hOp
          split at hOp
          · cases hOp
          · split at hOp
            · cases hOp
            · cases hOp
            · rename_i hne0 hne1
              have h0 : s.opcode.toNat ≠ 0 := fun h => hne0 h
              have h1 : s.opcode.toNat ≠ 1 := fun h => hne1 h
              exact BitVec.eq_of_toNat_eq (by simp; omega)
        have hAppF : (svcCombEval s r.byteValid r.byteOut false false coreWinner).appendOk = false := by
          rw [hAppEq, hPkt, hOp]; rfl
        have hResp : (svcCombEval s r.byteValid r.byteOut false false coreWinner).respond = true := by
          change (_ || false || _) = true; rw [hPacketT]; simp [hOp2]
        have hTx' := txRefines_start_reply_of_kind ⟨hSend, hTxBusy⟩ r.byteValid r.byteOut false false coreWinner hResp
          (fun h => by cases h) false true false 2#8 0xC2 0
          hClearF hWfT hAppF hOp2 rfl rfl
        have hRegs :
            let s' := svcTxStep s r.byteValid r.byteOut false false coreWinner
            s'.length = s.length ∧ s'.cached = s.cached ∧ s'.rxIndex = 0#3 := by
          unfold svcTxStep; dsimp only; rw [hClearRaw, hPacketT]; simp [hOp2]
        rcases hRegs with ⟨hL, hC, hRI⟩
        rw [hAppF] at hSb'; simp only [Bool.false_eq_true, ↓reduceIte] at hSb'
        simp only [tpDispatch, hOp, hTokEq0F, hPlan, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, tpReply]
        exact ⟨hSb', hTx', by rw [hL]; exact hSvc.2.2.1, by rw [hC]; exact hSvc.2.2.2.1,
               hSvc.2.2.2.2.1, partialRefines_nil hRI⟩
      | append =>
        have hWfT : ((s.checksum == r.byteOut) && ((s.highByte &&& 0xF0#8) == 0#8) && decide (s.opcode ≤ 2#8)) = true := by
          rw [hWfMatch, hOp]; rfl
        have hOp0 : s.opcode = 0#8 := by
          rw [hFs] at hOp; unfold tpKind at hOp; dsimp only at hOp; rw [hb1] at hOp
          split at hOp
          · cases hOp
          · split at hOp
            · rename_i h0; exact BitVec.eq_of_toNat_eq (by simpa using h0)
            · cases hOp
            · cases hOp
        have hResp : (svcCombEval s r.byteValid r.byteOut false false coreWinner).respond = true := by
          change (_ || false || _) = true; rw [hPacketT]; simp [hOp0]
        by_cases hOk : tpToken (some fs) < 512 ∧ sp.tape.length < tpContext
        · rcases hOk with ⟨hTokLt, hLenLt⟩
          have hAppT : (svcCombEval s r.byteValid r.byteOut false false coreWinner).appendOk = true := by
            rw [hAppEq, hPkt, hOp]
            have heqA : (some CmdKind.append == some CmdKind.append) = true := rfl
            rw [heqA]; simp [tpContext] at hLenLt; simp [hTokLt, hLenLt]
          have hWDataEq := hWData hAppT
          rw [hPkt] at hWDataEq
          have hAppRaw : (r.byteValid && !s.sending && s.rxIndex == 4#3 && !false &&
              (s.checksum == r.byteOut && s.highByte &&& 240#8 == 0#8 && decide (s.opcode ≤ 2#8)) &&
              s.opcode == 0#8 && s.highByte &&& 14#8 == 0#8 && decide (s.length < 128#8)) = true := hAppT
          have hTx' := txRefines_start_reply_of_kind ⟨hSend, hTxBusy⟩ r.byteValid r.byteOut false false coreWinner hResp
            (fun h => by cases h) false true true 0#8 0x80 0
            hClearF hWfT hAppT hOp0 rfl rfl
          have hRegs :
              let s' := svcTxStep s r.byteValid r.byteOut false false coreWinner
              s'.length = s.length + 1#8 ∧ s'.cached = s.cached ∧ s'.rxIndex = 0#3 := by
            unfold svcTxStep; dsimp only; rw [hClearRaw, hAppRaw, hPacketT]; simp [hOp0]
          rcases hRegs with ⟨hL, hC, hRI⟩
          rw [hAppT, hWDataEq] at hSb'; simp only [↓reduceIte] at hSb'
          simp only [tpDispatch, hOp, hPlan, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
                     hTokLt, hLenLt, decide_true, Bool.and_true, ↓reduceIte, tpReply]
          have hLenEq : (s.length + 1#8).toNat = sp.tape.length + 1 := by
            rw [BitVec.toNat_add, hSvc.2.2.1]; simp [tpContext] at hLenLt ⊢; omega
          have hCLt' : sp.cached = 0 ∨ sp.cached < (sp.tape ++ [tpToken (some fs)]).length := by
            rcases hSvc.2.2.2.2.1 with h0 | hlt
            · exact Or.inl h0
            · exact Or.inr (by simp; omega)
          exact ⟨hSb', hTx', by rw [hL, List.length_append]; exact hLenEq,
                 by rw [hC]; exact hSvc.2.2.2.1, hCLt', partialRefines_nil hRI⟩
        · have hAppF : (svcCombEval s r.byteValid r.byteOut false false coreWinner).appendOk = false := by
            rw [hAppEq, hPkt, hOp]
            have hcond : (decide (tpToken (some fs) < 512) && decide (sp.tape.length < 128)) = false := by
              by_cases h1 : tpToken (some fs) < 512
              · have h2 : ¬(sp.tape.length < 128) := fun h => hOk ⟨h1, h⟩
                simp [h2]
              · simp [h1]
            have heqA : (some CmdKind.append == some CmdKind.append) = true := rfl
            rw [heqA]; simp [hcond]
          have hAppRaw : (r.byteValid && !s.sending && s.rxIndex == 4#3 && !false &&
              (s.checksum == r.byteOut && s.highByte &&& 240#8 == 0#8 && decide (s.opcode ≤ 2#8)) &&
              s.opcode == 0#8 && s.highByte &&& 14#8 == 0#8 && decide (s.length < 128#8)) = false := hAppF
          have hTx' := txRefines_start_reply_of_kind ⟨hSend, hTxBusy⟩ r.byteValid r.byteOut false false coreWinner hResp
            (fun h => by cases h) false true false 0#8 0xC0 0
            hClearF hWfT hAppF hOp0 rfl rfl
          have hRegs :
              let s' := svcTxStep s r.byteValid r.byteOut false false coreWinner
              s'.length = s.length ∧ s'.cached = s.cached ∧ s'.rxIndex = 0#3 := by
            unfold svcTxStep; dsimp only; rw [hClearRaw, hAppRaw, hPacketT]; simp [hOp0]
          rcases hRegs with ⟨hL, hC, hRI⟩
          rw [hAppF] at hSb'; simp only [Bool.false_eq_true, ↓reduceIte] at hSb'
          have hCondF : (decide (tpToken (some fs) < 512) && decide (sp.tape.length < tpContext)) = false := by
            by_cases h1 : tpToken (some fs) < 512
            · have h2 : ¬(sp.tape.length < tpContext) := fun h => hOk ⟨h1, h⟩
              simp [h2]
            · simp [h1]
          simp only [tpDispatch, hOp, hPlan, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
                     hCondF, ↓reduceIte, tpReply]
          exact ⟨hSb', hTx', by rw [hL]; exact hSvc.2.2.1, by rw [hC]; exact hSvc.2.2.2.1,
                 hSvc.2.2.2.2.1, partialRefines_nil hRI⟩
      | step =>
        have hWfT : ((s.checksum == r.byteOut) && ((s.highByte &&& 0xF0#8) == 0#8) && decide (s.opcode ≤ 2#8)) = true := by
          rw [hWfMatch, hOp]; rfl
        have hOp1 : s.opcode = 1#8 := by
          rw [hFs] at hOp; unfold tpKind at hOp; dsimp only at hOp; rw [hb1] at hOp
          split at hOp
          · cases hOp
          · split at hOp
            · cases hOp
            · rename_i h1; exact BitVec.eq_of_toNat_eq (by simpa using h1)
            · cases hOp
        have hAppF : (svcCombEval s r.byteValid r.byteOut false false coreWinner).appendOk = false := by
          rw [hAppEq, hPkt, hOp]; rfl
        rw [hAppF] at hSb'; simp only [Bool.false_eq_true, ↓reduceIte] at hSb'
        by_cases hSt : tpToken (some fs) = 0 ∧ sp.tape.isEmpty = false ∧ sp.tape.length ≤ tpContext
        · rcases hSt with ⟨hTok0, hNE, hLe⟩
          have hStartT : (svcCombEval s r.byteValid r.byteOut false false coreWinner).start = true := by
            rw [hStartEq, hPkt, hOp]
            have heqS : (some CmdKind.step == some CmdKind.step) = true := rfl
            rw [heqS]; simp [tpContext] at hLe; simp [hTok0, hNE, hLe]
          have hStRaw : (r.byteValid && !s.sending && s.rxIndex == 4#3 && !false &&
              (s.checksum == r.byteOut && s.highByte &&& 240#8 == 0#8 && decide (s.opcode ≤ 2#8)) &&
              s.opcode == 1#8 && (s.highByte &&& 15#8 == 0#8 && s.lowByte == 0#8) &&
              s.length != 0#8 && decide (s.length ≤ 128#8)) = true := hStartT
          have hRespF : (svcCombEval s r.byteValid r.byteOut false false coreWinner).respond = false := by
            change (_ || false || _) = false; rw [hClearRaw, hStRaw]; simp
          have hPart' := partialStep_refines (svcTxRefines_partial hSvc) hSend hRx false false coreWinner hRespF
          have hRegs :
              let s' := svcTxStep s r.byteValid r.byteOut false false coreWinner
              s'.length = s.length ∧ s'.cached = s.cached ∧ s'.sending = false ∧ s'.txBusy = false := by
            unfold svcTxStep; dsimp only; rw [hClearRaw, hStRaw]; simp [hOp1, hSend, hTxBusy]
          rcases hRegs with ⟨hL, hC, hS', hB'⟩
          simp only [tpDispatch, hOp, hPlan, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
                     hTok0, hNE, hLe, beq_self_eq_true, Bool.not_false, decide_true, Bool.and_true, ↓reduceIte]
          exact ⟨hSb', by rw [hTx]; exact ⟨hS', hB'⟩,
                 by rw [hL]; exact hSvc.2.2.1, by rw [hC]; exact hSvc.2.2.2.1,
                 hSvc.2.2.2.2.1, hPart'⟩
        · have hStartF : (svcCombEval s r.byteValid r.byteOut false false coreWinner).start = false := by
            rw [hStartEq, hPkt, hOp]
            have hcond : ((tpToken (some fs) == 0) && !sp.tape.isEmpty && decide (sp.tape.length ≤ 128)) = false := by
              by_cases h1 : tpToken (some fs) = 0
              · by_cases h2 : sp.tape.isEmpty = false
                · have h3 : ¬(sp.tape.length ≤ 128) := fun h => hSt ⟨h1, h2, h⟩
                  simp [h3]
                · have h2t : sp.tape.isEmpty = true := by cases h : sp.tape.isEmpty <;> simp [h] at h2 ⊢
                  simp [h2t]
              · simp [beq_eq_false_iff_ne.mpr h1]
            have heqS : (some CmdKind.step == some CmdKind.step) = true := rfl
            rw [heqS]; simp [hcond]
          have hStRaw : (r.byteValid && !s.sending && s.rxIndex == 4#3 && !false &&
              (s.checksum == r.byteOut && s.highByte &&& 240#8 == 0#8 && decide (s.opcode ≤ 2#8)) &&
              s.opcode == 1#8 && (s.highByte &&& 15#8 == 0#8 && s.lowByte == 0#8) &&
              s.length != 0#8 && decide (s.length ≤ 128#8)) = false := hStartF
          have hResp : (svcCombEval s r.byteValid r.byteOut false false coreWinner).respond = true := by
            change (_ || false || _) = true; rw [hStRaw, hPacketT]; simp
          have hTx' := txRefines_start_reply_of_kind ⟨hSend, hTxBusy⟩ r.byteValid r.byteOut false false coreWinner hResp
            (fun h => by cases h) false true false 1#8 0xC1 0
            hClearF hWfT hAppF hOp1 rfl rfl
          have hRegs :
              let s' := svcTxStep s r.byteValid r.byteOut false false coreWinner
              s'.length = s.length ∧ s'.cached = s.cached ∧ s'.rxIndex = 0#3 := by
            unfold svcTxStep; dsimp only; rw [hClearRaw, hStRaw, hPacketT]; simp [hOp1]
          rcases hRegs with ⟨hL, hC, hRI⟩
          have hCondF : ((tpToken (some fs) == 0) && !sp.tape.isEmpty && decide (sp.tape.length ≤ tpContext)) = false := by
            by_cases h1 : tpToken (some fs) = 0
            · by_cases h2 : sp.tape.isEmpty = false
              · have h3 : ¬(sp.tape.length ≤ tpContext) := fun h => hSt ⟨h1, h2, h⟩
                simp [h3]
              · have h2t : sp.tape.isEmpty = true := by cases h : sp.tape.isEmpty <;> simp [h] at h2 ⊢
                simp [h2t]
            · simp [beq_eq_false_iff_ne.mpr h1]
          simp only [tpDispatch, hOp, hPlan, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
                     hCondF, ↓reduceIte, tpReply]
          exact ⟨hSb', hTx', by rw [hL]; exact hSvc.2.2.1, by rw [hC]; exact hSvc.2.2.2.1,
                 hSvc.2.2.2.2.1, partialRefines_nil hRI⟩

end Stories260k.Proof.ServiceRefinement
