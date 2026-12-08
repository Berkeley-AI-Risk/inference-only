/-
  Gate-level combinational datapath equivalence & 3-state X-isolation proofs for
  `stories260k_core` directly inside the flattened 16,102-wire `serviceNetlist`.

  Proves (all with full 3-state X-isolation via `unroll_cone_3state` + `bv_decide`):
    1. Constant netlist cells (`1241 = 0`, `5637 = 1`, `7387 = 1`, `7906 = 1`).
    2. `result[63:0]` 4-to-1 unit mux (`mac_value` / `quotient` / `root_value` / `simple_value`).
    3. `weight_q[9:0]` 16-to-1 weight ROM bank mux (selected by `weight_rom_ADAREG_G[14..17]`).
    4. `arg0[63:0]` and `arg1[63:0]` operand muxes across all 104 PCs (including 2-state
       cleanliness of `arg1` even on 1-ary PCs for `Observer.authenticateIssuePayload`).
    5. `w10B` (`arg2[15:0]`), `mulA_lo[25:0]`, `mulA_hi[20:0]`, and `mulB[32:0]` muxes.
    6. `expClamp` (`2160, 2161`), `rootLoad` (`radicand_shift_q/D`), and `divLoad`
       (`divisor_q/D`, `6597`, `dividend_shift_q/D`, `7336`) adapters.
    7. `simpleAddSub` (128 ALU cells) and `simple_value_d[63:0]` across all 10 fast ops.
-/

import Std.Tactic.BVDecide
import Stories260k.Proof.ConeEngine
import Stories260k.Proof.ArithCommon
import Stories260k.Proof.CoreControl
import Stories260k.Proof.CoreDatapathCones

namespace Stories260k.Proof.CoreDatapathMux

open Stories260k Stories260k.Primitives Stories260k.Netlist
open Stories260k.Generated.Service
open Stories260k.Proof.ConeEngine Stories260k.Proof.ArithCommon
open Stories260k.Proof.CoreControl Stories260k.Proof.CoreDatapathCones

/-! ## 1. Bit-Vector Join Helpers & Constant Wires -/

theorem wireBitsEq_join2 {W : Array Bit4} {wids : Array Nat} {n m : Nat}
    {lo : BitVec n} {hi : BitVec m} {full : BitVec (n + m)}
    (hlo : wireBitsEq W (wids.extract 0 n) lo)
    (hhi : wireBitsEq W (wids.extract n (n + m)) hi)
    (hsz : n + m ≤ wids.size)
    (hfullLo : ∀ k, k < n → full.getLsbD k = lo.getLsbD k)
    (hfullHi : ∀ k, k < m → full.getLsbD (n + k) = hi.getLsbD k) :
    wireBitsEq W wids full := by
  intro k hk
  by_cases hkn : k < n
  · have h1 := hlo k hkn
    rw [hfullLo k hkn]
    have hget : (wids.extract 0 n).getD k 0 = wids.getD k 0 := by
      simp [Array.getD, Array.getElem_extract, show k < wids.size by omega,
            show k < min n wids.size by omega]
    rwa [hget] at h1
  · have hkm : k - n < m := by omega
    have h1 := hhi (k - n) hkm
    have hkEq : n + (k - n) = k := by omega
    rw [← hkEq, hfullHi (k - n) hkm, hkEq]
    have hget : (wids.extract n (n + m)).getD (k - n) 0 = wids.getD k 0 := by
      simp [Array.getD, Array.getElem_extract, show k < wids.size by omega,
            show k - n < min (n + m) wids.size - n by omega, hkEq]
    rwa [hget] at h1

theorem wireBitsEq_join4_64 {W : Array Bit4} {wids : Array Nat} {full : BitVec 64}
    (hsz : 64 ≤ wids.size)
    (h0 : wireBitsEq W (wids.extract 0 16) (full.extractLsb' 0 16))
    (h1 : wireBitsEq W (wids.extract 16 32) (full.extractLsb' 16 16))
    (h2 : wireBitsEq W (wids.extract 32 48) (full.extractLsb' 32 16))
    (h3 : wireBitsEq W (wids.extract 48 64) (full.extractLsb' 48 16)) :
    wireBitsEq W wids full := by
  intro k hk
  by_cases c0 : k < 16
  · have h := h0 k c0
    have hget : (wids.extract 0 16).getD k 0 = wids.getD k 0 := by
      simp [Array.getD, Array.getElem_extract, show k < wids.size by omega,
            show k < min 16 wids.size by omega]
    rw [hget] at h; simpa [BitVec.getLsbD_extractLsb', c0] using h
  · by_cases c1 : k < 32
    · have hk' : k - 16 < 16 := by omega
      have h := h1 (k - 16) hk'
      have hget : (wids.extract 16 32).getD (k - 16) 0 = wids.getD k 0 := by
        simp [Array.getD, Array.getElem_extract, show k < wids.size by omega,
              show k - 16 < min 32 wids.size - 16 by omega, show 16 + (k - 16) = k by omega]
      rw [hget] at h; simpa [BitVec.getLsbD_extractLsb', hk', show 16 + (k - 16) = k by omega] using h
    · by_cases c2 : k < 48
      · have hk' : k - 32 < 16 := by omega
        have h := h2 (k - 32) hk'
        have hget : (wids.extract 32 48).getD (k - 32) 0 = wids.getD k 0 := by
          simp [Array.getD, Array.getElem_extract, show k < wids.size by omega,
                show k - 32 < min 48 wids.size - 32 by omega, show 32 + (k - 32) = k by omega]
        rw [hget] at h; simpa [BitVec.getLsbD_extractLsb', hk', show 32 + (k - 32) = k by omega] using h
      · have hk' : k - 48 < 16 := by omega
        have h := h3 (k - 48) hk'
        have hget : (wids.extract 48 64).getD (k - 48) 0 = wids.getD k 0 := by
          simp [Array.getD, Array.getElem_extract, show k < wids.size by omega,
                show k - 48 < min 64 wids.size - 48 by omega, show 48 + (k - 48) = k by omega]
        rw [hget] at h; simpa [BitVec.getLsbD_extractLsb', hk', show 48 + (k - 48) = k by omega] using h

theorem wireBitsDual_slice {W : Array Bit4} {wids : Array Nat} {n : Nat}
    {bv : BitVec n} {known : Bool} (h : wireBitsDual W wids bv known)
    (lo len : Nat) (hle : lo + len ≤ n) :
    wireBitsDual W (wids.extract lo (lo + len)) (bv.extractLsb' lo len) known := by
  intro k hk
  have h1 := h (lo + k) (by omega)
  have hget : (wids.extract lo (lo + len)).getD k 0 = wids.getD (lo + k) 0 := by
    by_cases hsz : lo + k < wids.size
    · simp [Array.getD, Array.getElem_extract, hsz, show k < min (lo + len) wids.size - lo by omega]
    · simp [Array.getD, hsz, show ¬ (k < min (lo + len) wids.size - lo) by omega]
  rw [hget]; simpa [BitVec.getLsbD_extractLsb', hk] using h1

/-- Constant GND/VCC wire proofs directly on `evalCombAll serviceNetlist`. -/
theorem wire_1241_zero (st : CircuitState) (rst rx : Bool) :
    (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 1241 .x = .zero := by
  have hCells := checkConeCells_sound serviceNetlist #[312] #[.gnd 1241]
    serviceNetlist_ssa constCell_1241_valid st (seedAll serviceNetlist st (svcInputs rst rx))
    (seedAll_size _ _ _)
  exact hCells 0 (by decide)

theorem wire_5637_one (st : CircuitState) (rst rx : Bool) :
    (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 5637 .x = .one := by
  have hCells := checkConeCells_sound serviceNetlist #[311] #[.vcc 5637]
    serviceNetlist_ssa constCell_5637_valid st (seedAll serviceNetlist st (svcInputs rst rx))
    (seedAll_size _ _ _)
  exact hCells 0 (by decide)

theorem wire_7387_one (st : CircuitState) (rst rx : Bool) :
    (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 7387 .x = .one := by
  have hCells := checkConeCells_sound serviceNetlist #[289] #[.vcc 7387]
    serviceNetlist_ssa constCell_7387_valid st (seedAll serviceNetlist st (svcInputs rst rx))
    (seedAll_size _ _ _)
  exact hCells 0 (by decide)

theorem wire_7906_one (st : CircuitState) (rst rx : Bool) :
    (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 7906 .x = .one := by
  have hCells := checkConeCells_sound serviceNetlist #[296] #[.vcc 7906]
    serviceNetlist_ssa constCell_7906_valid st (seedAll serviceNetlist st (svcInputs rst rx))
    (seedAll_size _ _ _)
  exact hCells 0 (by decide)

/-! ## 2. `result[63:0]` 4-to-1 Unit Mux (3-State X-Isolated) -/

def dpResultSpec (pc : BitVec 8) (mac quot simple : BitVec 64) (root : BitVec 23) : BitVec 64 :=
  if isMultiplyPc pc then mac
  else if isDivPc pc then quot
  else if isRootPc pc then root.zeroExtend 64
  else simple

private theorem resultLo_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < resultLoConeCells.size), CombCellEq st W resultLoConeCells[j])
    (pc : BitVec 8) (hpc : pc < 104#8)
    (macLo quotLo simpleLo : BitVec 32) (root : BitVec 23)
    (macK quotK simpleK rootK : Bool)
    (hneed : (if isMultiplyPc pc then macK
              else if isDivPc pc then quotK
              else if isRootPc pc then rootK
              else simpleK) = true)
    (hpcW : wireBitsEq W ctrlPcWires pc)
    (hmacW : wireBitsDual W (macValWires.extract 0 32) macLo macK)
    (hquotW : wireBitsDual W (divQuotWires.extract 0 32) quotLo quotK)
    (hrootW : wireBitsDual W rootResWires root rootK)
    (hsimpW : wireBitsDual W (simpleQWires.extract 0 32) simpleLo simpleK) :
    wireBitsEq W (resultWires.extract 0 32)
      (if isMultiplyPc pc then macLo
       else if isDivPc pc then quotLo
       else if isRootPc pc then root.zeroExtend 32
       else simpleLo) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem resultHi_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < resultHiConeCells.size), CombCellEq st W resultHiConeCells[j])
    (pc : BitVec 8) (hpc : pc < 104#8)
    (macHi quotHi simpleHi : BitVec 32)
    (macK quotK simpleK : Bool)
    (hneed : (if isMultiplyPc pc then macK
              else if isDivPc pc then quotK
              else if isRootPc pc then true
              else simpleK) = true)
    (hpcW : wireBitsEq W ctrlPcWires pc)
    (hmacW : wireBitsDual W (macValWires.extract 32 64) macHi macK)
    (hquotW : wireBitsDual W (divQuotWires.extract 32 64) quotHi quotK)
    (hsimpW : wireBitsDual W (simpleQWires.extract 32 64) simpleHi simpleK) :
    wireBitsEq W (resultWires.extract 32 64)
      (if isMultiplyPc pc then macHi
       else if isDivPc pc then quotHi
       else if isRootPc pc then 0#32
       else simpleHi) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

theorem core_result_equiv (st : CircuitState) (rst rx : Bool)
    (pc : BitVec 8) (hpc : pc < 104#8)
    (mac quot simple : BitVec 64) (root : BitVec 23)
    (macK quotK simpleK rootK : Bool)
    (hneed : (if isMultiplyPc pc then macK
              else if isDivPc pc then quotK
              else if isRootPc pc then rootK
              else simpleK) = true)
    (hpcW : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) ctrlPcWires pc)
    (hmacW : wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) macValWires mac macK)
    (hquotW : wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) divQuotWires quot quotK)
    (hrootW : wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) rootResWires root rootK)
    (hsimpW : wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) simpleQWires simple simpleK) :
    wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      resultWires (dpResultSpec pc mac quot simple root) := by
  have hLoCells := checkConeCells_sound serviceNetlist resultLoConeIndices resultLoConeCells
    serviceNetlist_ssa resultLoConeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hHiCells := checkConeCells_sound serviceNetlist resultHiConeIndices resultHiConeCells
    serviceNetlist_ssa resultHiConeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hLo := resultLo_core st _ hLoCells pc hpc
    (mac.extractLsb' 0 32) (quot.extractLsb' 0 32) (simple.extractLsb' 0 32) root
    macK quotK simpleK rootK hneed hpcW
    (wireBitsDual_slice hmacW 0 32 (by omega))
    (wireBitsDual_slice hquotW 0 32 (by omega))
    hrootW
    (wireBitsDual_slice hsimpW 0 32 (by omega))
  have hneedHi : (if isMultiplyPc pc then macK else if isDivPc pc then quotK else if isRootPc pc then true else simpleK) = true := by
    split <;> rename_i h1
    · simp only [h1, ↓reduceIte] at hneed; exact hneed
    · split <;> rename_i h2
      · simp only [h1, h2, ↓reduceIte] at hneed; exact hneed
      · split <;> rename_i h3
        · rfl
        · simp only [h1, h2, h3] at hneed; exact hneed
  have hHi := resultHi_core st _ hHiCells pc hpc
    (mac.extractLsb' 32 32) (quot.extractLsb' 32 32) (simple.extractLsb' 32 32)
    macK quotK simpleK hneedHi hpcW
    (wireBitsDual_slice hmacW 32 32 (by omega))
    (wireBitsDual_slice hquotW 32 32 (by omega))
    (wireBitsDual_slice hsimpW 32 32 (by omega))
  refine wireBitsEq_join2 hLo hHi (by decide) ?_ ?_
  · intro k hk; unfold dpResultSpec
    split
    · simp [hk]
    · split
      · simp [hk]
      · split
        · simp [hk, show k < 64 by omega]
        · simp [hk]
  · intro k hk; unfold dpResultSpec
    split
    · simp [hk]
    · split
      · simp [hk]
      · split
        · rw [BitVec.getLsbD_setWidth, BitVec.getLsbD, BitVec.getLsbD_zero, Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hlt : root.toNat < 2 ^ (32 + k) :=
            Nat.lt_of_lt_of_le root.isLt (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.div_eq_of_lt hlt]; simp
        · simp [hk]

/-! ## 3. `weight_q[9:0]` 16-to-1 Weight Bank Mux (3-State X-Isolated) -/

def weightBankRdWires (bank : Nat) : Array Nat :=
  match bank with
  | 0 => weightBank0RdWires   | 1 => weightBank1RdWires   | 2 => weightBank2RdWires   | 3 => weightBank3RdWires
  | 4 => weightBank4RdWires   | 5 => weightBank5RdWires   | 6 => weightBank6RdWires   | 7 => weightBank7RdWires
  | 8 => weightBank8RdWires   | 9 => weightBank9RdWires   | 10 => weightBank10RdWires | 11 => weightBank11RdWires
  | 12 => weightBank12RdWires | 13 => weightBank13RdWires | 14 => weightBank14RdWires | _ => weightBank15RdWires

private theorem weightMux_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < weightMuxConeCells.size), CombCellEq st W weightMuxConeCells[j])
    (adareg : BitVec 4)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 10)
    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 : Bool)
    (had : wireBitsEq W wromAdaregWires adareg)
    (h0 : wireBitsDual W weightBank0RdWires b0 k0) (h1 : wireBitsDual W weightBank1RdWires b1 k1)
    (h2 : wireBitsDual W weightBank2RdWires b2 k2) (h3 : wireBitsDual W weightBank3RdWires b3 k3)
    (h4 : wireBitsDual W weightBank4RdWires b4 k4) (h5 : wireBitsDual W weightBank5RdWires b5 k5)
    (h6 : wireBitsDual W weightBank6RdWires b6 k6) (h7 : wireBitsDual W weightBank7RdWires b7 k7)
    (h8 : wireBitsDual W weightBank8RdWires b8 k8) (h9 : wireBitsDual W weightBank9RdWires b9 k9)
    (h10 : wireBitsDual W weightBank10RdWires b10 k10) (h11 : wireBitsDual W weightBank11RdWires b11 k11)
    (h12 : wireBitsDual W weightBank12RdWires b12 k12) (h13 : wireBitsDual W weightBank13RdWires b13 k13)
    (h14 : wireBitsDual W weightBank14RdWires b14 k14) (h15 : wireBitsDual W weightBank15RdWires b15 k15)
    (hneed : (if adareg == 0#4 then k0 else if adareg == 1#4 then k1 else if adareg == 2#4 then k2 else if adareg == 3#4 then k3
      else if adareg == 4#4 then k4 else if adareg == 5#4 then k5 else if adareg == 6#4 then k6 else if adareg == 7#4 then k7
      else if adareg == 8#4 then k8 else if adareg == 9#4 then k9 else if adareg == 10#4 then k10 else if adareg == 11#4 then k11
      else if adareg == 12#4 then k12 else if adareg == 13#4 then k13 else if adareg == 14#4 then k14 else k15) = true) :
    wireBitsEq W weightQWires
      (if adareg == 0#4 then b0 else if adareg == 1#4 then b1 else if adareg == 2#4 then b2 else if adareg == 3#4 then b3
       else if adareg == 4#4 then b4 else if adareg == 5#4 then b5 else if adareg == 6#4 then b6 else if adareg == 7#4 then b7
       else if adareg == 8#4 then b8 else if adareg == 9#4 then b9 else if adareg == 10#4 then b10 else if adareg == 11#4 then b11
       else if adareg == 12#4 then b12 else if adareg == 13#4 then b13 else if adareg == 14#4 then b14 else b15) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem adareg_taut (adareg : BitVec 4) :
    (if adareg == 0#4 then adareg == 0#4 else if adareg == 1#4 then adareg == 1#4
     else if adareg == 2#4 then adareg == 2#4 else if adareg == 3#4 then adareg == 3#4
     else if adareg == 4#4 then adareg == 4#4 else if adareg == 5#4 then adareg == 5#4
     else if adareg == 6#4 then adareg == 6#4 else if adareg == 7#4 then adareg == 7#4
     else if adareg == 8#4 then adareg == 8#4 else if adareg == 9#4 then adareg == 9#4
     else if adareg == 10#4 then adareg == 10#4 else if adareg == 11#4 then adareg == 11#4
     else if adareg == 12#4 then adareg == 12#4 else if adareg == 13#4 then adareg == 13#4
     else if adareg == 14#4 then adareg == 14#4 else adareg == 15#4) = true := by
  revert adareg; decide

theorem core_weight_mux_equiv (st : CircuitState) (rst rx : Bool)
    (adareg : BitVec 4) (bankVal : BitVec 10)
    (had : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) wromAdaregWires adareg)
    (hbank : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      (weightBankRdWires adareg.toNat) bankVal) :
    wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      weightQWires bankVal := by
  have hCells := checkConeCells_sound serviceNetlist weightMuxConeIndices weightMuxConeCells
    serviceNetlist_ssa weightMuxConeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  -- Specialize for idx = 0..15 cleanly
  have mkB16 : ∀ (idx : Nat), idx < 16 →
      wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
        (weightBankRdWires idx) bankVal (adareg == BitVec.ofNat 4 idx) := by
    intro idx hlt
    cases heq : (adareg == BitVec.ofNat 4 idx)
    · exact wireBitsDual_false _ _ _
    · have h : adareg.toNat = idx := by rw [beq_iff_eq.mp heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rw [← h]; exact wireBitsDual_of_eq hbank
  have hres := weightMux_core st _ hCells adareg
    bankVal bankVal bankVal bankVal bankVal bankVal bankVal bankVal
    bankVal bankVal bankVal bankVal bankVal bankVal bankVal bankVal
    (adareg == 0#4) (adareg == 1#4) (adareg == 2#4) (adareg == 3#4)
    (adareg == 4#4) (adareg == 5#4) (adareg == 6#4) (adareg == 7#4)
    (adareg == 8#4) (adareg == 9#4) (adareg == 10#4) (adareg == 11#4)
    (adareg == 12#4) (adareg == 13#4) (adareg == 14#4) (adareg == 15#4)
    had
    (mkB16 0 (by omega)) (mkB16 1 (by omega)) (mkB16 2 (by omega)) (mkB16 3 (by omega))
    (mkB16 4 (by omega)) (mkB16 5 (by omega)) (mkB16 6 (by omega)) (mkB16 7 (by omega))
    (mkB16 8 (by omega)) (mkB16 9 (by omega)) (mkB16 10 (by omega)) (mkB16 11 (by omega))
    (mkB16 12 (by omega)) (mkB16 13 (by omega)) (mkB16 14 (by omega)) (mkB16 15 (by omega))
    (adareg_taut adareg)
  simpa [ite_self] using hres

/-! ## 4. Canonical Read-Latch State & `arg0` / `arg1` / `arg2` Specifications -/

/-- Exact snapshot of all 24 core memory output latches (each with its own 2-state `Known` flag). -/
structure CoreReadLatches where
  tape    : BitVec 9  := 0#9
  tapeK   : Bool := false
  token   : BitVec 10 := 0#10
  tokenK  : Bool := false
  ss      : BitVec 48 := 0#48
  ssK     : Bool := false
  den     : BitVec 48 := 0#48
  denK    : Bool := false
  a       : BitVec 64 := 0#64
  aK      : Bool := false
  b       : BitVec 64 := 0#64
  bK      : Bool := false
  c       : BitVec 64 := 0#64
  cK      : Bool := false
  e       : BitVec 32 := 0#32
  eK      : Bool := false
  best    : BitVec 48 := 0#48
  bestK   : Bool := false
  winner  : BitVec 10 := 0#10
  winnerK : Bool := false
  x       : BitVec 16 := 0#16
  xK      : Bool := false
  n       : BitVec 16 := 0#16
  nK      : Bool := false
  q       : BitVec 40 := 0#40
  qK      : Bool := false
  k       : BitVec 40 := 0#40
  kK      : Bool := false
  v       : BitVec 40 := 0#40
  vK      : Bool := false
  out     : BitVec 40 := 0#40
  outK    : Bool := false
  score   : BitVec 40 := 0#40
  scoreK  : Bool := false
  prob    : BitVec 32 := 0#32
  probK   : Bool := false
  max_    : BitVec 48 := 0#48
  maxK    : Bool := false
  sum_    : BitVec 40 := 0#40
  sumK    : Bool := false
  att     : BitVec 56 := 0#56
  attK    : Bool := false
  gate    : BitVec 40 := 0#40
  gateK   : Bool := false
  up      : BitVec 40 := 0#40
  upK     : Bool := false
  logit   : BitVec 40 := 0#40
  logitK  : Bool := false
  rotary  : BitVec 16 := 0#16
  rotaryK : Bool := false
  kc0     : BitVec 16 := 0#16
  kc0K    : Bool := false
  kc1     : BitVec 16 := 0#16
  kc1K    : Bool := false
  vc0     : BitVec 16 := 0#16
  vc0K    : Bool := false
  vc1     : BitVec 16 := 0#16
  vc1K    : Bool := false
  kcSel   : Bool := false
  kcSelK  : Bool := false
  vcSel   : Bool := false
  vcSelK  : Bool := false
  weightQ : BitVec 10 := 0#10
  weightK : Bool := false
  deriving Inhabited

/-- Hardware wire predicate binding every read latch in `CoreReadLatches` to `W`.
    Every single latch (including `b_operand`, `kc_selected`, `vc_selected`, and
    `weight_q`) is tracked with full 3-state `ofDual` monotonicity, requiring ZERO
    2-state cold-powerup assumptions. -/
def CoreReadLatchesHw (W : Array Bit4) (lat : CoreReadLatches) : Prop :=
  wireBitsDual W tapeRdWires lat.tape lat.tapeK ∧
  wireBitsDual W tokenRdWires lat.token lat.tokenK ∧
  wireBitsDual W ssRdWires lat.ss lat.ssK ∧
  wireBitsDual W denRdWires lat.den lat.denK ∧
  wireBitsDual W aRdWires lat.a lat.aK ∧
  wireBitsDual W bRdWires lat.b lat.bK ∧
  wireBitsDual W cRdWires lat.c lat.cK ∧
  wireBitsDual W eRdWires lat.e lat.eK ∧
  wireBitsDual W bestRdWires lat.best lat.bestK ∧
  wireBitsDual W winnerRdWires lat.winner lat.winnerK ∧
  wireBitsDual W xRdWires lat.x lat.xK ∧
  wireBitsDual W nRdWires lat.n lat.nK ∧
  wireBitsDual W qRdWires lat.q lat.qK ∧
  wireBitsDual W kRdWires lat.k lat.kK ∧
  wireBitsDual W vRdWires lat.v lat.vK ∧
  wireBitsDual W outRdWires lat.out lat.outK ∧
  wireBitsDual W scoreRdWires lat.score lat.scoreK ∧
  wireBitsDual W probRdWires lat.prob lat.probK ∧
  wireBitsDual W maxRdWires lat.max_ lat.maxK ∧
  wireBitsDual W sumRdWires lat.sum_ lat.sumK ∧
  wireBitsDual W attRdWires lat.att lat.attK ∧
  wireBitsDual W gateRdWires lat.gate lat.gateK ∧
  wireBitsDual W upRdWires lat.up lat.upK ∧
  wireBitsDual W logitRdWires lat.logit lat.logitK ∧
  wireBitsDual W rotaryRdWires lat.rotary lat.rotaryK ∧
  wireBitsDual W kc0RdWires lat.kc0 lat.kc0K ∧
  wireBitsDual W kc1RdWires lat.kc1 lat.kc1K ∧
  wireBitsDual W vc0RdWires lat.vc0 lat.vc0K ∧
  wireBitsDual W vc1RdWires lat.vc1 lat.vc1K ∧
  ofDual lat.kcSel lat.kcSelK ≤ W.getD 3675 .x ∧
  ofDual lat.vcSel lat.vcSelK ≤ W.getD 3672 .x ∧
  wireBitsDual W weightQWires lat.weightQ lat.weightK ∧
  W.getD 3980 .x = Bit4.ofBool (lat.b.getLsbD 1)

/-- Exact 64-bit `arg0` value for all 104 PCs (matching `schedule.svh`). -/
abbrev dpArg0Val (pc : BitVec 8)
    (tape : BitVec 9) (token : BitVec 10) (ss den : BitVec 48)
    (a b c : BitVec 64) (best : BitVec 48)
    (x : BitVec 16) (q k v out score : BitVec 40)
    (max_ : BitVec 48) (sum_ : BitVec 40) (att : BitVec 56)
    (gate up logit : BitVec 40) : BitVec 64 :=
  if pc == 0#8 then tape.zeroExtend 64
  else if pc == 1#8 then token.signExtend 64
  else if pc == 3#8 || pc == 60#8 || pc == 91#8 then ss.signExtend 64
  else if pc == 4#8 || pc == 61#8 || pc == 92#8 then 10737#64
  else if pc == 5#8 || pc == 62#8 || pc == 93#8 then den.signExtend 64
  else if pc == 6#8 || pc == 57#8 || pc == 63#8 || pc == 88#8 || pc == 94#8 then x.signExtend 64
  else if pc == 7#8 || pc == 8#8 || pc == 9#8 || pc == 13#8 || pc == 17#8 || pc == 21#8 ||
          pc == 23#8 || pc == 25#8 || pc == 31#8 || pc == 33#8 || pc == 45#8 || pc == 48#8 ||
          pc == 56#8 || pc == 58#8 || pc == 64#8 || pc == 65#8 || pc == 66#8 || pc == 70#8 ||
          pc == 74#8 || pc == 76#8 || pc == 81#8 || pc == 87#8 || pc == 89#8 || pc == 95#8 ||
          pc == 96#8 || pc == 97#8 then a
  else if pc == 11#8 || pc == 12#8 || pc == 22#8 || pc == 24#8 then q.signExtend 64
  else if pc == 15#8 || pc == 16#8 || pc == 30#8 || pc == 32#8 || pc == 38#8 then k.signExtend 64
  else if pc == 19#8 || pc == 20#8 || pc == 39#8 then v.signExtend 64
  else if pc == 26#8 || pc == 28#8 || pc == 34#8 || pc == 36#8 || pc == 79#8 || pc == 82#8 || pc == 83#8 then b
  else if pc == 27#8 || pc == 29#8 || pc == 35#8 || pc == 37#8 then c
  else if pc == 40#8 then BitVec.ofInt 64 (-1099511627776)
  else if pc == 43#8 || pc == 44#8 then score.signExtend 64
  else if pc == 46#8 || pc == 47#8 then max_.signExtend 64
  else if pc == 49#8 then sum_.signExtend 64
  else if pc == 51#8 || pc == 52#8 then att.signExtend 64
  else if pc == 54#8 || pc == 55#8 || pc == 85#8 || pc == 86#8 then out.signExtend 64
  else if pc == 68#8 || pc == 69#8 || pc == 75#8 || pc == 77#8 || pc == 78#8 then gate.signExtend 64
  else if pc == 72#8 || pc == 73#8 then up.signExtend 64
  else if pc == 80#8 then 1073741824#64
  else if pc == 99#8 || pc == 100#8 || pc == 102#8 then logit.signExtend 64
  else if pc == 103#8 then best.signExtend 64
  else 0#64

/-- Exact 3-state known condition for `arg0` (note: synthesized LUT on `arg0[1]` also requires `bK` when `pc ∈ {27,29,35,37}`). -/
abbrev dpArg0Known (pc : BitVec 8)
    (tapeK tokenK ssK denK aK bK cK bestK xK qK kK vK outK scoreK maxK sumK attK gateK upK logitK : Bool) : Bool :=
  if pc == 0#8 then tapeK
  else if pc == 1#8 then tokenK
  else if pc == 3#8 || pc == 60#8 || pc == 91#8 then ssK
  else if pc == 5#8 || pc == 62#8 || pc == 93#8 then denK
  else if pc == 6#8 || pc == 57#8 || pc == 63#8 || pc == 88#8 || pc == 94#8 then xK
  else if pc == 7#8 || pc == 8#8 || pc == 9#8 || pc == 13#8 || pc == 17#8 || pc == 21#8 ||
          pc == 23#8 || pc == 25#8 || pc == 31#8 || pc == 33#8 || pc == 45#8 || pc == 48#8 ||
          pc == 56#8 || pc == 58#8 || pc == 64#8 || pc == 65#8 || pc == 66#8 || pc == 70#8 ||
          pc == 74#8 || pc == 76#8 || pc == 81#8 || pc == 87#8 || pc == 89#8 || pc == 95#8 ||
          pc == 96#8 || pc == 97#8 then aK
  else if pc == 11#8 || pc == 12#8 || pc == 22#8 || pc == 24#8 then qK
  else if pc == 15#8 || pc == 16#8 || pc == 30#8 || pc == 32#8 || pc == 38#8 then kK
  else if pc == 19#8 || pc == 20#8 || pc == 39#8 then vK
  else if pc == 26#8 || pc == 28#8 || pc == 34#8 || pc == 36#8 || pc == 79#8 || pc == 82#8 || pc == 83#8 then bK
  else if pc == 27#8 || pc == 29#8 || pc == 35#8 || pc == 37#8 then cK
  else if pc == 43#8 || pc == 44#8 then scoreK
  else if pc == 46#8 || pc == 47#8 then maxK
  else if pc == 49#8 then sumK
  else if pc == 51#8 || pc == 52#8 then attK
  else if pc == 54#8 || pc == 55#8 || pc == 85#8 || pc == 86#8 then outK
  else if pc == 68#8 || pc == 69#8 || pc == 75#8 || pc == 77#8 || pc == 78#8 then gateK
  else if pc == 72#8 || pc == 73#8 then upK
  else if pc == 99#8 || pc == 100#8 || pc == 102#8 then logitK
  else if pc == 103#8 then bestK
  else true

/-- Exact 64-bit `arg1` value for all 104 PCs (matching `schedule.svh`, 0 on 1-ary ops). -/
abbrev dpArg1Val (pc : BitVec 8) (ii : BitVec 9)
    (ss den : BitVec 48) (a : BitVec 64) (e : BitVec 32) (best : BitVec 48)
    (x : BitVec 16) (q k out score : BitVec 40) (prob : BitVec 32)
    (sum_ up logit : BitVec 40) (rotary : BitVec 16) (wq : BitVec 10) : BitVec 64 :=
  if pc == 1#8 then ii.zeroExtend 64
  else if pc == 3#8 || pc == 60#8 || pc == 91#8 then x.signExtend 64
  else if pc == 4#8 || pc == 61#8 || pc == 92#8 then ss.signExtend 64
  else if pc == 6#8 || pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 54#8 ||
          pc == 63#8 || pc == 68#8 || pc == 72#8 || pc == 85#8 || pc == 94#8 || pc == 99#8 then wq.signExtend 64
  else if pc == 7#8 || pc == 20#8 || pc == 55#8 || pc == 64#8 || pc == 69#8 ||
          pc == 73#8 || pc == 86#8 || pc == 95#8 then 512#64
  else if pc == 8#8 || pc == 65#8 || pc == 96#8 then den.signExtend 64
  else if pc == 12#8 || pc == 16#8 || pc == 81#8 then 256#64
  else if pc == 22#8 || pc == 24#8 || pc == 30#8 || pc == 32#8 then rotary.signExtend 64
  else if pc == 23#8 || pc == 25#8 || pc == 43#8 then q.signExtend 64
  else if pc == 26#8 || pc == 27#8 || pc == 34#8 || pc == 35#8 then 16384#64
  else if pc == 31#8 || pc == 33#8 then k.signExtend 64
  else if pc == 44#8 then 11585#64
  else if pc == 45#8 then 8388608#64
  else if pc == 46#8 || pc == 47#8 then score.signExtend 64
  else if pc == 49#8 || pc == 51#8 then prob.signExtend 64
  else if pc == 52#8 then sum_.signExtend 64
  else if pc == 57#8 || pc == 88#8 then out.signExtend 64
  else if pc == 77#8 || pc == 80#8 then e.signExtend 64
  else if pc == 78#8 then up.signExtend 64
  else if pc == 79#8 || pc == 82#8 then a
  else if pc == 102#8 then best.signExtend 64
  else if pc == 103#8 then logit.signExtend 64
  else 0#64

abbrev dpArg1Known (pc : BitVec 8)
    (ssK denK aK eK bestK xK qK kK outK scoreK probK sumK upK logitK rotaryK weightK : Bool) : Bool :=
  if pc == 3#8 || pc == 60#8 || pc == 91#8 then xK
  else if pc == 4#8 || pc == 61#8 || pc == 92#8 then ssK
  else if pc == 6#8 || pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 54#8 ||
          pc == 63#8 || pc == 68#8 || pc == 72#8 || pc == 85#8 || pc == 94#8 || pc == 99#8 then weightK
  else if pc == 8#8 || pc == 65#8 || pc == 96#8 then denK
  else if pc == 22#8 || pc == 24#8 || pc == 30#8 || pc == 32#8 then rotaryK
  else if pc == 23#8 || pc == 25#8 || pc == 43#8 then qK
  else if pc == 31#8 || pc == 33#8 then kK
  else if pc == 46#8 || pc == 47#8 then scoreK
  else if pc == 49#8 || pc == 51#8 then probK
  else if pc == 52#8 then sumK
  else if pc == 57#8 || pc == 88#8 then outK
  else if pc == 77#8 || pc == 80#8 then eK
  else if pc == 78#8 then upK
  else if pc == 79#8 || pc == 82#8 then aK
  else if pc == 102#8 then bestK
  else if pc == 103#8 then logitK
  else true

/-- Exact 64-bit `arg2` value for all 104 PCs (matching `schedule.svh`). -/
abbrev dpArg2Val (pc : BitVec 8) (ii : BitVec 9)
    (x n rotary kc0 kc1 vc0 vc1 : BitVec 16) (kcSel vcSel : Bool)
    (att : BitVec 56) (gate : BitVec 40) : BitVec 64 :=
  if pc == 3#8 || pc == 60#8 || pc == 91#8 then x.signExtend 64
  else if pc == 4#8 || pc == 61#8 || pc == 92#8 then 256#64
  else if pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 68#8 || pc == 72#8 || pc == 99#8 then n.signExtend 64
  else if pc == 23#8 || pc == 25#8 || pc == 31#8 || pc == 33#8 then rotary.signExtend 64
  else if pc == 43#8 then (if kcSel then kc1 else kc0).signExtend 64
  else if pc == 51#8 then (if vcSel then vc1 else vc0).signExtend 64
  else if pc == 54#8 then att.signExtend 64
  else if pc == 77#8 then 1073741824#64
  else if pc == 85#8 then gate.signExtend 64
  else if pc == 102#8 then ii.zeroExtend 64
  else 0#64

abbrev dpArg2Known (pc : BitVec 8)
    (xK nK rotaryK kc0K kc1K vc0K vc1K kcSel kcSelK vcSel vcSelK attK gateK : Bool) : Bool :=
  if pc == 3#8 || pc == 60#8 || pc == 91#8 then xK
  else if pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 68#8 || pc == 72#8 || pc == 99#8 then nK
  else if pc == 23#8 || pc == 25#8 || pc == 31#8 || pc == 33#8 then rotaryK
  else if pc == 43#8 then kcSelK && (if kcSel then kc1K else kc0K)
  else if pc == 51#8 then vcSelK && (if vcSel then vc1K else vc0K)
  else if pc == 54#8 then attK
  else if pc == 85#8 then gateK
  else true

/-- Convenience wrappers over `CoreReadLatches`. -/
def dpArg0Spec (pc : BitVec 8) (lat : CoreReadLatches) : BitVec 64 :=
  dpArg0Val pc lat.tape lat.token lat.ss lat.den lat.a lat.b lat.c lat.best
    lat.x lat.q lat.k lat.v lat.out lat.score lat.max_ lat.sum_ lat.att lat.gate lat.up lat.logit

def dpArg0KnownSpec (pc : BitVec 8) (lat : CoreReadLatches) : Bool :=
  dpArg0Known pc lat.tapeK lat.tokenK lat.ssK lat.denK lat.aK lat.bK lat.cK lat.bestK
    lat.xK lat.qK lat.kK lat.vK lat.outK lat.scoreK lat.maxK lat.sumK lat.attK lat.gateK lat.upK lat.logitK

def dpArg1Spec (pc : BitVec 8) (ii : BitVec 9) (lat : CoreReadLatches) : BitVec 64 :=
  dpArg1Val pc ii lat.ss lat.den lat.a lat.e lat.best
    lat.x lat.q lat.k lat.out lat.score lat.prob lat.sum_ lat.up lat.logit lat.rotary lat.weightQ

def dpArg1KnownSpec (pc : BitVec 8) (lat : CoreReadLatches) : Bool :=
  dpArg1Known pc lat.ssK lat.denK lat.aK lat.eK lat.bestK
    lat.xK lat.qK lat.kK lat.outK lat.scoreK lat.probK lat.sumK lat.upK lat.logitK lat.rotaryK lat.weightK

def dpArg2Spec (pc : BitVec 8) (ii : BitVec 9) (lat : CoreReadLatches) : BitVec 64 :=
  dpArg2Val pc ii lat.x lat.n lat.rotary lat.kc0 lat.kc1 lat.vc0 lat.vc1 lat.kcSel lat.vcSel lat.att lat.gate

def dpArg2KnownSpec (pc : BitVec 8) (lat : CoreReadLatches) : Bool :=
  dpArg2Known pc lat.xK lat.nK lat.rotaryK lat.kc0K lat.kc1K lat.vc0K lat.vc1K lat.kcSel lat.kcSelK lat.vcSel lat.vcSelK lat.attK lat.gateK

/-! ## 5. `arg0[63:0]` 4-Chunk 3-State Proof (`arg0Chunk0..3Cone`) -/

abbrev sext16 (b : Bool) : BitVec 16 := if b then 0xFFFF#16 else 0#16

abbrev dpArg0Chunk0Val (pc : BitVec 8)
    (tape : BitVec 9) (token : BitVec 10) (ss den a b c best x q k v out score max_ sum_ att gate up logit : BitVec 16) : BitVec 16 :=
  if pc == 0#8 then tape.zeroExtend 16
  else if pc == 1#8 then token.signExtend 16
  else if pc == 3#8 || pc == 60#8 || pc == 91#8 then ss
  else if pc == 4#8 || pc == 61#8 || pc == 92#8 then 10737#16
  else if pc == 5#8 || pc == 62#8 || pc == 93#8 then den
  else if pc == 6#8 || pc == 57#8 || pc == 63#8 || pc == 88#8 || pc == 94#8 then x
  else if pc == 7#8 || pc == 8#8 || pc == 9#8 || pc == 13#8 || pc == 17#8 || pc == 21#8 ||
          pc == 23#8 || pc == 25#8 || pc == 31#8 || pc == 33#8 || pc == 45#8 || pc == 48#8 ||
          pc == 56#8 || pc == 58#8 || pc == 64#8 || pc == 65#8 || pc == 66#8 || pc == 70#8 ||
          pc == 74#8 || pc == 76#8 || pc == 81#8 || pc == 87#8 || pc == 89#8 || pc == 95#8 ||
          pc == 96#8 || pc == 97#8 then a
  else if pc == 11#8 || pc == 12#8 || pc == 22#8 || pc == 24#8 then q
  else if pc == 15#8 || pc == 16#8 || pc == 30#8 || pc == 32#8 || pc == 38#8 then k
  else if pc == 19#8 || pc == 20#8 || pc == 39#8 then v
  else if pc == 26#8 || pc == 28#8 || pc == 34#8 || pc == 36#8 || pc == 79#8 || pc == 82#8 || pc == 83#8 then b
  else if pc == 27#8 || pc == 29#8 || pc == 35#8 || pc == 37#8 then c
  else if pc == 40#8 then 0#16
  else if pc == 43#8 || pc == 44#8 then score
  else if pc == 46#8 || pc == 47#8 then max_
  else if pc == 49#8 then sum_
  else if pc == 51#8 || pc == 52#8 then att
  else if pc == 54#8 || pc == 55#8 || pc == 85#8 || pc == 86#8 then out
  else if pc == 68#8 || pc == 69#8 || pc == 75#8 || pc == 77#8 || pc == 78#8 then gate
  else if pc == 72#8 || pc == 73#8 then up
  else if pc == 80#8 then 0#16
  else if pc == 99#8 || pc == 100#8 || pc == 102#8 then logit
  else if pc == 103#8 then best
  else 0#16

abbrev dpArg0Chunk1Val (pc : BitVec 8)
    (tokS : Bool) (ss den a b c best : BitVec 16) (xS : Bool)
    (q k v out score max_ sum_ att gate up logit : BitVec 16) : BitVec 16 :=
  if pc == 0#8 then 0#16
  else if pc == 1#8 then sext16 tokS
  else if pc == 3#8 || pc == 60#8 || pc == 91#8 then ss
  else if pc == 4#8 || pc == 61#8 || pc == 92#8 then 0#16
  else if pc == 5#8 || pc == 62#8 || pc == 93#8 then den
  else if pc == 6#8 || pc == 57#8 || pc == 63#8 || pc == 88#8 || pc == 94#8 then sext16 xS
  else if pc == 7#8 || pc == 8#8 || pc == 9#8 || pc == 13#8 || pc == 17#8 || pc == 21#8 ||
          pc == 23#8 || pc == 25#8 || pc == 31#8 || pc == 33#8 || pc == 45#8 || pc == 48#8 ||
          pc == 56#8 || pc == 58#8 || pc == 64#8 || pc == 65#8 || pc == 66#8 || pc == 70#8 ||
          pc == 74#8 || pc == 76#8 || pc == 81#8 || pc == 87#8 || pc == 89#8 || pc == 95#8 ||
          pc == 96#8 || pc == 97#8 then a
  else if pc == 11#8 || pc == 12#8 || pc == 22#8 || pc == 24#8 then q
  else if pc == 15#8 || pc == 16#8 || pc == 30#8 || pc == 32#8 || pc == 38#8 then k
  else if pc == 19#8 || pc == 20#8 || pc == 39#8 then v
  else if pc == 26#8 || pc == 28#8 || pc == 34#8 || pc == 36#8 || pc == 79#8 || pc == 82#8 || pc == 83#8 then b
  else if pc == 27#8 || pc == 29#8 || pc == 35#8 || pc == 37#8 then c
  else if pc == 40#8 then 0#16
  else if pc == 43#8 || pc == 44#8 then score
  else if pc == 46#8 || pc == 47#8 then max_
  else if pc == 49#8 then sum_
  else if pc == 51#8 || pc == 52#8 then att
  else if pc == 54#8 || pc == 55#8 || pc == 85#8 || pc == 86#8 then out
  else if pc == 68#8 || pc == 69#8 || pc == 75#8 || pc == 77#8 || pc == 78#8 then gate
  else if pc == 72#8 || pc == 73#8 then up
  else if pc == 80#8 then 16384#16
  else if pc == 99#8 || pc == 100#8 || pc == 102#8 then logit
  else if pc == 103#8 then best
  else 0#16

abbrev dpArg0Chunk2Val (pc : BitVec 8)
    (tokS : Bool) (ss den a b c best : BitVec 16) (xS : Bool)
    (q k v out score : BitVec 8) (max_ : BitVec 16) (sum_ : BitVec 8)
    (att : BitVec 16) (gate up logit : BitVec 8) : BitVec 16 :=
  if pc == 0#8 then 0#16
  else if pc == 1#8 then sext16 tokS
  else if pc == 3#8 || pc == 60#8 || pc == 91#8 then ss
  else if pc == 4#8 || pc == 61#8 || pc == 92#8 then 0#16
  else if pc == 5#8 || pc == 62#8 || pc == 93#8 then den
  else if pc == 6#8 || pc == 57#8 || pc == 63#8 || pc == 88#8 || pc == 94#8 then sext16 xS
  else if pc == 7#8 || pc == 8#8 || pc == 9#8 || pc == 13#8 || pc == 17#8 || pc == 21#8 ||
          pc == 23#8 || pc == 25#8 || pc == 31#8 || pc == 33#8 || pc == 45#8 || pc == 48#8 ||
          pc == 56#8 || pc == 58#8 || pc == 64#8 || pc == 65#8 || pc == 66#8 || pc == 70#8 ||
          pc == 74#8 || pc == 76#8 || pc == 81#8 || pc == 87#8 || pc == 89#8 || pc == 95#8 ||
          pc == 96#8 || pc == 97#8 then a
  else if pc == 11#8 || pc == 12#8 || pc == 22#8 || pc == 24#8 then q.signExtend 16
  else if pc == 15#8 || pc == 16#8 || pc == 30#8 || pc == 32#8 || pc == 38#8 then k.signExtend 16
  else if pc == 19#8 || pc == 20#8 || pc == 39#8 then v.signExtend 16
  else if pc == 26#8 || pc == 28#8 || pc == 34#8 || pc == 36#8 || pc == 79#8 || pc == 82#8 || pc == 83#8 then b
  else if pc == 27#8 || pc == 29#8 || pc == 35#8 || pc == 37#8 then c
  else if pc == 40#8 then 0xFF00#16
  else if pc == 43#8 || pc == 44#8 then score.signExtend 16
  else if pc == 46#8 || pc == 47#8 then max_
  else if pc == 49#8 then sum_.signExtend 16
  else if pc == 51#8 || pc == 52#8 then att
  else if pc == 54#8 || pc == 55#8 || pc == 85#8 || pc == 86#8 then out.signExtend 16
  else if pc == 68#8 || pc == 69#8 || pc == 75#8 || pc == 77#8 || pc == 78#8 then gate.signExtend 16
  else if pc == 72#8 || pc == 73#8 then up.signExtend 16
  else if pc == 80#8 then 0#16
  else if pc == 99#8 || pc == 100#8 || pc == 102#8 then logit.signExtend 16
  else if pc == 103#8 then best
  else 0#16

abbrev dpArg0Chunk3Val (pc : BitVec 8)
    (tokS ssS denS : Bool) (a b c : BitVec 16)
    (bestS xS qS kS vS outS scoreS maxS sumS : Bool) (att : BitVec 8)
    (gateS upS logitS : Bool) : BitVec 16 :=
  if pc == 0#8 then 0#16
  else if pc == 1#8 then sext16 tokS
  else if pc == 3#8 || pc == 60#8 || pc == 91#8 then sext16 ssS
  else if pc == 4#8 || pc == 61#8 || pc == 92#8 then 0#16
  else if pc == 5#8 || pc == 62#8 || pc == 93#8 then sext16 denS
  else if pc == 6#8 || pc == 57#8 || pc == 63#8 || pc == 88#8 || pc == 94#8 then sext16 xS
  else if pc == 7#8 || pc == 8#8 || pc == 9#8 || pc == 13#8 || pc == 17#8 || pc == 21#8 ||
          pc == 23#8 || pc == 25#8 || pc == 31#8 || pc == 33#8 || pc == 45#8 || pc == 48#8 ||
          pc == 56#8 || pc == 58#8 || pc == 64#8 || pc == 65#8 || pc == 66#8 || pc == 70#8 ||
          pc == 74#8 || pc == 76#8 || pc == 81#8 || pc == 87#8 || pc == 89#8 || pc == 95#8 ||
          pc == 96#8 || pc == 97#8 then a
  else if pc == 11#8 || pc == 12#8 || pc == 22#8 || pc == 24#8 then sext16 qS
  else if pc == 15#8 || pc == 16#8 || pc == 30#8 || pc == 32#8 || pc == 38#8 then sext16 kS
  else if pc == 19#8 || pc == 20#8 || pc == 39#8 then sext16 vS
  else if pc == 26#8 || pc == 28#8 || pc == 34#8 || pc == 36#8 || pc == 79#8 || pc == 82#8 || pc == 83#8 then b
  else if pc == 27#8 || pc == 29#8 || pc == 35#8 || pc == 37#8 then c
  else if pc == 40#8 then 0xFFFF#16
  else if pc == 43#8 || pc == 44#8 then sext16 scoreS
  else if pc == 46#8 || pc == 47#8 then sext16 maxS
  else if pc == 49#8 then sext16 sumS
  else if pc == 51#8 || pc == 52#8 then att.signExtend 16
  else if pc == 54#8 || pc == 55#8 || pc == 85#8 || pc == 86#8 then sext16 outS
  else if pc == 68#8 || pc == 69#8 || pc == 75#8 || pc == 77#8 || pc == 78#8 then sext16 gateS
  else if pc == 72#8 || pc == 73#8 then sext16 upS
  else if pc == 80#8 then 0#16
  else if pc == 99#8 || pc == 100#8 || pc == 102#8 then sext16 logitS
  else if pc == 103#8 then sext16 bestS
  else 0#16

theorem ite_extractLsb' {n lo len : Nat} (c : Bool) (a b : BitVec n) :
    (if c = true then a else b).extractLsb' lo len =
      if c = true then a.extractLsb' lo len else b.extractLsb' lo len := by
  cases c <;> rfl

theorem bitVec_getLsbD_ge_false {n i : Nat} (x : BitVec n) (h : n ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hlt : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h)
  rw [Nat.div_eq_of_lt hlt]; rfl

theorem extractLsb'_signExtend_lo {n : Nat} (x : BitVec n) (hn : 16 ≤ n) :
    (x.signExtend 64).extractLsb' 0 16 = x.extractLsb' 0 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    Nat.zero_add, show i < 64 by omega, show i < n by omega, ↓reduceIte]

theorem extractLsb'_signExtend_eq16 (x : BitVec 16) :
    (x.signExtend 64).extractLsb' 0 16 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    Nat.zero_add, show i < 64 by omega, ↓reduceIte]

theorem extractLsb'_signExtend_lt16 {n : Nat} (x : BitVec n) :
    (x.signExtend 64).extractLsb' 0 16 = x.signExtend 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    Nat.zero_add, show i < 64 by omega]

theorem extractLsb'_zeroExtend_lo16 {n : Nat} (x : BitVec n) :
    (x.zeroExtend 64).extractLsb' 0 16 = x.zeroExtend 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    Nat.zero_add, show i < 64 by omega]

theorem extractLsb'_zeroExtend_hi16 {n lo : Nat} (x : BitVec n) (hle : n ≤ lo) :
    (x.zeroExtend 64).extractLsb' lo 16 = 0#16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true,
    bitVec_getLsbD_ge_false x (by omega : n ≤ lo + i), Bool.and_false, BitVec.getLsbD_zero]

theorem extractLsb'_signExtend_mid {n lo : Nat} (x : BitVec n) (hle : lo + 16 ≤ n) (h64 : lo + 16 ≤ 64) :
    (x.signExtend 64).extractLsb' lo 16 = x.extractLsb' lo 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    show lo + i < 64 by omega, show lo + i < n by omega, ↓reduceIte]

theorem extractLsb'_signExtend_hi {n lo : Nat} (x : BitVec n) (hn : 1 ≤ n) (hle : n ≤ lo) (h64 : lo + 16 ≤ 64) :
    (x.signExtend 64).extractLsb' lo 16 = sext16 (x.getLsbD (n - 1)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    show lo + i < 64 by omega, show ¬ (lo + i < n) by omega, ↓reduceIte, BitVec.msb_eq_getLsbD_last,
    sext16]
  cases x.getLsbD (n - 1)
  · simp [BitVec.getLsbD_zero]
  · change true = (0xFFFF#16).getLsbD i; revert i hi; decide

theorem extractLsb'_signExtend_part {n lo : Nat} (x : BitVec n) (hlo : lo < n) (hn : n < lo + 16) (h64 : lo + 16 ≤ 64) :
    (x.signExtend 64).extractLsb' lo 16 = (x.extractLsb' lo (n - lo)).signExtend 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    show lo + i < 64 by omega, BitVec.msb_eq_getLsbD_last]
  by_cases h : i < n - lo
  · simp only [h, ↓reduceIte, decide_true, Bool.true_and, show lo + i < n by omega]
  · simp only [h, ↓reduceIte, show ¬ (lo + i < n) by omega, show n - lo - 1 < n - lo by omega,
      decide_true, Bool.true_and, show lo + (n - lo - 1) = n - 1 by omega]

private theorem arg0Chunk0_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < arg0Chunk0ConeCells.size), CombCellEq st W arg0Chunk0ConeCells[j])
    (pc : BitVec 8) (hpc : pc < 104#8)
    (tape : BitVec 9) (token : BitVec 10)
    (ss den a b c best x q k v out score max_ sum_ att gate up logit : BitVec 16)
    (tapeK tokenK ssK denK aK bK cK bestK xK qK kK vK outK scoreK maxK sumK attK gateK upK logitK : Bool)
    (hk : dpArg0Known pc tapeK tokenK ssK denK aK bK cK bestK xK qK kK vK outK scoreK maxK sumK attK gateK upK logitK = true)
    (hpcW : wireBitsEq W ctrlPcWires pc)
    (hTape : wireBitsDual W tapeRdWires tape tapeK)
    (hTok : wireBitsDual W tokenRdWires token tokenK)
    (hSs : wireBitsDual W (ssRdWires.extract 0 16) ss ssK)
    (hDen : wireBitsDual W (denRdWires.extract 0 16) den denK)
    (hA : wireBitsDual W (aRdWires.extract 0 16) a aK)
    (hB0 : ofDual (b.getLsbD 0) bK ≤ W.getD 3995 .x)
    (hB1 : W.getD 3980 .x = Bit4.ofBool (b.getLsbD 1))
    (hBHi : wireBitsDual W (bRdWires.extract 2 16) (b.extractLsb' 2 14) bK)
    (hC : wireBitsDual W (cRdWires.extract 0 16) c cK)
    (hBest : wireBitsDual W (bestRdWires.extract 0 16) best bestK)
    (hX : wireBitsDual W xRdWires x xK)
    (hQ : wireBitsDual W (qRdWires.extract 0 16) q qK)
    (hK : wireBitsDual W (kRdWires.extract 0 16) k kK)
    (hV : wireBitsDual W (vRdWires.extract 0 16) v vK)
    (hOut : wireBitsDual W (outRdWires.extract 0 16) out outK)
    (hScore : wireBitsDual W (scoreRdWires.extract 0 16) score scoreK)
    (hMax : wireBitsDual W (maxRdWires.extract 0 16) max_ maxK)
    (hSum : wireBitsDual W (sumRdWires.extract 0 16) sum_ sumK)
    (hAtt : wireBitsDual W (attRdWires.extract 0 16) att attK)
    (hGate : wireBitsDual W (gateRdWires.extract 0 16) gate gateK)
    (hUp : wireBitsDual W (upRdWires.extract 0 16) up upK)
    (hLogit : wireBitsDual W (logitRdWires.extract 0 16) logit logitK) :
    wireBitsEq W (dpArg0Wires.extract 0 16)
      (dpArg0Chunk0Val pc tape token ss den a b c best x q k v out score max_ sum_ att gate up logit) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem arg0Chunk1_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < arg0Chunk1ConeCells.size), CombCellEq st W arg0Chunk1ConeCells[j])
    (pc : BitVec 8) (hpc : pc < 104#8)
    (tokS : Bool) (ss den a b c best : BitVec 16) (xS : Bool)
    (q k v out score max_ sum_ att gate up logit : BitVec 16)
    (tapeK tokenK ssK denK aK bK cK bestK xK qK kK vK outK scoreK maxK sumK attK gateK upK logitK : Bool)
    (hk : dpArg0Known pc tapeK tokenK ssK denK aK bK cK bestK xK qK kK vK outK scoreK maxK sumK attK gateK upK logitK = true)
    (hpcW : wireBitsEq W ctrlPcWires pc)
    (hTokS : ofDual tokS tokenK ≤ W.getD (tokenRdWires.getD 9 0) .x)
    (hSs : wireBitsDual W (ssRdWires.extract 16 32) ss ssK)
    (hDen : wireBitsDual W (denRdWires.extract 16 32) den denK)
    (hA : wireBitsDual W (aRdWires.extract 16 32) a aK)
    (hB : wireBitsDual W (bRdWires.extract 16 32) b bK)
    (hC : wireBitsDual W (cRdWires.extract 16 32) c cK)
    (hBest : wireBitsDual W (bestRdWires.extract 16 32) best bestK)
    (hXS : ofDual xS xK ≤ W.getD (xRdWires.getD 15 0) .x)
    (hQ : wireBitsDual W (qRdWires.extract 16 32) q qK)
    (hK : wireBitsDual W (kRdWires.extract 16 32) k kK)
    (hV : wireBitsDual W (vRdWires.extract 16 32) v vK)
    (hOut : wireBitsDual W (outRdWires.extract 16 32) out outK)
    (hScore : wireBitsDual W (scoreRdWires.extract 16 32) score scoreK)
    (hMax : wireBitsDual W (maxRdWires.extract 16 32) max_ maxK)
    (hSum : wireBitsDual W (sumRdWires.extract 16 32) sum_ sumK)
    (hAtt : wireBitsDual W (attRdWires.extract 16 32) att attK)
    (hGate : wireBitsDual W (gateRdWires.extract 16 32) gate gateK)
    (hUp : wireBitsDual W (upRdWires.extract 16 32) up upK)
    (hLogit : wireBitsDual W (logitRdWires.extract 16 32) logit logitK) :
    wireBitsEq W (dpArg0Wires.extract 16 32)
      (dpArg0Chunk1Val pc tokS ss den a b c best xS q k v out score max_ sum_ att gate up logit) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem arg0Chunk2_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < arg0Chunk2ConeCells.size), CombCellEq st W arg0Chunk2ConeCells[j])
    (pc : BitVec 8) (hpc : pc < 104#8)
    (tokS : Bool) (ss den a b c best : BitVec 16) (xS : Bool)
    (q k v out score : BitVec 8) (max_ : BitVec 16) (sum_ : BitVec 8)
    (att : BitVec 16) (gate up logit : BitVec 8)
    (tapeK tokenK ssK denK aK bK cK bestK xK qK kK vK outK scoreK maxK sumK attK gateK upK logitK : Bool)
    (hk : dpArg0Known pc tapeK tokenK ssK denK aK bK cK bestK xK qK kK vK outK scoreK maxK sumK attK gateK upK logitK = true)
    (hpcW : wireBitsEq W ctrlPcWires pc)
    (hTokS : ofDual tokS tokenK ≤ W.getD (tokenRdWires.getD 9 0) .x)
    (hSs : wireBitsDual W (ssRdWires.extract 32 48) ss ssK)
    (hDen : wireBitsDual W (denRdWires.extract 32 48) den denK)
    (hA : wireBitsDual W (aRdWires.extract 32 48) a aK)
    (hB : wireBitsDual W (bRdWires.extract 32 48) b bK)
    (hC : wireBitsDual W (cRdWires.extract 32 48) c cK)
    (hBest : wireBitsDual W (bestRdWires.extract 32 48) best bestK)
    (hXS : ofDual xS xK ≤ W.getD (xRdWires.getD 15 0) .x)
    (hQ : wireBitsDual W (qRdWires.extract 32 40) q qK)
    (hK : wireBitsDual W (kRdWires.extract 32 40) k kK)
    (hV : wireBitsDual W (vRdWires.extract 32 40) v vK)
    (hOut : wireBitsDual W (outRdWires.extract 32 40) out outK)
    (hScore : wireBitsDual W (scoreRdWires.extract 32 40) score scoreK)
    (hMax : wireBitsDual W (maxRdWires.extract 32 48) max_ maxK)
    (hSum : wireBitsDual W (sumRdWires.extract 32 40) sum_ sumK)
    (hAtt : wireBitsDual W (attRdWires.extract 32 48) att attK)
    (hGate : wireBitsDual W (gateRdWires.extract 32 40) gate gateK)
    (hUp : wireBitsDual W (upRdWires.extract 32 40) up upK)
    (hLogit : wireBitsDual W (logitRdWires.extract 32 40) logit logitK) :
    wireBitsEq W (dpArg0Wires.extract 32 48)
      (dpArg0Chunk2Val pc tokS ss den a b c best xS q k v out score max_ sum_ att gate up logit) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

set_option maxHeartbeats 600000 in
private theorem arg0Chunk3_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < arg0Chunk3ConeCells.size), CombCellEq st W arg0Chunk3ConeCells[j])
    (pc : BitVec 8) (hpc : pc < 104#8)
    (tokS ssS denS : Bool) (a b c : BitVec 16)
    (bestS xS qS kS vS outS scoreS maxS sumS : Bool) (att : BitVec 8)
    (gateS upS logitS : Bool)
    (tapeK tokenK ssK denK aK bK cK bestK xK qK kK vK outK scoreK maxK sumK attK gateK upK logitK : Bool)
    (hk : dpArg0Known pc tapeK tokenK ssK denK aK bK cK bestK xK qK kK vK outK scoreK maxK sumK attK gateK upK logitK = true)
    (hpcW : wireBitsEq W ctrlPcWires pc)
    (hTokS : ofDual tokS tokenK ≤ W.getD (tokenRdWires.getD 9 0) .x)
    (hSsS : ofDual ssS ssK ≤ W.getD (ssRdWires.getD 47 0) .x)
    (hDenS : ofDual denS denK ≤ W.getD (denRdWires.getD 47 0) .x)
    (hA : wireBitsDual W (aRdWires.extract 48 64) a aK)
    (hB : wireBitsDual W (bRdWires.extract 48 64) b bK)
    (hC : wireBitsDual W (cRdWires.extract 48 64) c cK)
    (hBestS : ofDual bestS bestK ≤ W.getD (bestRdWires.getD 47 0) .x)
    (hXS : ofDual xS xK ≤ W.getD (xRdWires.getD 15 0) .x)
    (hQS : ofDual qS qK ≤ W.getD (qRdWires.getD 39 0) .x)
    (hKS : ofDual kS kK ≤ W.getD (kRdWires.getD 39 0) .x)
    (hVS : ofDual vS vK ≤ W.getD (vRdWires.getD 39 0) .x)
    (hOutS : ofDual outS outK ≤ W.getD (outRdWires.getD 39 0) .x)
    (hScoreS : ofDual scoreS scoreK ≤ W.getD (scoreRdWires.getD 39 0) .x)
    (hMaxS : ofDual maxS maxK ≤ W.getD (maxRdWires.getD 47 0) .x)
    (hSumS : ofDual sumS sumK ≤ W.getD (sumRdWires.getD 39 0) .x)
    (hAtt : wireBitsDual W (attRdWires.extract 48 56) att attK)
    (hGateS : ofDual gateS gateK ≤ W.getD (gateRdWires.getD 39 0) .x)
    (hUpS : ofDual upS upK ≤ W.getD (upRdWires.getD 39 0) .x)
    (hLogitS : ofDual logitS logitK ≤ W.getD (logitRdWires.getD 39 0) .x) :
    wireBitsEq W (dpArg0Wires.extract 48 64)
      (dpArg0Chunk3Val pc tokS ssS denS a b c bestS xS qS kS vS outS scoreS maxS sumS att gateS upS logitS) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem dpArg0_chunk0_eq (pc : BitVec 8) (lat : CoreReadLatches) :
    dpArg0Chunk0Val pc lat.tape lat.token
      (lat.ss.extractLsb' 0 16) (lat.den.extractLsb' 0 16) (lat.a.extractLsb' 0 16)
      (lat.b.extractLsb' 0 16) (lat.c.extractLsb' 0 16) (lat.best.extractLsb' 0 16)
      lat.x (lat.q.extractLsb' 0 16) (lat.k.extractLsb' 0 16) (lat.v.extractLsb' 0 16)
      (lat.out.extractLsb' 0 16) (lat.score.extractLsb' 0 16) (lat.max_.extractLsb' 0 16)
      (lat.sum_.extractLsb' 0 16) (lat.att.extractLsb' 0 16) (lat.gate.extractLsb' 0 16)
      (lat.up.extractLsb' 0 16) (lat.logit.extractLsb' 0 16) =
    (dpArg0Spec pc lat).extractLsb' 0 16 := by
  unfold dpArg0Spec dpArg0Val dpArg0Chunk0Val
  simp only [ite_extractLsb', extractLsb'_zeroExtend_lo16, extractLsb'_signExtend_lt16 (n := 10),
    extractLsb'_signExtend_eq16, extractLsb'_signExtend_lo (n := 40) _ (by omega),
    extractLsb'_signExtend_lo (n := 48) _ (by omega), extractLsb'_signExtend_lo (n := 56) _ (by omega)]
  rfl

private theorem dpArg0_chunk1_eq (pc : BitVec 8) (lat : CoreReadLatches) :
    dpArg0Chunk1Val pc (lat.token.getLsbD 9)
      (lat.ss.extractLsb' 16 16) (lat.den.extractLsb' 16 16) (lat.a.extractLsb' 16 16)
      (lat.b.extractLsb' 16 16) (lat.c.extractLsb' 16 16) (lat.best.extractLsb' 16 16)
      (lat.x.getLsbD 15) (lat.q.extractLsb' 16 16) (lat.k.extractLsb' 16 16) (lat.v.extractLsb' 16 16)
      (lat.out.extractLsb' 16 16) (lat.score.extractLsb' 16 16) (lat.max_.extractLsb' 16 16)
      (lat.sum_.extractLsb' 16 16) (lat.att.extractLsb' 16 16) (lat.gate.extractLsb' 16 16)
      (lat.up.extractLsb' 16 16) (lat.logit.extractLsb' 16 16) =
    (dpArg0Spec pc lat).extractLsb' 16 16 := by
  unfold dpArg0Spec dpArg0Val dpArg0Chunk1Val
  simp only [ite_extractLsb', extractLsb'_zeroExtend_hi16 (n := 9) (lo := 16) _ (by omega),
    extractLsb'_signExtend_mid (n := 40) (lo := 16) _ (by omega) (by omega),
    extractLsb'_signExtend_mid (n := 48) (lo := 16) _ (by omega) (by omega),
    extractLsb'_signExtend_mid (n := 56) (lo := 16) _ (by omega) (by omega),
    extractLsb'_signExtend_hi (n := 10) (lo := 16) _ (by omega) (by omega) (by omega),
    extractLsb'_signExtend_hi (n := 16) (lo := 16) _ (by omega) (by omega) (by omega)]
  rfl

private theorem dpArg0_chunk2_eq (pc : BitVec 8) (lat : CoreReadLatches) :
    dpArg0Chunk2Val pc (lat.token.getLsbD 9)
      (lat.ss.extractLsb' 32 16) (lat.den.extractLsb' 32 16) (lat.a.extractLsb' 32 16)
      (lat.b.extractLsb' 32 16) (lat.c.extractLsb' 32 16) (lat.best.extractLsb' 32 16)
      (lat.x.getLsbD 15) (lat.q.extractLsb' 32 8) (lat.k.extractLsb' 32 8) (lat.v.extractLsb' 32 8)
      (lat.out.extractLsb' 32 8) (lat.score.extractLsb' 32 8) (lat.max_.extractLsb' 32 16)
      (lat.sum_.extractLsb' 32 8) (lat.att.extractLsb' 32 16) (lat.gate.extractLsb' 32 8)
      (lat.up.extractLsb' 32 8) (lat.logit.extractLsb' 32 8) =
    (dpArg0Spec pc lat).extractLsb' 32 16 := by
  unfold dpArg0Spec dpArg0Val dpArg0Chunk2Val
  simp only [ite_extractLsb', extractLsb'_zeroExtend_hi16 (n := 9) (lo := 32) _ (by omega),
    extractLsb'_signExtend_mid (n := 48) (lo := 32) _ (by omega) (by omega),
    extractLsb'_signExtend_mid (n := 56) (lo := 32) _ (by omega) (by omega),
    extractLsb'_signExtend_hi (n := 10) (lo := 32) _ (by omega) (by omega) (by omega),
    extractLsb'_signExtend_hi (n := 16) (lo := 32) _ (by omega) (by omega) (by omega),
    extractLsb'_signExtend_part (n := 40) (lo := 32) _ (by omega) (by omega) (by omega)]
  rfl

private theorem dpArg0_chunk3_eq (pc : BitVec 8) (lat : CoreReadLatches) :
    dpArg0Chunk3Val pc (lat.token.getLsbD 9) (lat.ss.getLsbD 47) (lat.den.getLsbD 47)
      (lat.a.extractLsb' 48 16) (lat.b.extractLsb' 48 16) (lat.c.extractLsb' 48 16)
      (lat.best.getLsbD 47) (lat.x.getLsbD 15) (lat.q.getLsbD 39) (lat.k.getLsbD 39) (lat.v.getLsbD 39)
      (lat.out.getLsbD 39) (lat.score.getLsbD 39) (lat.max_.getLsbD 47) (lat.sum_.getLsbD 39)
      (lat.att.extractLsb' 48 8) (lat.gate.getLsbD 39) (lat.up.getLsbD 39) (lat.logit.getLsbD 39) =
    (dpArg0Spec pc lat).extractLsb' 48 16 := by
  unfold dpArg0Spec dpArg0Val dpArg0Chunk3Val
  simp only [ite_extractLsb', extractLsb'_zeroExtend_hi16 (n := 9) (lo := 48) _ (by omega),
    extractLsb'_signExtend_hi (n := 10) (lo := 48) _ (by omega) (by omega) (by omega),
    extractLsb'_signExtend_hi (n := 16) (lo := 48) _ (by omega) (by omega) (by omega),
    extractLsb'_signExtend_hi (n := 40) (lo := 48) _ (by omega) (by omega) (by omega),
    extractLsb'_signExtend_hi (n := 48) (lo := 48) _ (by omega) (by omega) (by omega),
    extractLsb'_signExtend_part (n := 56) (lo := 48) _ (by omega) (by omega) (by omega)]
  rfl

theorem core_arg0_equiv (st : CircuitState) (rst rx : Bool)
    (pc : BitVec 8) (hpc : pc < 104#8) (lat : CoreReadLatches)
    (hk : dpArg0KnownSpec pc lat = true)
    (hpcW : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) ctrlPcWires pc)
    (hlat : CoreReadLatchesHw (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) lat) :
    wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      dpArg0Wires (dpArg0Spec pc lat) := by
  rcases hlat with ⟨hTape, hTok, hSs, hDen, hA, hB, hC, _, hBest, _, hX, _, hQ, hK, hV, hOut, hScore, _, hMax, hSum, hAtt, hGate, hUp, hLogit, _, _, _, _, _, _, _, _, hB1⟩
  have hC0 := checkConeCells_sound serviceNetlist arg0Chunk0ConeIndices arg0Chunk0ConeCells
    serviceNetlist_ssa arg0Chunk0ConeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hC1 := checkConeCells_sound serviceNetlist arg0Chunk1ConeIndices arg0Chunk1ConeCells
    serviceNetlist_ssa arg0Chunk1ConeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hC2 := checkConeCells_sound serviceNetlist arg0Chunk2ConeIndices arg0Chunk2ConeCells
    serviceNetlist_ssa arg0Chunk2ConeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hC3 := checkConeCells_sound serviceNetlist arg0Chunk3ConeIndices arg0Chunk3ConeCells
    serviceNetlist_ssa arg0Chunk3ConeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hB0' : ofDual ((lat.b.extractLsb' 0 16).getLsbD 0) lat.bK ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 3995 .x := by
    have h0 := hB 0 (by omega)
    have hwid : bRdWires.getD 0 0 = 3995 := by decide
    rw [hwid] at h0
    simpa [BitVec.getLsbD_extractLsb'] using h0
  have hB1' : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 3980 .x =
      Bit4.ofBool ((lat.b.extractLsb' 0 16).getLsbD 1) := by
    simpa [BitVec.getLsbD_extractLsb'] using hB1
  have hBHi' : wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      (bRdWires.extract 2 16) ((lat.b.extractLsb' 0 16).extractLsb' 2 14) lat.bK := by
    have hs := wireBitsDual_slice hB 2 14 (by omega)
    have heq : (lat.b.extractLsb' 0 16).extractLsb' 2 14 = lat.b.extractLsb' 2 14 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi]
    rwa [heq]
  refine wireBitsEq_join4_64 (by decide) ?_ ?_ ?_ ?_
  · rw [← dpArg0_chunk0_eq]
    exact arg0Chunk0_core st _ hC0 pc hpc lat.tape lat.token
      (lat.ss.extractLsb' 0 16) (lat.den.extractLsb' 0 16) (lat.a.extractLsb' 0 16)
      (lat.b.extractLsb' 0 16) (lat.c.extractLsb' 0 16) (lat.best.extractLsb' 0 16)
      lat.x (lat.q.extractLsb' 0 16) (lat.k.extractLsb' 0 16) (lat.v.extractLsb' 0 16)
      (lat.out.extractLsb' 0 16) (lat.score.extractLsb' 0 16) (lat.max_.extractLsb' 0 16)
      (lat.sum_.extractLsb' 0 16) (lat.att.extractLsb' 0 16) (lat.gate.extractLsb' 0 16)
      (lat.up.extractLsb' 0 16) (lat.logit.extractLsb' 0 16)
      lat.tapeK lat.tokenK lat.ssK lat.denK lat.aK lat.bK lat.cK lat.bestK
      lat.xK lat.qK lat.kK lat.vK lat.outK lat.scoreK lat.maxK lat.sumK lat.attK lat.gateK lat.upK lat.logitK
      hk hpcW hTape hTok
      (wireBitsDual_slice hSs 0 16 (by omega)) (wireBitsDual_slice hDen 0 16 (by omega))
      (wireBitsDual_slice hA 0 16 (by omega)) hB0' hB1' hBHi'
      (wireBitsDual_slice hC 0 16 (by omega)) (wireBitsDual_slice hBest 0 16 (by omega))
      hX (wireBitsDual_slice hQ 0 16 (by omega)) (wireBitsDual_slice hK 0 16 (by omega))
      (wireBitsDual_slice hV 0 16 (by omega)) (wireBitsDual_slice hOut 0 16 (by omega))
      (wireBitsDual_slice hScore 0 16 (by omega)) (wireBitsDual_slice hMax 0 16 (by omega))
      (wireBitsDual_slice hSum 0 16 (by omega)) (wireBitsDual_slice hAtt 0 16 (by omega))
      (wireBitsDual_slice hGate 0 16 (by omega)) (wireBitsDual_slice hUp 0 16 (by omega))
      (wireBitsDual_slice hLogit 0 16 (by omega))
  · rw [← dpArg0_chunk1_eq]
    exact arg0Chunk1_core st _ hC1 pc hpc (lat.token.getLsbD 9)
      (lat.ss.extractLsb' 16 16) (lat.den.extractLsb' 16 16) (lat.a.extractLsb' 16 16)
      (lat.b.extractLsb' 16 16) (lat.c.extractLsb' 16 16) (lat.best.extractLsb' 16 16)
      (lat.x.getLsbD 15) (lat.q.extractLsb' 16 16) (lat.k.extractLsb' 16 16) (lat.v.extractLsb' 16 16)
      (lat.out.extractLsb' 16 16) (lat.score.extractLsb' 16 16) (lat.max_.extractLsb' 16 16)
      (lat.sum_.extractLsb' 16 16) (lat.att.extractLsb' 16 16) (lat.gate.extractLsb' 16 16)
      (lat.up.extractLsb' 16 16) (lat.logit.extractLsb' 16 16)
      lat.tapeK lat.tokenK lat.ssK lat.denK lat.aK lat.bK lat.cK lat.bestK
      lat.xK lat.qK lat.kK lat.vK lat.outK lat.scoreK lat.maxK lat.sumK lat.attK lat.gateK lat.upK lat.logitK
      hk hpcW (hTok 9 (by omega))
      (wireBitsDual_slice hSs 16 16 (by omega)) (wireBitsDual_slice hDen 16 16 (by omega))
      (wireBitsDual_slice hA 16 16 (by omega)) (wireBitsDual_slice hB 16 16 (by omega))
      (wireBitsDual_slice hC 16 16 (by omega)) (wireBitsDual_slice hBest 16 16 (by omega))
      (hX 15 (by omega)) (wireBitsDual_slice hQ 16 16 (by omega)) (wireBitsDual_slice hK 16 16 (by omega))
      (wireBitsDual_slice hV 16 16 (by omega)) (wireBitsDual_slice hOut 16 16 (by omega))
      (wireBitsDual_slice hScore 16 16 (by omega)) (wireBitsDual_slice hMax 16 16 (by omega))
      (wireBitsDual_slice hSum 16 16 (by omega)) (wireBitsDual_slice hAtt 16 16 (by omega))
      (wireBitsDual_slice hGate 16 16 (by omega)) (wireBitsDual_slice hUp 16 16 (by omega))
      (wireBitsDual_slice hLogit 16 16 (by omega))
  · rw [← dpArg0_chunk2_eq]
    exact arg0Chunk2_core st _ hC2 pc hpc (lat.token.getLsbD 9)
      (lat.ss.extractLsb' 32 16) (lat.den.extractLsb' 32 16) (lat.a.extractLsb' 32 16)
      (lat.b.extractLsb' 32 16) (lat.c.extractLsb' 32 16) (lat.best.extractLsb' 32 16)
      (lat.x.getLsbD 15) (lat.q.extractLsb' 32 8) (lat.k.extractLsb' 32 8) (lat.v.extractLsb' 32 8)
      (lat.out.extractLsb' 32 8) (lat.score.extractLsb' 32 8) (lat.max_.extractLsb' 32 16)
      (lat.sum_.extractLsb' 32 8) (lat.att.extractLsb' 32 16) (lat.gate.extractLsb' 32 8)
      (lat.up.extractLsb' 32 8) (lat.logit.extractLsb' 32 8)
      lat.tapeK lat.tokenK lat.ssK lat.denK lat.aK lat.bK lat.cK lat.bestK
      lat.xK lat.qK lat.kK lat.vK lat.outK lat.scoreK lat.maxK lat.sumK lat.attK lat.gateK lat.upK lat.logitK
      hk hpcW (hTok 9 (by omega))
      (wireBitsDual_slice hSs 32 16 (by omega)) (wireBitsDual_slice hDen 32 16 (by omega))
      (wireBitsDual_slice hA 32 16 (by omega)) (wireBitsDual_slice hB 32 16 (by omega))
      (wireBitsDual_slice hC 32 16 (by omega)) (wireBitsDual_slice hBest 32 16 (by omega))
      (hX 15 (by omega)) (wireBitsDual_slice hQ 32 8 (by omega)) (wireBitsDual_slice hK 32 8 (by omega))
      (wireBitsDual_slice hV 32 8 (by omega)) (wireBitsDual_slice hOut 32 8 (by omega))
      (wireBitsDual_slice hScore 32 8 (by omega)) (wireBitsDual_slice hMax 32 16 (by omega))
      (wireBitsDual_slice hSum 32 8 (by omega)) (wireBitsDual_slice hAtt 32 16 (by omega))
      (wireBitsDual_slice hGate 32 8 (by omega)) (wireBitsDual_slice hUp 32 8 (by omega))
      (wireBitsDual_slice hLogit 32 8 (by omega))
  · rw [← dpArg0_chunk3_eq]
    exact arg0Chunk3_core st _ hC3 pc hpc (lat.token.getLsbD 9) (lat.ss.getLsbD 47) (lat.den.getLsbD 47)
      (lat.a.extractLsb' 48 16) (lat.b.extractLsb' 48 16) (lat.c.extractLsb' 48 16)
      (lat.best.getLsbD 47) (lat.x.getLsbD 15) (lat.q.getLsbD 39) (lat.k.getLsbD 39) (lat.v.getLsbD 39)
      (lat.out.getLsbD 39) (lat.score.getLsbD 39) (lat.max_.getLsbD 47) (lat.sum_.getLsbD 39)
      (lat.att.extractLsb' 48 8) (lat.gate.getLsbD 39) (lat.up.getLsbD 39) (lat.logit.getLsbD 39)
      lat.tapeK lat.tokenK lat.ssK lat.denK lat.aK lat.bK lat.cK lat.bestK
      lat.xK lat.qK lat.kK lat.vK lat.outK lat.scoreK lat.maxK lat.sumK lat.attK lat.gateK lat.upK lat.logitK
      hk hpcW (hTok 9 (by omega)) (hSs 47 (by omega)) (hDen 47 (by omega))
      (wireBitsDual_slice hA 48 16 (by omega)) (wireBitsDual_slice hB 48 16 (by omega))
      (wireBitsDual_slice hC 48 16 (by omega)) (hBest 47 (by omega))
      (hX 15 (by omega)) (hQ 39 (by omega)) (hK 39 (by omega)) (hV 39 (by omega))
      (hOut 39 (by omega)) (hScore 39 (by omega)) (hMax 47 (by omega)) (hSum 39 (by omega))
      (wireBitsDual_slice hAtt 48 8 (by omega)) (hGate 39 (by omega)) (hUp 39 (by omega)) (hLogit 39 (by omega))

/-! ## 6. `arg1[63:0]` 4-Chunk 3-State Proof (`arg1Chunk0..3Cone`) -/

abbrev dpArg1Chunk0Val (pc : BitVec 8) (ii : BitVec 9)
    (ss den a e best x q k out score prob sum_ up logit rotary : BitVec 16) (wq : BitVec 10) : BitVec 16 :=
  if pc == 1#8 then ii.zeroExtend 16
  else if pc == 3#8 || pc == 60#8 || pc == 91#8 then x
  else if pc == 4#8 || pc == 61#8 || pc == 92#8 then ss
  else if pc == 6#8 || pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 54#8 ||
          pc == 63#8 || pc == 68#8 || pc == 72#8 || pc == 85#8 || pc == 94#8 || pc == 99#8 then wq.signExtend 16
  else if pc == 7#8 || pc == 20#8 || pc == 55#8 || pc == 64#8 || pc == 69#8 ||
          pc == 73#8 || pc == 86#8 || pc == 95#8 then 512#16
  else if pc == 8#8 || pc == 65#8 || pc == 96#8 then den
  else if pc == 12#8 || pc == 16#8 || pc == 81#8 then 256#16
  else if pc == 22#8 || pc == 24#8 || pc == 30#8 || pc == 32#8 then rotary
  else if pc == 23#8 || pc == 25#8 || pc == 43#8 then q
  else if pc == 26#8 || pc == 27#8 || pc == 34#8 || pc == 35#8 then 16384#16
  else if pc == 31#8 || pc == 33#8 then k
  else if pc == 44#8 then 11585#16
  else if pc == 45#8 then 0#16
  else if pc == 46#8 || pc == 47#8 then score
  else if pc == 49#8 || pc == 51#8 then prob
  else if pc == 52#8 then sum_
  else if pc == 57#8 || pc == 88#8 then out
  else if pc == 77#8 || pc == 80#8 then e
  else if pc == 78#8 then up
  else if pc == 79#8 || pc == 82#8 then a
  else if pc == 102#8 then best
  else if pc == 103#8 then logit
  else 0#16

abbrev dpArg1Chunk1Val (pc : BitVec 8)
    (ss den a e best : BitVec 16) (xS : Bool)
    (q k out score prob sum_ up logit : BitVec 16) (rotS wqS : Bool) : BitVec 16 :=
  if pc == 1#8 then 0#16
  else if pc == 3#8 || pc == 60#8 || pc == 91#8 then sext16 xS
  else if pc == 4#8 || pc == 61#8 || pc == 92#8 then ss
  else if pc == 6#8 || pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 54#8 ||
          pc == 63#8 || pc == 68#8 || pc == 72#8 || pc == 85#8 || pc == 94#8 || pc == 99#8 then sext16 wqS
  else if pc == 7#8 || pc == 20#8 || pc == 55#8 || pc == 64#8 || pc == 69#8 ||
          pc == 73#8 || pc == 86#8 || pc == 95#8 then 0#16
  else if pc == 8#8 || pc == 65#8 || pc == 96#8 then den
  else if pc == 12#8 || pc == 16#8 || pc == 81#8 then 0#16
  else if pc == 22#8 || pc == 24#8 || pc == 30#8 || pc == 32#8 then sext16 rotS
  else if pc == 23#8 || pc == 25#8 || pc == 43#8 then q
  else if pc == 26#8 || pc == 27#8 || pc == 34#8 || pc == 35#8 then 0#16
  else if pc == 31#8 || pc == 33#8 then k
  else if pc == 44#8 then 0#16
  else if pc == 45#8 then 128#16
  else if pc == 46#8 || pc == 47#8 then score
  else if pc == 49#8 || pc == 51#8 then prob
  else if pc == 52#8 then sum_
  else if pc == 57#8 || pc == 88#8 then out
  else if pc == 77#8 || pc == 80#8 then e
  else if pc == 78#8 then up
  else if pc == 79#8 || pc == 82#8 then a
  else if pc == 102#8 then best
  else if pc == 103#8 then logit
  else 0#16

abbrev dpArg1Chunk2Val (pc : BitVec 8)
    (ss den a : BitVec 16) (eS : Bool) (best : BitVec 16) (xS : Bool)
    (q k out score : BitVec 8) (probS : Bool) (sum_ up logit : BitVec 8)
    (rotS wqS : Bool) : BitVec 16 :=
  if pc == 1#8 then 0#16
  else if pc == 3#8 || pc == 60#8 || pc == 91#8 then sext16 xS
  else if pc == 4#8 || pc == 61#8 || pc == 92#8 then ss
  else if pc == 6#8 || pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 54#8 ||
          pc == 63#8 || pc == 68#8 || pc == 72#8 || pc == 85#8 || pc == 94#8 || pc == 99#8 then sext16 wqS
  else if pc == 7#8 || pc == 20#8 || pc == 55#8 || pc == 64#8 || pc == 69#8 ||
          pc == 73#8 || pc == 86#8 || pc == 95#8 then 0#16
  else if pc == 8#8 || pc == 65#8 || pc == 96#8 then den
  else if pc == 12#8 || pc == 16#8 || pc == 81#8 then 0#16
  else if pc == 22#8 || pc == 24#8 || pc == 30#8 || pc == 32#8 then sext16 rotS
  else if pc == 23#8 || pc == 25#8 || pc == 43#8 then q.signExtend 16
  else if pc == 26#8 || pc == 27#8 || pc == 34#8 || pc == 35#8 then 0#16
  else if pc == 31#8 || pc == 33#8 then k.signExtend 16
  else if pc == 44#8 then 0#16
  else if pc == 45#8 then 0#16
  else if pc == 46#8 || pc == 47#8 then score.signExtend 16
  else if pc == 49#8 || pc == 51#8 then sext16 probS
  else if pc == 52#8 then sum_.signExtend 16
  else if pc == 57#8 || pc == 88#8 then out.signExtend 16
  else if pc == 77#8 || pc == 80#8 then sext16 eS
  else if pc == 78#8 then up.signExtend 16
  else if pc == 79#8 || pc == 82#8 then a
  else if pc == 102#8 then best
  else if pc == 103#8 then logit.signExtend 16
  else 0#16

abbrev dpArg1Chunk3Val (pc : BitVec 8)
    (ssS denS : Bool) (a : BitVec 16)
    (eS bestS xS qS kS outS scoreS probS sumS upS logitS rotS wqS : Bool) : BitVec 16 :=
  if pc == 1#8 then 0#16
  else if pc == 3#8 || pc == 60#8 || pc == 91#8 then sext16 xS
  else if pc == 4#8 || pc == 61#8 || pc == 92#8 then sext16 ssS
  else if pc == 6#8 || pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 54#8 ||
          pc == 63#8 || pc == 68#8 || pc == 72#8 || pc == 85#8 || pc == 94#8 || pc == 99#8 then sext16 wqS
  else if pc == 7#8 || pc == 20#8 || pc == 55#8 || pc == 64#8 || pc == 69#8 ||
          pc == 73#8 || pc == 86#8 || pc == 95#8 then 0#16
  else if pc == 8#8 || pc == 65#8 || pc == 96#8 then sext16 denS
  else if pc == 12#8 || pc == 16#8 || pc == 81#8 then 0#16
  else if pc == 22#8 || pc == 24#8 || pc == 30#8 || pc == 32#8 then sext16 rotS
  else if pc == 23#8 || pc == 25#8 || pc == 43#8 then sext16 qS
  else if pc == 26#8 || pc == 27#8 || pc == 34#8 || pc == 35#8 then 0#16
  else if pc == 31#8 || pc == 33#8 then sext16 kS
  else if pc == 44#8 then 0#16
  else if pc == 45#8 then 0#16
  else if pc == 46#8 || pc == 47#8 then sext16 scoreS
  else if pc == 49#8 || pc == 51#8 then sext16 probS
  else if pc == 52#8 then sext16 sumS
  else if pc == 57#8 || pc == 88#8 then sext16 outS
  else if pc == 77#8 || pc == 80#8 then sext16 eS
  else if pc == 78#8 then sext16 upS
  else if pc == 79#8 || pc == 82#8 then a
  else if pc == 102#8 then sext16 bestS
  else if pc == 103#8 then sext16 logitS
  else 0#16

private theorem arg1Chunk0_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < arg1Chunk0ConeCells.size), CombCellEq st W arg1Chunk0ConeCells[j])
    (pc : BitVec 8) (hpc : pc < 104#8) (ii : BitVec 9)
    (ss den a e best x q k out score prob sum_ up logit rotary : BitVec 16) (wq : BitVec 10)
    (ssK denK aK eK bestK xK qK kK outK scoreK probK sumK upK logitK rotaryK weightK : Bool)
    (hk : dpArg1Known pc ssK denK aK eK bestK xK qK kK outK scoreK probK sumK upK logitK rotaryK weightK = true)
    (hpcW : wireBitsEq W ctrlPcWires pc) (hiiW : wireBitsEq W ctrlIiWires ii)
    (hSs : wireBitsDual W (ssRdWires.extract 0 16) ss ssK)
    (hDen : wireBitsDual W (denRdWires.extract 0 16) den denK)
    (hA : wireBitsDual W (aRdWires.extract 0 16) a aK)
    (hE : wireBitsDual W (eRdWires.extract 0 16) e eK)
    (hBest : wireBitsDual W (bestRdWires.extract 0 16) best bestK)
    (hX : wireBitsDual W xRdWires x xK)
    (hQ : wireBitsDual W (qRdWires.extract 0 16) q qK)
    (hK : wireBitsDual W (kRdWires.extract 0 16) k kK)
    (hOut : wireBitsDual W (outRdWires.extract 0 16) out outK)
    (hScore : wireBitsDual W (scoreRdWires.extract 0 16) score scoreK)
    (hProb : wireBitsDual W (probRdWires.extract 0 16) prob probK)
    (hSum : wireBitsDual W (sumRdWires.extract 0 16) sum_ sumK)
    (hUp : wireBitsDual W (upRdWires.extract 0 16) up upK)
    (hLogit : wireBitsDual W (logitRdWires.extract 0 16) logit logitK)
    (hRot : wireBitsDual W rotaryRdWires rotary rotaryK)
    (hWq : wireBitsDual W weightQWires wq weightK) :
    wireBitsEq W (dpArg1Wires.extract 0 16)
      (dpArg1Chunk0Val pc ii ss den a e best x q k out score prob sum_ up logit rotary wq) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem arg1Chunk1_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < arg1Chunk1ConeCells.size), CombCellEq st W arg1Chunk1ConeCells[j])
    (pc : BitVec 8) (hpc : pc < 104#8)
    (ss den a e best : BitVec 16) (xS : Bool)
    (q k out score prob sum_ up logit : BitVec 16) (rotS wqS : Bool)
    (ssK denK aK eK bestK xK qK kK outK scoreK probK sumK upK logitK rotaryK weightK : Bool)
    (hk : dpArg1Known pc ssK denK aK eK bestK xK qK kK outK scoreK probK sumK upK logitK rotaryK weightK = true)
    (hpcW : wireBitsEq W ctrlPcWires pc)
    (hSs : wireBitsDual W (ssRdWires.extract 16 32) ss ssK)
    (hDen : wireBitsDual W (denRdWires.extract 16 32) den denK)
    (hA : wireBitsDual W (aRdWires.extract 16 32) a aK)
    (hE : wireBitsDual W (eRdWires.extract 16 32) e eK)
    (hBest : wireBitsDual W (bestRdWires.extract 16 32) best bestK)
    (hXS : ofDual xS xK ≤ W.getD (xRdWires.getD 15 0) .x)
    (hQ : wireBitsDual W (qRdWires.extract 16 32) q qK)
    (hK : wireBitsDual W (kRdWires.extract 16 32) k kK)
    (hOut : wireBitsDual W (outRdWires.extract 16 32) out outK)
    (hScore : wireBitsDual W (scoreRdWires.extract 16 32) score scoreK)
    (hProb : wireBitsDual W (probRdWires.extract 16 32) prob probK)
    (hSum : wireBitsDual W (sumRdWires.extract 16 32) sum_ sumK)
    (hUp : wireBitsDual W (upRdWires.extract 16 32) up upK)
    (hLogit : wireBitsDual W (logitRdWires.extract 16 32) logit logitK)
    (hRotS : ofDual rotS rotaryK ≤ W.getD (rotaryRdWires.getD 15 0) .x)
    (hWqS : ofDual wqS weightK ≤ W.getD (weightQWires.getD 9 0) .x) :
    wireBitsEq W (dpArg1Wires.extract 16 32)
      (dpArg1Chunk1Val pc ss den a e best xS q k out score prob sum_ up logit rotS wqS) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem arg1Chunk2_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < arg1Chunk2ConeCells.size), CombCellEq st W arg1Chunk2ConeCells[j])
    (pc : BitVec 8) (hpc : pc < 104#8)
    (ss den a : BitVec 16) (eS : Bool) (best : BitVec 16) (xS : Bool)
    (q k out score : BitVec 8) (probS : Bool) (sum_ up logit : BitVec 8)
    (rotS wqS : Bool)
    (ssK denK aK eK bestK xK qK kK outK scoreK probK sumK upK logitK rotaryK weightK : Bool)
    (hk : dpArg1Known pc ssK denK aK eK bestK xK qK kK outK scoreK probK sumK upK logitK rotaryK weightK = true)
    (hpcW : wireBitsEq W ctrlPcWires pc)
    (hSs : wireBitsDual W (ssRdWires.extract 32 48) ss ssK)
    (hDen : wireBitsDual W (denRdWires.extract 32 48) den denK)
    (hA : wireBitsDual W (aRdWires.extract 32 48) a aK)
    (hES : ofDual eS eK ≤ W.getD (eRdWires.getD 31 0) .x)
    (hBest : wireBitsDual W (bestRdWires.extract 32 48) best bestK)
    (hXS : ofDual xS xK ≤ W.getD (xRdWires.getD 15 0) .x)
    (hQ : wireBitsDual W (qRdWires.extract 32 40) q qK)
    (hK : wireBitsDual W (kRdWires.extract 32 40) k kK)
    (hOut : wireBitsDual W (outRdWires.extract 32 40) out outK)
    (hScore : wireBitsDual W (scoreRdWires.extract 32 40) score scoreK)
    (hProbS : ofDual probS probK ≤ W.getD (probRdWires.getD 31 0) .x)
    (hSum : wireBitsDual W (sumRdWires.extract 32 40) sum_ sumK)
    (hUp : wireBitsDual W (upRdWires.extract 32 40) up upK)
    (hLogit : wireBitsDual W (logitRdWires.extract 32 40) logit logitK)
    (hRotS : ofDual rotS rotaryK ≤ W.getD (rotaryRdWires.getD 15 0) .x)
    (hWqS : ofDual wqS weightK ≤ W.getD (weightQWires.getD 9 0) .x) :
    wireBitsEq W (dpArg1Wires.extract 32 48)
      (dpArg1Chunk2Val pc ss den a eS best xS q k out score probS sum_ up logit rotS wqS) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem arg1Chunk3_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < arg1Chunk3ConeCells.size), CombCellEq st W arg1Chunk3ConeCells[j])
    (pc : BitVec 8) (hpc : pc < 104#8)
    (ssS denS : Bool) (a : BitVec 16)
    (eS bestS xS qS kS outS scoreS probS sumS upS logitS rotS wqS : Bool)
    (ssK denK aK eK bestK xK qK kK outK scoreK probK sumK upK logitK rotaryK weightK : Bool)
    (hk : dpArg1Known pc ssK denK aK eK bestK xK qK kK outK scoreK probK sumK upK logitK rotaryK weightK = true)
    (hpcW : wireBitsEq W ctrlPcWires pc)
    (hSsS : ofDual ssS ssK ≤ W.getD (ssRdWires.getD 47 0) .x)
    (hDenS : ofDual denS denK ≤ W.getD (denRdWires.getD 47 0) .x)
    (hA : wireBitsDual W (aRdWires.extract 48 64) a aK)
    (hES : ofDual eS eK ≤ W.getD (eRdWires.getD 31 0) .x)
    (hBestS : ofDual bestS bestK ≤ W.getD (bestRdWires.getD 47 0) .x)
    (hXS : ofDual xS xK ≤ W.getD (xRdWires.getD 15 0) .x)
    (hQS : ofDual qS qK ≤ W.getD (qRdWires.getD 39 0) .x)
    (hKS : ofDual kS kK ≤ W.getD (kRdWires.getD 39 0) .x)
    (hOutS : ofDual outS outK ≤ W.getD (outRdWires.getD 39 0) .x)
    (hScoreS : ofDual scoreS scoreK ≤ W.getD (scoreRdWires.getD 39 0) .x)
    (hProbS : ofDual probS probK ≤ W.getD (probRdWires.getD 31 0) .x)
    (hSumS : ofDual sumS sumK ≤ W.getD (sumRdWires.getD 39 0) .x)
    (hUpS : ofDual upS upK ≤ W.getD (upRdWires.getD 39 0) .x)
    (hLogitS : ofDual logitS logitK ≤ W.getD (logitRdWires.getD 39 0) .x)
    (hRotS : ofDual rotS rotaryK ≤ W.getD (rotaryRdWires.getD 15 0) .x)
    (hWqS : ofDual wqS weightK ≤ W.getD (weightQWires.getD 9 0) .x) :
    wireBitsEq W (dpArg1Wires.extract 48 64)
      (dpArg1Chunk3Val pc ssS denS a eS bestS xS qS kS outS scoreS probS sumS upS logitS rotS wqS) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem dpArg1_chunk0_eq (pc : BitVec 8) (ii : BitVec 9) (lat : CoreReadLatches) :
    dpArg1Chunk0Val pc ii
      (lat.ss.extractLsb' 0 16) (lat.den.extractLsb' 0 16) (lat.a.extractLsb' 0 16)
      (lat.e.extractLsb' 0 16) (lat.best.extractLsb' 0 16) lat.x
      (lat.q.extractLsb' 0 16) (lat.k.extractLsb' 0 16) (lat.out.extractLsb' 0 16)
      (lat.score.extractLsb' 0 16) (lat.prob.extractLsb' 0 16) (lat.sum_.extractLsb' 0 16)
      (lat.up.extractLsb' 0 16) (lat.logit.extractLsb' 0 16) lat.rotary lat.weightQ =
    (dpArg1Spec pc ii lat).extractLsb' 0 16 := by
  unfold dpArg1Spec dpArg1Val dpArg1Chunk0Val
  simp only [ite_extractLsb', extractLsb'_zeroExtend_lo16, extractLsb'_signExtend_lt16 (n := 10),
    extractLsb'_signExtend_eq16, extractLsb'_signExtend_lo (n := 32) _ (by omega),
    extractLsb'_signExtend_lo (n := 40) _ (by omega), extractLsb'_signExtend_lo (n := 48) _ (by omega)]
  rfl

private theorem dpArg1_chunk1_eq (pc : BitVec 8) (ii : BitVec 9) (lat : CoreReadLatches) :
    dpArg1Chunk1Val pc
      (lat.ss.extractLsb' 16 16) (lat.den.extractLsb' 16 16) (lat.a.extractLsb' 16 16)
      (lat.e.extractLsb' 16 16) (lat.best.extractLsb' 16 16) (lat.x.getLsbD 15)
      (lat.q.extractLsb' 16 16) (lat.k.extractLsb' 16 16) (lat.out.extractLsb' 16 16)
      (lat.score.extractLsb' 16 16) (lat.prob.extractLsb' 16 16) (lat.sum_.extractLsb' 16 16)
      (lat.up.extractLsb' 16 16) (lat.logit.extractLsb' 16 16) (lat.rotary.getLsbD 15) (lat.weightQ.getLsbD 9) =
    (dpArg1Spec pc ii lat).extractLsb' 16 16 := by
  unfold dpArg1Spec dpArg1Val dpArg1Chunk1Val
  simp only [ite_extractLsb', extractLsb'_zeroExtend_hi16 (n := 9) (lo := 16) _ (by omega),
    extractLsb'_signExtend_mid (n := 32) (lo := 16) _ (by omega) (by omega),
    extractLsb'_signExtend_mid (n := 40) (lo := 16) _ (by omega) (by omega),
    extractLsb'_signExtend_mid (n := 48) (lo := 16) _ (by omega) (by omega),
    extractLsb'_signExtend_hi (n := 10) (lo := 16) _ (by omega) (by omega) (by omega),
    extractLsb'_signExtend_hi (n := 16) (lo := 16) _ (by omega) (by omega) (by omega)]
  rfl

private theorem dpArg1_chunk2_eq (pc : BitVec 8) (ii : BitVec 9) (lat : CoreReadLatches) :
    dpArg1Chunk2Val pc
      (lat.ss.extractLsb' 32 16) (lat.den.extractLsb' 32 16) (lat.a.extractLsb' 32 16)
      (lat.e.getLsbD 31) (lat.best.extractLsb' 32 16) (lat.x.getLsbD 15)
      (lat.q.extractLsb' 32 8) (lat.k.extractLsb' 32 8) (lat.out.extractLsb' 32 8)
      (lat.score.extractLsb' 32 8) (lat.prob.getLsbD 31) (lat.sum_.extractLsb' 32 8)
      (lat.up.extractLsb' 32 8) (lat.logit.extractLsb' 32 8) (lat.rotary.getLsbD 15) (lat.weightQ.getLsbD 9) =
    (dpArg1Spec pc ii lat).extractLsb' 32 16 := by
  unfold dpArg1Spec dpArg1Val dpArg1Chunk2Val
  simp only [ite_extractLsb', extractLsb'_zeroExtend_hi16 (n := 9) (lo := 32) _ (by omega),
    extractLsb'_signExtend_mid (n := 48) (lo := 32) _ (by omega) (by omega),
    extractLsb'_signExtend_hi (n := 10) (lo := 32) _ (by omega) (by omega) (by omega),
    extractLsb'_signExtend_hi (n := 16) (lo := 32) _ (by omega) (by omega) (by omega),
    extractLsb'_signExtend_hi (n := 32) (lo := 32) _ (by omega) (by omega) (by omega),
    extractLsb'_signExtend_part (n := 40) (lo := 32) _ (by omega) (by omega) (by omega)]
  rfl

private theorem dpArg1_chunk3_eq (pc : BitVec 8) (ii : BitVec 9) (lat : CoreReadLatches) :
    dpArg1Chunk3Val pc
      (lat.ss.getLsbD 47) (lat.den.getLsbD 47) (lat.a.extractLsb' 48 16)
      (lat.e.getLsbD 31) (lat.best.getLsbD 47) (lat.x.getLsbD 15)
      (lat.q.getLsbD 39) (lat.k.getLsbD 39) (lat.out.getLsbD 39)
      (lat.score.getLsbD 39) (lat.prob.getLsbD 31) (lat.sum_.getLsbD 39)
      (lat.up.getLsbD 39) (lat.logit.getLsbD 39) (lat.rotary.getLsbD 15) (lat.weightQ.getLsbD 9) =
    (dpArg1Spec pc ii lat).extractLsb' 48 16 := by
  unfold dpArg1Spec dpArg1Val dpArg1Chunk3Val
  simp only [ite_extractLsb', extractLsb'_zeroExtend_hi16 (n := 9) (lo := 48) _ (by omega),
    extractLsb'_signExtend_hi (n := 10) (lo := 48) _ (by omega) (by omega) (by omega),
    extractLsb'_signExtend_hi (n := 16) (lo := 48) _ (by omega) (by omega) (by omega),
    extractLsb'_signExtend_hi (n := 32) (lo := 48) _ (by omega) (by omega) (by omega),
    extractLsb'_signExtend_hi (n := 40) (lo := 48) _ (by omega) (by omega) (by omega),
    extractLsb'_signExtend_hi (n := 48) (lo := 48) _ (by omega) (by omega) (by omega)]
  rfl

theorem core_arg1_equiv (st : CircuitState) (rst rx : Bool)
    (pc : BitVec 8) (hpc : pc < 104#8) (ii : BitVec 9) (lat : CoreReadLatches)
    (hk : dpArg1KnownSpec pc lat = true)
    (hpcW : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) ctrlPcWires pc)
    (hiiW : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) ctrlIiWires ii)
    (hlat : CoreReadLatchesHw (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) lat) :
    wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      dpArg1Wires (dpArg1Spec pc ii lat) := by
  rcases hlat with ⟨_, _, hSs, hDen, hA, _, _, hE, hBest, _, hX, _, hQ, hK, _, hOut, hScore, hProb, _, hSum, _, _, hUp, hLogit, hRot, _, _, _, _, _, _, hWq, _⟩
  have hC0 := checkConeCells_sound serviceNetlist arg1Chunk0ConeIndices arg1Chunk0ConeCells
    serviceNetlist_ssa arg1Chunk0ConeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hC1 := checkConeCells_sound serviceNetlist arg1Chunk1ConeIndices arg1Chunk1ConeCells
    serviceNetlist_ssa arg1Chunk1ConeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hC2 := checkConeCells_sound serviceNetlist arg1Chunk2ConeIndices arg1Chunk2ConeCells
    serviceNetlist_ssa arg1Chunk2ConeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hC3 := checkConeCells_sound serviceNetlist arg1Chunk3ConeIndices arg1Chunk3ConeCells
    serviceNetlist_ssa arg1Chunk3ConeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  refine wireBitsEq_join4_64 (by decide) ?_ ?_ ?_ ?_
  · rw [← dpArg1_chunk0_eq]
    exact arg1Chunk0_core st _ hC0 pc hpc ii
      (lat.ss.extractLsb' 0 16) (lat.den.extractLsb' 0 16) (lat.a.extractLsb' 0 16)
      (lat.e.extractLsb' 0 16) (lat.best.extractLsb' 0 16) lat.x
      (lat.q.extractLsb' 0 16) (lat.k.extractLsb' 0 16) (lat.out.extractLsb' 0 16)
      (lat.score.extractLsb' 0 16) (lat.prob.extractLsb' 0 16) (lat.sum_.extractLsb' 0 16)
      (lat.up.extractLsb' 0 16) (lat.logit.extractLsb' 0 16) lat.rotary lat.weightQ
      lat.ssK lat.denK lat.aK lat.eK lat.bestK lat.xK lat.qK lat.kK lat.outK lat.scoreK
      lat.probK lat.sumK lat.upK lat.logitK lat.rotaryK lat.weightK
      hk hpcW hiiW
      (wireBitsDual_slice hSs 0 16 (by omega)) (wireBitsDual_slice hDen 0 16 (by omega))
      (wireBitsDual_slice hA 0 16 (by omega)) (wireBitsDual_slice hE 0 16 (by omega))
      (wireBitsDual_slice hBest 0 16 (by omega)) hX
      (wireBitsDual_slice hQ 0 16 (by omega)) (wireBitsDual_slice hK 0 16 (by omega))
      (wireBitsDual_slice hOut 0 16 (by omega)) (wireBitsDual_slice hScore 0 16 (by omega))
      (wireBitsDual_slice hProb 0 16 (by omega)) (wireBitsDual_slice hSum 0 16 (by omega))
      (wireBitsDual_slice hUp 0 16 (by omega)) (wireBitsDual_slice hLogit 0 16 (by omega))
      hRot hWq
  · rw [← dpArg1_chunk1_eq]
    exact arg1Chunk1_core st _ hC1 pc hpc
      (lat.ss.extractLsb' 16 16) (lat.den.extractLsb' 16 16) (lat.a.extractLsb' 16 16)
      (lat.e.extractLsb' 16 16) (lat.best.extractLsb' 16 16) (lat.x.getLsbD 15)
      (lat.q.extractLsb' 16 16) (lat.k.extractLsb' 16 16) (lat.out.extractLsb' 16 16)
      (lat.score.extractLsb' 16 16) (lat.prob.extractLsb' 16 16) (lat.sum_.extractLsb' 16 16)
      (lat.up.extractLsb' 16 16) (lat.logit.extractLsb' 16 16) (lat.rotary.getLsbD 15) (lat.weightQ.getLsbD 9)
      lat.ssK lat.denK lat.aK lat.eK lat.bestK lat.xK lat.qK lat.kK lat.outK lat.scoreK
      lat.probK lat.sumK lat.upK lat.logitK lat.rotaryK lat.weightK
      hk hpcW
      (wireBitsDual_slice hSs 16 16 (by omega)) (wireBitsDual_slice hDen 16 16 (by omega))
      (wireBitsDual_slice hA 16 16 (by omega)) (wireBitsDual_slice hE 16 16 (by omega))
      (wireBitsDual_slice hBest 16 16 (by omega)) (hX 15 (by omega))
      (wireBitsDual_slice hQ 16 16 (by omega)) (wireBitsDual_slice hK 16 16 (by omega))
      (wireBitsDual_slice hOut 16 16 (by omega)) (wireBitsDual_slice hScore 16 16 (by omega))
      (wireBitsDual_slice hProb 16 16 (by omega)) (wireBitsDual_slice hSum 16 16 (by omega))
      (wireBitsDual_slice hUp 16 16 (by omega)) (wireBitsDual_slice hLogit 16 16 (by omega))
      (hRot 15 (by omega)) (hWq 9 (by omega))
  · rw [← dpArg1_chunk2_eq]
    exact arg1Chunk2_core st _ hC2 pc hpc
      (lat.ss.extractLsb' 32 16) (lat.den.extractLsb' 32 16) (lat.a.extractLsb' 32 16)
      (lat.e.getLsbD 31) (lat.best.extractLsb' 32 16) (lat.x.getLsbD 15)
      (lat.q.extractLsb' 32 8) (lat.k.extractLsb' 32 8) (lat.out.extractLsb' 32 8)
      (lat.score.extractLsb' 32 8) (lat.prob.getLsbD 31) (lat.sum_.extractLsb' 32 8)
      (lat.up.extractLsb' 32 8) (lat.logit.extractLsb' 32 8) (lat.rotary.getLsbD 15) (lat.weightQ.getLsbD 9)
      lat.ssK lat.denK lat.aK lat.eK lat.bestK lat.xK lat.qK lat.kK lat.outK lat.scoreK
      lat.probK lat.sumK lat.upK lat.logitK lat.rotaryK lat.weightK
      hk hpcW
      (wireBitsDual_slice hSs 32 16 (by omega)) (wireBitsDual_slice hDen 32 16 (by omega))
      (wireBitsDual_slice hA 32 16 (by omega)) (hE 31 (by omega))
      (wireBitsDual_slice hBest 32 16 (by omega)) (hX 15 (by omega))
      (wireBitsDual_slice hQ 32 8 (by omega)) (wireBitsDual_slice hK 32 8 (by omega))
      (wireBitsDual_slice hOut 32 8 (by omega)) (wireBitsDual_slice hScore 32 8 (by omega))
      (hProb 31 (by omega)) (wireBitsDual_slice hSum 32 8 (by omega))
      (wireBitsDual_slice hUp 32 8 (by omega)) (wireBitsDual_slice hLogit 32 8 (by omega))
      (hRot 15 (by omega)) (hWq 9 (by omega))
  · rw [← dpArg1_chunk3_eq]
    exact arg1Chunk3_core st _ hC3 pc hpc
      (lat.ss.getLsbD 47) (lat.den.getLsbD 47) (lat.a.extractLsb' 48 16)
      (lat.e.getLsbD 31) (lat.best.getLsbD 47) (lat.x.getLsbD 15)
      (lat.q.getLsbD 39) (lat.k.getLsbD 39) (lat.out.getLsbD 39)
      (lat.score.getLsbD 39) (lat.prob.getLsbD 31) (lat.sum_.getLsbD 39)
      (lat.up.getLsbD 39) (lat.logit.getLsbD 39) (lat.rotary.getLsbD 15) (lat.weightQ.getLsbD 9)
      lat.ssK lat.denK lat.aK lat.eK lat.bestK lat.xK lat.qK lat.kK lat.outK lat.scoreK
      lat.probK lat.sumK lat.upK lat.logitK lat.rotaryK lat.weightK
      hk hpcW (hSs 47 (by omega)) (hDen 47 (by omega))
      (wireBitsDual_slice hA 48 16 (by omega)) (hE 31 (by omega)) (hBest 47 (by omega))
      (hX 15 (by omega)) (hQ 39 (by omega)) (hK 39 (by omega)) (hOut 39 (by omega))
      (hScore 39 (by omega)) (hProb 31 (by omega)) (hSum 39 (by omega)) (hUp 39 (by omega))
      (hLogit 39 (by omega)) (hRot 15 (by omega)) (hWq 9 (by omega))

end Stories260k.Proof.CoreDatapathMux
