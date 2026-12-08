/-
  Gate-level equivalence & exact signed-multiplication arithmetic proof for the
  multiply/MAC/MSUB pipeline inside `chip/service/core`:
    - `accumulator[63:0]` (64 DFFs), `product[63:0]` (64 DFFs), `mac_value[63:0]` (64 DFFs)
    - DSP 0 (`mult_89052_0_s`, 27×36 signed), DSP 1 (`mult_89053_0_s`, 27×36 signed),
      DSP 2 (`w10/u_direct_signed/w10_product_0_s`, 27×18 signed)
    - Multiply polarity observer contacts (`select-net = 5399`, `carry-net = 2530`)
    - `acc-enable = 766`, `acc-reset = 5181`, DSP `ce/rst` (`1187/1241`, `764/8041`)

  Directly on the full flattened 16,102-wire `serviceNetlist` (330 comb cells, 0 extra leaves),
  with exact 3-state cold-start X-tracking so unreset registers start cold (`known = false`)
  and become 2-state on their scheduled pipeline stages (`age = 2, 3, 4`).
-/

import Std.Tactic.BVDecide
import Stories260k.Proof.ConeEngine
import Stories260k.Proof.ArithCones
import Stories260k.Proof.ArithCommon

namespace Stories260k.Proof.MulUnit

open Stories260k Stories260k.Primitives Stories260k.Netlist
open Stories260k.Generated.Service Stories260k.Proof.ConeEngine
open Stories260k.Proof.ArithCones Stories260k.Proof.ArithCommon

/-! ## 1. `BitVec` ↔ `Array Bit4` Bridge & Exact `signedMul4` Semantics -/

/-- Convert a `BitVec n` to a little-endian `Array Bit4` of length `n`. -/
def bvToBit4s {n : Nat} (bv : BitVec n) : Array Bit4 :=
  Array.ofFn (n := n) fun k => Bit4.ofBool (bv.getLsbD k.val)

theorem bvToBit4s_size {n : Nat} (bv : BitVec n) : (bvToBit4s bv).size = n := by
  simp [bvToBit4s]

theorem bvToBit4s_getD {n : Nat} (bv : BitVec n) (k : Nat) (hk : k < n) :
    (bvToBit4s bv).getD k .x = Bit4.ofBool (bv.getLsbD k) := by
  rw [Array.getD]; simp [bvToBit4s, hk]

private theorem nat_lor_two_pow_of_lt (acc i : Nat) (h : acc < 2 ^ i) :
    (acc ||| (1 <<< i)) = acc + 2 ^ i := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  induction i generalizing acc with
  | zero =>
    have h0 : acc = 0 := by omega
    subst h0; decide
  | succ i ih =>
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
    have hdiv : acc / 2 < 2 ^ i := by omega
    have hsub := ih (acc / 2) hdiv
    apply Nat.eq_of_testBit_eq
    intro j
    cases j with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_two_pow]
      have hne : ¬ (i + 1 = 0) := by omega
      rw [decide_eq_false hne, Bool.or_false]
      rw [Nat.testBit_zero, Nat.testBit_zero]
      have : (acc + 2 ^ (i + 1)) % 2 = acc % 2 := by rw [hpow]; omega
      rw [this]
    | succ j =>
      rw [Nat.testBit_or, Nat.testBit_two_pow]
      have hdec : decide (i + 1 = j + 1) = decide (i = j) := by
        by_cases h1 : i = j <;> simp [h1]
      rw [hdec]
      have hadd : (acc + 2 ^ (i + 1)).testBit (j + 1) = (acc / 2 + 2 ^ i).testBit j := by
        rw [Nat.testBit_succ]
        have : (acc + 2 ^ (i + 1)) / 2 = acc / 2 + 2 ^ i := by rw [hpow]; omega
        rw [this]
      rw [hadd, ← hsub, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_succ]

private theorem bitsToOptionNatAux_bvToBit4s {n : Nat} (bv : BitVec n) :
    ∀ (i : Nat), i ≤ n → ∀ (acc : Nat), acc < 2 ^ i →
      Bit4.bitsToOptionNatAux (bvToBit4s bv) i acc =
        some (acc + (bv.toNat / 2 ^ i) * 2 ^ i) := by
  intro i
  suffices ∀ rem (hrem : i + rem = n) (acc : Nat) (hacc : acc < 2 ^ i),
      Bit4.bitsToOptionNatAux (bvToBit4s bv) i acc =
        some (acc + (bv.toNat / 2 ^ i) * 2 ^ i) by
    intro hi acc hacc
    exact this (n - i) (by omega) acc hacc
  intro rem
  induction rem generalizing i with
  | zero =>
    intro hrem acc _
    have hin : i = n := by omega
    subst hin
    unfold Bit4.bitsToOptionNatAux
    have hlt : ¬ (i < (bvToBit4s bv).size) := by simp [bvToBit4s]
    simp only [hlt, ↓reduceDIte]
    have hdiv0 : bv.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt bv.isLt
    simp [hdiv0]
  | succ rem ih =>
    intro hrem acc hacc
    have hi : i < (bvToBit4s bv).size := by simp [bvToBit4s]; omega
    unfold Bit4.bitsToOptionNatAux
    simp only [hi, ↓reduceDIte]
    have hget : (bvToBit4s bv)[i] = Bit4.ofBool (bv.getLsbD i) := by
      simp only [bvToBit4s, Array.getElem_ofFn]
    rw [hget]
    have htest : bv.getLsbD i = ((bv.toNat / 2 ^ i) % 2 == 1) := by
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
      have hlt2 : (bv.toNat / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
      generalize (bv.toNat / 2 ^ i) % 2 = m at hlt2 ⊢
      match m with | 0 => rfl | 1 => rfl | _ + 2 => omega
    have hdivStep : (bv.toNat / 2 ^ i) = 2 * (bv.toNat / 2 ^ (i + 1)) + (bv.toNat / 2 ^ i) % 2 := by
      have h1 : bv.toNat / 2 ^ (i + 1) = (bv.toNat / 2 ^ i) / 2 := by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      rw [h1]; omega
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
    cases hb : bv.getLsbD i
    · have hmod0 : (bv.toNat / 2 ^ i) % 2 = 0 := by
        rw [hb] at htest
        have hlt2 : (bv.toNat / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
        cases hm : (bv.toNat / 2 ^ i) % 2 with
        | zero => rfl
        | succ m =>
          have : m = 0 := by omega
          subst this; simp [hm] at htest
      simp only [Bit4.ofBool]
      rw [ih (i + 1) (by omega) acc (by omega)]
      congr 1
      have hq : bv.toNat / 2 ^ i * 2 ^ i = bv.toNat / 2 ^ (i + 1) * 2 ^ (i + 1) := by
        calc bv.toNat / 2 ^ i * 2 ^ i
            = (2 * (bv.toNat / 2 ^ (i + 1)) + 0) * 2 ^ i := by rw [hdivStep, hmod0]
          _ = bv.toNat / 2 ^ (i + 1) * (2 * 2 ^ i) := by
              rw [Nat.add_zero, Nat.mul_comm 2, Nat.mul_assoc]
          _ = bv.toNat / 2 ^ (i + 1) * 2 ^ (i + 1) := by rw [← hpow]
      omega
    · have hmod1 : (bv.toNat / 2 ^ i) % 2 = 1 := by
        rw [hb] at htest
        have hlt2 : (bv.toNat / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
        cases hm : (bv.toNat / 2 ^ i) % 2 with
        | zero => simp [hm] at htest
        | succ m => omega
      simp only [Bit4.ofBool]
      rw [nat_lor_two_pow_of_lt acc i hacc]
      rw [ih (i + 1) (by omega) (acc + 2 ^ i) (by omega)]
      congr 1
      have hq : bv.toNat / 2 ^ i * 2 ^ i = 2 ^ i + bv.toNat / 2 ^ (i + 1) * 2 ^ (i + 1) := by
        calc bv.toNat / 2 ^ i * 2 ^ i
            = (2 * (bv.toNat / 2 ^ (i + 1)) + 1) * 2 ^ i := by rw [hdivStep, hmod1]
          _ = 2 * (bv.toNat / 2 ^ (i + 1)) * 2 ^ i + 2 ^ i := by rw [Nat.add_mul, Nat.one_mul]
          _ = bv.toNat / 2 ^ (i + 1) * (2 * 2 ^ i) + 2 ^ i := by
              rw [Nat.mul_comm 2 (bv.toNat / 2 ^ (i + 1)), Nat.mul_assoc]
          _ = 2 ^ i + bv.toNat / 2 ^ (i + 1) * 2 ^ (i + 1) := by rw [← hpow, Nat.add_comm]
      omega

theorem bitsToOptionNat_bvToBit4s {n : Nat} (bv : BitVec n) :
    Bit4.bitsToOptionNat (bvToBit4s bv) = some bv.toNat := by
  unfold Bit4.bitsToOptionNat
  rw [bitsToOptionNatAux_bvToBit4s bv 0 (Nat.zero_le n) 0 (by decide)]
  simp

theorem signExtendInt_bvToNat {w : Nat} (hw : 0 < w) (bv : BitVec w) :
    signExtendInt w bv.toNat = bv.toInt := by
  unfold signExtendInt BitVec.toInt
  have hw0 : (w == 0) = false := by
    cases w with | zero => omega | succ _ => rfl
  simp only [hw0, Bool.false_eq_true, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
  have hmask : bv.toNat &&& (2 ^ w - 1) = bv.toNat := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt bv.isLt]
  rw [hmask]
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    cases w with | zero => omega | succ k => simp only [Nat.add_sub_cancel]; rw [Nat.pow_succ]; omega
  have hlt : bv.toNat < 2 * 2 ^ (w - 1) := by rw [← hpow]; exact bv.isLt
  have hbit : ((bv.toNat &&& 2 ^ (w - 1)) != 0) = decide (2 * bv.toNat ≥ 2 ^ w) := by
    have hand_eq : bv.toNat &&& 2 ^ (w - 1) =
        if bv.toNat / 2 ^ (w - 1) % 2 == 1 then 2 ^ (w - 1) else 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hj : w - 1 = j
      · subst hj
        simp only [decide_true, Bool.and_true]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
        cases hq : (bv.toNat / 2 ^ (w - 1) % 2 == 1)
        · have h0 : bv.toNat / 2 ^ (w - 1) % 2 = 0 := by
            have := Nat.mod_lt (bv.toNat / 2 ^ (w - 1)) (by omega : 0 < 2)
            cases hm : bv.toNat / 2 ^ (w - 1) % 2 with
            | zero => rfl
            | succ m =>
              have : m = 0 := by omega
              subst this; simp [hm] at hq
          simp [h0]
        · have h1 : bv.toNat / 2 ^ (w - 1) % 2 = 1 := by
            simp only [beq_iff_eq] at hq; exact hq
          simp [h1]
      · simp only [decide_eq_false hj, Bool.and_false]
        cases (bv.toNat / 2 ^ (w - 1) % 2 == 1)
        · simp
        · simp [hj]
    rw [hand_eq]
    by_cases hge : 2 * bv.toNat ≥ 2 ^ w
    · have hdiv1 : bv.toNat / 2 ^ (w - 1) = 1 := by
        have hpos' : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
        have hge' : 2 ^ (w - 1) ≤ bv.toNat := by omega
        have h1 := Nat.div_le_div_right (c := 2 ^ (w - 1)) hge'
        rw [Nat.div_self hpos'] at h1
        have h2 : bv.toNat / 2 ^ (w - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      simp [hge, hdiv1]
    · have hdiv0 : bv.toNat / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hge, hdiv0]
  rw [hbit]
  by_cases hge : 2 * bv.toNat ≥ 2 ^ w
  · have hnotlt : ¬ (2 * bv.toNat < 2 ^ w) := by omega
    simp [hge, hnotlt]
  · have hlt' : 2 * bv.toNat < 2 ^ w := by omega
    simp [hge, hlt']

theorem intToBits_eq_bvToBit4s (w : Nat) (v : Int) :
    intToBits w v = bvToBit4s (BitVec.ofInt w v) := by
  unfold intToBits Bit4.natToBits bvToBit4s
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_ofFn]
    have hm : (1 <<< w) = 2 ^ w := by simp [Nat.shiftLeft_eq]
    rw [hm]
    have hmod : ((v % Int.ofNat (2 ^ w) + Int.ofNat (2 ^ w)) % Int.ofNat (2 ^ w)).toNat =
        (BitVec.ofInt w v).toNat := by
      rw [BitVec.toNat_ofInt]
      have h1 : (v % Int.ofNat (2 ^ w) + Int.ofNat (2 ^ w)) % Int.ofNat (2 ^ w) = v % Int.ofNat (2 ^ w) := by
        rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod, Int.emod_emod]
      rw [h1]
      rfl
    change Bit4.ofBool (((v % Int.ofNat (2 ^ w) + Int.ofNat (2 ^ w)) % Int.ofNat (2 ^ w)).toNat.testBit i) = _
    rw [hmod]
    rfl

theorem signedMul4_bvToBit4s {wa wb : Nat} (hwa : 0 < wa) (hwb : 0 < wb) (wout : Nat)
    (a : BitVec wa) (b : BitVec wb) :
    signedMul4 wa wb wout (bvToBit4s a) (bvToBit4s b) =
      bvToBit4s (BitVec.ofInt wout (a.toInt * b.toInt)) := by
  unfold signedMul4
  rw [bitsToOptionNat_bvToBit4s a, bitsToOptionNat_bvToBit4s b]
  dsimp only
  rw [signExtendInt_bvToNat hwa a, signExtendInt_bvToNat hwb b]
  exact intToBits_eq_bvToBit4s wout (a.toInt * b.toInt)

/-! ## 2. Pure-Lean Exact Split-DSP & W10-DSP Multiplication Theorems -/

private theorem bv_toInt_bounds {w : Nat} (hw : 0 < w) (x : BitVec w) :
    -(((2 ^ (w - 1) : Nat) : Int)) ≤ x.toInt ∧ x.toInt < ((2 ^ (w - 1) : Nat) : Int) := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    cases w with | zero => omega | succ k => simp only [Nat.add_sub_cancel]; rw [Nat.pow_succ]; omega
  have hlt := x.isLt
  unfold BitVec.toInt
  split <;> omega

private theorem bv_toInt_signExtend_of_le {w v : Nat} (hw : 0 < w) (h : w ≤ v) (x : BitVec w) :
    (x.signExtend v).toInt = x.toInt := by
  rw [BitVec.toInt_signExtend]
  have hmin : min v w = w := Nat.min_eq_right h
  rw [hmin]
  have hb := bv_toInt_bounds hw x
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    cases w with | zero => omega | succ k => simp only [Nat.add_sub_cancel]; rw [Nat.pow_succ]; omega
  have h1 : -(((2 ^ w : Nat) : Int) / 2) ≤ x.toInt := by omega
  have h2 : x.toInt < (((2 ^ w : Nat) : Int) + 1) / 2 := by omega
  exact Int.bmod_eq_of_le h1 h2

/-- Exact 47×33 signed multiplication via Gowin's split 27×36 + 27×36 DSP pair:
    `lo = zext27(a[25:0]) * sext36(b[32:0])`, `hi = sext27(a[46:26]) * sext36(b[32:0])`.
    Holds unconditionally for ALL `a : BitVec 47`, `b : BitVec 33`! -/
theorem split_dsp_mul_exact (a : BitVec 47) (b : BitVec 33) :
    let aLo27 : BitVec 27 := 0#1 ++ a.extractLsb' 0 26
    let aHi27 : BitVec 27 := (a.extractLsb' 26 21).signExtend 27
    let b36   : BitVec 36 := b.signExtend 36
    let p0    : BitVec 63 := BitVec.ofInt 63 (aLo27.toInt * b36.toInt)
    let p1    : BitVec 63 := BitVec.ofInt 63 (aHi27.toInt * b36.toInt)
    p0.signExtend 64 + (p1.signExtend 64 <<< 26) = BitVec.ofInt 64 (a.toInt * b.toInt) := by
  intro aLo27 aHi27 b36 p0 p1
  have hb36 : b36.toInt = b.toInt := bv_toInt_signExtend_of_le (by omega) (by omega) b
  have haLo : aLo27.toInt = ((a.toNat % 2 ^ 26 : Nat) : Int) := by
    have hnat : aLo27.toNat = a.toNat % 2 ^ 26 := by
      simp [aLo27, BitVec.toNat_append, BitVec.extractLsb']
    have hlt : aLo27.toNat < 2 ^ 26 := by rw [hnat]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    unfold BitVec.toInt
    rw [hnat]
    have hcond : 2 * (a.toNat % 2 ^ 26) < 2 ^ 27 := by omega
    simp only [hcond, ↓reduceIte]
  have haHi : aHi27.toInt = (a.extractLsb' 26 21).toInt :=
    bv_toInt_signExtend_of_le (by omega) (by omega) (a.extractLsb' 26 21)
  have haSplit : a.toInt = ((a.toNat % 2 ^ 26 : Nat) : Int) + (a.extractLsb' 26 21).toInt * (2 ^ 26 : Int) := by
    have hhiNat : (a.extractLsb' 26 21).toNat = a.toNat / 2 ^ 26 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by have := a.isLt; omega))
    have hdm := Nat.div_add_mod a.toNat (2 ^ 26)
    have haLt := a.isLt
    unfold BitVec.toInt
    rw [hhiNat]
    by_cases hneg : 2 * a.toNat < 2 ^ 47
    · have hhiLt : 2 * (a.toNat / 2 ^ 26) < 2 ^ 21 := by omega
      simp only [hneg, hhiLt, ↓reduceIte]
      omega
    · have hhiGe : ¬ (2 * (a.toNat / 2 ^ 26) < 2 ^ 21) := by omega
      simp only [hneg, hhiGe, ↓reduceIte]
      omega
  have hbBnd := bv_toInt_bounds (by omega) b
  have haLoBnd : 0 ≤ aLo27.toInt ∧ aLo27.toInt < (2 ^ 26 : Int) := by
    rw [haLo]; have := Nat.mod_lt a.toNat (Nat.two_pow_pos 26); omega
  have haHiBnd := bv_toInt_bounds (by omega) (a.extractLsb' 26 21)
  rw [← haHi] at haHiBnd
  have hp0Bnd : -(2 ^ 62 : Int) ≤ aLo27.toInt * b36.toInt ∧ aLo27.toInt * b36.toInt < (2 ^ 62 : Int) := by
    rw [hb36]
    have habs : (aLo27.toInt * b.toInt).natAbs ≤ 2 ^ 26 * 2 ^ 32 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp1Bnd : -(2 ^ 62 : Int) ≤ aHi27.toInt * b36.toInt ∧ aHi27.toInt * b36.toInt < (2 ^ 62 : Int) := by
    rw [hb36]
    have habs : (aHi27.toInt * b.toInt).natAbs ≤ 2 ^ 20 * 2 ^ 32 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp0Int : p0.toInt = aLo27.toInt * b36.toInt := by
    simp only [p0, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hp1Int : p1.toInt = aHi27.toInt * b36.toInt := by
    simp only [p1, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hp0Se : p0.signExtend 64 = BitVec.ofInt 64 (aLo27.toInt * b.toInt) := by
    apply BitVec.eq_of_toInt_eq
    rw [bv_toInt_signExtend_of_le (by omega) (by omega), hp0Int, hb36, BitVec.toInt_ofInt]
    rw [hb36] at hp0Bnd
    exact (Int.bmod_eq_of_le (by omega) (by omega)).symm
  have hp1Se : p1.signExtend 64 = BitVec.ofInt 64 (aHi27.toInt * b.toInt) := by
    apply BitVec.eq_of_toInt_eq
    rw [bv_toInt_signExtend_of_le (by omega) (by omega), hp1Int, hb36, BitVec.toInt_ofInt]
    rw [hb36] at hp1Bnd
    exact (Int.bmod_eq_of_le (by omega) (by omega)).symm
  have hsh : (BitVec.ofInt 64 (aHi27.toInt * b.toInt) <<< 26) =
      BitVec.ofInt 64 (aHi27.toInt * b.toInt * (2 ^ 26 : Int)) := by
    have hmul : BitVec.ofInt 64 (aHi27.toInt * b.toInt) <<< 26 =
        BitVec.ofInt 64 (aHi27.toInt * b.toInt) * BitVec.ofInt 64 (2 ^ 26 : Int) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]
      rfl
    rw [hmul, ← BitVec.ofInt_mul]
  rw [hp0Se, hp1Se, hsh, ← BitVec.ofInt_add]
  congr 1
  rw [haSplit, haLo, haHi]
  rw [Int.add_mul, Int.mul_right_comm]

/-- Exact 10×16 signed multiplication via DSP 2 (`w10_product_0_s`, 27×18 → 48b, truncated to 26b
    and sign-extended to 64b). Holds unconditionally for ALL `coeff : BitVec 10`, `act : BitVec 16`! -/
theorem w10_dsp_mul_exact (coeff : BitVec 10) (act : BitVec 16) :
    let c27 : BitVec 27 := coeff.signExtend 27
    let a18 : BitVec 18 := act.signExtend 18
    let p48 : BitVec 48 := BitVec.ofInt 48 (c27.toInt * a18.toInt)
    (p48.truncate 26).signExtend 64 = BitVec.ofInt 64 (coeff.toInt * act.toInt) := by
  intro c27 a18 p48
  have hc : c27.toInt = coeff.toInt := bv_toInt_signExtend_of_le (by omega) (by omega) coeff
  have ha : a18.toInt = act.toInt := bv_toInt_signExtend_of_le (by omega) (by omega) act
  have hcb := bv_toInt_bounds (by omega) coeff
  have hab := bv_toInt_bounds (by omega) act
  have hprodAbs : (coeff.toInt * act.toInt).natAbs ≤ 2 ^ 9 * 2 ^ 15 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  have htrunc : p48.truncate 26 = BitVec.ofInt 26 (coeff.toInt * act.toInt) := by
    apply BitVec.eq_of_toNat_eq
    simp only [p48, hc, ha, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    have hdiv : ((2 ^ 26 : Nat) : Int) ∣ ((2 ^ 48 : Nat) : Int) := ⟨2 ^ 22, by decide⟩
    have hmod : (coeff.toInt * act.toInt % (2 ^ 48 : Nat)).toNat % 2 ^ 26 =
        (coeff.toInt * act.toInt % (2 ^ 26 : Nat)).toNat := by
      have h1 : (coeff.toInt * act.toInt % (2 ^ 48 : Nat)) % (2 ^ 26 : Nat) =
          coeff.toInt * act.toInt % (2 ^ 26 : Nat) := Int.emod_emod_of_dvd _ hdiv
      have hnn : 0 ≤ coeff.toInt * act.toInt % (2 ^ 48 : Nat) :=
        Int.emod_nonneg _ (by decide)
      omega
    exact hmod
  rw [htrunc]
  apply BitVec.eq_of_toInt_eq
  rw [bv_toInt_signExtend_of_le (by omega) (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

/-! ## 3. Hardware State & Exact 1-Cycle RTL Model for Multiply Pipeline -/

structure MulRegs where
  acc       : BitVec 64
  accKnown  : Bool
  prod      : BitVec 64
  prodKnown : Bool
  mac       : BitVec 64
  macKnown  : Bool
  mulA      : BitVec 47
  mulB      : BitVec 33
  dsp01Known : Bool
  w10Coeff  : BitVec 10
  w10Act    : BitVec 16
  dsp2Known : Bool
  deriving DecidableEq, Repr

/-- Cold post-reset state (all unreset registers start unknown; trivially satisfied after reset!). -/
def mulCold : MulRegs :=
  { acc := 0#64, accKnown := false, prod := 0#64, prodKnown := false, mac := 0#64, macKnown := false,
    mulA := 0#47, mulB := 0#33, dsp01Known := false, w10Coeff := 0#10, w10Act := 0#16, dsp2Known := false }

def dsp01HwState (st : CircuitState) (mulA : BitVec 47) (mulB : BitVec 33) (known : Bool) : Prop :=
  known = true →
    st.dsps.getD 0 (dspAllX 27 36) =
      { regA := bvToBit4s (0#1 ++ mulA.extractLsb' 0 26),
        regB := bvToBit4s (mulB.signExtend 36) } ∧
    st.dsps.getD 1 (dspAllX 27 36) =
      { regA := bvToBit4s ((mulA.extractLsb' 26 21).signExtend 27),
        regB := bvToBit4s (mulB.signExtend 36) }

def dsp2HwState (st : CircuitState) (coeff : BitVec 10) (act : BitVec 16) (known : Bool) : Prop :=
  known = true →
    st.dsps.getD 2 (dspAllX 27 18) =
      { regA := bvToBit4s (coeff.signExtend 27),
        regB := bvToBit4s (act.signExtend 18) }

def MulHwState (st : CircuitState) (m : MulRegs) : Prop :=
  dffBitsDual st mul_acc_dffs m.acc m.accKnown ∧
  dffBitsDual st mul_prod_dffs m.prod m.prodKnown ∧
  dffBitsDual st mul_mac_dffs m.mac m.macKnown ∧
  dsp01HwState st m.mulA m.mulB m.dsp01Known ∧
  dsp2HwState st m.w10Coeff m.w10Act m.dsp2Known

theorem mul_cold_establishes (st : CircuitState) : MulHwState st mulCold :=
  ⟨dffBitsDual_false _ _ _, dffBitsDual_false _ _ _, dffBitsDual_false _ _ _,
   (fun h => nomatch h), (fun h => nomatch h)⟩

/-- Exact 1-cycle RTL transition of the multiply pipeline when `rstN = true`. -/
abbrev mulStep (permit : Bool) (c : CoreStatus)
    (arg0 : BitVec 64) (mulAIn : BitVec 47) (mulBIn : BitVec 33)
    (w10CoeffIn : BitVec 10) (w10ActIn : BitVec 16) (m : MulRegs) : MulRegs :=
  let live := c.busy && permit && !c.fault
  let isMul := isMulPc c.pc
  let isMsub := isMsubPc c.pc
  let isW10 := isW10Pc c.pc
  let mult := isMultiplyPc c.pc
  let issueMul := live && (c.age == 2#7) && mult
  let prodEn := live && (c.age == 3#7) && mult
  let macEn := live && (c.age == 4#7) && mult
  let nextProd : BitVec 64 :=
    if isW10 then
      BitVec.ofInt 64 (m.w10Coeff.toInt * m.w10Act.toInt)
    else
      BitVec.ofInt 64 (m.mulA.toInt * m.mulB.toInt)
  { acc := if issueMul then (if isMul then 0#64 else arg0) else m.acc
    accKnown := if issueMul then true else m.accKnown
    prod := if prodEn then nextProd else m.prod
    prodKnown := if prodEn then true else m.prodKnown
    mac := if macEn then (if isMsub then m.acc - m.prod else m.acc + m.prod) else m.mac
    macKnown := if macEn then true else m.macKnown
    mulA := if issueMul && !isW10 then mulAIn else m.mulA
    mulB := if issueMul && !isW10 then mulBIn else m.mulB
    dsp01Known := if issueMul && !isW10 then true else m.dsp01Known
    w10Coeff := if issueMul && isW10 then w10CoeffIn else m.w10Coeff
    w10Act := if issueMul && isW10 then w10ActIn else m.w10Act
    dsp2Known := if issueMul && isW10 then true else m.dsp2Known }

/-! ## 4. Verified DSP Read Comb Cells & DSP Sequential Update Lemmas -/

def dspRdConeIndices : Array Nat := #[257, 258, 306]
def dspRdConeCells : Array CombCell := #[
  .mult27Rd 0 dsp0OutWires,
  .mult27Rd 1 dsp1OutWires,
  .multAluRd 2 dsp2OutWires,
]
theorem dspRdConeValid : checkConeCells serviceNetlist dspRdConeIndices dspRdConeCells = true := by
  native_decide

private theorem dsp01_out_wires (st : CircuitState) (rstN rx : Bool)
    (mulA : BitVec 47) (mulB : BitVec 33) (known : Bool)
    (hdsp : dsp01HwState st mulA mulB known) :
    let W := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rstN rx))
    let p0 : BitVec 63 := BitVec.ofInt 63 ((0#1 ++ mulA.extractLsb' 0 26).toInt * (mulB.signExtend 36).toInt)
    let p1 : BitVec 63 := BitVec.ofInt 63 (((mulA.extractLsb' 26 21).signExtend 27).toInt * (mulB.signExtend 36).toInt)
    wireBitsDual W dsp0OutWires p0 known ∧ wireBitsDual W dsp1OutWires p1 known := by
  intro W p0 p1
  cases known
  · exact ⟨wireBitsDual_false _ _ _, wireBitsDual_false _ _ _⟩
  · rcases hdsp rfl with ⟨h0, h1⟩
    have hc := checkConeCells_sound serviceNetlist dspRdConeIndices dspRdConeCells
      serviceNetlist_ssa dspRdConeValid st (seedAll serviceNetlist st (svcInputs rstN rx))
      (seedAll_size _ _ _)
    have hc0 : ∀ k, k < min dsp0OutWires.size
        (signedMul4 27 36 63 (st.dsps.getD 0 (dspAllX 27 36)).regA (st.dsps.getD 0 (dspAllX 27 36)).regB).size →
        W.getD (dsp0OutWires.getD k 0) .x =
          (signedMul4 27 36 63 (st.dsps.getD 0 (dspAllX 27 36)).regA (st.dsps.getD 0 (dspAllX 27 36)).regB).getD k .x :=
      hc 0 (by decide)
    have hc1 : ∀ k, k < min dsp1OutWires.size
        (signedMul4 27 36 63 (st.dsps.getD 1 (dspAllX 27 36)).regA (st.dsps.getD 1 (dspAllX 27 36)).regB).size →
        W.getD (dsp1OutWires.getD k 0) .x =
          (signedMul4 27 36 63 (st.dsps.getD 1 (dspAllX 27 36)).regA (st.dsps.getD 1 (dspAllX 27 36)).regB).getD k .x :=
      hc 1 (by decide)
    refine ⟨wireBitsDual_of_eq ?_, wireBitsDual_of_eq ?_⟩
    · intro k hk
      have hsz : min dsp0OutWires.size
          (signedMul4 27 36 63 (st.dsps.getD 0 (dspAllX 27 36)).regA (st.dsps.getD 0 (dspAllX 27 36)).regB).size = 63 := by
        rw [signedMul4_size]; rfl
      have hget := hc0 k (by omega)
      rw [h0, signedMul4_bvToBit4s (by omega) (by omega) 63] at hget
      rw [hget]
      exact bvToBit4s_getD p0 k hk
    · intro k hk
      have hsz : min dsp1OutWires.size
          (signedMul4 27 36 63 (st.dsps.getD 1 (dspAllX 27 36)).regA (st.dsps.getD 1 (dspAllX 27 36)).regB).size = 63 := by
        rw [signedMul4_size]; rfl
      have hget := hc1 k (by omega)
      rw [h1, signedMul4_bvToBit4s (by omega) (by omega) 63] at hget
      rw [hget]
      exact bvToBit4s_getD p1 k hk

private theorem dsp2_out_wires (st : CircuitState) (rstN rx : Bool)
    (coeff : BitVec 10) (act : BitVec 16) (known : Bool)
    (hdsp : dsp2HwState st coeff act known) :
    let W := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rstN rx))
    let p2 : BitVec 48 := BitVec.ofInt 48 ((coeff.signExtend 27).toInt * (act.signExtend 18).toInt)
    wireBitsDual W dsp2OutWires p2 known := by
  intro W p2
  cases known
  · exact wireBitsDual_false _ _ _
  · have h2 := hdsp rfl
    have hc := checkConeCells_sound serviceNetlist dspRdConeIndices dspRdConeCells
      serviceNetlist_ssa dspRdConeValid st (seedAll serviceNetlist st (svcInputs rstN rx))
      (seedAll_size _ _ _)
    have hc2 : ∀ k, k < min dsp2OutWires.size
        (signedMul4 27 18 48 (st.dsps.getD 2 (dspAllX 27 18)).regA (st.dsps.getD 2 (dspAllX 27 18)).regB).size →
        W.getD (dsp2OutWires.getD k 0) .x =
          (signedMul4 27 18 48 (st.dsps.getD 2 (dspAllX 27 18)).regA (st.dsps.getD 2 (dspAllX 27 18)).regB).getD k .x :=
      hc 2 (by decide)
    apply wireBitsDual_of_eq
    intro k hk
    have hsz : min dsp2OutWires.size
        (signedMul4 27 18 48 (st.dsps.getD 2 (dspAllX 27 18)).regA (st.dsps.getD 2 (dspAllX 27 18)).regB).size = 48 := by
      rw [signedMul4_size]; rfl
    have hget := hc2 k (by omega)
    rw [h2, signedMul4_bvToBit4s (by omega) (by omega) 48] at hget
    rw [hget]
    exact bvToBit4s_getD p2 k hk

/-- DSP input pin wire arrays (directly matching `serviceDsps[0..2]`). -/
abbrev mulALo26Wires : Array Nat :=
  #[694, 691, 688, 685, 682, 679, 676, 673, 670, 667, 664, 661, 658,
    655, 652, 649, 646, 643, 640, 637, 634, 631, 628, 625, 622, 619]
abbrev mulAHi21Wires : Array Nat :=
  #[616, 613, 610, 607, 604, 601, 598, 595, 592, 589, 586, 583, 580,
    577, 574, 571, 568, 565, 562, 559, 555]
abbrev mulB33Wires : Array Nat :=
  #[762, 760, 758, 756, 754, 752, 750, 748, 746, 744, 742, 740, 738,
    736, 734, 732, 730, 728, 726, 724, 722, 720, 718, 716, 714, 712,
    710, 708, 706, 704, 702, 700, 697]
abbrev w10Coeff10Wires : Array Nat :=
  #[695, 692, 689, 686, 683, 680, 677, 674, 671, 668]
abbrev w10Act16Wires : Array Nat :=
  #[763, 761, 759, 757, 755, 753, 751, 749, 747, 745, 743, 741, 739, 737, 735, 733]

private def checkDspSpecs : Bool :=
  serviceNetlist.dsps.size == 3 &&
  (let d0 := serviceNetlist.dsps.getD 0 default
   let d1 := serviceNetlist.dsps.getD 1 default
   let d2 := serviceNetlist.dsps.getD 2 default
   d0.wa == 27 && d0.wb == 36 && d0.ce == 1187 && d0.rst == 1241 &&
   d0.a == mulALo26Wires.push 1241 &&
   d0.b == mulB33Wires ++ #[697, 697, 697] &&
   d1.wa == 27 && d1.wb == 36 && d1.ce == 1187 && d1.rst == 1241 &&
   d1.a == mulAHi21Wires ++ #[555, 555, 555, 555, 555, 555] &&
   d1.b == mulB33Wires ++ #[697, 697, 697] &&
   d2.wa == 27 && d2.wb == 18 && d2.ce == 764 && d2.rst == 8041 &&
   d2.a == w10Coeff10Wires ++ Array.replicate 17 668 &&
   d2.b == w10Act16Wires ++ #[733, 733])

private theorem checkDspSpecs_valid : checkDspSpecs = true := by native_decide

private theorem stepSeqEdge_dsp_getD (roms : Array (Array Nat)) (st : CircuitState)
    (preW : Array Bit4) (i : Nat) (hi : i < serviceNetlist.dsps.size) :
    (stepSeqEdge serviceNetlist roms st preW false).dsps.getD i (dspAllX (serviceNetlist.dsps[i]'hi).wa (serviceNetlist.dsps[i]'hi).wb) =
      let d := serviceNetlist.dsps[i]'hi
      dspNext d.wa d.wb (st.dsps.getD i (dspAllX d.wa d.wb))
        (preW.getD d.ce .x) (preW.getD d.rst .x)
        (getWires preW d.a) (getWires preW d.b) := by
  unfold stepSeqEdge
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Array.getD]
  simp only [Array.size_ofFn, hi, ↓reduceDIte]
  have hElem : (Array.ofFn (n := serviceNetlist.dsps.size) fun j =>
      let d := serviceNetlist.dsps[j]!
      let ds := st.dsps.getD j.val (dspAllX d.wa d.wb)
      dspNext d.wa d.wb ds (preW.getD d.ce .x) (preW.getD d.rst .x)
        (getWires preW d.a) (getWires preW d.b))[i]'(by simp [hi]) =
      (let d := serviceNetlist.dsps[i]'hi
       dspNext d.wa d.wb (st.dsps.getD i (dspAllX d.wa d.wb))
         (preW.getD d.ce .x) (preW.getD d.rst .x)
         (getWires preW d.a) (getWires preW d.b)) := by
    rw [Array.getElem_ofFn]
    have hdi : serviceNetlist.dsps[(⟨i, hi⟩ : Fin serviceNetlist.dsps.size)]! = serviceNetlist.dsps[i]'hi :=
      getElem!_pos serviceNetlist.dsps i hi
    simp only [hdi]
  exact hElem

/-! ## 5. Single-Cycle 3-State Gate-Level Equivalence Inside Full `serviceNetlist` -/

/-- Pure-kernel DFF hold helper: when `ce = 0` and `ctrl = 0`, any DFF holds its 4-state value
    regardless of arbitrary `X` on `d` or `q`. -/
private theorem dffBitsDual_hold (st : CircuitState) (roms : Array (Array Nat)) (preW : Array Bit4)
    (specs : Array DffPinSpec) (hchk : checkDffSpecs serviceNetlist specs = true)
    (idxs : Array Nat) {n : Nat} (bv : BitVec n) (known : Bool)
    (ceW ctrlW : WireId)
    (hce : preW.getD ceW .x = Bit4.ofBool false)
    (hctrl : preW.getD ctrlW .x = Bit4.ofBool false)
    (hcov : (Array.ofFn (n := n) fun k =>
      specs.any (fun sp => sp.idx == idxs.getD k.val 0 && sp.ce == ceW && sp.ctrl == ctrlW)).all id = true)
    (hprev : dffBitsDual st idxs bv known) :
    dffBitsDual (stepSeqEdge serviceNetlist roms st preW false) idxs bv known := by
  intro k hk
  have h1 := Array.all_eq_true.mp hcov k (by simp [hk])
  simp only [Array.getElem_ofFn, id_eq, Array.any_eq_true] at h1
  rcases h1 with ⟨j, hj, hjeq⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hjeq
  rcases hjeq with ⟨⟨hidx, hspCe⟩, hspCtrl⟩
  have hn := dffSpec_next specs hchk j hj roms st preW
  dsimp only at hn
  rw [hidx, hspCe, hspCtrl, hce, hctrl] at hn
  have hhold : (stepSeqEdge serviceNetlist roms st preW false).dffs.getD (idxs.getD k 0) .x =
      st.dffs.getD (idxs.getD k 0) .x := by
    cases hknd : specs[j].kind <;> (rw [hknd] at hn; exact hn)
  rw [hhold]
  exact hprev k hk

/-- Pure-kernel DFF sync-reset-to-zero helper: when `ctrl = 1` on `dffre`/`dffce`, all covered bits become `0`. -/
private theorem dffBitsEq_zero_of_ctrl_one (st : CircuitState) (roms : Array (Array Nat)) (preW : Array Bit4)
    (specs : Array DffPinSpec) (hchk : checkDffSpecs serviceNetlist specs = true)
    (idxs : Array Nat) {n : Nat} (ctrlW : WireId)
    (hctrl : preW.getD ctrlW .x = Bit4.ofBool true)
    (hcov : (Array.ofFn (n := n) fun k =>
      specs.any (fun sp => sp.idx == idxs.getD k.val 0 &&
        (decide (sp.kind = .dffre) || decide (sp.kind = .dffce)) && sp.ctrl == ctrlW)).all id = true) :
    dffBitsEq (stepSeqEdge serviceNetlist roms st preW false) idxs (0 : BitVec n) := by
  intro k hk
  have h1 := Array.all_eq_true.mp hcov k (by simp [hk])
  simp only [Array.getElem_ofFn, id_eq, Array.any_eq_true] at h1
  rcases h1 with ⟨j, hj, hjeq⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hjeq
  rcases hjeq with ⟨⟨hidx, hknd⟩, hspCtrl⟩
  have hn := dffSpec_next specs hchk j hj roms st preW
  dsimp only at hn
  rw [hidx, hspCtrl, hctrl] at hn
  have hz : (stepSeqEdge serviceNetlist roms st preW false).dffs.getD (idxs.getD k 0) .x = Bit4.ofBool false := by
    rcases hknd with h | h <;> (rw [h] at hn; exact hn)
  simpa [BitVec.getLsbD_zero] using hz

/-- 1. Control & polarity wires (ALL 2-state, zero data bits, < 1s in `bv_decide`!). -/
private theorem mul_ctrl_wires_equiv (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool) (c : CoreStatus)
    (hstatus : CoreStatusHw st c)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let live := c.busy && permit && !c.fault
    let mult := isMultiplyPc c.pc
    let issueMul := live && (c.age == 2#7) && mult
    preW.getD 1187 .x = Bit4.ofBool (issueMul && !isW10Pc c.pc) ∧
    preW.getD 1241 .x = Bit4.ofBool false ∧
    preW.getD 764  .x = Bit4.ofBool (issueMul && isW10Pc c.pc) ∧
    preW.getD 8041 .x = Bit4.ofBool false ∧
    preW.getD 766  .x = Bit4.ofBool issueMul ∧
    preW.getD 5181 .x = Bit4.ofBool (issueMul && isMulPc c.pc) ∧
    preW.getD 767  .x = Bit4.ofBool (live && (c.age == 3#7) && mult) ∧
    preW.getD 926  .x = Bit4.ofBool (live && (c.age == 4#7) && mult) ∧
    preW.getD 5399 .x = Bit4.ofBool (!isMsubPc c.pc) ∧
    preW.getD 2530 .x = Bit4.ofBool (isMsubPc c.pc) := by
  intro preW live mult issueMul
  rcases hstatus with ⟨hcbusy, hcfault, hcpc, hcage⟩
  have hw_1 := (service_seed_wires st hsh true rx).2.1
  have hw_278 : preW.getD 278 .x = Bit4.ofBool false := wire278_eq st hsh true rx
  have hCells := checkConeCells_sound serviceNetlist mulConeIndices mulConeCells
    serviceNetlist_ssa mulConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  unpack_dff_bits
  bind_dff_wires coreStatusDffs_valid st hsh true rx
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  rcases c with ⟨cbusy, cfault, cpc, cage⟩
  dsimp only [live, mult, issueMul] at ⊢
  bv_decide

/-- 2. `accumulator` load on `OP_MAC` / `OP_MSUB` (`ce = 1, ctrl = 0`, 2-state `arg0`). -/
private theorem mul_acc_load_equiv (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool) (c : CoreStatus) (arg0 : BitVec 64)
    (hstatus : CoreStatusHw st c)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (harg0 : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      arg0Wires arg0)
    (hfire : (c.busy && permit && !c.fault && (c.age == 2#7) && (isMacPc c.pc || isMsubPc c.pc)) = true) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    dffBitsEq (stepSeqEdge serviceNetlist roms st preW false) mul_acc_dffs arg0 := by
  intro preW
  rcases hstatus with ⟨hcbusy, hcfault, hcpc, hcage⟩
  have hw_1 := (service_seed_wires st hsh true rx).2.1
  have hw_278 : preW.getD 278 .x = Bit4.ofBool false := wire278_eq st hsh true rx
  have hCells := checkConeCells_sound serviceNetlist mulConeIndices mulConeCells
    serviceNetlist_ssa mulConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  unpack_dff_bits
  bind_dff_wires coreStatusDffs_valid st hsh true rx
  unpack_wire_bits
  unroll_cone_3state hCells
  step_dff_3state mulDffs_valid roms st true rx
  reduce_bit_goals
  clear_netlist_hyps
  rcases c with ⟨cbusy, cfault, cpc, cage⟩
  dsimp only at hfire ⊢
  bv_decide

/-- 3a. `product` load on general multiply (`!isW10`, 2-state `p0, p1` -> 1-Bool fast path!). -/
private theorem mul_prod_gen_equiv (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool) (c : CoreStatus) (p0 p1 : BitVec 63)
    (hstatus : CoreStatusHw st c)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (hp0 : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      dsp0OutWires p0)
    (hp1 : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      dsp1OutWires p1)
    (hfire : (c.busy && permit && !c.fault && (c.age == 3#7) && isMultiplyPc c.pc && !isW10Pc c.pc) = true) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    dffBitsEq (stepSeqEdge serviceNetlist roms st preW false) mul_prod_dffs
      (p0.signExtend 64 + (p1.signExtend 64 <<< 26)) := by
  intro preW
  rcases hstatus with ⟨hcbusy, hcfault, hcpc, hcage⟩
  have hw_1 := (service_seed_wires st hsh true rx).2.1
  have hw_278 : preW.getD 278 .x = Bit4.ofBool false := wire278_eq st hsh true rx
  have hCells := checkConeCells_sound serviceNetlist mulConeIndices mulConeCells
    serviceNetlist_ssa mulConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  unpack_dff_bits
  bind_dff_wires coreStatusDffs_valid st hsh true rx
  unpack_wire_bits
  unroll_cone_3state hCells
  step_dff_3state mulDffs_valid roms st true rx
  reduce_bit_goals
  clear_netlist_hyps
  rcases c with ⟨cbusy, cfault, cpc, cage⟩
  dsimp only at hfire ⊢
  bv_decide

/-- 3b. `product` load on W10 multiply (`isW10`, 2-state `p2` -> 1-Bool fast path!). -/
private theorem mul_prod_w10_equiv (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool) (c : CoreStatus) (p2 : BitVec 48)
    (hstatus : CoreStatusHw st c)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (hp2 : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      dsp2OutWires p2)
    (hfire : (c.busy && permit && !c.fault && (c.age == 3#7) && isW10Pc c.pc) = true) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    dffBitsEq (stepSeqEdge serviceNetlist roms st preW false) mul_prod_dffs
      ((p2.truncate 26).signExtend 64) := by
  intro preW
  rcases hstatus with ⟨hcbusy, hcfault, hcpc, hcage⟩
  have hw_1 := (service_seed_wires st hsh true rx).2.1
  have hw_278 : preW.getD 278 .x = Bit4.ofBool false := wire278_eq st hsh true rx
  have hCells := checkConeCells_sound serviceNetlist mulConeIndices mulConeCells
    serviceNetlist_ssa mulConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  unpack_dff_bits
  bind_dff_wires coreStatusDffs_valid st hsh true rx
  unpack_wire_bits
  unroll_cone_3state hCells
  step_dff_3state mulDffs_valid roms st true rx
  reduce_bit_goals
  clear_netlist_hyps
  rcases c with ⟨cbusy, cfault, cpc, cage⟩
  dsimp only at hfire ⊢
  bv_decide

/-- 4. `mac_value` load (`age = 4`, 2-state `acc` and `prod` -> 1-Bool fast path!). -/
private theorem mul_mac_load_equiv (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool) (c : CoreStatus) (macc mprod : BitVec 64)
    (hstatus : CoreStatusHw st c)
    (hacc : dffBitsEq st mul_acc_dffs macc)
    (hprod : dffBitsEq st mul_prod_dffs mprod)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (hfire : (c.busy && permit && !c.fault && (c.age == 4#7) && isMultiplyPc c.pc) = true) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    dffBitsEq (stepSeqEdge serviceNetlist roms st preW false) mul_mac_dffs
      (if isMsubPc c.pc then macc - mprod else macc + mprod) := by
  intro preW
  rcases hstatus with ⟨hcbusy, hcfault, hcpc, hcage⟩
  have hw_1 := (service_seed_wires st hsh true rx).2.1
  have hw_278 : preW.getD 278 .x = Bit4.ofBool false := wire278_eq st hsh true rx
  have hCells := checkConeCells_sound serviceNetlist mulConeIndices mulConeCells
    serviceNetlist_ssa mulConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  unpack_dff_bits
  bind_dff_wires coreStatusDffs_valid st hsh true rx
  bind_dff_wires mulDffs_valid st hsh true rx
  unroll_cone_3state hCells
  step_dff_3state mulDffs_valid roms st true rx
  reduce_bit_goals
  clear_netlist_hyps
  rcases c with ⟨cbusy, cfault, cpc, cage⟩
  dsimp only at hfire ⊢
  bv_decide

private theorem getWires_mulALo (W : Array Bit4) (mulA : BitVec 47)
    (hALo : wireBitsEq W mulALo26Wires (mulA.extractLsb' 0 26))
    (h1241 : W.getD 1241 .x = Bit4.ofBool false) :
    getWires W (mulALo26Wires.push 1241) = bvToBit4s (0#1 ++ mulA.extractLsb' 0 26) := by
  apply Array.ext
  · simp [getWires, bvToBit4s, mulALo26Wires]
  · intro k hk1 hk2
    simp only [getWires, Array.getElem_map, bvToBit4s, Array.getElem_ofFn]
    have hk' : k < 27 := by simp [bvToBit4s] at hk2; exact hk2
    by_cases hk26 : k < 26
    · have hpush : (mulALo26Wires.push 1241)[k]'(by simp [mulALo26Wires]; omega) = mulALo26Wires.getD k 0 := by
        rw [Array.getElem_push_lt (by simp [mulALo26Wires]; omega), Array.getD]
        simp [mulALo26Wires, hk26]
      rw [hpush, hALo k hk26]
      congr 1
      rw [BitVec.getLsbD_append]
      simp only [hk26, ↓reduceIte]
    · have hk26eq : k = 26 := by omega
      subst hk26eq
      have hpush : (mulALo26Wires.push 1241)[26]'(by decide) = 1241 := rfl
      rw [hpush, h1241]
      congr 1
      rw [BitVec.getLsbD_append]
      rfl

private theorem getWires_mulAHi (W : Array Bit4) (mulA : BitVec 47)
    (hAHi : wireBitsEq W mulAHi21Wires (mulA.extractLsb' 26 21)) :
    getWires W (mulAHi21Wires ++ #[555, 555, 555, 555, 555, 555]) =
      bvToBit4s ((mulA.extractLsb' 26 21).signExtend 27) := by
  apply Array.ext
  · simp [getWires, bvToBit4s, mulAHi21Wires]
  · intro k hk1 hk2
    simp only [getWires, Array.getElem_map, bvToBit4s, Array.getElem_ofFn]
    have hk' : k < 27 := by simp [bvToBit4s] at hk2; exact hk2
    by_cases hk21 : k < 21
    · have hcat : (mulAHi21Wires ++ #[555, 555, 555, 555, 555, 555])[k]'(by simp [mulAHi21Wires]; omega) = mulAHi21Wires.getD k 0 := by
        rw [Array.getElem_append_left (by simp [mulAHi21Wires]; omega), Array.getD]
        simp [mulAHi21Wires, hk21]
      rw [hcat, hAHi k hk21]
      congr 1; rw [BitVec.getLsbD_signExtend]; simp [hk21, hk']
    · have hcat : (mulAHi21Wires ++ #[555, 555, 555, 555, 555, 555])[k]'(by simp [mulAHi21Wires]; omega) = 555 := by
        have hcases : k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have h20 := hAHi 20 (by omega)
      rw [show mulAHi21Wires.getD 20 0 = 555 from rfl] at h20
      rw [hcat, h20]; congr 1
      rw [BitVec.getLsbD_signExtend]; simp only [hk', decide_true, Bool.true_and]
      have : ¬ (k < 21) := hk21
      simp [this, BitVec.msb_eq_getLsbD_last]

private theorem getWires_mulB (W : Array Bit4) (mulB : BitVec 33)
    (hB : wireBitsEq W mulB33Wires mulB) :
    getWires W (mulB33Wires ++ #[697, 697, 697]) = bvToBit4s (mulB.signExtend 36) := by
  apply Array.ext
  · simp [getWires, bvToBit4s, mulB33Wires]
  · intro k hk1 hk2
    simp only [getWires, Array.getElem_map, bvToBit4s, Array.getElem_ofFn]
    have hk' : k < 36 := by simp [bvToBit4s] at hk2; exact hk2
    by_cases hk33 : k < 33
    · have hcat : (mulB33Wires ++ #[697, 697, 697])[k]'(by simp [mulB33Wires]; omega) = mulB33Wires.getD k 0 := by
        rw [Array.getElem_append_left (by simp [mulB33Wires]; omega), Array.getD]
        simp [mulB33Wires, hk33]
      rw [hcat, hB k hk33]
      congr 1; rw [BitVec.getLsbD_signExtend]; simp [hk33, hk']
    · have hcat : (mulB33Wires ++ #[697, 697, 697])[k]'(by simp [mulB33Wires]; omega) = 697 := by
        have hcases : k = 33 ∨ k = 34 ∨ k = 35 := by omega
        rcases hcases with rfl | rfl | rfl <;> rfl
      have h32 := hB 32 (by omega)
      rw [show mulB33Wires.getD 32 0 = 697 from rfl] at h32
      rw [hcat, h32]; congr 1
      rw [BitVec.getLsbD_signExtend]; simp only [hk', decide_true, Bool.true_and]
      have : ¬ (k < 33) := hk33
      simp [this, BitVec.msb_eq_getLsbD_last]

private theorem getWires_w10Coeff (W : Array Bit4) (coeff : BitVec 10)
    (hC : wireBitsEq W w10Coeff10Wires coeff) :
    getWires W (w10Coeff10Wires ++ Array.replicate 17 668) = bvToBit4s (coeff.signExtend 27) := by
  apply Array.ext
  · simp [getWires, bvToBit4s, w10Coeff10Wires]
  · intro k hk1 hk2
    simp only [getWires, Array.getElem_map, bvToBit4s, Array.getElem_ofFn]
    have hk' : k < 27 := by simp [bvToBit4s] at hk2; exact hk2
    by_cases hk10 : k < 10
    · have hcat : (w10Coeff10Wires ++ Array.replicate 17 668)[k]'(by simp [w10Coeff10Wires]; omega) = w10Coeff10Wires.getD k 0 := by
        rw [Array.getElem_append_left (by simp [w10Coeff10Wires]; omega), Array.getD]
        simp [w10Coeff10Wires, hk10]
      rw [hcat, hC k hk10]
      congr 1; rw [BitVec.getLsbD_signExtend]; simp [hk10, hk']
    · have hcat : (w10Coeff10Wires ++ Array.replicate 17 668)[k]'(by simp [w10Coeff10Wires]; omega) = 668 := by
        rw [Array.getElem_append_right (by simp [w10Coeff10Wires]; omega), Array.getElem_replicate]
      have h9 := hC 9 (by omega)
      rw [show w10Coeff10Wires.getD 9 0 = 668 from rfl] at h9
      rw [hcat, h9]; congr 1
      rw [BitVec.getLsbD_signExtend]; simp only [hk', decide_true, Bool.true_and]
      have : ¬ (k < 10) := hk10
      simp [this, BitVec.msb_eq_getLsbD_last]

private theorem getWires_w10Act (W : Array Bit4) (act : BitVec 16)
    (hA : wireBitsEq W w10Act16Wires act) :
    getWires W (w10Act16Wires ++ #[733, 733]) = bvToBit4s (act.signExtend 18) := by
  apply Array.ext
  · simp [getWires, bvToBit4s, w10Act16Wires]
  · intro k hk1 hk2
    simp only [getWires, Array.getElem_map, bvToBit4s, Array.getElem_ofFn]
    have hk' : k < 18 := by simp [bvToBit4s] at hk2; exact hk2
    by_cases hk16 : k < 16
    · have hcat : (w10Act16Wires ++ #[733, 733])[k]'(by simp [w10Act16Wires]; omega) = w10Act16Wires.getD k 0 := by
        rw [Array.getElem_append_left (by simp [w10Act16Wires]; omega), Array.getD]
        simp [w10Act16Wires, hk16]
      rw [hcat, hA k hk16]
      congr 1; rw [BitVec.getLsbD_signExtend]; simp [hk16, hk']
    · have hcat : (w10Act16Wires ++ #[733, 733])[k]'(by simp [w10Act16Wires]; omega) = 733 := by
        have hcases : k = 16 ∨ k = 17 := by omega
        rcases hcases with rfl | rfl <;> rfl
      have h15 := hA 15 (by omega)
      rw [show w10Act16Wires.getD 15 0 = 733 from rfl] at h15
      rw [hcat, h15]; congr 1
      rw [BitVec.getLsbD_signExtend]; simp only [hk', decide_true, Bool.true_and]
      have : ¬ (k < 16) := hk16
      simp [this, BitVec.msb_eq_getLsbD_last]

/-- Direct gate-level equivalence of all 192 `mul` DFFs (`accumulator`, `product`, `mac_value`),
    all 3 DSP blocks (`mult_89052_0_s`, `mult_89053_0_s`, `w10_product_0_s`), and all 8 multiply
    control/polarity wires (`1187, 1241, 764, 8041, 766, 5181, 5399, 2530`) inside 16,102-wire
    `serviceNetlist` when `rstN = true`! -/
theorem mul_step_equiv (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool)
    (c : CoreStatus) (m : MulRegs)
    (arg0 : BitVec 64) (arg0Known : Bool)
    (mulAIn : BitVec 47) (mulBIn : BitVec 33) (genInKnown : Bool)
    (w10CoeffIn : BitVec 10) (w10ActIn : BitVec 16) (w10InKnown : Bool)
    (hstatus : CoreStatusHw st c)
    (hmul : MulHwState st m)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (harg0 : wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      arg0Wires arg0 arg0Known)
    (hmulALo : genInKnown = true →
      wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
        mulALo26Wires (mulAIn.extractLsb' 0 26))
    (hmulAHi : genInKnown = true →
      wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
        mulAHi21Wires (mulAIn.extractLsb' 26 21))
    (hmulB : genInKnown = true →
      wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
        mulB33Wires mulBIn)
    (hw10C : w10InKnown = true →
      wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
        w10Coeff10Wires w10CoeffIn)
    (hw10A : w10InKnown = true →
      wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
        w10Act16Wires w10ActIn)
    (hneedArg0 : (c.busy && permit && !c.fault && (c.age == 2#7) && (isMacPc c.pc || isMsubPc c.pc)) = true →
      arg0Known = true)
    (hneedGenIn : (c.busy && permit && !c.fault && (c.age == 2#7) && isMultiplyPc c.pc && !isW10Pc c.pc) = true →
      genInKnown = true)
    (hneedW10In : (c.busy && permit && !c.fault && (c.age == 2#7) && isW10Pc c.pc) = true →
      w10InKnown = true)
    (hneedDsp01 : (c.busy && permit && !c.fault && (c.age == 3#7) && isMultiplyPc c.pc && !isW10Pc c.pc) = true →
      m.dsp01Known = true)
    (hneedDsp2 : (c.busy && permit && !c.fault && (c.age == 3#7) && isW10Pc c.pc) = true →
      m.dsp2Known = true)
    (hneedAccProd : (c.busy && permit && !c.fault && (c.age == 4#7) && isMultiplyPc c.pc) = true →
      m.accKnown = true ∧ m.prodKnown = true) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let st1 := stepSeqEdge serviceNetlist roms st preW false
    let live := c.busy && permit && !c.fault
    let issueMul := live && (c.age == 2#7) && isMultiplyPc c.pc
    MulHwState st1 (mulStep permit c arg0 mulAIn mulBIn w10CoeffIn w10ActIn m) ∧
    preW.getD 1187 .x = Bit4.ofBool (issueMul && !isW10Pc c.pc) ∧
    preW.getD 1241 .x = Bit4.ofBool false ∧
    preW.getD 764  .x = Bit4.ofBool (issueMul && isW10Pc c.pc) ∧
    preW.getD 8041 .x = Bit4.ofBool false ∧
    preW.getD 766  .x = Bit4.ofBool issueMul ∧
    preW.getD 5181 .x = Bit4.ofBool (issueMul && isMulPc c.pc) ∧
    preW.getD 5399 .x = Bit4.ofBool (!isMsubPc c.pc) ∧
    preW.getD 2530 .x = Bit4.ofBool (isMsubPc c.pc) := by
  intro preW st1 live issueMul
  rcases hmul with ⟨hacc, hprod, hmac, hdsp01, hdsp2⟩
  have hctrl := mul_ctrl_wires_equiv st hsh rx permit c hstatus hpermit
  rcases hctrl with ⟨h1187, h1241, h764, h8041, h766, h5181, h767, h926, h5399, h2530⟩
  -- 1. `accumulator[63:0]` next state
  have hacc1 : dffBitsDual st1 mul_acc_dffs
      (mulStep permit c arg0 mulAIn mulBIn w10CoeffIn w10ActIn m).acc
      (mulStep permit c arg0 mulAIn mulBIn w10CoeffIn w10ActIn m).accKnown := by
    dsimp only [mulStep]
    by_cases hi : issueMul = true
    · have hi' : (c.busy && permit && !c.fault && (c.age == 2#7) && isMultiplyPc c.pc) = true := hi
      simp only [hi', ↓reduceIte]
      by_cases hmulPc : isMulPc c.pc = true
      · simp only [hmulPc, ↓reduceIte]
        have hctrl1 : preW.getD 5181 .x = Bit4.ofBool true := by
          rw [h5181, hi', hmulPc]; rfl
        exact dffBitsDual_of_eq (dffBitsEq_zero_of_ctrl_one st roms preW mulDffs mulDffs_valid
          mul_acc_dffs 5181 hctrl1 (by native_decide))
      · have hmulF : isMulPc c.pc = false := by cases h : isMulPc c.pc <;> simp_all
        simp only [hmulF, Bool.false_eq_true, ↓reduceIte]
        have hmacOrSub : (c.busy && permit && !c.fault && (c.age == 2#7) && (isMacPc c.pc || isMsubPc c.pc)) = true := by
          revert hi' hmulF; cases c.busy <;> cases permit <;> cases c.fault <;> bv_decide
        have haK := hneedArg0 hmacOrSub
        have hargEq : wireBitsEq preW arg0Wires arg0 := fun k hk => eq_of_ofDual_le (haK ▸ harg0 k hk)
        exact dffBitsDual_of_eq (mul_acc_load_equiv roms st hsh rx permit c arg0 hstatus hpermit hargEq hmacOrSub)
    · have hiF : (c.busy && permit && !c.fault && (c.age == 2#7) && isMultiplyPc c.pc) = false := by
        cases h : (c.busy && permit && !c.fault && (c.age == 2#7) && isMultiplyPc c.pc)
        · rfl
        · exact absurd h hi
      simp only [hiF, Bool.false_eq_true, ↓reduceIte]
      have hce0 : preW.getD 766 .x = Bit4.ofBool false := by rw [h766, hiF]
      have hctrl0 : preW.getD 5181 .x = Bit4.ofBool false := by rw [h5181, hiF]; rfl
      exact dffBitsDual_hold st roms preW mulDffs mulDffs_valid mul_acc_dffs m.acc m.accKnown
        766 5181 hce0 hctrl0 (by native_decide) hacc
  -- 2. `product[63:0]` next state
  have hprod1 : dffBitsDual st1 mul_prod_dffs
      (mulStep permit c arg0 mulAIn mulBIn w10CoeffIn w10ActIn m).prod
      (mulStep permit c arg0 mulAIn mulBIn w10CoeffIn w10ActIn m).prodKnown := by
    dsimp only [mulStep]
    by_cases hp : (c.busy && permit && !c.fault && (c.age == 3#7) && isMultiplyPc c.pc) = true
    · simp only [hp, ↓reduceIte]
      by_cases hw10 : isW10Pc c.pc = true
      · simp only [hw10, ↓reduceIte]
        have hwfire : (c.busy && permit && !c.fault && (c.age == 3#7) && isW10Pc c.pc) = true := by
          revert hp hw10; cases c.busy <;> cases permit <;> cases c.fault <;> bv_decide
        have hd2K := hneedDsp2 hwfire
        have hd2W := dsp2_out_wires st true rx m.w10Coeff m.w10Act m.dsp2Known hdsp2
        have hp2Eq : wireBitsEq preW dsp2OutWires
            (BitVec.ofInt 48 ((m.w10Coeff.signExtend 27).toInt * (m.w10Act.signExtend 18).toInt)) :=
          fun k hk => eq_of_ofDual_le (hd2K ▸ hd2W k hk)
        have hres := mul_prod_w10_equiv roms st hsh rx permit c _ hstatus hpermit hp2Eq hwfire
        rw [w10_dsp_mul_exact m.w10Coeff m.w10Act] at hres
        exact dffBitsDual_of_eq hres
      · have hw10F : isW10Pc c.pc = false := by cases h : isW10Pc c.pc <;> simp_all
        simp only [hw10F, Bool.false_eq_true, ↓reduceIte]
        have hgfire : (c.busy && permit && !c.fault && (c.age == 3#7) && isMultiplyPc c.pc && !isW10Pc c.pc) = true := by
          rw [hp, hw10F]; rfl
        have hd01K := hneedDsp01 hgfire
        have hd01W := dsp01_out_wires st true rx m.mulA m.mulB m.dsp01Known hdsp01
        have hp0Eq : wireBitsEq preW dsp0OutWires
            (BitVec.ofInt 63 ((0#1 ++ m.mulA.extractLsb' 0 26).toInt * (m.mulB.signExtend 36).toInt)) :=
          fun k hk => eq_of_ofDual_le (hd01K ▸ hd01W.1 k hk)
        have hp1Eq : wireBitsEq preW dsp1OutWires
            (BitVec.ofInt 63 (((m.mulA.extractLsb' 26 21).signExtend 27).toInt * (m.mulB.signExtend 36).toInt)) :=
          fun k hk => eq_of_ofDual_le (hd01K ▸ hd01W.2 k hk)
        have hres := mul_prod_gen_equiv roms st hsh rx permit c _ _ hstatus hpermit hp0Eq hp1Eq hgfire
        rw [split_dsp_mul_exact m.mulA m.mulB] at hres
        exact dffBitsDual_of_eq hres
    · have hpF : (c.busy && permit && !c.fault && (c.age == 3#7) && isMultiplyPc c.pc) = false := by
        cases h : (c.busy && permit && !c.fault && (c.age == 3#7) && isMultiplyPc c.pc)
        · rfl
        · exact absurd h hp
      simp only [hpF, Bool.false_eq_true, ↓reduceIte]
      have hce0 : preW.getD 767 .x = Bit4.ofBool false := by rw [h767, hpF]
      exact dffBitsDual_hold st roms preW mulDffs mulDffs_valid mul_prod_dffs m.prod m.prodKnown
        767 1241 hce0 h1241 (by native_decide) hprod
  -- 3. `mac_value[63:0]` next state
  have hmac1 : dffBitsDual st1 mul_mac_dffs
      (mulStep permit c arg0 mulAIn mulBIn w10CoeffIn w10ActIn m).mac
      (mulStep permit c arg0 mulAIn mulBIn w10CoeffIn w10ActIn m).macKnown := by
    dsimp only [mulStep]
    by_cases hm : (c.busy && permit && !c.fault && (c.age == 4#7) && isMultiplyPc c.pc) = true
    · simp only [hm, ↓reduceIte]
      rcases hneedAccProd hm with ⟨haccK, hprodK⟩
      have haccEq : dffBitsEq st mul_acc_dffs m.acc := dffBitsEq_of_dual_true (haccK ▸ hacc)
      have hprodEq : dffBitsEq st mul_prod_dffs m.prod := dffBitsEq_of_dual_true (hprodK ▸ hprod)
      exact dffBitsDual_of_eq (mul_mac_load_equiv roms st hsh rx permit c m.acc m.prod
        hstatus haccEq hprodEq hpermit hm)
    · have hmF : (c.busy && permit && !c.fault && (c.age == 4#7) && isMultiplyPc c.pc) = false := by
        cases h : (c.busy && permit && !c.fault && (c.age == 4#7) && isMultiplyPc c.pc)
        · rfl
        · exact absurd h hm
      simp only [hmF, Bool.false_eq_true, ↓reduceIte]
      have hce0 : preW.getD 926 .x = Bit4.ofBool false := by rw [h926, hmF]
      exact dffBitsDual_hold st roms preW mulDffs mulDffs_valid mul_mac_dffs m.mac m.macKnown
        926 1241 hce0 h1241 (by native_decide) hmac
  -- 4. DSP 0/1 and DSP 2 sequential updates from `checkDspSpecs_valid` + `h1187/h1241/h764/h8041`!
  have hsp := checkDspSpecs_valid
  unfold checkDspSpecs at hsp
  simp only [Bool.and_eq_true, beq_iff_eq] at hsp
  rcases hsp with ⟨hsz3, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0wa, h0wb⟩, h0ce⟩, h0rst⟩, h0a⟩, h0b⟩,
    h1wa⟩, h1wb⟩, h1ce⟩, h1rst⟩, h1a⟩, h1b⟩,
    h2wa⟩, h2wb⟩, h2ce⟩, h2rst⟩, h2a⟩, h2b⟩⟩
  have h0lt : 0 < serviceNetlist.dsps.size := by omega
  have h1lt : 1 < serviceNetlist.dsps.size := by omega
  have h2lt : 2 < serviceNetlist.dsps.size := by omega
  have hd0get : serviceNetlist.dsps.getD 0 default = serviceNetlist.dsps[0]'h0lt := by
    rw [Array.getD]; simp only [h0lt, ↓reduceDIte]; rfl
  have hd1get : serviceNetlist.dsps.getD 1 default = serviceNetlist.dsps[1]'h1lt := by
    rw [Array.getD]; simp only [h1lt, ↓reduceDIte]; rfl
  have hd2get : serviceNetlist.dsps.getD 2 default = serviceNetlist.dsps[2]'h2lt := by
    rw [Array.getD]; simp only [h2lt, ↓reduceDIte]; rfl
  rw [hd0get] at h0wa h0wb h0ce h0rst h0a h0b
  rw [hd1get] at h1wa h1wb h1ce h1rst h1a h1b
  rw [hd2get] at h2wa h2wb h2ce h2rst h2a h2b
  have hdsp01Next : dsp01HwState st1
      (mulStep permit c arg0 mulAIn mulBIn w10CoeffIn w10ActIn m).mulA
      (mulStep permit c arg0 mulAIn mulBIn w10CoeffIn w10ActIn m).mulB
      (mulStep permit c arg0 mulAIn mulBIn w10CoeffIn w10ActIn m).dsp01Known := by
    dsimp only [dsp01HwState, mulStep]
    intro hkn
    have hstep0 := stepSeqEdge_dsp_getD roms st preW 0 h0lt
    have hstep1 := stepSeqEdge_dsp_getD roms st preW 1 h1lt
    dsimp only at hstep0 hstep1
    rw [h0wa, h0wb, h0ce, h0rst, h0a, h0b, h1241] at hstep0
    rw [h1wa, h1wb, h1ce, h1rst, h1a, h1b, h1241] at hstep1
    by_cases hgen : (c.busy && permit && !c.fault && (c.age == 2#7) && isMultiplyPc c.pc && !isW10Pc c.pc) = true
    · have hgen' : (issueMul && !isW10Pc c.pc) = true := hgen
      have hgk : genInKnown = true := hneedGenIn hgen
      simp only [hgen, ↓reduceIte]
      rw [h1187, hgen'] at hstep0 hstep1
      simp only [Bit4.ofBool, dspNext] at hstep0 hstep1
      rw [hstep0, hstep1]
      refine ⟨?_, ?_⟩
      · rw [getWires_mulALo preW mulAIn (hmulALo hgk) h1241, getWires_mulB preW mulBIn (hmulB hgk)]
      · rw [getWires_mulAHi preW mulAIn (hmulAHi hgk), getWires_mulB preW mulBIn (hmulB hgk)]
    · have hgenF : (c.busy && permit && !c.fault && (c.age == 2#7) && isMultiplyPc c.pc && !isW10Pc c.pc) = false := by
        cases h : (c.busy && permit && !c.fault && (c.age == 2#7) && isMultiplyPc c.pc && !isW10Pc c.pc)
        · rfl
        · exact absurd h hgen
      simp only [hgenF, Bool.false_eq_true, ↓reduceIte] at hkn ⊢
      have hgen' : (issueMul && !isW10Pc c.pc) = false := hgenF
      rw [h1187, hgen'] at hstep0 hstep1
      simp only [Bit4.ofBool, dspNext] at hstep0 hstep1
      rw [hstep0, hstep1]
      exact hdsp01 hkn
  have hdsp2Next : dsp2HwState st1
      (mulStep permit c arg0 mulAIn mulBIn w10CoeffIn w10ActIn m).w10Coeff
      (mulStep permit c arg0 mulAIn mulBIn w10CoeffIn w10ActIn m).w10Act
      (mulStep permit c arg0 mulAIn mulBIn w10CoeffIn w10ActIn m).dsp2Known := by
    dsimp only [dsp2HwState, mulStep]
    intro hkn
    have hstep2 := stepSeqEdge_dsp_getD roms st preW 2 h2lt
    dsimp only at hstep2
    rw [h2wa, h2wb, h2ce, h2rst, h2a, h2b, h8041] at hstep2
    by_cases hw10 : (c.busy && permit && !c.fault && (c.age == 2#7) && isMultiplyPc c.pc && isW10Pc c.pc) = true
    · have hw10' : (issueMul && isW10Pc c.pc) = true := hw10
      have hw10Pc : (c.busy && permit && !c.fault && (c.age == 2#7) && isW10Pc c.pc) = true := by
        revert hw10; bv_decide
      have hwk : w10InKnown = true := hneedW10In hw10Pc
      simp only [hw10, ↓reduceIte]
      rw [h764, hw10'] at hstep2
      simp only [Bit4.ofBool, dspNext] at hstep2
      rw [hstep2]
      rw [getWires_w10Coeff preW w10CoeffIn (hw10C hwk), getWires_w10Act preW w10ActIn (hw10A hwk)]
    · have hw10F : (c.busy && permit && !c.fault && (c.age == 2#7) && isMultiplyPc c.pc && isW10Pc c.pc) = false := by
        cases h : (c.busy && permit && !c.fault && (c.age == 2#7) && isMultiplyPc c.pc && isW10Pc c.pc)
        · rfl
        · exact absurd h hw10
      simp only [hw10F, Bool.false_eq_true, ↓reduceIte] at hkn ⊢
      have hw10' : (issueMul && isW10Pc c.pc) = false := hw10F
      rw [h764, hw10'] at hstep2
      simp only [Bit4.ofBool, dspNext] at hstep2
      rw [hstep2]
      exact hdsp2 hkn
  exact ⟨⟨hacc1, hprod1, hmac1, hdsp01Next, hdsp2Next⟩,
    h1187, h1241, h764, h8041, h766, h5181, h5399, h2530⟩

end Stories260k.Proof.MulUnit
