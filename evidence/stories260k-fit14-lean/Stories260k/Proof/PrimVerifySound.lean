/-
  Pure-Kernel Soundness Proof for the Behavioral Verilog Primitive Verifier (`PrimVerify`).

  Proves INSIDE THE LEAN KERNEL (using ONLY `[propext, Classical.choice, Quot.sound]`,
  zero `sorry`, zero `native_decide`):

    `theorem checkVerilogPrimLib_sound (lib : VerilogPrimLib)`
    `    (h : checkVerilogPrimLib lib = .ok ()) :`
    `    PrimLibSound lib.toPrimSemantics`
-/

import Stories260k.Bit4
import Stories260k.Primitives
import Stories260k.Netlist
import Stories260k.VerilogSem
import Stories260k.PrimVerify
import Stories260k.Proof.GowinSim

namespace Stories260k.Proof.PrimVerifySound

open Stories260k
open Stories260k.Primitives
open Stories260k.Netlist
open Stories260k.VerilogSem
open Stories260k.PrimVerify
open Stories260k.Proof.Monotonicity
open Stories260k.Proof.GowinSim

/-! ## 1. General Checker, Bit-Vector, & Behavioral-Interpreter Lemmas -/

private instance : LawfulBEq Bit4 where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h
  rfl {a} := by cases a <;> rfl

private theorem checkCond_ok {b : Bool} {msg : String} (h : checkCond b msg = .ok ()) :
    b = true := by
  unfold checkCond at h
  cases b <;> simp at h ⊢

private theorem bind_ok_unit {a b : Except String Unit}
    (h : (a >>= fun _ => b) = .ok ()) : a = .ok () ∧ b = .ok () := by
  cases a with
  | error _ => simp [Bind.bind, Except.bind] at h
  | ok u => cases u; exact ⟨rfl, h⟩

private theorem forall_bit4_of_all {p : Bit4 → Bool}
    (h : allBit4List.all p = true) (b : Bit4) : p b = true := by
  unfold allBit4List at h
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private theorem bitsToOptionNatAux_spec' (bits : Array Bit4) (i acc : Nat)
    (hi : i ≤ bits.size) (hacc : ∀ j ≥ i, acc.testBit j = false) (v : Nat)
    (h : Bit4.bitsToOptionNatAux bits i acc = some v) :
    (∀ j (hj : j < bits.size), i ≤ j → bits[j] = Bit4.ofBool (v.testBit j)) ∧
    (∀ j < i, v.testBit j = acc.testBit j) ∧
    (∀ j ≥ bits.size, v.testBit j = false) := by
  unfold Bit4.bitsToOptionNatAux at h
  split at h
  · rename_i hlt
    cases hb : bits[i] with
    | x => simp [hb] at h
    | z => simp [hb] at h
    | zero =>
      simp only [hb] at h
      have ih := bitsToOptionNatAux_spec' bits (i + 1) acc (by omega)
        (fun j hj => hacc j (by omega)) v h
      refine ⟨fun j hj hij => ?_, fun j hj => ih.2.1 j (by omega), ih.2.2⟩
      by_cases heq : j = i
      · subst heq
        have htb := ih.2.1 j (by omega)
        rw [hacc j (Nat.le_refl _)] at htb
        simp [hb, htb, Bit4.ofBool]
      · exact ih.1 j hj (by omega)
    | one =>
      simp only [hb] at h
      have hacc1 : ∀ j ≥ i + 1, (acc ||| (1 <<< i)).testBit j = false := by
        intro j hj
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
        have h1 : (1 : Nat).testBit (j - i) = false := by
          cases hji : j - i with
          | zero => omega
          | succ _ => simp [Nat.testBit_succ]
        simp [hacc j (by omega), h1]
      have ih := bitsToOptionNatAux_spec' bits (i + 1) (acc ||| (1 <<< i)) (by omega) hacc1 v h
      refine ⟨fun j hj hij => ?_, fun j hj => ?_, ih.2.2⟩
      · by_cases heq : j = i
        · subst heq
          have htb := ih.2.1 j (by omega)
          have h10 : (1 : Nat).testBit 0 = true := by decide
          simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.le_refl, decide_true,
                     Nat.sub_self, h10, Bool.true_and, Bool.or_true] at htb
          simp [hb, htb, Bit4.ofBool]
        · exact ih.1 j hj (by omega)
      · have htb := ih.2.1 j (by omega)
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft] at htb
        have hlt2 : ¬(i ≤ j) := by omega
        simpa [hlt2] using htb
  · rename_i hge
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨fun j hj hij => by omega, fun _ _ => rfl, fun j hj => hacc j (by omega)⟩
termination_by bits.size - i

private theorem bitsToOptionNatAux_of_spec' (bits : Array Bit4) (i acc v : Nat)
    (h1 : ∀ j (hj : j < bits.size), i ≤ j → bits[j] = Bit4.ofBool (v.testBit j))
    (h2 : ∀ j < i, v.testBit j = acc.testBit j)
    (h3 : ∀ j ≥ i, acc.testBit j = false)
    (h4 : ∀ j ≥ bits.size, v.testBit j = false) :
    Bit4.bitsToOptionNatAux bits i acc = some v := by
  unfold Bit4.bitsToOptionNatAux
  split
  · rename_i hlt
    have hi := h1 i hlt (Nat.le_refl i)
    cases hv : v.testBit i with
    | false =>
      simp only [hv, Bit4.ofBool] at hi
      simp only [hi]
      exact bitsToOptionNatAux_of_spec' bits (i + 1) acc v
        (fun j hj hij => h1 j hj (by omega))
        (fun j hj => by
          by_cases heq : j = i
          · subst heq; rw [hv, h3 j (Nat.le_refl _)]
          · exact h2 j (by omega))
        (fun j hj => h3 j (by omega))
        h4
    | true =>
      simp only [hv, Bit4.ofBool] at hi
      simp only [hi]
      exact bitsToOptionNatAux_of_spec' bits (i + 1) (acc ||| (1 <<< i)) v
        (fun j hj hij => h1 j hj (by omega))
        (fun j hj => by
          simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
          by_cases heq : j = i
          · subst heq; simp [hv]
          · have hlt2 : ¬(i ≤ j) := by omega
            simp [hlt2, h2 j (by omega)])
        (fun j hij => by
          simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
          have h1' : (1 : Nat).testBit (j - i) = false := by
            cases hji : j - i with
            | zero => omega
            | succ _ => simp [Nat.testBit_succ]
          simp [h3 j (by omega), h1'])
        h4
  · rename_i hge
    congr 1
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hlt : j < i
    · exact (h2 j hlt).symm
    · exact (h3 j (by omega)).trans (h4 j (by omega)).symm
termination_by bits.size - i

private theorem bitsToOptionNat_of_spec {bits : Array Bit4} {v : Nat}
    (h1 : ∀ j (hj : j < bits.size), bits[j] = Bit4.ofBool (v.testBit j))
    (h2 : ∀ j ≥ bits.size, v.testBit j = false) :
    Bit4.bitsToOptionNat bits = some v :=
  bitsToOptionNatAux_of_spec' bits 0 0 v
    (fun j hj _ => h1 j hj) (fun _ h => by omega) (fun _ _ => by simp) h2

private theorem bitsToOptionNat_lt {bits : Array Bit4} {v : Nat}
    (h : Bit4.bitsToOptionNat bits = some v) : v < 2 ^ bits.size := by
  have hsp := bitsToOptionNatAux_spec' bits 0 0 (Nat.zero_le _) (fun _ _ => by simp) v h
  have hmod : v % 2 ^ bits.size = v := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases hj : j < bits.size
    · simp [hj]
    · simp [hj, hsp.2.2 j (by omega)]
  rw [← hmod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem bitsToOptionNat_natToBits (w n : Nat) (hn : n < 2 ^ w) :
    Bit4.bitsToOptionNat (Bit4.natToBits w n) = some n := by
  apply bitsToOptionNat_of_spec
  · intro j hj
    simp only [Bit4.natToBits, Array.getElem_ofFn, Nat.testBit]
  · intro j hj
    simp only [Bit4.natToBits, Array.size_ofFn] at hj
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hj))

private theorem bitsToOptionNat_none_iff {bits : Array Bit4} :
    Bit4.bitsToOptionNat bits = none ↔ ∃ i, ∃ hi : i < bits.size, bits[i] = .x ∨ bits[i] = .z := by
  constructor
  · intro hnone
    apply Classical.byContradiction
    intro hno
    have hbin : ∀ i (hi : i < bits.size), bits[i] = .zero ∨ bits[i] = .one := by
      intro i hi
      cases hb : bits[i] with
      | zero => exact Or.inl rfl
      | one => exact Or.inr rfl
      | x => exact False.elim (hno ⟨i, hi, Or.inl hb⟩)
      | z => exact False.elim (hno ⟨i, hi, Or.inr hb⟩)
    have hsome : ∀ (k : Nat) (acc : Nat), k ≤ bits.size →
        ∃ v, Bit4.bitsToOptionNatAux bits k acc = some v := by
      intro k
      induction hr : bits.size - k generalizing k with
      | zero =>
        intro acc hk
        unfold Bit4.bitsToOptionNatAux
        have hge : ¬(k < bits.size) := by omega
        simp [hge]
      | succ rem ih =>
        intro acc hk
        unfold Bit4.bitsToOptionNatAux
        have hlt : k < bits.size := by omega
        simp only [hlt, ↓reduceDIte]
        rcases hbin k hlt with hb | hb <;> simp only [hb]
        · exact ih (k + 1) (by omega) acc (by omega)
        · exact ih (k + 1) (by omega) (acc ||| (1 <<< k)) (by omega)
    rcases hsome 0 0 (Nat.zero_le _) with ⟨v, hv⟩
    unfold Bit4.bitsToOptionNat at hnone
    rw [hnone] at hv; cases hv
  · rintro ⟨i, hi, hxz⟩
    cases h : Bit4.bitsToOptionNat bits with
    | none => rfl
    | some v =>
      have hsp := bitsToOptionNatAux_spec' bits 0 0 (Nat.zero_le _) (fun _ _ => by simp) v h
      have hbi := hsp.1 i hi (Nat.zero_le _)
      rcases hxz with hx | hz
      · rw [hx] at hbi; cases htb : v.testBit i <;> rw [htb] at hbi <;> simp [Bit4.ofBool] at hbi
      · rw [hz] at hbi; cases htb : v.testBit i <;> rw [htb] at hbi <;> simp [Bit4.ofBool] at hbi

private theorem vConcat_pair (a b : VVal) : vConcat [a, b] = b ++ a := by
  simp [vConcat]

private theorem vResize_of_size {v : VVal} {w : Nat} (h : v.size = w) : vResize w v = v := by
  apply Array.ext
  · simp [vResize, h]
  · intro i h1 h2
    simp [vResize, Array.getD, h2]

private theorem vSlice_full {v : VVal} {n : Nat} (h : v.size = n + 1) : vSlice v n 0 = v := by
  apply Array.ext
  · simp [vSlice, h]
  · intro i h1 h2
    simp [vSlice, Array.getD, h2]

private theorem vSlice_vResize_prefix {v : VVal} {w n : Nat} (hv : v.size = n + 1) (hw : n + 1 ≤ w) :
    vSlice (vResize w v) n 0 = v := by
  apply Array.ext
  · simp [vSlice, hv]
  · intro i h1 h2
    have hiw : i < w := by omega
    simp [vSlice, vResize, Array.getD, hiw, h2]

private theorem vSlice_vWriteSlice_prefix {cur rhs : VVal} {n : Nat}
    (hcur : n + 1 ≤ cur.size) (hrhs : rhs.size = n + 1) :
    vSlice (vWriteSlice cur rhs n 0) n 0 = rhs := by
  apply Array.ext
  · simp [vSlice, hrhs]
  · intro i h1 h2
    have hic : i < cur.size := by omega
    have hle : i ≤ n := by omega
    simp [vSlice, vWriteSlice, Array.getD, hic, hle, h2]

private theorem vWriteSlice_full {cur rhs : VVal} {n : Nat}
    (hcur : cur.size = n + 1) (hrhs : rhs.size = n + 1) :
    vWriteSlice cur rhs n 0 = rhs := by
  apply Array.ext
  · simp [vWriteSlice, hcur, hrhs]
  · intro i h1 h2
    have hle : i ≤ n := by omega
    simp [vWriteSlice, hle, Array.getD, h2]

private theorem bitsToOptionNat_vResize_ge {v : VVal} {w : Nat} (hle : v.size ≤ w) :
    Bit4.bitsToOptionNat (vResize w v) = Bit4.bitsToOptionNat v := by
  cases hv : Bit4.bitsToOptionNat v with
  | none =>
    rw [bitsToOptionNat_none_iff] at hv ⊢
    rcases hv with ⟨i, hi, hxz⟩
    refine ⟨i, by simp [vResize]; omega, ?_⟩
    simpa [vResize, Array.getD, hi] using hxz
  | some val =>
    have hsp := bitsToOptionNatAux_spec' v 0 0 (Nat.zero_le _) (fun _ _ => by simp) val hv
    apply bitsToOptionNat_of_spec
    · intro j hj
      simp only [vResize, Array.size_ofFn] at hj
      simp only [vResize, Array.getElem_ofFn]
      by_cases hjv : j < v.size
      · simp only [Array.getD, hjv, ↓reduceDIte]; exact hsp.1 j hjv (Nat.zero_le _)
      · simp only [Array.getD, hjv, ↓reduceDIte]
        rw [hsp.2.2 j (by omega)]; rfl
    · intro j hj
      simp only [vResize, Array.size_ofFn] at hj
      exact hsp.2.2 j (by omega)

private theorem bitsToOptionNat_aligned_concat (ad : Array Bit4) (had : ad.size = 14)
    (shift : Nat) (hs1 : 1 ≤ shift) (hs13 : shift ≤ 13) :
    Bit4.bitsToOptionNat (vConcat [vSlice ad 13 shift, Bit4.natToBits shift 0]) =
      (Bit4.bitsToOptionNat (ad.extract shift 14)).map (· <<< shift) := by
  rw [vConcat_pair]
  have hsz : (Bit4.natToBits shift 0 ++ vSlice ad 13 shift).size = 14 := by
    simp [vSlice, Bit4.natToBits]; omega
  have hget : ∀ j (hj : j < (Bit4.natToBits shift 0 ++ vSlice ad 13 shift).size),
      (Bit4.natToBits shift 0 ++ vSlice ad 13 shift)[j] =
        if j < shift then .zero else ad.getD j .x := by
    intro j hj
    rw [Array.getElem_append]
    split
    · rename_i hlt
      simp only [Bit4.natToBits, Array.size_ofFn] at hlt
      simp [Bit4.natToBits, hlt, Bit4.ofBool]
    · rename_i hge
      simp only [Bit4.natToBits, Array.size_ofFn] at hge
      have hnot : ¬(j < shift) := hge
      simp only [hnot, ↓reduceIte, vSlice, Array.getElem_ofFn, Bit4.natToBits, Array.size_ofFn]
      congr 1; omega
  cases hex : Bit4.bitsToOptionNat (ad.extract shift 14) with
  | none =>
    simp only [Option.map_none]
    rw [bitsToOptionNat_none_iff] at hex ⊢
    rcases hex with ⟨i, hi, hxz⟩
    rw [Array.size_extract] at hi
    rw [Array.getElem_extract] at hxz
    refine ⟨shift + i, by omega, ?_⟩
    rw [hget (shift + i) (by omega)]
    have hnot : ¬(shift + i < shift) := by omega
    have hlt : shift + i < ad.size := by omega
    simpa [hnot, Array.getD, hlt] using hxz
  | some hiVal =>
    simp only [Option.map_some]
    have hsp := bitsToOptionNatAux_spec' (ad.extract shift 14) 0 0 (Nat.zero_le _) (fun _ _ => by simp) hiVal hex
    apply bitsToOptionNat_of_spec
    · intro j hj
      rw [hget j hj, Nat.testBit_shiftLeft]
      by_cases hlt : j < shift
      · have hge : ¬(shift ≤ j) := by omega
        simp [hlt, hge, Bit4.ofBool]
      · have hge : shift ≤ j := by omega
        have hjad : j < ad.size := by omega
        have hji : j - shift < (ad.extract shift 14).size := by rw [Array.size_extract]; omega
        have hbit := hsp.1 (j - shift) hji (Nat.zero_le _)
        rw [Array.getElem_extract] at hbit
        have hidx : ad[shift + (j - shift)]'(by omega) = ad[j]'hjad := by congr 1; omega
        rw [hidx] at hbit
        simp [hlt, hge, Array.getD, hjad, hbit]
    · intro j hj
      rw [Nat.testBit_shiftLeft]
      by_cases hge : shift ≤ j
      · simp only [hge, decide_true, Bool.true_and]
        exact hsp.2.2 (j - shift) (by rw [Array.size_extract]; omega)
      · simp [hge]

private theorem evalVExpr_add_nat32_ok (env : VEnv) (addrNm : String) (k : Nat)
    (hsz : (vEnvGet env addrNm).size ≤ 32) (hk : k < 2 ^ 32) :
    Bit4.bitsToOptionNat (evalVExpr env (.binOp .add (.var addrNm) (.lit (Bit4.natToBits 32 k)))) =
      (Bit4.bitsToOptionNat (vEnvGet env addrNm)).map (fun base => (base + k) % 2 ^ 32) := by
  simp only [evalVExpr, vAdd]
  have hmax : max (vEnvGet env addrNm).size (Bit4.natToBits 32 k).size = 32 := by
    simp [Bit4.natToBits]; omega
  rw [hmax, bitsToOptionNat_vResize_ge hsz, vResize_of_size (by simp [Bit4.natToBits]),
      bitsToOptionNat_natToBits 32 k hk]
  cases Bit4.bitsToOptionNat (vEnvGet env addrNm) with
  | none =>
    simp only [Option.map_none]
    rw [bitsToOptionNat_none_iff]
    exact ⟨0, by simp [Bit4.allX], Or.inl (by simp [Bit4.allX])⟩
  | some base =>
    simp only [Option.map_some]
    exact bitsToOptionNat_natToBits 32 ((base + k) % 2 ^ 32) (Nat.mod_lt _ (Nat.two_pow_pos 32))

/-! ## 2. General Inductive Lemmas for Wide Memory Reads/Writes, `case`, `if-else`, & Disjointness -/

private theorem evalVExpr_mkMemReadConcat (env : VEnv) (memNm addrNm : String)
    (hsz : (vEnvGet env addrNm).size ≤ 20) (off n : Nat) (hn : off + n < 2 ^ 20) :
    evalVExpr env (.concat (mkMemReadConcat memNm addrNm off n)) =
      match Bit4.bitsToOptionNat (vEnvGet env addrNm) with
      | some base => Array.ofFn (n := n) fun k => (vEnvGet env memNm).getD (base + off + k.val) .x
      | none => Bit4.allX n := by
  induction n with
  | zero =>
    cases Bit4.bitsToOptionNat (vEnvGet env addrNm) <;>
      simp [evalVExpr, evalVExprList, mkMemReadConcat, vConcat, Bit4.allX]
  | succ k ih =>
    have ih' := ih (by omega)
    have hstep : evalVExpr env (.concat (mkMemReadConcat memNm addrNm off (k + 1))) =
        evalVExpr env (.concat (mkMemReadConcat memNm addrNm off k)) ++
        evalVExpr env (.bitSel (.var memNm)
          (if off + k == 0 then .var addrNm else .binOp .add (.var addrNm) (.lit (Bit4.natToBits 32 (off + k))))) := by
      simp [evalVExpr, evalVExprList, mkMemReadConcat, vConcat, List.foldl_append]
    rw [hstep, ih']
    have hbit : evalVExpr env (.bitSel (.var memNm)
        (if off + k == 0 then .var addrNm else .binOp .add (.var addrNm) (.lit (Bit4.natToBits 32 (off + k))))) =
        match Bit4.bitsToOptionNat (vEnvGet env addrNm) with
        | some base => #[(vEnvGet env memNm).getD (base + off + k) .x]
        | none => #[.x] := by
      by_cases h0 : off + k == 0
      · have h0' : off + k = 0 := beq_iff_eq.mp h0
        simp only [h0, ↓reduceIte, evalVExpr, vDynBitSelect]
        cases Bit4.bitsToOptionNat (vEnvGet env addrNm) with
        | none => rfl
        | some base => simp [show base + off + k = base by omega]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        have hk32 : off + k < 2 ^ 32 := by
          have : 2 ^ 20 < 2 ^ 32 := by decide
          omega
        change vDynBitSelect (vEnvGet env memNm) (evalVExpr env (.binOp .add (.var addrNm) (.lit (Bit4.natToBits 32 (off + k))))) = _
        unfold vDynBitSelect
        rw [evalVExpr_add_nat32_ok env addrNm (off + k) (by omega) hk32]
        cases had : Bit4.bitsToOptionNat (vEnvGet env addrNm) with
        | none => rfl
        | some base =>
          have hblt : base < 2 ^ 20 := Nat.lt_of_lt_of_le (bitsToOptionNat_lt had)
            (Nat.pow_le_pow_right (by omega) hsz)
          have h20 : 2 ^ 20 = 1048576 := by decide
          have h32 : 2 ^ 32 = 4294967296 := by decide
          have hmod : (base + (off + k)) % 2 ^ 32 = base + off + k := by
            rw [Nat.mod_eq_of_lt (by rw [h20] at hblt hn; rw [h32]; omega)]; omega
          simp [hmod]
    rw [hbit]
    cases Bit4.bitsToOptionNat (vEnvGet env addrNm) with
    | none =>
      apply Array.ext
      · simp [Bit4.allX]
      · intro i h1 h2
        rw [Array.getElem_append]
        split <;> simp [Bit4.allX]
    | some base =>
      apply Array.ext
      · simp
      · intro i h1 h2
        rw [Array.getElem_append]
        split
        · rename_i hlt
          simp only [Array.size_ofFn] at hlt
          simp
        · rename_i hge
          simp only [Array.size_ofFn] at hge
          have heq : i = k := by simp at h2; omega
          subst heq
          simp

private theorem sdpbWriteRangeAux_succ_right (mem : Array Bit4) (base : Nat) (di : Array Bit4)
    (diOff k n : Nat) :
    sdpbWriteRangeAux mem base di diOff k (n + 1) =
      let m1 := sdpbWriteRangeAux mem base di diOff k n
      if base + (k + n) < m1.size then m1.set! (base + (k + n)) (di.getD (diOff + (k + n)) .x) else m1 := by
  induction n generalizing mem k with
  | zero => simp [sdpbWriteRangeAux]
  | succ n ih =>
    unfold sdpbWriteRangeAux
    dsimp only
    rw [ih _ (k + 1)]
    have h1 : k + 1 + n = k + (n + 1) := by omega
    rw [h1]

private theorem option_orElse_some {α : Type} (x : α) (y : Option α) :
    (some x <|> y) = some x := rfl

private theorem writeVLhs_mkMemWriteConcat_gen (baseEnv curMap : VEnv) (memNm addrNm : String)
    (hsz : (vEnvGet baseEnv addrNm).size ≤ 20) (off n : Nat) (hn : off + n < 2 ^ 20)
    (rhsVal : VVal) (hrhs : n ≤ rhsVal.size)
    (hmem : ∃ m0, (vEnvGet? curMap memNm <|> vEnvGet? baseEnv memNm) = some m0) :
    let cur0 := (vEnvGet? curMap memNm <|> vEnvGet? baseEnv memNm).getD #[]
    let res := writeVLhsListMsb baseEnv curMap rhsVal (mkMemWriteConcat memNm addrNm off n)
    res.2 = n ∧
    (vEnvGet? res.1 memNm <|> vEnvGet? baseEnv memNm) =
      some (match Bit4.bitsToOptionNat (vEnvGet baseEnv addrNm) with
            | some base => sdpbWriteRange cur0 (base + off) rhsVal 0 n
            | none => cur0) ∧
    (∀ v, v ≠ memNm → vEnvGet? res.1 v = vEnvGet? curMap v) := by
  induction n with
  | zero =>
    rcases hmem with ⟨m0, hm0⟩
    simp only [mkMemWriteConcat, writeVLhsListMsb, hm0, Option.getD_some]
    refine ⟨trivial, ?_, fun _ _ => trivial⟩
    cases Bit4.bitsToOptionNat (vEnvGet baseEnv addrNm) <;> simp [sdpbWriteRange, sdpbWriteRangeAux]
  | succ k ih =>
    rcases ih (by omega) (by omega) with ⟨hoff, hmem1, hother⟩
    simp only [mkMemWriteConcat, writeVLhsListMsb]
    rw [hoff]
    simp only [vLhsWidth, writeVLhs]
    refine ⟨trivial, ?_, ?_⟩
    · rw [hmem1]
      simp only [Option.getD_some, vEnvSet, vEnvGet?_cons_self, option_orElse_some, Option.some.injEq]
      have hsliceBit : (Array.ofFn (n := 1) fun i => rhsVal.getD (k + i.val) .zero).getD 0 .x =
          rhsVal.getD k .x := by
        have hklt : k < rhsVal.size := by omega
        simp [Array.getD, hklt]
      rw [hsliceBit]
      unfold vWriteBit
      by_cases h0 : off + k == 0
      · have h0' : off + k = 0 := beq_iff_eq.mp h0
        have hoff0 : off = 0 ∧ k = 0 := by omega
        rcases hoff0 with ⟨rfl, rfl⟩
        simp only [h0, ↓reduceIte, evalVExpr]
        cases Bit4.bitsToOptionNat (vEnvGet baseEnv addrNm) with
        | none => rfl
        | some base => simp [sdpbWriteRange, sdpbWriteRangeAux]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        have hk32 : off + k < 2 ^ 32 := by
          have : 2 ^ 20 < 2 ^ 32 := by decide
          omega
        rw [evalVExpr_add_nat32_ok baseEnv addrNm (off + k) (by omega) hk32]
        cases had : Bit4.bitsToOptionNat (vEnvGet baseEnv addrNm) with
        | none => rfl
        | some base =>
          have hblt : base < 2 ^ 20 := Nat.lt_of_lt_of_le (bitsToOptionNat_lt had)
            (Nat.pow_le_pow_right (by omega) hsz)
          have h20 : 2 ^ 20 = 1048576 := by decide
          have h32 : 2 ^ 32 = 4294967296 := by decide
          have hmod : (base + (off + k)) % 2 ^ 32 = base + off + k := by
            rw [Nat.mod_eq_of_lt (by rw [h20] at hblt hn; rw [h32]; omega)]; omega
          simp only [Option.map_some, hmod, sdpbWriteRange]
          rw [sdpbWriteRangeAux_succ_right]
          simp only [Nat.zero_add]
          rfl
    · intro v hne
      have hbeq : (v == memNm) = false := beq_false_of_ne hne
      simp only [vEnvSet, vEnvGet?_cons_ne hbeq]
      exact hother v hne

private theorem checkCaseArmsAux_findBody (env : VEnv) (targetVar : String) (req : List (Nat × Nat))
    (seen : List Nat) (arms : List (VExpr × VStmt)) (defBr : VStmt)
    (hcheck : checkCaseArmsAux targetVar req seen arms = true)
    (k v : Nat) (hk32 : k < 2 ^ 32) (hkv : req.find? (fun p => p.1 == k) = some (k, v))
    (hnotseen : seen.contains k = false) :
    isConstAssignTo targetVar v (findCaseBody env (Bit4.natToBits 32 k) arms defBr) = true := by
  induction arms generalizing seen with
  | nil =>
    simp only [checkCaseArmsAux, List.all_eq_true] at hcheck
    have hmem : (k, v) ∈ req := List.mem_of_find?_eq_some hkv
    have hseen := hcheck (k, v) hmem
    rw [hseen] at hnotseen; exact Bool.noConfusion hnotseen
  | cons arm rest ih =>
    rcases arm with ⟨pat, body⟩
    unfold checkCaseArmsAux at hcheck
    cases pat with
    | lit kv =>
      dsimp only at hcheck
      cases hkv' : Bit4.bitsToOptionNat kv with
      | none => simp [hkv'] at hcheck
      | some kp =>
        simp only [hkv'] at hcheck
        by_cases hbad : (kv.size != 32 || seen.contains kp) = true
        · simp only [hbad, ↓reduceIte] at hcheck; exact Bool.noConfusion hcheck
        · have hbadF : (kv.size != 32 || seen.contains kp) = false := by
            cases h : (kv.size != 32 || seen.contains kp) <;> simp_all
          simp only [hbadF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
          have hkvsz : kv.size = 32 := by
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hbadF; exact hbadF.1
          have hkv_eq : kv = Bit4.natToBits 32 kp := by
            have hsp := bitsToOptionNatAux_spec' kv 0 0 (Nat.zero_le _) (fun _ _ => by simp) kp hkv'
            apply Array.ext
            · simp [hkvsz, Bit4.natToBits]
            · intro j h1 h2
              simp only [Bit4.natToBits, Array.getElem_ofFn, Nat.testBit]
              exact hsp.1 j h1 (Nat.zero_le _)
          unfold findCaseBody
          have hsz32 : (Bit4.natToBits 32 k).size = 32 := by simp [Bit4.natToBits]
          have hsz32p : (Bit4.natToBits 32 kp).size = 32 := by simp [Bit4.natToBits]
          have hceq : vCaseEq (Bit4.natToBits 32 k) (evalVExpr env (.lit kv)) =
              #[Bit4.ofBool (Bit4.natToBits 32 k == Bit4.natToBits 32 kp)] := by
            simp only [evalVExpr, hkv_eq, vCaseEq, hsz32, hsz32p, Nat.max_self,
                       vResize_of_size hsz32, vResize_of_size hsz32p]
          rw [hceq]
          by_cases heq : k = kp
          · subst heq
            simp only [beq_self_eq_true, Bit4.ofBool, ↓reduceIte]
            have hbody := hcheck.1
            rw [hkv] at hbody
            exact hbody
          · have hneq : (Bit4.natToBits 32 k == Bit4.natToBits 32 kp) = false := by
              apply beq_false_of_ne
              intro hEq
              have hklt2 : kp < 2 ^ 32 := by simpa [hkvsz] using bitsToOptionNat_lt hkv'
              have h1 := bitsToOptionNat_natToBits 32 k hk32
              have h2 := bitsToOptionNat_natToBits 32 kp hklt2
              rw [hEq] at h1
              exact heq (Option.some.inj (h1.symm.trans h2))
            simp only [hneq, Bit4.ofBool, show (#[Bit4.zero] == #[Bit4.one]) = false by decide,
                       Bool.false_eq_true, ↓reduceIte]
            exact ih (kp :: seen) hcheck.2 (by simp only [List.contains_cons, beq_false_of_ne heq, Bool.false_or, hnotseen])
    | _ => simp at hcheck

private theorem evalVStmt_of_isConstAssignTo (env : VEnv) (targetVar : String) (v : Nat) (body : VStmt)
    (hbody : isConstAssignTo targetVar v body = true)
    (htarg : ∃ cur, vEnvGet? env targetVar = some cur ∧ cur.size = 32) :
    evalVStmt env [] body = (vEnvSet env targetVar (Bit4.natToBits 32 v), []) := by
  rcases htarg with ⟨cur, hcur, hcursz⟩
  have hszv : (Bit4.natToBits 32 v).size = 32 := by simp [Bit4.natToBits]
  cases body with
  | blockAssign lhs rhs =>
    cases lhs with
    | var vn =>
      cases rhs with
      | lit lv =>
        simp only [isConstAssignTo, Bool.and_eq_true, beq_iff_eq] at hbody
        rcases hbody with ⟨rfl, rfl⟩
        simp only [evalVStmt, evalVExpr, writeVLhs, hcur, option_orElse_some, hcursz,
                   vResize_of_size hszv, vEnvSet]
      | _ => simp [isConstAssignTo] at hbody
    | _ => simp [isConstAssignTo] at hbody
  | seq ss =>
    cases ss with
    | cons s0 rest0 =>
      cases rest0 with
      | nil =>
        cases s0 with
        | blockAssign lhs rhs =>
          cases lhs with
          | var vn =>
            cases rhs with
            | lit lv =>
              simp only [isConstAssignTo, Bool.and_eq_true, beq_iff_eq] at hbody
              rcases hbody with ⟨rfl, rfl⟩
              simp only [evalVStmt, evalVStmtSeq, evalVExpr, writeVLhs, hcur, option_orElse_some,
                         hcursz, vResize_of_size hszv, vEnvSet]
            | _ => simp [isConstAssignTo] at hbody
          | _ => simp [isConstAssignTo] at hbody
        | _ => simp [isConstAssignTo] at hbody
      | cons _ _ => simp [isConstAssignTo] at hbody
    | nil => simp [isConstAssignTo] at hbody
  | _ => simp [isConstAssignTo] at hbody

private theorem checkWidthIfChainAux_eval (env nb : VEnv) (varNm : String)
    (req : List (Nat × VStmt)) (found : List Nat) (s : VStmt)
    (hcheck : checkWidthIfChainAux varNm req found s = true)
    (k : Nat) (expBody : VStmt) (hk32 : k < 2 ^ 32)
    (hvar : vEnvGet env varNm = Bit4.natToBits 32 k)
    (hreq : req.find? (fun p => p.1 == k) = some (k, expBody))
    (hnotfound : found.contains k = false) :
    evalVStmt env nb s = evalVStmt env nb expBody := by
  match s with
  | .noop =>
    simp only [checkWidthIfChainAux, List.all_eq_true] at hcheck
    have hmem : (k, expBody) ∈ req := List.mem_of_find?_eq_some hreq
    have hf := hcheck (k, expBody) hmem
    rw [hf] at hnotfound; exact Bool.noConfusion hnotfound
  | .ifElse (.binOp .logEq (.var vn) (.lit kv)) thenBr elseBr =>
    unfold checkWidthIfChainAux at hcheck
    by_cases hbad : (vn != varNm || kv.size != 32) = true
    · simp [hbad] at hcheck
    · have hbadF : (vn != varNm || kv.size != 32) = false := by
        cases h : (vn != varNm || kv.size != 32) <;> simp_all
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hcheck
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hbadF
      rcases hbadF with ⟨rfl, hkvsz⟩
      cases hkv' : Bit4.bitsToOptionNat kv with
      | none => simp [hkv'] at hcheck
      | some kp =>
        simp only [hkv'] at hcheck
        by_cases hdup : found.contains kp = true
        · simp only [hdup, ↓reduceIte] at hcheck; exact Bool.noConfusion hcheck
        · have hdupF : found.contains kp = false := by
            cases h : found.contains kp <;> simp_all
          simp only [hdupF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
          have hsz32 : (Bit4.natToBits 32 k).size = 32 := by simp [Bit4.natToBits]
          have hcond : evalVExpr env (.binOp .logEq (.var vn) (.lit kv)) = #[Bit4.ofBool (k == kp)] := by
            simp only [evalVExpr, vLogEq, hvar, hsz32, hkvsz, Nat.max_self,
                       vResize_of_size hsz32, vResize_of_size hkvsz,
                       bitsToOptionNat_natToBits 32 k hk32, hkv']
          rw [evalVStmt]
          rw [hcond]
          by_cases heq : k = kp
          · subst heq
            have hvt1 : verilogIsTrue #[Bit4.one] = true := by simp [verilogIsTrue]
            simp only [beq_self_eq_true, Bit4.ofBool, hvt1, ↓reduceIte]
            have hbr := hcheck.1
            rw [hreq] at hbr
            rw [beq_iff_eq.mp hbr]
          · have hvt0 : verilogIsTrue #[Bit4.zero] = false := by simp [verilogIsTrue]
            simp only [beq_false_of_ne heq, Bit4.ofBool, hvt0, Bool.false_eq_true, ↓reduceIte]
            exact checkWidthIfChainAux_eval env nb vn req (kp :: found) elseBr hcheck.2 k expBody hk32
              hvar hreq (by simp only [List.contains_cons, beq_false_of_ne heq, Bool.false_or, hnotfound])
  | .ifElse (.binOp .logEq (.var _) (.strLit _)) _ _
  | .ifElse (.binOp .logEq (.var _) (.var _)) _ _
  | .ifElse (.binOp .logEq (.var _) (.bitSel _ _)) _ _
  | .ifElse (.binOp .logEq (.var _) (.partSel _ _ _)) _ _
  | .ifElse (.binOp .logEq (.var _) (.dynPartSel _ _ _)) _ _
  | .ifElse (.binOp .logEq (.var _) (.concat _)) _ _
  | .ifElse (.binOp .logEq (.var _) (.repl _ _)) _ _
  | .ifElse (.binOp .logEq (.var _) (.unOp _ _)) _ _
  | .ifElse (.binOp .logEq (.var _) (.binOp _ _ _)) _ _
  | .ifElse (.binOp .logEq (.var _) (.ite _ _ _)) _ _ => simp [checkWidthIfChainAux] at hcheck
  | .ifElse (.binOp .logEq (.lit _) _) _ _
  | .ifElse (.binOp .logEq (.strLit _) _) _ _
  | .ifElse (.binOp .logEq (.bitSel _ _) _) _ _
  | .ifElse (.binOp .logEq (.partSel _ _ _) _) _ _
  | .ifElse (.binOp .logEq (.dynPartSel _ _ _) _) _ _
  | .ifElse (.binOp .logEq (.concat _) _) _ _
  | .ifElse (.binOp .logEq (.repl _ _) _) _ _
  | .ifElse (.binOp .logEq (.unOp _ _) _) _ _
  | .ifElse (.binOp .logEq (.binOp _ _ _) _) _ _
  | .ifElse (.binOp .logEq (.ite _ _ _) _) _ _ => simp [checkWidthIfChainAux] at hcheck
  | .ifElse (.binOp .bitAnd _ _) _ _
  | .ifElse (.binOp .bitOr _ _) _ _
  | .ifElse (.binOp .bitXor _ _) _ _
  | .ifElse (.binOp .logAnd _ _) _ _
  | .ifElse (.binOp .logOr _ _) _ _
  | .ifElse (.binOp .logNeq _ _) _ _
  | .ifElse (.binOp .caseEq _ _) _ _
  | .ifElse (.binOp .caseNeq _ _) _ _
  | .ifElse (.binOp .add _ _) _ _
  | .ifElse (.binOp .sub _ _) _ _
  | .ifElse (.binOp .mul _ _) _ _ => simp [checkWidthIfChainAux] at hcheck
  | .ifElse (.lit _) _ _
  | .ifElse (.strLit _) _ _
  | .ifElse (.var _) _ _
  | .ifElse (.bitSel _ _) _ _
  | .ifElse (.partSel _ _ _) _ _
  | .ifElse (.dynPartSel _ _ _) _ _
  | .ifElse (.concat _) _ _
  | .ifElse (.repl _ _) _ _
  | .ifElse (.unOp _ _) _ _
  | .ifElse (.ite _ _ _) _ _ => simp [checkWidthIfChainAux] at hcheck
  | .seq _ | .blockAssign _ _ | .nonblockAssign _ _ | .caseStmt _ _ _ =>
    simp [checkWidthIfChainAux] at hcheck
termination_by sizeOf s

private theorem writeVLhs_disjoint (baseEnv curMap : VEnv) (lhs : VLhs) (rhsVal : VVal)
    (k : String) (hdisj : (vLhsVars lhs).contains k = false) :
    vEnvGet? (writeVLhs baseEnv curMap lhs rhsVal) k = vEnvGet? curMap k := by
  match lhs with
  | .var nm =>
    simp only [vLhsVars, List.contains_cons, List.contains_nil, Bool.or_false] at hdisj
    unfold writeVLhs
    cases (vEnvGet? curMap nm <|> vEnvGet? baseEnv nm) <;>
      simp [vEnvSet, vEnvGet?_cons_ne hdisj]
  | .bitSel nm idxE =>
    simp only [vLhsVars, List.contains_cons, List.contains_nil, Bool.or_false] at hdisj
    simp [writeVLhs, vEnvSet, vEnvGet?_cons_ne hdisj]
  | .partSel nm hi lo =>
    simp only [vLhsVars, List.contains_cons, List.contains_nil, Bool.or_false] at hdisj
    simp [writeVLhs, vEnvSet, vEnvGet?_cons_ne hdisj]
  | .dynPartSel nm hiE loE =>
    simp only [vLhsVars, List.contains_cons, List.contains_nil, Bool.or_false] at hdisj
    unfold writeVLhs
    cases Bit4.bitsToOptionNat (evalVExpr baseEnv hiE) <;>
      cases Bit4.bitsToOptionNat (evalVExpr baseEnv loE) <;>
      simp [vEnvSet, vEnvGet?_cons_ne hdisj]
  | .concat items =>
    simp only [writeVLhs]
    exact writeVLhsListMsb_disjoint baseEnv curMap rhsVal items k (by simpa [vLhsVars] using hdisj)
termination_by sizeOf lhs
where
  writeVLhsListMsb_disjoint (baseEnv curMap : VEnv) (rhsVal : VVal) (ls : List VLhs)
      (k : String) (hd : (vLhsVarsList ls).contains k = false) :
      vEnvGet? (writeVLhsListMsb baseEnv curMap rhsVal ls).1 k = vEnvGet? curMap k := by
    match ls with
    | [] => rfl
    | it :: rest =>
      simp only [vLhsVarsList, List.contains_append, Bool.or_eq_false_iff] at hd
      simp only [writeVLhsListMsb]
      rw [writeVLhs_disjoint baseEnv _ it _ k hd.1]
      exact writeVLhsListMsb_disjoint baseEnv curMap rhsVal rest k hd.2
  termination_by sizeOf ls

private theorem evalVStmt_disjoint (env nb : VEnv) (s : VStmt) (k : String)
    (hdisj : (vStmtAssignedVars s).contains k = false) :
    vEnvGet? (evalVStmt env nb s).1 k = vEnvGet? env k ∧
    vEnvGet? (evalVStmt env nb s).2 k = vEnvGet? nb k := by
  match s with
  | .noop => simp [evalVStmt]
  | .blockAssign lhs rhs =>
    simp only [evalVStmt]
    exact ⟨writeVLhs_disjoint env env lhs _ k (by simpa [vStmtAssignedVars] using hdisj), trivial⟩
  | .nonblockAssign lhs rhs =>
    simp only [evalVStmt]
    exact ⟨trivial, writeVLhs_disjoint env nb lhs _ k (by simpa [vStmtAssignedVars] using hdisj)⟩
  | .ifElse cond t f =>
    simp only [vStmtAssignedVars, List.contains_append, Bool.or_eq_false_iff] at hdisj
    rw [evalVStmt]
    split
    · exact evalVStmt_disjoint env nb t k hdisj.1
    · exact evalVStmt_disjoint env nb f k hdisj.2
  | .seq stmts =>
    simpa [evalVStmt] using evalVStmtSeq_disjoint env nb stmts k (by simpa [vStmtAssignedVars] using hdisj)
  | .caseStmt scrut arms defBr =>
    simp only [vStmtAssignedVars, List.contains_append, Bool.or_eq_false_iff] at hdisj
    have hfb : (vStmtAssignedVars (findCaseBody env (evalVExpr env scrut) arms defBr)).contains k = false :=
      findCaseBody_disjoint env (evalVExpr env scrut) arms defBr k hdisj.1 hdisj.2
    have hszF : sizeOf (findCaseBody env (evalVExpr env scrut) arms defBr) <
        sizeOf (VStmt.caseStmt scrut arms defBr) := by
      have := sizeOf_findCaseBody env (evalVExpr env scrut) arms defBr
      simp only [VStmt.caseStmt.sizeOf_spec]; omega
    simpa [evalVStmt] using evalVStmt_disjoint env nb (findCaseBody env (evalVExpr env scrut) arms defBr) k hfb
termination_by sizeOf s
decreasing_by
  all_goals simp_wf
  all_goals try (have := sizeOf_findCaseBody env (evalVExpr env scrut) arms defBr; omega)
  all_goals omega
where
  findCaseBody_disjoint (e : VEnv) (sv : VVal) (as : List (VExpr × VStmt)) (defBr : VStmt)
      (k : String) (hda : (vStmtCaseAssignedVars as).contains k = false)
      (hdd : (vStmtAssignedVars defBr).contains k = false) :
      (vStmtAssignedVars (findCaseBody e sv as defBr)).contains k = false := by
    match as with
    | [] => exact hdd
    | (pat, body) :: rest =>
      simp only [vStmtCaseAssignedVars, List.contains_append, Bool.or_eq_false_iff] at hda
      unfold findCaseBody
      split
      · exact hda.1
      · exact findCaseBody_disjoint e sv rest defBr k hda.2 hdd

  evalVStmtSeq_disjoint (e n : VEnv) (ss : List VStmt) (k : String)
      (hd : (vStmtListAssignedVars ss).contains k = false) :
      vEnvGet? (evalVStmtSeq e n ss).1 k = vEnvGet? e k ∧
      vEnvGet? (evalVStmtSeq e n ss).2 k = vEnvGet? n k := by
    match ss with
    | [] => simp [evalVStmtSeq]
    | s0 :: rest =>
      simp only [vStmtListAssignedVars, List.contains_append, Bool.or_eq_false_iff] at hd
      have h1 := evalVStmt_disjoint e n s0 k hd.1
      have h2 := evalVStmtSeq_disjoint (evalVStmt e n s0).1 (evalVStmt e n s0).2 rest k hd.2
      simpa [evalVStmtSeq, h1.1, h1.2] using h2
  termination_by sizeOf ss

private theorem evalCombAlways_disjoint (env : VEnv) (s : VStmt) (k : String)
    (hdisj : (vStmtAssignedVars s).contains k = false) :
    vEnvGet? (evalCombAlways env s) k = vEnvGet? env k := by
  have h := evalVStmt_disjoint env [] s k hdisj
  simp [evalCombAlways, commitNB, vEnvGet?_append, h.1, h.2, vEnvGet?]

/-! ## 3. Signed Multiplication Arithmetic Lemmas (`MULT12X12`, `MULT27X36`, `MULTALU27X18`) -/

private theorem signExt_concat_value (a : Array Bit4) (wa wout : Nat)
    (hwa : 1 ≤ wa) (hle : wa ≤ wout) (ha : a.size = wa) :
    let ext := vConcat [vConcat (List.replicate (wout - wa) #[a.getD (wa - 1) .x]), vSlice a (wa - 1) 0]
    ext.size = wout ∧
    (∀ j (hj : j < ext.size), ext[j] = if j < wa then a.getD j .x else a.getD (wa - 1) .x) := by
  have hrepl : ∀ (n : Nat) (b : Bit4),
      (vConcat (List.replicate n #[b])).size = n ∧
      ∀ j (hj : j < (vConcat (List.replicate n #[b])).size), (vConcat (List.replicate n #[b]))[j] = b := by
    intro n b
    induction n with
    | zero => exact ⟨by simp [vConcat], fun j hj => by simp [vConcat] at hj⟩
    | succ k ih =>
      have hfold : vConcat (List.replicate (k + 1) #[b]) =
          vConcat (List.replicate k #[b]) ++ #[b] := by
        simp [vConcat, List.replicate_succ, List.foldl_append]
      have hsz : (vConcat (List.replicate (k + 1) #[b])).size = k + 1 := by
        rw [hfold, Array.size_append, ih.1]; rfl
      refine ⟨hsz, fun j hj => ?_⟩
      have heq : (vConcat (List.replicate (k + 1) #[b]))[j] =
          (vConcat (List.replicate k #[b]) ++ #[b])[j]'(by rw [← hfold]; exact hj) := by
        congr 1
      rw [heq, Array.getElem_append]
      split
      · rename_i hlt; exact ih.2 j hlt
      · simp
  have hslice : vSlice a (wa - 1) 0 = a := vSlice_full (by omega)
  have hconc : vConcat [vConcat (List.replicate (wout - wa) #[a.getD (wa - 1) .x]), vSlice a (wa - 1) 0] =
      a ++ vConcat (List.replicate (wout - wa) #[a.getD (wa - 1) .x]) := by
    rw [vConcat_pair, hslice]
  have hr := hrepl (wout - wa) (a.getD (wa - 1) .x)
  have hsz : (vConcat [vConcat (List.replicate (wout - wa) #[a.getD (wa - 1) .x]), vSlice a (wa - 1) 0]).size = wout := by
    rw [hconc, Array.size_append, ha, hr.1]; omega
  refine ⟨hsz, fun j hj => ?_⟩
  have heq : (vConcat [vConcat (List.replicate (wout - wa) #[a.getD (wa - 1) .x]), vSlice a (wa - 1) 0])[j] =
      (a ++ vConcat (List.replicate (wout - wa) #[a.getD (wa - 1) .x]))[j]'(by rw [← hconc]; exact hj) := by
    congr 1
  rw [heq, Array.getElem_append]
  split
  · rename_i hlt
    have hjwa : j < wa := ha ▸ hlt
    simp [hjwa]
  · rename_i hge
    have hjwa : ¬(j < wa) := ha ▸ hge
    simp only [hjwa, ↓reduceIte]
    exact hr.2 (j - a.size) (by rw [hr.1]; omega)

private theorem nat_and_shiftLeft_one_ne_zero (v bit : Nat) :
    (v &&& (1 <<< bit) != 0) = v.testBit bit := by
  by_cases htb : v.testBit bit = true
  · have hnz : (v &&& (1 <<< bit)) ≠ 0 := by
      intro hz
      have := congrArg (fun x => x.testBit bit) hz
      have h10 : (1 : Nat).testBit 0 = true := by decide
      simp [Nat.testBit_and, Nat.testBit_shiftLeft, h10, htb] at this
    simp [htb, hnz]
  · have htbF : v.testBit bit = false := by cases h : v.testBit bit <;> simp_all
    have hz : (v &&& (1 <<< bit)) = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft]
      by_cases hj : j = bit
      · subst hj; simp [htbF]
      · by_cases hge : bit ≤ j
        · cases hd : j - bit with
          | zero => omega
          | succ _ => simp [Nat.testBit_succ]
        · simp [hge]
    simp [htbF, hz]

private theorem int_add_emod_self (a b : Int) : (a + b) % b = a % b := by
  rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]

private theorem testBit_add_mul_two_pow (av k wa j : Nat) (hav : av < 2 ^ wa) :
    (av + k * 2 ^ wa).testBit j = if j < wa then av.testBit j else k.testBit (j - wa) := by
  by_cases hj : j < wa
  · simp only [hj, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ wa = 2 ^ (wa - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
    have hmul : k * 2 ^ wa = (k * 2 ^ (wa - j)) * 2 ^ j := by rw [hpow, Nat.mul_assoc]
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
    have heven : 2 ∣ k * 2 ^ (wa - j) := by
      have hge1 : 1 ≤ wa - j := by omega
      have h2 : 2 ^ (wa - j) = 2 * 2 ^ (wa - j - 1) := by
        cases hd : wa - j with
        | zero => omega
        | succ d => simp [Nat.pow_succ, Nat.mul_comm]
      rw [h2]
      exact ⟨k * 2 ^ (wa - j - 1), by rw [Nat.mul_left_comm]⟩
    rcases heven with ⟨q, hq⟩
    rw [hq, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod,
        show (av / 2 ^ j + 2 * q) % 2 = (av / 2 ^ j) % 2 by omega]
  · simp only [hj, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ j = 2 ^ wa * 2 ^ (j - wa) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos wa),
        Nat.div_eq_of_lt hav, Nat.zero_add]

private theorem signExt_bitsToOptionNat (a : Array Bit4) (wa wout : Nat)
    (hwa : 1 ≤ wa) (hle : wa ≤ wout) (ha : a.size = wa) :
    let ext := vConcat [vConcat (List.replicate (wout - wa) #[a.getD (wa - 1) .x]), vSlice a (wa - 1) 0]
    match Bit4.bitsToOptionNat a with
    | none => Bit4.bitsToOptionNat ext = none
    | some av =>
      ∃ u : Nat, Bit4.bitsToOptionNat ext = some u ∧
        u < 2 ^ wout ∧
        ((u : Int) % (2 ^ wout : Int)) = ((signExtendInt wa av % (2 ^ wout : Int) + (2 ^ wout : Int)) % (2 ^ wout : Int)) := by
  dsimp only
  have hse := signExt_concat_value a wa wout hwa hle ha
  let ext := vConcat [vConcat (List.replicate (wout - wa) #[a.getD (wa - 1) .x]), vSlice a (wa - 1) 0]
  cases hav : Bit4.bitsToOptionNat a with
  | none =>
    rw [bitsToOptionNat_none_iff] at hav ⊢
    rcases hav with ⟨i, hi, hxz⟩
    refine ⟨i, by omega, ?_⟩
    have hidx := hse.2 i (by omega)
    have hwa' : i < wa := ha ▸ hi
    simpa [hwa', Array.getD, hi] using (hidx.trans (by simp [hwa', Array.getD, hi] : _ = a[i])).symm ▸ hxz
  | some av =>
    have hsp := bitsToOptionNatAux_spec' a 0 0 (Nat.zero_le _) (fun _ _ => by simp) av hav
    have havlt : av < 2 ^ wa := ha ▸ bitsToOptionNat_lt hav
    have hmsb : a.getD (wa - 1) .x = Bit4.ofBool (av.testBit (wa - 1)) := by
      have hlt : wa - 1 < a.size := by omega
      simp only [Array.getD, hlt, ↓reduceDIte]
      exact hsp.1 (wa - 1) hlt (Nat.zero_le _)
    have hmask : av &&& ((1 <<< wa) - 1) = av := by
      have hpow : (1 <<< wa) = 2 ^ wa := by simp [Nat.shiftLeft_eq]
      rw [hpow, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt havlt]
    have hsbit : (av &&& (1 <<< (wa - 1)) != 0) = av.testBit (wa - 1) :=
      nat_and_shiftLeft_one_ne_zero av (wa - 1)
    cases hsign : av.testBit (wa - 1) with
    | false =>
      refine ⟨av, ?_, Nat.lt_of_lt_of_le havlt (Nat.pow_le_pow_right (by omega) hle), ?_⟩
      · apply bitsToOptionNat_of_spec
        · intro j hj
          have hget := hse.2 j hj
          rw [hget]
          by_cases hjwa : j < wa
          · have hja : j < a.size := ha.symm ▸ hjwa
            simp only [hjwa, ↓reduceIte, Array.getD, hja, ↓reduceDIte]
            exact hsp.1 j hja (Nat.zero_le _)
          · simp only [hjwa, ↓reduceIte, hmsb, hsign, Bit4.ofBool]
            rw [hsp.2.2 j (by omega)]
        · intro j hj
          exact hsp.2.2 j (by omega)
      · unfold signExtendInt
        have hwa0 : (wa == 0) = false := by cases wa with | zero => omega | succ _ => rfl
        rw [hwa0]
        simp only [Bool.false_eq_true, ↓reduceIte, hmask, hsbit, hsign]
        have hpos : (0 : Int) ≤ (av : Int) := Int.natCast_nonneg av
        have hlt2 : (av : Int) < (2 ^ wout : Int) := by
          exact_mod_cast Nat.lt_of_lt_of_le havlt (Nat.pow_le_pow_right (by omega) hle)
        rw [Int.emod_eq_of_lt hpos hlt2, int_add_emod_self, Int.emod_eq_of_lt hpos hlt2]
    | true =>
      let u : Nat := (2 ^ wout - 2 ^ wa) + av
      have hpowle : 2 ^ wa ≤ 2 ^ wout := Nat.pow_le_pow_right (by omega) hle
      have hult : u < 2 ^ wout := by dsimp [u]; omega
      refine ⟨u, ?_, hult, ?_⟩
      · apply bitsToOptionNat_of_spec
        · intro j hj
          have hget := hse.2 j hj
          rw [hget]
          have hu_tb : u.testBit j = if j < wa then av.testBit j else true := by
            have hdecomp : u = av + (2 ^ (wout - wa) - 1) * 2 ^ wa := by
              have hmul : 2 ^ (wout - wa) * 2 ^ wa = 2 ^ wout := by
                rw [← Nat.pow_add]; congr 1; omega
              dsimp [u]
              rw [Nat.sub_mul, Nat.one_mul, hmul]
              omega
            rw [hdecomp, testBit_add_mul_two_pow _ _ _ _ havlt]
            by_cases hjwa : j < wa
            · simp [hjwa]
            · have hsub : j - wa < wout - wa := by omega
              have hones : (2 ^ (wout - wa) - 1).testBit (j - wa) = true := by
                rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hsub
              simp [hjwa, hones]
          rw [hu_tb]
          by_cases hjwa : j < wa
          · have hja : j < a.size := ha.symm ▸ hjwa
            simp only [hjwa, ↓reduceIte, Array.getD, hja, ↓reduceDIte]
            exact hsp.1 j hja (Nat.zero_le _)
          · simp [hjwa, hmsb, hsign, Bit4.ofBool]
        · intro j hj
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hult (Nat.pow_le_pow_right (by omega) (hse.1 ▸ hj)))
      · unfold signExtendInt
        have hwa0 : (wa == 0) = false := by cases wa with | zero => omega | succ _ => rfl
        rw [hwa0]
        simp only [Bool.false_eq_true, ↓reduceIte, hmask, hsbit, hsign]
        have hshift : ((1 <<< wa : Nat) : Int) = (2 ^ wa : Int) := by
          have : (1 <<< wa : Nat) = 2 ^ wa := by simp [Nat.shiftLeft_eq]
          exact_mod_cast this
        rw [hshift]
        have hu_int : (u : Int) = (2 ^ wout : Int) + ((av : Int) - (2 ^ wa : Int)) := by
          dsimp [u]
          have h2i : ((2 : Nat) : Int) = 2 := rfl
          rw [Int.natCast_sub hpowle, Int.natCast_pow, Int.natCast_pow, h2i]
          omega
        have hpos : (0 : Int) ≤ (u : Int) := Int.natCast_nonneg u
        have hlt2 : (u : Int) < (2 ^ wout : Int) := by exact_mod_cast hult
        rw [Int.emod_eq_of_lt hpos hlt2]
        have heq : (av : Int) - (2 ^ wa : Int) = (u : Int) - (2 ^ wout : Int) := by omega
        rw [heq, Int.sub_emod_right, Int.emod_eq_of_lt hpos hlt2, int_add_emod_self, Int.emod_eq_of_lt hpos hlt2]

private theorem vMul_signExt_eq_signedMul4 (a b : Array Bit4) (wa wb wout : Nat)
    (hwa : 1 ≤ wa) (hwb : 1 ≤ wb) (hlea : wa ≤ wout) (hleb : wb ≤ wout)
    (ha : a.size = wa) (hb : b.size = wb) :
    let extA := vConcat [vConcat (List.replicate (wout - wa) #[a.getD (wa - 1) .x]), vSlice a (wa - 1) 0]
    let extB := vConcat [vConcat (List.replicate (wout - wb) #[b.getD (wb - 1) .x]), vSlice b (wb - 1) 0]
    vMul wout extA extB = signedMul4 wa wb wout a b := by
  dsimp only
  let extA := vConcat [vConcat (List.replicate (wout - wa) #[a.getD (wa - 1) .x]), vSlice a (wa - 1) 0]
  let extB := vConcat [vConcat (List.replicate (wout - wb) #[b.getD (wb - 1) .x]), vSlice b (wb - 1) 0]
  have hsA := (signExt_concat_value a wa wout hwa hlea ha).1
  have hsB := (signExt_concat_value b wb wout hwb hleb hb).1
  have hA := signExt_bitsToOptionNat a wa wout hwa hlea ha
  have hB := signExt_bitsToOptionNat b wb wout hwb hleb hb
  unfold vMul signedMul4
  rw [vResize_of_size hsA, vResize_of_size hsB]
  cases haN : Bit4.bitsToOptionNat a with
  | none => simp only [haN] at hA; rw [hA]
  | some av =>
    cases hbN : Bit4.bitsToOptionNat b with
    | none =>
      simp only [hbN] at hB; rw [hB]
      cases Bit4.bitsToOptionNat extA <;> rfl
    | some bv =>
      simp only [haN] at hA; simp only [hbN] at hB
      rcases hA with ⟨ua, hua, _, hAmod⟩
      rcases hB with ⟨ub, hub, _, hBmod⟩
      rw [hua, hub]
      dsimp only
      unfold intToBits
      have hpow : (1 <<< wout : Nat) = 2 ^ wout := by simp [Nat.shiftLeft_eq]
      rw [hpow]
      dsimp only
      congr 1
      have hM : (0 : Int) < (2 ^ wout : Int) := by exact_mod_cast Nat.two_pow_pos wout
      have h2pow : ((2 ^ wout : Nat) : Int) = (2 : Int) ^ wout := by
        rw [Int.natCast_pow]; simp
      have h1 : (((ua * ub) % 2 ^ wout : Nat) : Int) =
          (((signExtendInt wa av * signExtendInt wb bv) % (2 ^ wout : Int) + (2 ^ wout : Int)) % (2 ^ wout : Int)) := by
        rw [Int.natCast_emod, Int.natCast_mul, h2pow, Int.mul_emod, hAmod, hBmod]
        have hsimp : ∀ x : Int, ((x % (2 ^ wout : Int) + (2 ^ wout : Int)) % (2 ^ wout : Int)) % (2 ^ wout : Int) =
            x % (2 ^ wout : Int) := by
          intro x; rw [Int.emod_emod, int_add_emod_self, Int.emod_emod]
        have hLHS : (((signExtendInt wa av % (2 ^ wout : Int) + (2 ^ wout : Int)) % (2 ^ wout : Int)) *
                     ((signExtendInt wb bv % (2 ^ wout : Int) + (2 ^ wout : Int)) % (2 ^ wout : Int))) % (2 ^ wout : Int) =
                    (signExtendInt wa av * signExtendInt wb bv) % (2 ^ wout : Int) := by
          rw [Int.mul_emod, hsimp, hsimp, ← Int.mul_emod]
        rw [hLHS]
        have hnn : 0 ≤ (signExtendInt wa av * signExtendInt wb bv) % (2 ^ wout : Int) :=
          Int.emod_nonneg _ (Int.ne_of_gt hM)
        have hlt : (signExtendInt wa av * signExtendInt wb bv) % (2 ^ wout : Int) < (2 ^ wout : Int) :=
          Int.emod_lt_of_pos _ hM
        rw [int_add_emod_self, Int.emod_eq_of_lt hnn hlt]
      rw [h2pow, ← h1, Int.toNat_natCast]

private theorem signExtendInt_bounds (w v : Nat) (hw : 1 ≤ w) (hv : v < 2 ^ w) :
    -(2 ^ (w - 1) : Int) ≤ signExtendInt w v ∧ signExtendInt w v < (2 ^ (w - 1) : Int) := by
  have hw0 : (w == 0) = false := by cases w with | zero => omega | succ _ => rfl
  have hpow : (1 <<< w : Nat) = 2 ^ w := by simp [Nat.shiftLeft_eq]
  have hmask : v &&& ((1 <<< w) - 1) = v := by
    rw [hpow, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv]
  have hsbit : (v &&& (1 <<< (w - 1)) != 0) = v.testBit (w - 1) :=
    nat_and_shiftLeft_one_ne_zero v (w - 1)
  have h2w : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
    cases w with
    | zero => omega
    | succ w' => simp [Nat.pow_succ]; omega
  have h2wCast : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by rw [Int.natCast_pow]; simp
  have h2wm1Cast : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by rw [Int.natCast_pow]; simp
  have h2wi : (2 : Int) ^ w = (2 : Int) ^ (w - 1) + (2 : Int) ^ (w - 1) := by
    rw [← h2wCast, ← h2wm1Cast]; exact_mod_cast h2w
  have hvlti : (v : Int) < (2 : Int) ^ w := by rw [← h2wCast]; exact_mod_cast hv
  simp only [signExtendInt, hw0, Bool.false_eq_true, ↓reduceIte, hmask, hsbit]
  cases htb : v.testBit (w - 1) with
  | true =>
    have hge : 2 ^ (w - 1) ≤ v := by
      apply Classical.byContradiction; intro hlt
      have : v.testBit (w - 1) = false := Nat.testBit_lt_two_pow (by omega)
      rw [htb] at this; exact Bool.noConfusion this
    have hgei : (2 : Int) ^ (w - 1) ≤ (v : Int) := by rw [← h2wm1Cast]; exact_mod_cast hge
    simp only [↓reduceIte, hpow, h2wCast]
    omega
  | false =>
    have hlt : v < 2 ^ (w - 1) := by
      apply Classical.byContradiction; intro hge
      have hdiv : v / 2 ^ (w - 1) = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      have h1 : v.testBit (w - 1) = true := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      rw [htb] at h1; exact Bool.noConfusion h1
    have hlti : (v : Int) < (2 : Int) ^ (w - 1) := by rw [← h2wm1Cast]; exact_mod_cast hlt
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpos : (0 : Int) ≤ (v : Int) := Int.natCast_nonneg v
    have h2pos : (0 : Int) ≤ (2 : Int) ^ (w - 1) := by rw [← h2wm1Cast]; exact Int.natCast_nonneg _
    omega

private theorem signExt45_to_48_allX :
    vConcat [vConcat (List.replicate 3 #[(Bit4.allX 45).getD 44 .x]), vSlice (Bit4.allX 45) 44 0] =
      Bit4.allX 48 := by decide

private theorem int_emod_of_neg (P M : Int) (h1 : -M ≤ P) (h2 : P < 0) :
    P % M = P + M := by
  rw [← int_add_emod_self P M, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem signExt45_to_48_intToBits (P : Int)
    (hPbd : -(2 ^ 44 : Int) ≤ P ∧ P < (2 ^ 44 : Int)) :
    vConcat [vConcat (List.replicate 3 #[(intToBits 45 P).getD 44 .x]), vSlice (intToBits 45 P) 44 0] =
      intToBits 48 P := by
  have hsz45 : (intToBits 45 P).size = 45 := by simp [intToBits, Bit4.natToBits]
  have hse := signExt_concat_value (intToBits 45 P) 45 48 (by omega) (by omega) hsz45
  apply Array.ext
  · exact hse.1.trans (by simp [intToBits, Bit4.natToBits])
  · intro j h1 h2
    have hget := hse.2 j h1
    rw [hget]
    have hm45 : (1 <<< 45 : Nat) = 2 ^ 45 := by simp [Nat.shiftLeft_eq]
    have hm48 : (1 <<< 48 : Nat) = 2 ^ 48 := by simp [Nat.shiftLeft_eq]
    have h44i : (2 ^ 44 : Int) = 17592186044416 := by decide
    have h45i : (2 ^ 45 : Int) = 35184372088832 := by decide
    have h48i : (2 ^ 48 : Int) = 281474976710656 := by decide
    have hcast45 : ((2 ^ 45 : Nat) : Int) = (2 ^ 45 : Int) := by rw [Int.natCast_pow]; rfl
    have hcast48 : ((2 ^ 48 : Nat) : Int) = (2 ^ 48 : Int) := by rw [Int.natCast_pow]; rfl
    simp only [intToBits, hm45, hm48, hcast45, hcast48]
    by_cases hPneg : P < 0
    · have h45mod : P % (2 ^ 45 : Int) = P + 35184372088832 := by
        rw [h45i]; exact int_emod_of_neg P 35184372088832 (by rw [h44i] at hPbd; omega) hPneg
      have h48mod : P % (2 ^ 48 : Int) = P + 281474976710656 := by
        rw [h48i]; exact int_emod_of_neg P 281474976710656 (by rw [h44i] at hPbd; omega) hPneg
      have hu45 : ((P % (2 ^ 45 : Int) + (2 ^ 45 : Int)) % (2 ^ 45 : Int)).toNat = (P + 35184372088832).toNat := by
        rw [h45mod, h45i, int_add_emod_self, Int.emod_eq_of_lt (by rw [h44i] at hPbd; omega) (by omega)]
      have hu48 : ((P % (2 ^ 48 : Int) + (2 ^ 48 : Int)) % (2 ^ 48 : Int)).toNat = (P + 281474976710656).toNat := by
        rw [h48mod, h48i, int_add_emod_self, Int.emod_eq_of_lt (by rw [h44i] at hPbd; omega) (by omega)]
      simp only [hu45, hu48]
      let v45 := (P + 35184372088832).toNat
      let v48 := (P + 281474976710656).toNat
      have hv45_ge : 17592186044416 ≤ v45 := by dsimp [v45]; rw [h44i] at hPbd; omega
      have hv45_lt : v45 < 35184372088832 := by dsimp [v45]; omega
      have hv48_eq : v48 = v45 + 7 * 35184372088832 := by dsimp [v45, v48]; rw [h44i] at hPbd; omega
      have hj48 : j < 48 := hse.1 ▸ h1
      have hmsb : v45.testBit 44 = true := by
        have hdiv : v45 / 2 ^ 44 = 1 := by
          have : (2 ^ 44 : Nat) = 17592186044416 := by decide
          omega
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      have hv48_tb : v48.testBit j = if j < 45 then v45.testBit j else true := by
        have h45eq : (35184372088832 : Nat) = 2 ^ 45 := by decide
        have hdecomp : v48 = v45 + 7 * 2 ^ 45 := by rw [← h45eq]; exact hv48_eq
        rw [hdecomp, testBit_add_mul_two_pow _ _ _ _ (by rw [← h45eq]; exact hv45_lt)]
        by_cases hj45 : j < 45
        · simp [hj45]
        · have hj3 : j - 45 = 0 ∨ j - 45 = 1 ∨ j - 45 = 2 := by omega
          rcases hj3 with h0 | h1' | h2' <;> simp [*] <;> decide
      by_cases hj45 : j < 45
      · dsimp only [v45, v48] at hv48_tb
        simp [hj45, Array.getD, Bit4.natToBits, hv48_tb]
      · dsimp only [v45, v48] at hv48_tb hmsb
        simp [hj45, Array.getD, Bit4.natToBits, hv48_tb, hmsb]
    · have hu45 : ((P % (2 ^ 45 : Int) + (2 ^ 45 : Int)) % (2 ^ 45 : Int)).toNat = P.toNat := by
        rw [h45i, int_add_emod_self, Int.emod_emod, Int.emod_eq_of_lt (by omega) (by rw [h44i] at hPbd; omega)]
      have hu48 : ((P % (2 ^ 48 : Int) + (2 ^ 48 : Int)) % (2 ^ 48 : Int)).toNat = P.toNat := by
        rw [h48i, int_add_emod_self, Int.emod_emod, Int.emod_eq_of_lt (by omega) (by rw [h44i] at hPbd; omega)]
      simp only [hu45, hu48]
      have hPn_lt : P.toNat < 2 ^ 44 := by
        have : (2 ^ 44 : Nat) = 17592186044416 := by decide
        rw [h44i] at hPbd; omega
      have hmsb : P.toNat.testBit 44 = false := Nat.testBit_lt_two_pow hPn_lt
      by_cases hj45 : j < 45
      · simp [hj45, Array.getD, Bit4.natToBits]
      · have hhi : P.toNat.testBit j = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hPn_lt (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hj45, Array.getD, Bit4.natToBits, hmsb, hhi]

private theorem signExt45_to_48_signedMul4 (a b : Array Bit4) (ha : a.size = 27) (hb : b.size = 18) :
    let p45 := signedMul4 27 18 45 a b
    let ext48 := vConcat [vConcat (List.replicate 3 #[p45.getD 44 .x]), vSlice p45 44 0]
    ext48 = signedMul4 27 18 48 a b := by
  dsimp only
  unfold signedMul4
  cases haN : Bit4.bitsToOptionNat a with
  | none => exact signExt45_to_48_allX
  | some av =>
    cases hbN : Bit4.bitsToOptionNat b with
    | none => exact signExt45_to_48_allX
    | some bv =>
      have hbdA := signExtendInt_bounds 27 av (by decide) (ha ▸ bitsToOptionNat_lt haN)
      have hbdB := signExtendInt_bounds 18 bv (by decide) (hb ▸ bitsToOptionNat_lt hbN)
      let P : Int := signExtendInt 27 av * signExtendInt 18 bv
      have hPbd : -(2 ^ 44 : Int) ≤ P ∧ P < (2 ^ 44 : Int) := by
        have h26 : (2 ^ 26 : Int) = 67108864 := by decide
        have h17 : (2 ^ 17 : Int) = 131072 := by decide
        have h44 : (2 ^ 44 : Int) = 17592186044416 := by decide
        have hA' : -(67108864 : Int) ≤ signExtendInt 27 av ∧ signExtendInt 27 av ≤ 67108863 := by
          rw [show (27 - 1 : Nat) = 26 by rfl, h26] at hbdA; omega
        have hB' : -(131072 : Int) ≤ signExtendInt 18 bv ∧ signExtendInt 18 bv ≤ 131071 := by
          rw [show (18 - 1 : Nat) = 17 by rfl, h17] at hbdB; omega
        have habs : P.natAbs ≤ 67108864 * 131072 := by
          dsimp [P]; rw [Int.natAbs_mul]
          have ha1 : (signExtendInt 27 av).natAbs ≤ 67108864 := by omega
          have hb1 : (signExtendInt 18 bv).natAbs ≤ 131072 := by omega
          exact Nat.mul_le_mul ha1 hb1
        rw [h44]; omega
      exact signExt45_to_48_intToBits P hPbd

private theorem vAdd48_zero_left (v : VVal) (hv : v.size = 48) :
    vAdd 48 (Bit4.natToBits 48 0) v =
      match Bit4.bitsToOptionNat v with
      | some _ => v
      | none => Bit4.allX 48 := by
  have hsz48 : (Bit4.natToBits 48 0).size = 48 := by simp [Bit4.natToBits]
  unfold vAdd
  rw [vResize_of_size hsz48, vResize_of_size hv, bitsToOptionNat_natToBits 48 0 (by decide)]
  cases h : Bit4.bitsToOptionNat v with
  | none => rfl
  | some val =>
    have hsp := bitsToOptionNatAux_spec' v 0 0 (Nat.zero_le _) (fun _ _ => by simp) val h
    have hlt : val < 2 ^ 48 := hv ▸ bitsToOptionNat_lt h
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hlt]
    apply Array.ext
    · simp [Bit4.natToBits, hv]
    · intro j h1 h2
      simp only [Bit4.natToBits, Array.getElem_ofFn]
      exact (hsp.1 j h2 (Nat.zero_le _)).symm

private theorem vAdd48_zero_right (v : VVal) (hv : v.size = 48) :
    vAdd 48 v (Bit4.natToBits 48 0) =
      match Bit4.bitsToOptionNat v with
      | some _ => v
      | none => Bit4.allX 48 := by
  have hsz48 : (Bit4.natToBits 48 0).size = 48 := by simp [Bit4.natToBits]
  unfold vAdd
  rw [vResize_of_size hsz48, vResize_of_size hv, bitsToOptionNat_natToBits 48 0 (by decide)]
  cases h : Bit4.bitsToOptionNat v with
  | none => rfl
  | some val =>
    have hsp := bitsToOptionNatAux_spec' v 0 0 (Nat.zero_le _) (fun _ _ => by simp) val h
    have hlt : val < 2 ^ 48 := hv ▸ bitsToOptionNat_lt h
    simp only [Nat.add_zero, Nat.mod_eq_of_lt hlt]
    apply Array.ext
    · simp [Bit4.natToBits, hv]
    · intro j h1 h2
      simp only [Bit4.natToBits, Array.getElem_ofFn]
      exact (hsp.1 j h2 (Nat.zero_le _)).symm

/-! ## 4. Per-Primitive Pure-Kernel Soundness Theorems -/

private theorem checkSimpleCombLib_sound (lib : VerilogPrimLib)
    (h : checkSimpleCombLib lib = .ok ()) :
    lib.toPrimSemantics.vccVal = .one ∧
    lib.toPrimSemantics.gndVal = .zero ∧
    (∀ b : Bool, lib.toPrimSemantics.ibufFn (Bit4.ofBool b) = Bit4.ofBool b) ∧
    (∀ b : Bool, lib.toPrimSemantics.obufFn (Bit4.ofBool b) = Bit4.ofBool b) ∧
    (∀ a, lib.toPrimSemantics.invFn a = Bit4.not a) := by
  unfold checkSimpleCombLib at h
  rcases bind_ok_unit h with ⟨hVcc, h⟩
  rcases bind_ok_unit h with ⟨hGnd, h⟩
  rcases bind_ok_unit h with ⟨hIbuf, h⟩
  rcases bind_ok_unit h with ⟨hObuf, hInv⟩
  have h1 := checkCond_ok hVcc; simp only [Bool.and_eq_true, beq_iff_eq] at h1
  have h2 := checkCond_ok hGnd; simp only [Bool.and_eq_true, beq_iff_eq] at h2
  have h3 := checkCond_ok hIbuf; simp only [Bool.and_eq_true, beq_iff_eq] at h3
  have h4 := checkCond_ok hObuf; simp only [Bool.and_eq_true, beq_iff_eq] at h4
  have h5 := checkCond_ok hInv; simp only [Bool.and_eq_true] at h5
  refine ⟨h1.2, h2.2, ?_, ?_, ?_⟩
  · intro b; cases b <;> simp [VerilogPrimLib.toPrimSemantics, evalBufMod, h3.1.1, toLogic1, Bit4.ofBool]
  · intro b; cases b <;> simp [VerilogPrimLib.toPrimSemantics, evalBufMod, h4.1.1, toLogic1, Bit4.ofBool]
  · intro a; exact beq_iff_eq.mp (forall_bit4_of_all h5.2 a)

private theorem checkMuxAndLutLib_sound (lib : VerilogPrimLib)
    (h : checkMuxAndLutLib lib = .ok ()) :
    (∀ a b s, lib.toPrimSemantics.mux2Fn a b s = Bit4.ite4 s b a) ∧
    (∀ init a b, lib.toPrimSemantics.lut2Fn init a b = Bit4.lut2 init a b) ∧
    (∀ init a b c, lib.toPrimSemantics.lut3Fn init a b c = Bit4.lut3 init a b c) ∧
    (∀ init a b c d, lib.toPrimSemantics.lut4Fn init a b c d = Bit4.lut4 init a b c d) := by
  unfold checkMuxAndLutLib at h
  rcases bind_ok_unit h with ⟨hUdp, h⟩
  rcases bind_ok_unit h with ⟨hM2, h⟩
  rcases bind_ok_unit h with ⟨hM4, h⟩
  rcases bind_ok_unit h with ⟨hM8, h⟩
  rcases bind_ok_unit h with ⟨hM16, h⟩
  rcases bind_ok_unit h with ⟨hML, h⟩
  rcases bind_ok_unit h with ⟨hL2, h⟩
  rcases bind_ok_unit h with ⟨hL3, hL4⟩
  have hUdp' : ∀ a b s, evalUdp lib.mux2Udp #[a, b, s] = Bit4.mux2 a b s := fun a b s =>
    beq_iff_eq.mp (forall_bit4_of_all (forall_bit4_of_all (forall_bit4_of_all (checkCond_ok hUdp) a) b) s)
  have hm2 : lib.mux2Mod.insts = [("mux2", ["O", "I0", "I1", "S0"])] := by
    have := checkCond_ok hM2; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  have hm4 : lib.mux4Mod.insts = [
      ("MUX2", ["O1", "I0", "I1", "S0"]),
      ("MUX2", ["O2", "I2", "I3", "S0"]),
      ("MUX2", ["O", "O1", "O2", "S1"])] := by
    have := checkCond_ok hM4; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  have hm8 : lib.mux8Mod.insts = [
      ("MUX4", ["O1", "I0", "I1", "I2", "I3", "S0", "S1"]),
      ("MUX4", ["O2", "I4", "I5", "I6", "I7", "S0", "S1"]),
      ("MUX2", ["O", "O1", "O2", "S2"])] := by
    have := checkCond_ok hM8; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  have hm16 : lib.mux16Mod.insts = [
      ("MUX8", ["O1", "I0", "I1", "I2", "I3", "I4", "I5", "I6", "I7", "S0", "S1", "S2"]),
      ("MUX8", ["O2", "I8", "I9", "I10", "I11", "I12", "I13", "I14", "I15", "S0", "S1", "S2"]),
      ("MUX2", ["O", "O1", "O2", "S3"])] := by
    have := checkCond_ok hM16; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  have hml5 : lib.mux2Lut5Mod.insts = [("MUX2", ["O", "I0", "I1", "S0"])] := by
    have hML1 : checkCond (lib.mux2Lut5Mod.ports == ["O", "I0", "I1", "S0"] &&
        checkDecls lib.mux2Lut5Mod [(.output, "O", .scalar), (.input, "I0", .scalar), (.input, "I1", .scalar), (.input, "S0", .scalar)] &&
        (allParamsUnranged lib.mux2Lut5Mod && lib.mux2Lut5Mod.assigns.isEmpty && lib.mux2Lut5Mod.always.isEmpty && lib.mux2Lut5Mod.wireInits.isEmpty && lib.mux2Lut5Mod.regInits.isEmpty && lib.mux2Lut5Mod.inits.isEmpty) &&
        lib.mux2Lut5Mod.insts == [("MUX2", ["O", "I0", "I1", "S0"])])
        (toString "MUX2_LUT5" ++ toString " wiring failed") = .ok () := by
      cases hc : checkCond (lib.mux2Lut5Mod.ports == ["O", "I0", "I1", "S0"] &&
          checkDecls lib.mux2Lut5Mod [(.output, "O", .scalar), (.input, "I0", .scalar), (.input, "I1", .scalar), (.input, "S0", .scalar)] &&
          (allParamsUnranged lib.mux2Lut5Mod && lib.mux2Lut5Mod.assigns.isEmpty && lib.mux2Lut5Mod.always.isEmpty && lib.mux2Lut5Mod.wireInits.isEmpty && lib.mux2Lut5Mod.regInits.isEmpty && lib.mux2Lut5Mod.inits.isEmpty) &&
          lib.mux2Lut5Mod.insts == [("MUX2", ["O", "I0", "I1", "S0"])])
          (toString "MUX2_LUT5" ++ toString " wiring failed") with
      | ok u => cases u; rfl
      | error e =>
        simp [forIn, hc, Bind.bind, Except.bind] at hML
    have := checkCond_ok hML1; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  have hl2 : lib.lut2Mod.insts = [("MUX4", ["F", "INIT[0]", "INIT[1]", "INIT[2]", "INIT[3]", "I0", "I1"])] := by
    have := checkCond_ok hL2; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  have hl3 : lib.lut3Mod.insts = [("MUX8", ["F"] ++ (List.range 8).map (fun k => s!"INIT[{k}]") ++ ["I0", "I1", "I2"])] := by
    have := checkCond_ok hL3; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  have hl4 : lib.lut4Mod.insts = [("MUX16", ["F"] ++ (List.range 16).map (fun k => s!"INIT[{k}]") ++ ["I0", "I1", "I2", "I3"])] := by
    have := checkCond_ok hL4; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  have hmux_ite : ∀ a b s, Bit4.mux2 a b s = Bit4.ite4 s b a := by
    intro a b s; cases a <;> cases b <;> cases s <;> rfl
  have hI0 : toString "I" ++ Nat.repr 0 = "I0" := rfl
  have hI1 : toString "I" ++ Nat.repr 1 = "I1" := rfl
  have hI2 : toString "I" ++ Nat.repr 2 = "I2" := rfl
  have hI3 : toString "I" ++ Nat.repr 3 = "I3" := rfl
  have hI4 : toString "I" ++ Nat.repr 4 = "I4" := rfl
  have hI5 : toString "I" ++ Nat.repr 5 = "I5" := rfl
  have hI6 : toString "I" ++ Nat.repr 6 = "I6" := rfl
  have hI7 : toString "I" ++ Nat.repr 7 = "I7" := rfl
  have hI8 : toString "I" ++ Nat.repr 8 = "I8" := rfl
  have hI9 : toString "I" ++ Nat.repr 9 = "I9" := rfl
  have hI10 : toString "I" ++ Nat.repr 10 = "I10" := rfl
  have hI11 : toString "I" ++ Nat.repr 11 = "I11" := rfl
  have hI12 : toString "I" ++ Nat.repr 12 = "I12" := rfl
  have hI13 : toString "I" ++ Nat.repr 13 = "I13" := rfl
  have hI14 : toString "I" ++ Nat.repr 14 = "I14" := rfl
  have hI15 : toString "I" ++ Nat.repr 15 = "I15" := rfl
  have hS0 : toString "S" ++ Nat.repr 0 = "S0" := rfl
  have hS1 : toString "S" ++ Nat.repr 1 = "S1" := rfl
  have hS2 : toString "S" ++ Nat.repr 2 = "S2" := rfl
  have hS3 : toString "S" ++ Nat.repr 3 = "S3" := rfl
  have hM2Eval : ∀ fuel a b s, evalMuxInsts lib (fuel + 1) "MUX2" [("I0", a), ("I1", b), ("S0", s)] = Bit4.mux2 a b s := by
    intro fuel a b s; unfold evalMuxInsts; dsimp only; rw [hm2]; simp [hUdp']
  have hM4Eval : ∀ fuel x0 x1 x2 x3 s0 s1,
      evalMuxInsts lib (fuel + 2) "MUX4"
        [("I0", x0), ("I1", x1), ("I2", x2), ("I3", x3), ("S0", s0), ("S1", s1)] =
        Bit4.mux2 (Bit4.mux2 x0 x1 s0) (Bit4.mux2 x2 x3 s0) s1 := by
    intro fuel x0 x1 x2 x3 s0 s1
    unfold evalMuxInsts; dsimp only; rw [hm4]
    simp [hI0, hI1, hS0, hM2Eval]
  have hM8Eval : ∀ fuel x0 x1 x2 x3 x4 x5 x6 x7 s0 s1 s2,
      evalMuxInsts lib (fuel + 3) "MUX8"
        [("I0", x0), ("I1", x1), ("I2", x2), ("I3", x3), ("I4", x4), ("I5", x5), ("I6", x6), ("I7", x7),
         ("S0", s0), ("S1", s1), ("S2", s2)] =
        Bit4.mux2 (Bit4.mux2 (Bit4.mux2 x0 x1 s0) (Bit4.mux2 x2 x3 s0) s1)
                  (Bit4.mux2 (Bit4.mux2 x4 x5 s0) (Bit4.mux2 x6 x7 s0) s1) s2 := by
    intro fuel x0 x1 x2 x3 x4 x5 x6 x7 s0 s1 s2
    unfold evalMuxInsts; dsimp only; rw [hm8]
    simp [hI0, hI1, hI2, hI3, hS0, hS1, hM4Eval, hM2Eval]
  have hM16Eval : ∀ fuel x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 s0 s1 s2 s3,
      evalMuxInsts lib (fuel + 4) "MUX16"
        [("I0", x0), ("I1", x1), ("I2", x2), ("I3", x3), ("I4", x4), ("I5", x5), ("I6", x6), ("I7", x7),
         ("I8", x8), ("I9", x9), ("I10", x10), ("I11", x11), ("I12", x12), ("I13", x13), ("I14", x14), ("I15", x15),
         ("S0", s0), ("S1", s1), ("S2", s2), ("S3", s3)] =
        Bit4.mux2 (Bit4.mux2 (Bit4.mux2 (Bit4.mux2 x0 x1 s0) (Bit4.mux2 x2 x3 s0) s1)
                             (Bit4.mux2 (Bit4.mux2 x4 x5 s0) (Bit4.mux2 x6 x7 s0) s1) s2)
                  (Bit4.mux2 (Bit4.mux2 (Bit4.mux2 x8 x9 s0) (Bit4.mux2 x10 x11 s0) s1)
                             (Bit4.mux2 (Bit4.mux2 x12 x13 s0) (Bit4.mux2 x14 x15 s0) s1) s2) s3 := by
    intro fuel x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 s0 s1 s2 s3
    unfold evalMuxInsts; dsimp only; rw [hm16]
    simp [hI0, hI1, hI2, hI3, hI4, hI5, hI6, hI7, hS0, hS1, hS2, hM8Eval, hM2Eval]
  have hIn : (toString "INIT[" ++ Nat.repr 0 ++ toString "]" = "INIT[0]") ∧
      (toString "INIT[" ++ Nat.repr 1 ++ toString "]" = "INIT[1]") ∧
      (toString "INIT[" ++ Nat.repr 2 ++ toString "]" = "INIT[2]") ∧
      (toString "INIT[" ++ Nat.repr 3 ++ toString "]" = "INIT[3]") ∧
      (toString "INIT[" ++ Nat.repr 4 ++ toString "]" = "INIT[4]") ∧
      (toString "INIT[" ++ Nat.repr 5 ++ toString "]" = "INIT[5]") ∧
      (toString "INIT[" ++ Nat.repr 6 ++ toString "]" = "INIT[6]") ∧
      (toString "INIT[" ++ Nat.repr 7 ++ toString "]" = "INIT[7]") ∧
      (toString "INIT[" ++ Nat.repr 8 ++ toString "]" = "INIT[8]") ∧
      (toString "INIT[" ++ Nat.repr 9 ++ toString "]" = "INIT[9]") ∧
      (toString "INIT[" ++ Nat.repr 10 ++ toString "]" = "INIT[10]") ∧
      (toString "INIT[" ++ Nat.repr 11 ++ toString "]" = "INIT[11]") ∧
      (toString "INIT[" ++ Nat.repr 12 ++ toString "]" = "INIT[12]") ∧
      (toString "INIT[" ++ Nat.repr 13 ++ toString "]" = "INIT[13]") ∧
      (toString "INIT[" ++ Nat.repr 14 ++ toString "]" = "INIT[14]") ∧
      (toString "INIT[" ++ Nat.repr 15 ++ toString "]" = "INIT[15]") := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b s
    simp only [VerilogPrimLib.toPrimSemantics, evalMux2FromLib]
    unfold evalMuxInsts; dsimp only; rw [hml5]; simp [hI0, hI1, hS0, hM2Eval, hmux_ite]
  · intro init a b
    simp only [VerilogPrimLib.toPrimSemantics, evalLut2FromLib, Bit4.lut2]
    unfold evalMuxInsts; dsimp only; rw [hl2]
    simp [List.range, List.range.loop, hI0, hI1, hI2, hI3, hS0, hS1, hIn, hM4Eval]
  · intro init a b c
    simp only [VerilogPrimLib.toPrimSemantics, evalLut3FromLib, Bit4.lut3]
    unfold evalMuxInsts; dsimp only; rw [hl3]
    simp [List.range, List.range.loop, hI0, hI1, hI2, hI3, hI4, hI5, hI6, hI7, hS0, hS1, hS2, hIn, hM8Eval]
  · intro init a b c d
    simp only [VerilogPrimLib.toPrimSemantics, evalLut4FromLib, Bit4.lut4]
    unfold evalMuxInsts; dsimp only; rw [hl4]
    simp [List.range, List.range.loop, hI0, hI1, hI2, hI3, hI4, hI5, hI6, hI7,
          hI8, hI9, hI10, hI11, hI12, hI13, hI14, hI15, hS0, hS1, hS2, hS3, hIn, hM16Eval]

private theorem checkAluMod_sound (m : VModParsed) (h : checkAluMod m = .ok ()) :
    ∀ mode, mode < 4 → ∀ a b d ci, evalAluFromMod m mode a b d ci = evalAluGowin mode a b d ci := by
  unfold checkAluMod at h
  rcases bind_ok_unit h with ⟨_, hAll⟩
  have ha := checkCond_ok hAll
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ha
  intro mode hmode a b d ci
  have hcase : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  · exact beq_iff_eq.mp (forall_bit4_of_all (forall_bit4_of_all (forall_bit4_of_all (forall_bit4_of_all ha.1 a) b) d) ci)
  · exact beq_iff_eq.mp (forall_bit4_of_all (forall_bit4_of_all (forall_bit4_of_all (forall_bit4_of_all ha.2.1 a) b) d) ci)
  · exact beq_iff_eq.mp (forall_bit4_of_all (forall_bit4_of_all (forall_bit4_of_all (forall_bit4_of_all ha.2.2.1 a) b) d) ci)
  · exact beq_iff_eq.mp (forall_bit4_of_all (forall_bit4_of_all (forall_bit4_of_all (forall_bit4_of_all ha.2.2.2 a) b) d) ci)

private theorem checkDffLib_sound (lib : VerilogPrimLib) (h : checkDffLib lib = .ok ()) :
    (∀ rv q d ce rst, lib.toPrimSemantics.dffSyncFn rv q d ce rst = dffSyncNextGowin rv q d ce rst) ∧
    (∀ av q ctrl, lib.toPrimSemantics.dffAsyncPh av q ctrl = dffAsyncPhaseGowin av q ctrl) ∧
    (∀ av q d ce ctrl, lib.toPrimSemantics.dffAsyncRs av q d ce ctrl = dffAsyncRiseGowin av q d ce ctrl) := by
  unfold checkDffLib at h
  dsimp only at h
  rcases bind_ok_unit h with ⟨hRE, h⟩
  rcases bind_ok_unit h with ⟨hSE, h⟩
  rcases bind_ok_unit h with ⟨hCE, hPE⟩
  rcases bind_ok_unit hRE with ⟨_, hRE'⟩
  rcases bind_ok_unit hSE with ⟨_, hSE'⟩
  rcases bind_ok_unit hCE with ⟨_, hCE⟩
  rcases bind_ok_unit hCE with ⟨hCEp, hCEr⟩
  rcases bind_ok_unit hPE with ⟨_, hPE⟩
  rcases bind_ok_unit hPE with ⟨hPEp, hPEr⟩
  refine ⟨?_, ?_, ?_⟩
  · intro rv q d ce rst
    cases rv
    · exact beq_iff_eq.mp (forall_bit4_of_all (forall_bit4_of_all (forall_bit4_of_all (forall_bit4_of_all (checkCond_ok hRE') q) d) ce) rst)
    · exact beq_iff_eq.mp (forall_bit4_of_all (forall_bit4_of_all (forall_bit4_of_all (forall_bit4_of_all (checkCond_ok hSE') q) d) ce) rst)
  · intro av q ctrl
    cases av
    · exact beq_iff_eq.mp (forall_bit4_of_all (forall_bit4_of_all (checkCond_ok hCEp) q) ctrl)
    · exact beq_iff_eq.mp (forall_bit4_of_all (forall_bit4_of_all (checkCond_ok hPEp) q) ctrl)
  · intro av q d ce ctrl
    cases av
    · exact beq_iff_eq.mp (forall_bit4_of_all (forall_bit4_of_all (forall_bit4_of_all (forall_bit4_of_all (checkCond_ok hCEr) q) d) ce) ctrl)
    · exact beq_iff_eq.mp (forall_bit4_of_all (forall_bit4_of_all (forall_bit4_of_all (forall_bit4_of_all (checkCond_ok hPEr) q) d) ce) ctrl)

private theorem evalVStmt_seq1 (env nb : VEnv) (s : VStmt) :
    evalVStmt env nb (.seq [s]) = evalVStmt env nb s := by
  rw [evalVStmt, evalVStmtSeq]; simp only [evalVStmtSeq]

private theorem evalVStmt_seq2 (env nb : VEnv) (s1 s2 : VStmt) :
    evalVStmt env nb (.seq [s1, s2]) =
      let p1 := evalVStmt env nb s1
      evalVStmt p1.1 p1.2 s2 := by
  rw [evalVStmt, evalVStmtSeq]; dsimp only; rw [evalVStmtSeq]; simp only [evalVStmtSeq]

private theorem evalVStmt_seq4 (env nb : VEnv) (s1 s2 s3 s4 : VStmt) :
    evalVStmt env nb (.seq [s1, s2, s3, s4]) =
      let p1 := evalVStmt env nb s1
      let p2 := evalVStmt p1.1 p1.2 s2
      let p3 := evalVStmt p2.1 p2.2 s3
      evalVStmt p3.1 p3.2 s4 := by
  rw [evalVStmt, evalVStmtSeq]; dsimp only; rw [evalVStmtSeq]; dsimp only
  rw [evalVStmtSeq]; dsimp only; rw [evalVStmtSeq]; simp only [evalVStmtSeq]

private theorem evalVStmt_ifElse (env nb : VEnv) (c : VExpr) (t e : VStmt) :
    evalVStmt env nb (.ifElse c t e) =
      if verilogIsTrue (evalVExpr env c) then evalVStmt env nb t else evalVStmt env nb e := by
  rw [evalVStmt]

private theorem evalVStmt_noop (env nb : VEnv) :
    evalVStmt env nb .noop = (env, nb) := by
  rw [evalVStmt]

private theorem evalVStmt_block (env nb : VEnv) (lhs : VLhs) (rhs : VExpr) :
    evalVStmt env nb (.blockAssign lhs rhs) = (writeVLhs env env lhs (evalVExpr env rhs), nb) := by
  rw [evalVStmt]

private theorem evalVStmt_nonblock (env nb : VEnv) (lhs : VLhs) (rhs : VExpr) :
    evalVStmt env nb (.nonblockAssign lhs rhs) = (env, writeVLhs env nb lhs (evalVExpr env rhs)) := by
  rw [evalVStmt]

private theorem checkRam16Mod_sound (m : VModParsed) (h : checkRam16Mod m = .ok ()) :
    (∀ mem rad, mem.size = 64 → rad.size = 4 → evalRam16RdFromMod m mem rad = ram16Read mem rad) ∧
    (∀ mem wre wad di, mem.size = 64 → wad.size = 4 → di.size = 4 →
      evalRam16WrFromMod m mem wre wad di = ram16WriteGowin mem wre wad di) := by
  have hc := checkCond_ok h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨⟨_, hass⟩, halw⟩
  have hfa0 : findAssign? m (.bitSel "DO" (.lit (Bit4.natToBits 32 0))) = some (.bitSel (.var "mem0") (.var "RAD")) := by
    simp only [findAssign?, hass]; decide
  have hfa1 : findAssign? m (.bitSel "DO" (.lit (Bit4.natToBits 32 1))) = some (.bitSel (.var "mem1") (.var "RAD")) := by
    simp only [findAssign?, hass]; decide
  have hfa2 : findAssign? m (.bitSel "DO" (.lit (Bit4.natToBits 32 2))) = some (.bitSel (.var "mem2") (.var "RAD")) := by
    simp only [findAssign?, hass]; decide
  have hfa3 : findAssign? m (.bitSel "DO" (.lit (Bit4.natToBits 32 3))) = some (.bitSel (.var "mem3") (.var "RAD")) := by
    simp only [findAssign?, hass]; decide
  have hrepack_id : ∀ mem : Array Bit4, mem.size = 64 →
      let (m0, m1, m2, m3) := unpackRam16 mem
      repackRam16 m0 m1 m2 m3 = mem := by
    intro mem hmem
    dsimp only
    apply Array.ext
    · simp [repackRam16, hmem]
    · intro i h1 h2
      have hi64 : i < 64 := by simpa [repackRam16] using h1
      have hi16 : i / 4 < 16 := by omega
      simp only [repackRam16, unpackRam16, Array.getElem_ofFn]
      have hm4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases hm4 with hm | hm | hm | hm
      · simp [hm, hi16, h2, Array.getD, show i / 4 * 4 = i by omega]
      · simp [hm, hi16, h2, Array.getD, show i / 4 * 4 + 1 = i by omega]
      · simp [hm, hi16, h2, Array.getD, show i / 4 * 4 + 2 = i by omega]
      · simp [hm, hi16, h2, Array.getD, show i / 4 * 4 + 3 = i by omega]
  constructor
  · intro mem rad hmem hrad
    unfold evalRam16RdFromMod ram16Read
    cases hradN : Bit4.bitsToOptionNat rad with
    | none =>
      apply Array.ext
      · simp [Bit4.allX]
      · intro k h1 h2
        have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at h1; omega
        rcases hk with rfl | rfl | rfl | rfl
        · simp [hfa0, evalVExpr, vDynBitSelect, hradN, Bit4.allX, vEnvGet, vEnvGet?]
        · simp [hfa1, evalVExpr, vDynBitSelect, hradN, Bit4.allX, vEnvGet, vEnvGet?]
        · simp [hfa2, evalVExpr, vDynBitSelect, hradN, Bit4.allX, vEnvGet, vEnvGet?]
        · simp [hfa3, evalVExpr, vDynBitSelect, hradN, Bit4.allX, vEnvGet, vEnvGet?]
    | some aVal =>
      have halt : aVal < 16 := by simpa [hrad] using bitsToOptionNat_lt hradN
      have hmod : aVal % 16 = aVal := Nat.mod_eq_of_lt halt
      apply Array.ext
      · simp
      · intro k h1 h2
        have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at h1; omega
        rcases hk with rfl | rfl | rfl | rfl
        · simp [hfa0, evalVExpr, vDynBitSelect, hradN, unpackRam16, Array.getD, halt, hmod, vEnvGet, vEnvGet?]
        · simp [hfa1, evalVExpr, vDynBitSelect, hradN, unpackRam16, Array.getD, halt, hmod, vEnvGet, vEnvGet?]
        · simp [hfa2, evalVExpr, vDynBitSelect, hradN, unpackRam16, Array.getD, halt, hmod, vEnvGet, vEnvGet?]
        · simp [hfa3, evalVExpr, vDynBitSelect, hradN, unpackRam16, Array.getD, halt, hmod, vEnvGet, vEnvGet?]
  · intro mem wre wad di hmem hwad hdi
    unfold evalRam16WrFromMod ram16WriteGowin
    rw [halw]
    dsimp only [expectedRam16AlwaysBody]
    rw [evalVStmt_seq1, evalVStmt_ifElse]
    have hwreV : evalVExpr [("mem0", (unpackRam16 mem).1), ("mem1", (unpackRam16 mem).2.1),
        ("mem2", (unpackRam16 mem).2.2.1), ("mem3", (unpackRam16 mem).2.2.2),
        ("WRE", #[wre]), ("WAD", wad), ("DI", di)] (.var "WRE") = #[wre] := by
      simp [evalVExpr, vEnvGet, vEnvGet?]
    rw [hwreV]
    cases wre with
    | one =>
      have hvt1 : verilogIsTrue #[Bit4.one] = true := by simp [verilogIsTrue]
      have hn0 : Bit4.bitsToOptionNat (Bit4.natToBits 32 0) = some 0 := bitsToOptionNat_natToBits 32 0 (by decide)
      have hn1 : Bit4.bitsToOptionNat (Bit4.natToBits 32 1) = some 1 := bitsToOptionNat_natToBits 32 1 (by decide)
      have hn2 : Bit4.bitsToOptionNat (Bit4.natToBits 32 2) = some 2 := bitsToOptionNat_natToBits 32 2 (by decide)
      have hn3 : Bit4.bitsToOptionNat (Bit4.natToBits 32 3) = some 3 := bitsToOptionNat_natToBits 32 3 (by decide)
      have hopt1 : ∀ {α : Type} (x : α) (y : Option α), (some x <|> y) = some x := fun _ _ => rfl
      have hopt0 : ∀ {α : Type} (y : Option α), (none <|> y) = y := fun _ => rfl
      rw [hvt1]; simp only [↓reduceIte, evalVStmt_seq4]
      simp only [evalVStmt_nonblock, evalVExpr, writeVLhs, vEnvGet?, vEnvGet, vEnvSet,
                 vDynBitSelect, commitNB, vEnvGet?_append, hn0, hn1, hn2, hn3,
                 String.reduceEq, beq_iff_eq, ↓reduceIte, hopt1, hopt0, Option.getD]
      have hget0 : ∀ b : Bit4, #[b].getD 0 .x = b := fun _ => rfl
      simp only [hget0]
      cases hwadN : Bit4.bitsToOptionNat wad with
      | none =>
        simpa [vWriteBit, hwadN] using hrepack_id mem hmem
      | some aVal =>
        dsimp only
        have halt : aVal < 16 := by simpa [hwad] using bitsToOptionNat_lt hwadN
        have hmod : aVal % 16 = aVal := Nat.mod_eq_of_lt halt
        have hset4 : ∀ (i : Nat) (hi : i < 64),
            ((((mem.set! (aVal * 4 + 0) (di.getD 0 .x)).set! (aVal * 4 + 1) (di.getD 1 .x)).set!
              (aVal * 4 + 2) (di.getD 2 .x)).set! (aVal * 4 + 3) (di.getD 3 .x))[i]'(by simp [Array.set!, hmem, hi]) =
            if i / 4 = aVal then di.getD (i % 4) .x else mem[i]'(by omega) := by
          intro i hi
          have hs0 : aVal * 4 + 0 < mem.size := by omega
          have hs1 : aVal * 4 + 1 < mem.size := by omega
          have hs2 : aVal * 4 + 2 < mem.size := by omega
          have hs3 : aVal * 4 + 3 < mem.size := by omega
          simp only [Array.set!, Array.setIfInBounds, Array.size_set, hs0, hs1, hs2, hs3, ↓reduceDIte]
          by_cases h3 : aVal * 4 + 3 = i
          · subst h3; rw [Array.getElem_set_self]
            simp [show (aVal * 4 + 3) / 4 = aVal by omega, show (aVal * 4 + 3) % 4 = 3 by omega]
          · rw [Array.getElem_set_ne (by simp [Array.size_set, hs3]) (by simp [Array.size_set, hmem, hi]) h3]
            by_cases h2 : aVal * 4 + 2 = i
            · subst h2; rw [Array.getElem_set_self]
              simp [show (aVal * 4 + 2) / 4 = aVal by omega, show (aVal * 4 + 2) % 4 = 2 by omega]
            · rw [Array.getElem_set_ne (by simp [Array.size_set, hs2]) (by simp [Array.size_set, hmem, hi]) h2]
              by_cases h1 : aVal * 4 + 1 = i
              · subst h1; rw [Array.getElem_set_self]
                simp [show (aVal * 4 + 1) / 4 = aVal by omega, show (aVal * 4 + 1) % 4 = 1 by omega]
              · rw [Array.getElem_set_ne (by simp [Array.size_set, hs1]) (by simp [Array.size_set, hmem, hi]) h1]
                by_cases h0 : aVal * 4 + 0 = i
                · subst h0; rw [Array.getElem_set_self]
                  simp
                · rw [Array.getElem_set_ne hs0 (by omega) h0]
                  have hne : i / 4 ≠ aVal := by omega
                  simp [hne]
        apply Array.ext
        · simp [repackRam16, Array.set!, hmem]
        · intro i h1 h2
          have hi64 : i < 64 := by simpa [repackRam16] using h1
          have hi16 : i / 4 < 16 := by omega
          rw [show ((((mem.set! (aVal % 16 * 4) (di.getD 0 .x)).set! (aVal % 16 * 4 + 1) (di.getD 1 .x)).set!
                (aVal % 16 * 4 + 2) (di.getD 2 .x)).set! (aVal % 16 * 4 + 3) (di.getD 3 .x))[i]'h2 =
              if i / 4 = aVal then di.getD (i % 4) .x else mem[i]'(by omega) by
            simpa [hmod] using hset4 i hi64]
          simp only [repackRam16, unpackRam16, vWriteBit, hwadN, Array.size_ofFn, halt,
                     ↓reduceIte, Array.getElem_ofFn]
          have hsetK : ∀ (k : Nat),
              ((Array.ofFn (n := 16) fun a => mem.getD (a.val * 4 + k) .x).set! aVal (di.getD k .x)).getD (i / 4) .x =
                if i / 4 = aVal then di.getD k .x else mem.getD (i / 4 * 4 + k) .x := by
            intro k
            by_cases heq : i / 4 = aVal
            · subst heq; simp [Array.getD, Array.set!, Array.setIfInBounds, halt]
            · simp [heq, Array.getD, Array.set!, Array.setIfInBounds, halt, hi16,
                    Array.getElem_set_ne, Ne.symm heq]
          have hm4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
          have him : i < mem.size := by omega
          rcases hm4 with hm | hm | hm | hm
          · rw [hm, hsetK 0]; by_cases heq : i / 4 = aVal <;> simp [heq, Array.getD, him, show i / 4 * 4 = i by omega]
          · rw [hm, hsetK 1]; by_cases heq : i / 4 = aVal <;> simp [heq, Array.getD, him, show i / 4 * 4 + 1 = i by omega]
          · rw [hm, hsetK 2]; by_cases heq : i / 4 = aVal <;> simp [heq, Array.getD, him, show i / 4 * 4 + 2 = i by omega]
          · rw [hm, hsetK 3]; by_cases heq : i / 4 = aVal <;> simp [heq, Array.getD, him, show i / 4 * 4 + 3 = i by omega]
    | zero =>
      have hf : verilogIsTrue #[Bit4.zero] = false := by simp [verilogIsTrue]
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, evalVStmt_noop]
      simpa [commitNB, vEnvGet, vEnvGet?] using hrepack_id mem hmem
    | x =>
      have hf : verilogIsTrue #[Bit4.x] = false := by simp [verilogIsTrue]
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, evalVStmt_noop]
      simpa [commitNB, vEnvGet, vEnvGet?] using hrepack_id mem hmem
    | z =>
      have hf : verilogIsTrue #[Bit4.z] = false := by simp [verilogIsTrue]
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, evalVStmt_noop]
      simpa [commitNB, vEnvGet, vEnvGet?] using hrepack_id mem hmem

/-! ## 5. Soundness of Wide Memories (`pROM`, `SDPB`, `SDPX9B`) -/

private theorem vSlice_eq_extract (v : VVal) (hi lo : Nat) (hhi : hi < v.size) (hlo : lo ≤ hi) :
    vSlice v hi lo = v.extract lo (hi + 1) := by
  apply Array.ext
  · simp [vSlice, Array.size_extract]; omega
  · intro i h1 h2
    simp only [vSlice, Array.getElem_ofFn, Array.getElem_extract, Array.getD]
    have hlt : lo + i < v.size := by simp [vSlice] at h1; omega
    simp [hlt]

private theorem evalVStmt_checkCaseMap (env : VEnv) (scrutVar targetVar : String)
    (req : List (Nat × Nat)) (s : VStmt)
    (hcm : checkCaseMap scrutVar targetVar req s = true)
    (k val : Nat) (hk : k < 2 ^ 32)
    (hscrut : vEnvGet env scrutVar = Bit4.natToBits 32 k)
    (hreq : req.find? (fun p => p.1 == k) = some (k, val))
    (htarget : ∃ cur, vEnvGet? env targetVar = some cur ∧ cur.size = 32) :
    evalVStmt env [] s = (vEnvSet env targetVar (Bit4.natToBits 32 val), []) := by
  cases s with
  | caseStmt scrut arms defBr =>
    cases scrut with
    | var sv =>
      simp only [checkCaseMap, Bool.and_eq_true, beq_iff_eq] at hcm
      rcases hcm with ⟨rfl, harus⟩
      have hfb := checkCaseArmsAux_findBody env targetVar req [] arms defBr harus k val hk hreq (by simp)
      rw [evalVStmt]
      have hscrutE : evalVExpr env (.var sv) = Bit4.natToBits 32 k := by simpa [evalVExpr] using hscrut
      rw [hscrutE]
      exact evalVStmt_of_isConstAssignTo env targetVar val _ hfb htarget
    | _ => simp [checkCaseMap] at hcm
  | _ => simp [checkCaseMap] at hcm

private theorem evalCombAlways_of_no_nb (env : VEnv) (s : VStmt) (env' : VEnv)
    (h : evalVStmt env [] s = (env', [])) :
    evalCombAlways env s = env' := by
  simp [evalCombAlways, h, commitNB]

private theorem evalVExpr_var_eq (env : VEnv) (k : String) :
    evalVExpr env (.var k) = vEnvGet env k := rfl

private theorem vEnvGet_set_self (env : VEnv) (k : String) (v : VVal) :
    vEnvGet (vEnvSet env k v) k = v := by
  simp [vEnvGet, vEnvSet, vEnvGet?]

private theorem vEnvGet_set_ne (env : VEnv) (k k' : String) (v : VVal) (hne : (k' == k) = false) :
    vEnvGet (vEnvSet env k v) k' = vEnvGet env k' := by
  simp [vEnvGet, vEnvSet, vEnvGet?_cons_ne hne]

private theorem vEnvGet_commitNB_of_get?_some (env nb : VEnv) (k : String) (v : VVal)
    (h : vEnvGet? nb k = some v) :
    vEnvGet (commitNB env nb) k = v := by
  simp [vEnvGet, commitNB, vEnvGet?_append, h]

private theorem vEnvGet_commitNB_of_get?_none (env nb : VEnv) (k : String)
    (h : vEnvGet? nb k = none) :
    vEnvGet (commitNB env nb) k = vEnvGet env k := by
  simp [vEnvGet, commitNB, vEnvGet?_append, h]

private theorem evalPromSyncClk_sound (env : VEnv) (bw : Nat) (bp memT : VVal) (ce rst : Bit4)
    (hbw1 : 1 ≤ bw) (hbw32 : bw ≤ 32) (hbp : bp.size = bw)
    (hgrstn : vEnvGet env "grstn" = #[.one])
    (hrst : vEnvGet env "RESET" = #[rst])
    (hoce : vEnvGet env "OCE" = #[.zero])
    (hce : vEnvGet env "CE" = #[ce])
    (hbwE : vEnvGet env "BIT_WIDTH" = Bit4.natToBits 32 bw)
    (hbpE : vEnvGet env "bp_reg_sync" = vResize 32 bp)
    (hmemTE : vEnvGet env "mem_t" = memT) :
    let (eClk, nbClk) := evalVStmt env [] expectedPromSyncClk
    let envAfterClk := commitNB eClk nbClk
    (vEnvGet envAfterClk "bp_reg_sync").size = 32 ∧
    vSlice (vEnvGet envAfterClk "bp_reg_sync") (bw - 1) 0 =
      match rst with
      | .one => Array.replicate bw .zero
      | _ => match ce with
        | .one => vSlice memT (bw - 1) 0
        | _ => bp := by
  dsimp only
  unfold expectedPromSyncClk
  rw [evalVStmt_seq1, evalVStmt_ifElse]
  have hng : evalVExpr env (.unOp .logNot (.var "grstn")) = #[.zero] := by
    simp [evalVExpr, hgrstn, vLogNot]
  have hf0 : verilogIsTrue #[Bit4.zero] = false := by simp [verilogIsTrue]
  have ht1 : verilogIsTrue #[Bit4.one] = true := by simp [verilogIsTrue]
  have hfx : verilogIsTrue #[Bit4.x] = false := by simp [verilogIsTrue]
  have hfz : verilogIsTrue #[Bit4.z] = false := by simp [verilogIsTrue]
  rw [hng, hf0]; simp only [Bool.false_eq_true, ↓reduceIte]
  simp only [evalVStmt_ifElse, evalVExpr_var_eq, hrst]
  have hszBp : (vResize 32 bp).size = 32 := by simp [vResize]
  have hsz32z : (Bit4.natToBits 32 0).size = 32 := by simp [Bit4.natToBits]
  cases rst with
  | one =>
    simp only [ht1, ↓reduceIte, evalVStmt_seq2, evalVStmt_nonblock, evalVExpr]
    have hnb : vEnvGet? (writeVLhs env (writeVLhs env [] (.var "pl_reg_sync") (Bit4.natToBits 32 0))
        (.var "bp_reg_sync") (Bit4.natToBits 32 0)) "bp_reg_sync" = some (Bit4.natToBits 32 0) := by
      have hdisj : vEnvGet? (writeVLhs env [] (.var "pl_reg_sync") (Bit4.natToBits 32 0)) "bp_reg_sync" = none :=
        writeVLhs_disjoint env [] (.var "pl_reg_sync") _ "bp_reg_sync" (by decide)
      have hget : vEnvGet? env "bp_reg_sync" = some (vResize 32 bp) := by
        cases h : vEnvGet? env "bp_reg_sync" with
        | none => simp [vEnvGet, h] at hbpE; have := congrArg Array.size hbpE; simp [vResize] at this
        | some v => simp [vEnvGet, h] at hbpE; subst hbpE; rfl
      unfold writeVLhs
      have hopt0 : (none <|> some (vResize 32 bp)) = some (vResize 32 bp) := rfl
      rw [hdisj, hget, hopt0]
      simp [vEnvSet, vEnvGet?, hszBp, vResize_of_size hsz32z]
    rw [vEnvGet_commitNB_of_get?_some _ _ _ _ hnb]
    refine ⟨hsz32z, ?_⟩
    apply Array.ext
    · simp [vSlice]; omega
    · intro i h1 h2
      have hibw : i < bw := by simp at h2; exact h2
      have hi32 : i < 32 := by omega
      simp [vSlice, Bit4.natToBits, Array.getD, hi32, Nat.zero_testBit, Bit4.ofBool]
  | zero | x | z =>
    simp only [hf0, hfx, hfz, Bool.false_eq_true, ↓reduceIte, evalVStmt_seq2,
               evalVStmt_ifElse, evalVExpr_var_eq, hoce, evalVStmt_noop, hce]
    cases ce with
    | one =>
      simp only [ht1, ↓reduceIte, evalVStmt_seq1, evalVStmt_nonblock]
      have hhiE : evalVExpr env (.binOp .sub (.var "BIT_WIDTH") (.lit (Bit4.natToBits 32 1))) =
          Bit4.natToBits 32 (bw - 1) := by
        have h2p32 : 32 < 2 ^ 32 := Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6) (Nat.pow_le_pow_right (by omega) (by omega : 6 ≤ 32))
        have hbwLt : bw < 2 ^ 32 := by omega
        have h1Lt : 1 < 2 ^ 32 := by omega
        have hszBw : (Bit4.natToBits 32 bw).size = 32 := by simp [Bit4.natToBits]
        have hsz1 : (Bit4.natToBits 32 1).size = 32 := by simp [Bit4.natToBits]
        simp only [evalVExpr, hbwE, vSub, hszBw, hsz1, Nat.max_self,
                   vResize_of_size hszBw, vResize_of_size hsz1,
                   bitsToOptionNat_natToBits 32 bw hbwLt,
                   bitsToOptionNat_natToBits 32 1 h1Lt]
        apply congrArg (Bit4.natToBits 32)
        rw [Nat.mod_eq_of_lt h1Lt, Nat.add_sub_assoc hbw1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hloE : evalVExpr env (.lit (Bit4.natToBits 32 0)) = Bit4.natToBits 32 0 := rfl
      have hhiN : Bit4.bitsToOptionNat (Bit4.natToBits 32 (bw - 1)) = some (bw - 1) :=
        bitsToOptionNat_natToBits 32 (bw - 1) (Nat.lt_of_lt_of_le (by omega : bw - 1 < 2 ^ 6) (Nat.pow_le_pow_right (by omega) (by omega : 6 ≤ 32)))
      have hloN : Bit4.bitsToOptionNat (Bit4.natToBits 32 0) = some 0 :=
        bitsToOptionNat_natToBits 32 0 (by decide)
      have hrhs : evalVExpr env (.dynPartSel (.var "mem_t")
          (.binOp .sub (.var "BIT_WIDTH") (.lit (Bit4.natToBits 32 1))) (.lit (Bit4.natToBits 32 0))) =
          vSlice memT (bw - 1) 0 := by
        rw [evalVExpr, evalVExpr_var_eq, hmemTE, hhiE, hloE, hhiN, hloN]
      have hget : vEnvGet? env "bp_reg_sync" = some (vResize 32 bp) := by
        cases h : vEnvGet? env "bp_reg_sync" with
        | none => simp [vEnvGet, h] at hbpE; have := congrArg Array.size hbpE; simp [vResize] at this
        | some v => simp [vEnvGet, h] at hbpE; subst hbpE; rfl
      have hnb : vEnvGet? (writeVLhs env []
          (.dynPartSel "bp_reg_sync" (.binOp .sub (.var "BIT_WIDTH") (.lit (Bit4.natToBits 32 1)))
            (.lit (Bit4.natToBits 32 0))) (vSlice memT (bw - 1) 0)) "bp_reg_sync" =
          some (vWriteSlice (vResize 32 bp) (vSlice memT (bw - 1) 0) (bw - 1) 0) := by
        unfold writeVLhs
        rw [hhiE, hloE, hhiN, hloN]
        have hopt0 : (none <|> some (vResize 32 bp)) = some (vResize 32 bp) := rfl
        simp [vEnvGet?, hget, hopt0, vEnvSet]
      rw [hrhs, vEnvGet_commitNB_of_get?_some _ _ _ _ hnb]
      refine ⟨by simp [vWriteSlice, hszBp], ?_⟩
      exact vSlice_vWriteSlice_prefix (by rw [hszBp]; omega) (by simp [vSlice])
    | zero | x | z =>
      simp only [hf0, hfx, hfz, Bool.false_eq_true, ↓reduceIte]
      rw [vEnvGet_commitNB_of_get?_none _ _ _ rfl, hbpE]
      exact ⟨hszBp, vSlice_vResize_prefix (by omega) (by omega)⟩

private def strToNat (s : String) : Nat :=
  s.toList.foldl (fun acc c => acc * 256 + (c.toNat % 256)) 0

private theorem strToNat_testBit_aux (cs : List Char) (acc : Nat) (j : Nat) :
    (cs.foldl (fun a c => a * 256 + (c.toNat % 256)) acc).testBit j =
      if hj : j < cs.length * 8 then
        ((cs[cs.length - 1 - j / 8]'(by omega)).toNat % 256).testBit (j % 8)
      else acc.testBit (j - cs.length * 8) := by
  induction cs generalizing acc with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    by_cases hj : j < rest.length * 8
    · have hj' : j < (rest.length + 1) * 8 := by omega
      simp only [hj, hj', ↓reduceDIte]
      have hidx : rest.length + 1 - 1 - j / 8 = (rest.length - 1 - j / 8) + 1 := by omega
      simp only [hidx, List.getElem_cons_succ]
    · by_cases hj' : j < (rest.length + 1) * 8
      · simp only [hj, hj', ↓reduceDIte]
        have hdiv : j / 8 = rest.length := by omega
        have hidx0 : rest.length + 1 - 1 - j / 8 = 0 := by omega
        have hsub : j - rest.length * 8 = j % 8 := by omega
        have hmodlt : c.toNat % 256 < 2 ^ 8 := by omega
        have hcomm : acc * 256 + c.toNat % 256 = c.toNat % 256 + acc * 2 ^ 8 := by omega
        rw [hcomm, testBit_add_mul_two_pow _ _ 8 _ hmodlt]
        have hlt8 : j % 8 < 8 := Nat.mod_lt j (by decide)
        simp only [hsub, hlt8, ↓reduceIte, hidx0, List.getElem_cons_zero]
      · simp only [hj, hj', ↓reduceDIte]
        have hmodlt : c.toNat % 256 < 2 ^ 8 := by omega
        have hcomm : acc * 256 + c.toNat % 256 = c.toNat % 256 + acc * 2 ^ 8 := by omega
        rw [hcomm, testBit_add_mul_two_pow _ _ 8 _ hmodlt]
        have hge8 : ¬(j - rest.length * 8 < 8) := by omega
        simp only [hge8, ↓reduceIte]
        congr 1; omega

private theorem bitsToOptionNat_strToVVal (s : String) :
    Bit4.bitsToOptionNat (strToVVal s) = some (strToNat s) := by
  apply bitsToOptionNat_of_spec
  · intro j hj
    have hj' : j < s.toList.length * 8 := by simpa [strToVVal] using hj
    have htb := strToNat_testBit_aux s.toList 0 j
    simp only [hj', ↓reduceDIte] at htb
    simp only [strToVVal, Array.getElem_ofFn, List.size_toArray, strToNat, htb]
    have hbi : s.toList.length - 1 - j / 8 < s.toList.length := by omega
    simp only [Array.getD, List.size_toArray, hbi, ↓reduceDIte]
    have hgetArr : s.toList.toArray.getInternal (s.toList.length - 1 - j / 8) (by simp [hbi]) =
        s.toList[s.toList.length - 1 - j / 8] := rfl
    rw [hgetArr]
    have hbit : (((s.toList[s.toList.length - 1 - j / 8]).toNat >>> (j % 8) &&& 1) == 1) =
        ((s.toList[s.toList.length - 1 - j / 8]).toNat % 256).testBit (j % 8) := by
      have htb1 : (((s.toList[s.toList.length - 1 - j / 8]).toNat >>> (j % 8) &&& 1) == 1) =
          (s.toList[s.toList.length - 1 - j / 8]).toNat.testBit (j % 8) := by simp [Nat.testBit]
      rw [htb1, show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
      have hlt8 : j % 8 < 8 := Nat.mod_lt _ (by decide)
      simp [hlt8]
    rw [hbit]
  · intro j hj
    have hj' : ¬(j < s.toList.length * 8) := by simp [strToVVal] at hj; omega
    have htb := strToNat_testBit_aux s.toList 0 j
    simp only [hj', ↓reduceDIte, Nat.zero_testBit] at htb
    exact htb

private theorem vLogEq_str (s1 s2 : String) :
    vLogEq (strToVVal s1) (strToVVal s2) = #[Bit4.ofBool (strToNat s1 == strToNat s2)] := by
  have h1 := bitsToOptionNat_strToVVal s1
  have h2 := bitsToOptionNat_strToVVal s2
  have hr1 : Bit4.bitsToOptionNat (vResize (max (strToVVal s1).size (strToVVal s2).size) (strToVVal s1)) = some (strToNat s1) :=
    (bitsToOptionNat_vResize_ge (Nat.le_max_left _ _)).trans h1
  have hr2 : Bit4.bitsToOptionNat (vResize (max (strToVVal s1).size (strToVVal s2).size) (strToVVal s2)) = some (strToNat s2) :=
    (bitsToOptionNat_vResize_ge (Nat.le_max_right _ _)).trans h2
  simp only [vLogEq, hr1, hr2]

private theorem vLogEq_bit (a b : Bit4) :
    vLogEq #[a] #[b] = match a, b with
      | .zero, .zero => #[.one] | .one, .one => #[.one]
      | .zero, .one => #[.zero] | .one, .zero => #[.zero]
      | _, _ => #[.x] := by
  have hsz : ∀ v : Bit4, (#[v]).size = 1 := fun _ => rfl
  have hn0 : Bit4.bitsToOptionNat #[Bit4.zero] = some 0 := bitsToOptionNat_natToBits 1 0 (by decide)
  have hn1 : Bit4.bitsToOptionNat #[Bit4.one] = some 1 := bitsToOptionNat_natToBits 1 1 (by decide)
  have hnx : Bit4.bitsToOptionNat #[Bit4.x] = none := by rw [bitsToOptionNat_none_iff]; exact ⟨0, by decide, Or.inl rfl⟩
  have hnz : Bit4.bitsToOptionNat #[Bit4.z] = none := by rw [bitsToOptionNat_none_iff]; exact ⟨0, by decide, Or.inr rfl⟩
  cases a <;> cases b <;>
    simp [vLogEq, hsz, vResize_of_size (hsz _), hn0, hn1, hnx, hnz, Bit4.ofBool]

private theorem vIte_one (t e : VVal) (h : t.size = e.size) :
    vIte #[.one] t e = t := by
  have h1 : (#[Bit4.one].any (· == .one)) = true := by simp
  simp only [vIte, h1, ↓reduceIte, h, Nat.max_self, vResize_of_size h]

private theorem evalSyncResetMux_do (env : VEnv) (rstMuxBody : VStmt) (doExpr : VExpr)
    (bpSyncVal : VVal) (w : Nat) (hw1 : 1 < w) (hsz : bpSyncVal.size = w)
    (hrm : ∃ tBr, rstMuxBody = .seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) tBr expectedSyncResetMuxElse])
    (hdo : doExpr = .ite (.binOp .caseEq (.var "READ_MODE") (.lit #[.zero])) (.var "bp_reg") (.var "pl_reg") ∨
           doExpr = .ite (.binOp .logEq (.var "READ_MODE") (.lit #[.zero])) (.var "bp_reg") (.var "pl_reg"))
    (hmode : vEnvGet env "RESET_MODE" = strToVVal "SYNC")
    (hrm0 : vEnvGet env "READ_MODE" = #[.zero])
    (hbps : vEnvGet env "bp_reg_sync" = bpSyncVal)
    (hbpSz : (vEnvGet env "bp_reg").size = w)
    (hplSz : (vEnvGet env "pl_reg").size = w) :
    evalVExpr (evalCombAlways env rstMuxBody) doExpr = bpSyncVal := by
  rcases hrm with ⟨tBr, rfl⟩
  have hneV : vLogEq (strToVVal "SYNC") (strToVVal "ASYNC") = #[.zero] := by
    rw [vLogEq_str]; decide
  have hne : verilogIsTrue (vLogEq (strToVVal "SYNC") (strToVVal "ASYNC")) = false := by
    rw [hneV]; simp [verilogIsTrue]
  have hcond : evalVExpr env (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) =
      vLogEq (strToVVal "SYNC") (strToVVal "ASYNC") := by
    simp [evalVExpr, hmode]
  have hgetBp : vEnvGet? env "bp_reg" = some (vEnvGet env "bp_reg") := by
    cases h : vEnvGet? env "bp_reg" with
    | none => simp [vEnvGet, h] at hbpSz; omega
    | some v => simp [vEnvGet, h]
  have hgetPl : vEnvGet? env "pl_reg" = some (vEnvGet env "pl_reg") := by
    cases h : vEnvGet? env "pl_reg" with
    | none => simp [vEnvGet, h] at hplSz; omega
    | some v => simp [vEnvGet, h]
  have heval : evalVStmt env [] (.seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) tBr expectedSyncResetMuxElse]) =
      let nb1 := writeVLhs env [] (.var "bp_reg") bpSyncVal
      (env, writeVLhs env nb1 (.var "pl_reg") (vEnvGet env "pl_reg_sync")) := by
    rw [evalVStmt_seq1, evalVStmt_ifElse, hcond, hne]
    simp only [Bool.false_eq_true, ↓reduceIte, expectedSyncResetMuxElse, evalVStmt_seq2,
               evalVStmt_nonblock, evalVExpr_var_eq, hbps]
  have hnbBp : vEnvGet? (evalVStmt env [] (.seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) tBr expectedSyncResetMuxElse])).2 "bp_reg" =
      some bpSyncVal := by
    rw [heval]
    dsimp only
    have hneq : ("bp_reg" == "pl_reg") = false := by decide
    have hwr1 : writeVLhs env [] (.var "bp_reg") bpSyncVal = [("bp_reg", bpSyncVal)] := by
      unfold writeVLhs
      have hopt0 : (none <|> vEnvGet? env "bp_reg") = vEnvGet? env "bp_reg" := rfl
      rw [vEnvGet?, hopt0, hgetBp]
      simp [vEnvSet, hbpSz, vResize_of_size hsz]
    rw [hwr1]
    unfold writeVLhs
    cases (vEnvGet? [("bp_reg", bpSyncVal)] "pl_reg" <|> vEnvGet? env "pl_reg") <;>
      simp [vEnvSet, vEnvGet?_cons_ne hneq, vEnvGet?]
  have hnbPlSz : (vEnvGet (evalCombAlways env (.seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) tBr expectedSyncResetMuxElse])) "pl_reg").size = w := by
    have he1 : (evalVStmt env [] (.seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) tBr expectedSyncResetMuxElse])).1 = env := by
      rw [heval]
    have hnbPl : vEnvGet? (evalVStmt env [] (.seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) tBr expectedSyncResetMuxElse])).2 "pl_reg" =
        some (vResize w (vEnvGet env "pl_reg_sync")) := by
      rw [heval]; dsimp only
      have hdisj : vEnvGet? (writeVLhs env [] (.var "bp_reg") bpSyncVal) "pl_reg" = none :=
        writeVLhs_disjoint env [] (.var "bp_reg") _ "pl_reg" (by decide)
      unfold writeVLhs
      have hopt0 : (none <|> some (vEnvGet env "pl_reg")) = some (vEnvGet env "pl_reg") := rfl
      rw [hdisj, hgetPl, hopt0]; simp [vEnvSet, vEnvGet?, hplSz]
    simp only [evalCombAlways, he1]
    rw [vEnvGet_commitNB_of_get?_some _ _ _ _ hnbPl]; simp [vResize]
  have hnbRm : vEnvGet? (evalVStmt env [] (.seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) tBr expectedSyncResetMuxElse])).2 "READ_MODE" =
      none := by
    rw [heval]
    dsimp only
    rw [writeVLhs_disjoint _ _ _ _ "READ_MODE" (by simp [vLhsVars]),
        writeVLhs_disjoint _ _ _ _ "READ_MODE" (by simp [vLhsVars])]
    rfl
  have hrmAfter : vEnvGet (evalCombAlways env (.seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) tBr expectedSyncResetMuxElse])) "READ_MODE" = #[.zero] := by
    have he1 : (evalVStmt env [] (.seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) tBr expectedSyncResetMuxElse])).1 = env := by
      rw [heval]
    simp only [evalCombAlways, he1]
    rw [vEnvGet_commitNB_of_get?_none _ _ _ hnbRm, hrm0]
  have hbpAfter : vEnvGet (evalCombAlways env (.seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) tBr expectedSyncResetMuxElse])) "bp_reg" = bpSyncVal := by
    have he1 : (evalVStmt env [] (.seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) tBr expectedSyncResetMuxElse])).1 = env := by
      rw [heval]
    simp only [evalCombAlways, he1]
    exact vEnvGet_commitNB_of_get?_some _ _ _ _ hnbBp
  rcases hdo with rfl | rfl
  · have hceqV : vCaseEq #[.zero] #[.zero] = #[.one] := by decide
    simp only [evalVExpr, hrmAfter, hbpAfter, hceqV]
    exact vIte_one bpSyncVal _ (hsz.trans hnbPlSz.symm)
  · have hleqV : vLogEq #[.zero] #[.zero] = #[.one] := vLogEq_bit .zero .zero
    simp only [evalVExpr, hrmAfter, hbpAfter, hleqV]
    exact vIte_one bpSyncVal _ (hsz.trans hnbPlSz.symm)

private theorem checkPromMod_extract (m : VModParsed) (h : checkPromMod m = .ok ()) :
    m.assigns = [(.var "DO", .ite (.binOp .caseEq (.var "READ_MODE") (.lit #[.zero])) (.var "bp_reg") (.var "pl_reg"))] ∧
    ∃ init0 widthCase s0 ifChain s1 rtBr s2 asyncClkBody s3,
      m.inits = [init0, .seq [widthCase]] ∧
      m.always = [(s0, .seq [ifChain]),
                  (s1, .seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) rtBr expectedSyncResetMuxElse]),
                  (s2, asyncClkBody),
                  (s3, expectedPromSyncClk)] ∧
      checkCaseMap "dwidth" "awidth" [(1, 14), (4, 12), (16, 10)] widthCase = true ∧
      checkWidthIfChain "awidth" expectedPromReadBranches ifChain = true := by
  unfold checkPromMod at h
  rcases bind_ok_unit h with ⟨_, h⟩
  rcases bind_ok_unit h with ⟨_, h⟩
  rcases bind_ok_unit h with ⟨hAss, h⟩
  have hassigns := beq_iff_eq.mp (checkCond_ok hAss)
  split at h
  · rename_i init0 widthCase s0 combBody s1 rstMuxBody s2 asyncClkBody s3 syncClkBody hinits halw
    rcases bind_ok_unit h with ⟨_, h⟩
    rcases bind_ok_unit h with ⟨hWCase, h⟩
    rcases bind_ok_unit h with ⟨_, h⟩
    have hcombEq : ∃ ifChain, combBody = .seq [ifChain] := by
      cases combBody with
      | seq l =>
        cases l with
        | nil => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
        | cons hd tl =>
          cases tl with
          | nil => exact ⟨hd, rfl⟩
          | cons _ _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    rcases hcombEq with ⟨ifChain, rfl⟩
    simp only at h
    rcases bind_ok_unit h with ⟨hIfCh, h⟩
    have hrstEq : ∃ rtBr relseBr,
        rstMuxBody = .seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) rtBr relseBr] := by
      cases rstMuxBody with
      | seq l =>
        cases l with
        | cons s tl =>
          cases tl with
          | nil =>
            cases s with
            | ifElse c tb eb =>
              cases c with
              | binOp op a b =>
                cases op <;> try (simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h; done)
                cases a with
                | var vn =>
                  by_cases hvn : vn = "RESET_MODE"
                  · subst hvn
                    cases b with
                    | strLit sv =>
                      by_cases hsv : sv = "ASYNC"
                      · subst hsv; exact ⟨tb, eb, rfl⟩
                      · simp [hsv, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                    | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                  · simp [hvn, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
              | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
            | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
          | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
        | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    rcases hrstEq with ⟨rtBr, relseBr, rfl⟩
    simp only at h
    rcases bind_ok_unit h with ⟨hRstElse, h⟩
    rcases bind_ok_unit h with ⟨_, hSync⟩
    have hElseEq : relseBr = expectedSyncResetMuxElse := by
      have := checkCond_ok hRstElse; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
    have hSyncEq : syncClkBody = expectedPromSyncClk := by
      have := checkCond_ok hSync; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
    subst hElseEq hSyncEq
    exact ⟨hassigns, init0, widthCase, s0, ifChain, s1, rtBr, s2, asyncClkBody, s3,
           hinits, halw, checkCond_ok hWCase, checkCond_ok hIfCh⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem array_getD_of_lt {α : Type} (a : Array α) (i : Nat) (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by
  unfold Array.getD; simp [h]

private theorem unpackRomRows_getD (rows : Array Nat) (idx : Nat) (h : idx < 16384) :
    (unpackRomRows rows).getD idx .x = Bit4.ofBool ((rows.getD (idx / 256) 0).testBit (idx % 256)) := by
  have hsz : (unpackRomRows rows).size = 16384 := by simp [unpackRomRows]
  rw [array_getD_of_lt _ _ _ (by omega)]
  simp only [unpackRomRows, Array.getElem_ofFn]

private theorem checkPromMod_sound (m : VModParsed) (h : checkPromMod m = .ok ()) :
    ∀ rows bw bp, bp.size = bw → (bw = 1 ∨ bw = 4 ∨ bw = 16) →
    ∀ ce rst ad, ad.size = 14 →
      evalPromFromMod m rows bw bp ce rst ad = promNextGowin rows bw bp ce rst ad := by
  rcases checkPromMod_extract m h with ⟨hassigns, init0, widthCase, s0, ifChain, s1, rtBr, s2, asyncClkBody, s3,
    hinits, halw, hWCase', hIfCh'⟩
  intro rows bw bp hbp hbw ce rst ad had
  unfold evalPromFromMod
  rw [hinits, halw]
  dsimp only
  have hdoF : findAssign? m (.var "DO") =
      some (.ite (.binOp .caseEq (.var "READ_MODE") (.lit #[.zero])) (.var "bp_reg") (.var "pl_reg")) := by
    simp [findAssign?, hassigns]
  rw [hdoF]
  let env0 : VEnv := [
    ("BIT_WIDTH", Bit4.natToBits 32 bw),
    ("dwidth", Bit4.natToBits 32 bw),
    ("awidth", Bit4.natToBits 32 0),
    ("READ_MODE", #[.zero]),
    ("RESET_MODE", strToVVal "SYNC"),
    ("OCE", #[.zero]),
    ("grstn", #[.one]),
    ("CE", #[ce]),
    ("RESET", #[rst]),
    ("AD", ad),
    ("ram_MEM", unpackRomRows rows),
    ("bp_reg_sync", vResize 32 bp),
    ("bp_reg", vResize 32 bp),
    ("pl_reg_sync", Bit4.natToBits 32 0),
    ("pl_reg", Bit4.natToBits 32 0),
    ("addr", Bit4.natToBits 14 0),
    ("mem_t", Bit4.allX 32)
  ]
  let aw := match bw with | 1 => 14 | 4 => 12 | _ => 10
  have hmemT_after :
      let envW := vEnvSet env0 "awidth" (Bit4.natToBits 32 aw)
      let envPre := evalCombAlways envW (.seq [ifChain])
      (vEnvGet envPre "mem_t").size = 32 ∧
      vSlice (vEnvGet envPre "mem_t") (bw - 1) 0 = promLookupGowin rows bw ad ∧
      vEnvGet envPre "grstn" = #[.one] ∧
      vEnvGet envPre "RESET" = #[rst] ∧
      vEnvGet envPre "OCE" = #[.zero] ∧
      vEnvGet envPre "CE" = #[ce] ∧
      vEnvGet envPre "BIT_WIDTH" = Bit4.natToBits 32 bw ∧
      vEnvGet envPre "bp_reg_sync" = vResize 32 bp ∧
      vEnvGet envPre "bp_reg" = vResize 32 bp ∧
      vEnvGet envPre "pl_reg" = Bit4.natToBits 32 0 ∧
      vEnvGet envPre "RESET_MODE" = strToVVal "SYNC" ∧
      vEnvGet envPre "READ_MODE" = #[.zero] := by
    dsimp only
    rcases hbw with rfl | rfl | rfl
    · have haw : aw = 14 := rfl; rw [haw]
      have hstep := checkWidthIfChainAux_eval (vEnvSet env0 "awidth" (Bit4.natToBits 32 14)) [] "awidth"
        expectedPromReadBranches [] ifChain hIfCh'
        14 (.seq [.blockAssign (.partSel "addr" 13 0) (.partSel (.var "AD") 13 0),
                  .blockAssign (.bitSel "mem_t" (.lit (Bit4.natToBits 32 0))) (.bitSel (.var "ram_MEM") (.var "addr"))])
        (by decide) (by simp [vEnvGet, vEnvSet, vEnvGet?]) (by decide) (by simp)
      have hcomb : evalCombAlways (vEnvSet env0 "awidth" (Bit4.natToBits 32 14)) (.seq [ifChain]) =
          let e1 := vEnvSet (vEnvSet env0 "awidth" (Bit4.natToBits 32 14)) "addr" ad
          vEnvSet e1 "mem_t" (vWriteBit (Bit4.allX 32) (Bit4.natToBits 32 0)
            ((vDynBitSelect (unpackRomRows rows) ad).getD 0 .x)) := by
        apply evalCombAlways_of_no_nb
        rw [evalVStmt_seq1, hstep, evalVStmt_seq2, evalVStmt_block, evalVStmt_block]
        have hvs : vSlice ad 13 0 = ad := vSlice_full (by omega)
        have hws : vWriteSlice (Bit4.natToBits 14 0) ad 13 0 = ad :=
          vWriteSlice_full (by simp [Bit4.natToBits]) (by omega)
        have hopt1 : ∀ {α : Type} (x : α) (y : Option α), (some x <|> y) = some x := fun _ _ => rfl
        simp only [evalVExpr, writeVLhs, vEnvGet, vEnvGet?, vEnvSet, env0,
                   String.reduceEq, beq_iff_eq, ↓reduceIte, hopt1, Option.getD, hvs, hws]
      rw [hcomb]; dsimp only
      have hszM : (vWriteBit (Bit4.allX 32) (Bit4.natToBits 32 0)
          ((vDynBitSelect (unpackRomRows rows) ad).getD 0 .x)).size = 32 := by
        simp [vWriteBit, bitsToOptionNat_natToBits 32 0 (by decide), Bit4.allX, Array.set!]
      refine ⟨by rw [vEnvGet_set_self]; exact hszM, ?_,
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0]⟩
      simp only [vEnvGet, vEnvSet, vEnvGet?, beq_self_eq_true, ↓reduceIte, Option.getD]
      simp only [promLookupGowin, bramAlignShift]
      have hex0 : ad.extract 0 ad.size = ad := by
        apply Array.ext
        · simp
        · intro i h1 h2; simp
      rw [hex0]
      cases hadN : Bit4.bitsToOptionNat ad with
      | none =>
        apply Array.ext
        · simp [vSlice, Bit4.allX]
        · intro i h1 h2
          have hi0 : i = 0 := by simp [vSlice] at h1; omega
          subst hi0
          simp [vSlice, vWriteBit, bitsToOptionNat_natToBits 32 0 (by decide),
                vDynBitSelect, hadN, Bit4.allX, Array.getD, Array.set!, Array.setIfInBounds]
      | some aVal =>
        have halt : aVal < 16384 := by
          have := bitsToOptionNat_lt hadN; rw [had] at this
          have h14 : 2 ^ 14 = 16384 := by decide
          omega
        apply Array.ext
        · simp [vSlice]
        · intro i h1 h2
          have hi0 : i = 0 := by simp [vSlice] at h1; omega
          subst hi0
          simp [vSlice, vWriteBit, bitsToOptionNat_natToBits 32 0 (by decide),
                vDynBitSelect, hadN, unpackRomRows, Bit4.allX,
                Array.getD, Array.set!, Array.setIfInBounds, halt, Nat.shiftLeft_eq]
    · have haw : aw = 12 := rfl; rw [haw]
      have hstep := checkWidthIfChainAux_eval (vEnvSet env0 "awidth" (Bit4.natToBits 32 12)) [] "awidth"
        expectedPromReadBranches [] ifChain hIfCh'
        12 (.seq [.blockAssign (.partSel "addr" 13 0) (.concat [.partSel (.var "AD") 13 2, .lit (Bit4.natToBits 2 0)]),
                  .blockAssign (.partSel "mem_t" 3 0) (.concat (mkMemReadConcat "ram_MEM" "addr" 0 4))])
        (by decide) (by simp [vEnvGet, vEnvSet, vEnvGet?]) (by decide) (by simp)
      let addrVal := vConcat [vSlice ad 13 2, Bit4.natToBits 2 0]
      have haddrSz : addrVal.size = 14 := by
        simp [addrVal, vConcat_pair, vSlice, Bit4.natToBits]
      have hcomb : evalCombAlways (vEnvSet env0 "awidth" (Bit4.natToBits 32 12)) (.seq [ifChain]) =
          let e1 := vEnvSet (vEnvSet env0 "awidth" (Bit4.natToBits 32 12)) "addr" addrVal
          vEnvSet e1 "mem_t" (vWriteSlice (Bit4.allX 32)
            (evalVExpr e1 (.concat (mkMemReadConcat "ram_MEM" "addr" 0 4))) 3 0) := by
        apply evalCombAlways_of_no_nb
        rw [evalVStmt_seq1, hstep, evalVStmt_seq2, evalVStmt_block, evalVStmt_block]
        have hws : vWriteSlice (Bit4.natToBits 14 0) addrVal 13 0 = addrVal :=
          vWriteSlice_full (by simp [Bit4.natToBits]) haddrSz
        have hopt1 : ∀ {α : Type} (x : α) (y : Option α), (some x <|> y) = some x := fun _ _ => rfl
        simp only [evalVExpr, evalVExprList, writeVLhs, vEnvGet, vEnvGet?, vEnvSet, env0,
                   String.reduceEq, beq_iff_eq, ↓reduceIte, hopt1, Option.getD, hws, addrVal]
      rw [hcomb]; dsimp only
      have hszM : (vWriteSlice (Bit4.allX 32)
          (evalVExpr (vEnvSet (vEnvSet env0 "awidth" (Bit4.natToBits 32 12)) "addr" addrVal)
            (.concat (mkMemReadConcat "ram_MEM" "addr" 0 4))) 3 0).size = 32 := by
        simp [vWriteSlice, Bit4.allX]
      refine ⟨by rw [vEnvGet_set_self]; exact hszM, ?_,
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0]⟩
      rw [vEnvGet_set_self]
      have haddrE : vEnvGet (vEnvSet (vEnvSet env0 "awidth" (Bit4.natToBits 32 12)) "addr" addrVal) "addr" = addrVal := by
        simp [vEnvGet, vEnvSet, vEnvGet?]
      have hromE : vEnvGet (vEnvSet (vEnvSet env0 "awidth" (Bit4.natToBits 32 12)) "addr" addrVal) "ram_MEM" = unpackRomRows rows := by
        simp [vEnvGet, vEnvSet, vEnvGet?, env0]
      have hmr := evalVExpr_mkMemReadConcat
        (vEnvSet (vEnvSet env0 "awidth" (Bit4.natToBits 32 12)) "addr" addrVal)
        "ram_MEM" "addr" (by rw [haddrE, haddrSz]; decide) 0 4 (by decide)
      have hmrSz : (evalVExpr (vEnvSet (vEnvSet env0 "awidth" (Bit4.natToBits 32 12)) "addr" addrVal)
          (.concat (mkMemReadConcat "ram_MEM" "addr" 0 4))).size = 4 := by
        rw [hmr, haddrE]; cases Bit4.bitsToOptionNat addrVal <;> simp [Bit4.allX]
      rw [vSlice_vWriteSlice_prefix (by simp [Bit4.allX]) hmrSz, hmr, haddrE, hromE]
      have hal : Bit4.bitsToOptionNat addrVal = (Bit4.bitsToOptionNat (ad.extract 2 14)).map (· <<< 2) :=
        bitsToOptionNat_aligned_concat ad had 2 (by decide) (by decide)
      rw [hal]; simp only [promLookupGowin, bramAlignShift, had]
      cases hhi : Bit4.bitsToOptionNat (ad.extract 2 14) with
      | none => rfl
      | some hiVal =>
        simp only [Option.map_some]
        have hlt : hiVal < 4096 := by
          have := bitsToOptionNat_lt hhi
          have hszE : (ad.extract 2 14).size = 12 := by simp [had]
          rw [hszE] at this
          have h12 : 2 ^ 12 = 4096 := by decide
          omega
        apply Array.ext
        · simp
        · intro i h1 h2
          have hi4 : i < 4 := by simp at h1; exact h1
          have hidx : (hiVal <<< 2) + i < 16384 := by
            simp only [Nat.shiftLeft_eq]; omega
          rw [Array.getElem_ofFn, Array.getElem_ofFn]
          rw [← unpackRomRows_getD rows _ hidx]
          apply congrArg (fun k => (unpackRomRows rows).getD k .x)
          dsimp only; omega
    · have haw : aw = 10 := rfl; rw [haw]
      have hstep := checkWidthIfChainAux_eval (vEnvSet env0 "awidth" (Bit4.natToBits 32 10)) [] "awidth"
        expectedPromReadBranches [] ifChain hIfCh'
        10 (.seq [.blockAssign (.partSel "addr" 13 0) (.concat [.partSel (.var "AD") 13 4, .lit (Bit4.natToBits 4 0)]),
                  .blockAssign (.partSel "mem_t" 15 0) (.concat (mkMemReadConcat "ram_MEM" "addr" 0 16))])
        (by decide) (by simp [vEnvGet, vEnvSet, vEnvGet?]) (by decide) (by simp)
      let addrVal := vConcat [vSlice ad 13 4, Bit4.natToBits 4 0]
      have haddrSz : addrVal.size = 14 := by
        simp [addrVal, vConcat_pair, vSlice, Bit4.natToBits]
      have hcomb : evalCombAlways (vEnvSet env0 "awidth" (Bit4.natToBits 32 10)) (.seq [ifChain]) =
          let e1 := vEnvSet (vEnvSet env0 "awidth" (Bit4.natToBits 32 10)) "addr" addrVal
          vEnvSet e1 "mem_t" (vWriteSlice (Bit4.allX 32)
            (evalVExpr e1 (.concat (mkMemReadConcat "ram_MEM" "addr" 0 16))) 15 0) := by
        apply evalCombAlways_of_no_nb
        rw [evalVStmt_seq1, hstep, evalVStmt_seq2, evalVStmt_block, evalVStmt_block]
        have hws : vWriteSlice (Bit4.natToBits 14 0) addrVal 13 0 = addrVal :=
          vWriteSlice_full (by simp [Bit4.natToBits]) haddrSz
        have hopt1 : ∀ {α : Type} (x : α) (y : Option α), (some x <|> y) = some x := fun _ _ => rfl
        simp only [evalVExpr, evalVExprList, writeVLhs, vEnvGet, vEnvGet?, vEnvSet, env0,
                   String.reduceEq, beq_iff_eq, ↓reduceIte, hopt1, Option.getD, hws, addrVal]
      rw [hcomb]; dsimp only
      have hszM : (vWriteSlice (Bit4.allX 32)
          (evalVExpr (vEnvSet (vEnvSet env0 "awidth" (Bit4.natToBits 32 10)) "addr" addrVal)
            (.concat (mkMemReadConcat "ram_MEM" "addr" 0 16))) 15 0).size = 32 := by
        simp [vWriteSlice, Bit4.allX]
      refine ⟨by rw [vEnvGet_set_self]; exact hszM, ?_,
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0],
              by simp [vEnvGet, vEnvSet, vEnvGet?, env0]⟩
      rw [vEnvGet_set_self]
      have haddrE : vEnvGet (vEnvSet (vEnvSet env0 "awidth" (Bit4.natToBits 32 10)) "addr" addrVal) "addr" = addrVal := by
        simp [vEnvGet, vEnvSet, vEnvGet?]
      have hromE : vEnvGet (vEnvSet (vEnvSet env0 "awidth" (Bit4.natToBits 32 10)) "addr" addrVal) "ram_MEM" = unpackRomRows rows := by
        simp [vEnvGet, vEnvSet, vEnvGet?, env0]
      have hmr := evalVExpr_mkMemReadConcat
        (vEnvSet (vEnvSet env0 "awidth" (Bit4.natToBits 32 10)) "addr" addrVal)
        "ram_MEM" "addr" (by rw [haddrE, haddrSz]; decide) 0 16 (by decide)
      have hmrSz : (evalVExpr (vEnvSet (vEnvSet env0 "awidth" (Bit4.natToBits 32 10)) "addr" addrVal)
          (.concat (mkMemReadConcat "ram_MEM" "addr" 0 16))).size = 16 := by
        rw [hmr, haddrE]; cases Bit4.bitsToOptionNat addrVal <;> simp [Bit4.allX]
      rw [vSlice_vWriteSlice_prefix (by simp [Bit4.allX]) hmrSz, hmr, haddrE, hromE]
      have hal : Bit4.bitsToOptionNat addrVal = (Bit4.bitsToOptionNat (ad.extract 4 14)).map (· <<< 4) :=
        bitsToOptionNat_aligned_concat ad had 4 (by decide) (by decide)
      rw [hal]; simp only [promLookupGowin, bramAlignShift, had]
      cases hhi : Bit4.bitsToOptionNat (ad.extract 4 14) with
      | none => rfl
      | some hiVal =>
        simp only [Option.map_some]
        have hlt : hiVal < 1024 := by
          have := bitsToOptionNat_lt hhi
          have hszE : (ad.extract 4 14).size = 10 := by simp [had]
          rw [hszE] at this
          have h10 : 2 ^ 10 = 1024 := by decide
          omega
        apply Array.ext
        · simp
        · intro i h1 h2
          have hi16 : i < 16 := by simp at h1; exact h1
          have hidx : (hiVal <<< 4) + i < 16384 := by
            simp only [Nat.shiftLeft_eq]; omega
          rw [Array.getElem_ofFn, Array.getElem_ofFn]
          rw [← unpackRomRows_getD rows _ hidx]
          apply congrArg (fun k => (unpackRomRows rows).getD k .x)
          dsimp only; omega
  have hbw1 : 1 ≤ bw := by rcases hbw with rfl | rfl | rfl <;> omega
  have hbw32 : bw ≤ 32 := by rcases hbw with rfl | rfl | rfl <;> omega
  have henvW : evalCombAlways env0 (.seq [widthCase]) = vEnvSet env0 "awidth" (Bit4.natToBits 32 aw) := by
    apply evalCombAlways_of_no_nb
    rw [evalVStmt_seq1]
    have hreq : [(1, 14), (4, 12), (16, 10)].find? (fun p => p.1 == bw) = some (bw, aw) := by
      rcases hbw with rfl | rfl | rfl <;> decide
    exact evalVStmt_checkCaseMap env0 "dwidth" "awidth" [(1, 14), (4, 12), (16, 10)] widthCase hWCase'
      bw aw (by omega) (by simp [env0, vEnvGet, vEnvGet?]) hreq
      ⟨Bit4.natToBits 32 0, by simp [env0, vEnvGet?], by simp [Bit4.natToBits]⟩
  let envPre := evalCombAlways (vEnvSet env0 "awidth" (Bit4.natToBits 32 aw)) (.seq [ifChain])
  rcases hmemT_after with ⟨hMsz, hMval, hgr, hrstE, hoceE, hceE, hbwE, hbpsE, hbpE, hplE, hrmodeE, hrmE⟩
  have hclk := evalPromSyncClk_sound envPre bw bp (vEnvGet envPre "mem_t") ce rst
    hbw1 hbw32 hbp hgr hrstE hoceE hceE hbwE hbpsE rfl
  have hdisj : ∀ nm, (vStmtAssignedVars expectedPromSyncClk).contains nm = false →
      vEnvGet (commitNB (evalVStmt envPre [] expectedPromSyncClk).1
        (evalVStmt envPre [] expectedPromSyncClk).2) nm = vEnvGet envPre nm := by
    intro nm hnm
    have hd := evalVStmt_disjoint envPre [] expectedPromSyncClk nm hnm
    simp [vEnvGet, commitNB, vEnvGet?_append, hd.1, hd.2, vEnvGet?]
  have hmode2 : vEnvGet (commitNB (evalVStmt envPre [] expectedPromSyncClk).1
      (evalVStmt envPre [] expectedPromSyncClk).2) "RESET_MODE" = strToVVal "SYNC" := by
    rw [hdisj "RESET_MODE" (by decide), hrmodeE]
  have hrm2 : vEnvGet (commitNB (evalVStmt envPre [] expectedPromSyncClk).1
      (evalVStmt envPre [] expectedPromSyncClk).2) "READ_MODE" = #[.zero] := by
    rw [hdisj "READ_MODE" (by decide), hrmE]
  have hbp2 : vEnvGet (commitNB (evalVStmt envPre [] expectedPromSyncClk).1
      (evalVStmt envPre [] expectedPromSyncClk).2) "bp_reg" = vResize 32 bp := by
    rw [hdisj "bp_reg" (by decide), hbpE]
  have hpl2 : vEnvGet (commitNB (evalVStmt envPre [] expectedPromSyncClk).1
      (evalVStmt envPre [] expectedPromSyncClk).2) "pl_reg" = Bit4.natToBits 32 0 := by
    rw [hdisj "pl_reg" (by decide), hplE]
  have hdoEval := evalSyncResetMux_do
    (commitNB (evalVStmt envPre [] expectedPromSyncClk).1 (evalVStmt envPre [] expectedPromSyncClk).2)
    (.seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) rtBr expectedSyncResetMuxElse])
    (.ite (.binOp .caseEq (.var "READ_MODE") (.lit #[.zero])) (.var "bp_reg") (.var "pl_reg"))
    (vEnvGet (commitNB (evalVStmt envPre [] expectedPromSyncClk).1 (evalVStmt envPre [] expectedPromSyncClk).2) "bp_reg_sync")
    32 (by decide) hclk.1 ⟨rtBr, rfl⟩ (Or.inl rfl) hmode2 hrm2 rfl (by rw [hbp2]; simp [vResize]) (by rw [hpl2]; simp [Bit4.natToBits])
  rw [show evalCombAlways env0 (.seq [widthCase]) = vEnvSet env0 "awidth" (Bit4.natToBits 32 aw) from henvW]
  dsimp only [envPre] at hdoEval hclk ⊢
  rw [hdoEval]
  rw [hclk.2, hMval]
  cases rst <;> cases ce <;> rfl

/-! ### `SDPB` Soundness (1/16/32-bit Reads incl. `mem_b[31:0]` & Writes incl. All 4 Byte Lanes) -/

private theorem evalVExpr_logAnd_1bit (a b : Bit4) :
    vLogAnd #[a] #[b] =
      if verilogIsTrue #[a] && verilogIsTrue #[b] then #[.one]
      else if (a == .zero) || (b == .zero) then #[.zero]
      else #[.x] := by
  cases a <;> cases b <;> simp [vLogAnd, verilogIsTrue, Bit4.and]

private theorem verilogIsTrue_vLogAnd_one_bit (a : Bit4) :
    verilogIsTrue (vLogAnd #[a] #[.one]) = (a == .one) := by
  cases a <;> (simp [vLogAnd, verilogIsTrue, Bit4.and]; try decide)

private theorem verilogIsTrue_pcea_bit (a : Bit4) :
    verilogIsTrue (vLogAnd (vLogAnd #[a] #[.one]) #[.one]) = (a == .one) := by
  cases a <;> (simp [vLogAnd, verilogIsTrue, Bit4.and]; try decide)

private theorem evalBramSyncClkB_sound (env nb0 : VEnv) (wReg bw : Nat) (bp memB : VVal)
    (ceb rst : Bit4) (stmt : VStmt)
    (hstmt : (wReg = 32 ∧ stmt = expectedSdpbSyncClkB) ∨ (wReg = 36 ∧ stmt = expectedSdpx9bSyncClkB))
    (hbw1 : 1 ≤ bw) (hbwLe : bw ≤ wReg) (hbp : bp.size = bw)
    (hgrstn : vEnvGet env "grstn" = #[.one])
    (hrst : vEnvGet env "RESET" = #[rst])
    (hoce : vEnvGet env "OCE" = #[.zero])
    (hpceb : verilogIsTrue (vEnvGet env "pceb") = (ceb == .one))
    (hbwE : vEnvGet env "BIT_WIDTH_1" = Bit4.natToBits 32 bw)
    (hbpE : vEnvGet env "bp_reg_sync" = vResize wReg bp)
    (hmemBE : vEnvGet env "mem_b" = memB)
    (hnb0Bp : vEnvGet? nb0 "bp_reg_sync" = none) :
    let (_, nb1) := evalVStmt env nb0 stmt
    let envAfterClk := commitNB env nb1
    (vEnvGet envAfterClk "bp_reg_sync").size = wReg ∧
    vSlice (vEnvGet envAfterClk "bp_reg_sync") (bw - 1) 0 =
      match rst with
      | .one => Array.replicate bw .zero
      | _ => match ceb with
        | .one => vSlice memB (bw - 1) 0
        | _ => bp := by
  dsimp only
  have hng : evalVExpr env (.unOp .logNot (.var "grstn")) = #[.zero] := by
    simp [evalVExpr, hgrstn, vLogNot]
  have hf0 : verilogIsTrue #[Bit4.zero] = false := by simp [verilogIsTrue]
  have ht1 : verilogIsTrue #[Bit4.one] = true := by simp [verilogIsTrue]
  have hfx : verilogIsTrue #[Bit4.x] = false := by simp [verilogIsTrue]
  have hfz : verilogIsTrue #[Bit4.z] = false := by simp [verilogIsTrue]
  have hszBp : (vResize wReg bp).size = wReg := by simp [vResize]
  have hget : vEnvGet? env "bp_reg_sync" = some (vResize wReg bp) := by
    cases h : vEnvGet? env "bp_reg_sync" with
    | none =>
      have h1 : vEnvGet env "bp_reg_sync" = #[.x] := by simp [vEnvGet, h]
      rw [h1] at hbpE; have := congrArg Array.size hbpE
      rcases hstmt with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [vResize] at this
    | some v => simp [vEnvGet, h] at hbpE; subst hbpE; rfl
  have hopt0 : (none <|> some (vResize wReg bp)) = some (vResize wReg bp) := rfl
  have hceBranch : ∀ (hbpS : wReg = 32 ∨ wReg = 36),
      let sCe := VStmt.seq [
        .ifElse (.var "OCE") (.seq [.nonblockAssign (.var "pl_reg_sync") (.var "bp_reg")]) .noop,
        .ifElse (.var "pceb")
          (.seq [.nonblockAssign
            (.dynPartSel "bp_reg_sync" (.binOp .sub (.var "BIT_WIDTH_1") (.lit (Bit4.natToBits 32 1))) (.lit (Bit4.natToBits 32 0)))
            (.dynPartSel (.var "mem_b") (.binOp .sub (.var "BIT_WIDTH_1") (.lit (Bit4.natToBits 32 1))) (.lit (Bit4.natToBits 32 0)))])
          .noop]
      let envA := commitNB env (evalVStmt env nb0 sCe).2
      (vEnvGet envA "bp_reg_sync").size = wReg ∧
      vSlice (vEnvGet envA "bp_reg_sync") (bw - 1) 0 =
        match ceb with | .one => vSlice memB (bw - 1) 0 | _ => bp := by
    intro hbpS; dsimp only
    simp only [evalVStmt_seq2, evalVStmt_ifElse, evalVExpr_var_eq, hoce, hf0,
               Bool.false_eq_true, ↓reduceIte, evalVStmt_noop, hpceb]
    cases ceb with
    | one =>
      simp only [beq_self_eq_true, ↓reduceIte, evalVStmt_seq1, evalVStmt_nonblock]
      have h2p32 : 36 < 2 ^ 32 := Nat.lt_of_lt_of_le (by decide : 36 < 2 ^ 6) (Nat.pow_le_pow_right (by omega) (by omega : 6 ≤ 32))
      have hbwLt : bw < 2 ^ 32 := by rcases hbpS with rfl | rfl <;> omega
      have h1Lt : 1 < 2 ^ 32 := by omega
      have hszBw : (Bit4.natToBits 32 bw).size = 32 := by simp [Bit4.natToBits]
      have hsz1 : (Bit4.natToBits 32 1).size = 32 := by simp [Bit4.natToBits]
      have hhiE : evalVExpr env (.binOp .sub (.var "BIT_WIDTH_1") (.lit (Bit4.natToBits 32 1))) =
          Bit4.natToBits 32 (bw - 1) := by
        simp only [evalVExpr, hbwE, vSub, hszBw, hsz1, Nat.max_self,
                   vResize_of_size hszBw, vResize_of_size hsz1,
                   bitsToOptionNat_natToBits 32 bw hbwLt,
                   bitsToOptionNat_natToBits 32 1 h1Lt]
        apply congrArg (Bit4.natToBits 32)
        rw [Nat.mod_eq_of_lt h1Lt, Nat.add_sub_assoc hbw1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hloE : evalVExpr env (.lit (Bit4.natToBits 32 0)) = Bit4.natToBits 32 0 := rfl
      have hhiN : Bit4.bitsToOptionNat (Bit4.natToBits 32 (bw - 1)) = some (bw - 1) :=
        bitsToOptionNat_natToBits 32 (bw - 1) (by omega)
      have hloN : Bit4.bitsToOptionNat (Bit4.natToBits 32 0) = some 0 :=
        bitsToOptionNat_natToBits 32 0 (by decide)
      have hrhs : evalVExpr env (.dynPartSel (.var "mem_b")
          (.binOp .sub (.var "BIT_WIDTH_1") (.lit (Bit4.natToBits 32 1))) (.lit (Bit4.natToBits 32 0))) =
          vSlice memB (bw - 1) 0 := by
        rw [evalVExpr, evalVExpr_var_eq, hmemBE, hhiE, hloE, hhiN, hloN]
      have hnb : vEnvGet? (writeVLhs env nb0
          (.dynPartSel "bp_reg_sync" (.binOp .sub (.var "BIT_WIDTH_1") (.lit (Bit4.natToBits 32 1)))
            (.lit (Bit4.natToBits 32 0))) (vSlice memB (bw - 1) 0)) "bp_reg_sync" =
          some (vWriteSlice (vResize wReg bp) (vSlice memB (bw - 1) 0) (bw - 1) 0) := by
        unfold writeVLhs
        rw [hhiE, hloE, hhiN, hloN, hnb0Bp, hget, hopt0]
        simp [vEnvSet, vEnvGet?]
      rw [hrhs, vEnvGet_commitNB_of_get?_some _ _ _ _ hnb]
      exact ⟨by simp [vWriteSlice, hszBp], vSlice_vWriteSlice_prefix (by rw [hszBp]; omega) (by simp [vSlice])⟩
    | zero | x | z =>
      have hbeqF : (Bit4.zero == Bit4.one) = false ∧ (Bit4.x == Bit4.one) = false ∧ (Bit4.z == Bit4.one) = false := by decide
      simp only [hbeqF, Bool.false_eq_true, ↓reduceIte]
      rw [vEnvGet_commitNB_of_get?_none _ _ _ hnb0Bp, hbpE]
      exact ⟨hszBp, vSlice_vResize_prefix (by omega) (by omega)⟩
  have hzeroSlice : ∀ (w : Nat), bw ≤ w →
      vSlice (vResize w (Bit4.natToBits 32 0)) (bw - 1) 0 = Array.replicate bw .zero := by
    intro w hwle
    apply Array.ext
    · simp [vSlice]; omega
    · intro i h1 h2
      have hibw : i < bw := by simp at h2; exact h2
      have hiw : i < w := by omega
      simp only [vSlice, vResize, Array.getElem_ofFn, Array.getD, Array.size_ofFn, hiw, ↓reduceDIte,
                 Array.getElem_replicate, Nat.zero_add]
      by_cases hi32 : i < 32
      · simp [Bit4.natToBits, Nat.testBit, Bit4.ofBool]
      · simp [Bit4.natToBits, hi32]
  rcases hstmt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold expectedSdpbSyncClkB
    rw [evalVStmt_seq1, evalVStmt_ifElse, hng, hf0]; simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [evalVStmt_ifElse, evalVExpr_var_eq, hrst]
    cases rst with
    | one =>
      simp only [ht1, ↓reduceIte, evalVStmt_seq2, evalVStmt_nonblock, evalVExpr]
      have hdisj : vEnvGet? (writeVLhs env nb0 (.var "pl_reg_sync") (Bit4.natToBits 32 0)) "bp_reg_sync" = none := by
        rw [writeVLhs_disjoint env nb0 (.var "pl_reg_sync") _ "bp_reg_sync" (by decide), hnb0Bp]
      have hnb : vEnvGet? (writeVLhs env (writeVLhs env nb0 (.var "pl_reg_sync") (Bit4.natToBits 32 0))
          (.var "bp_reg_sync") (Bit4.natToBits 32 0)) "bp_reg_sync" = some (vResize 32 (Bit4.natToBits 32 0)) := by
        unfold writeVLhs
        rw [hdisj, hget, hopt0]; simp [vEnvSet, vEnvGet?, hszBp]
      rw [vEnvGet_commitNB_of_get?_some _ _ _ _ hnb]
      exact ⟨by simp [vResize], hzeroSlice 32 hbwLe⟩
    | zero | x | z =>
      simp only [hf0, hfx, hfz, Bool.false_eq_true, ↓reduceIte]
      exact hceBranch (Or.inl rfl)
  · unfold expectedSdpx9bSyncClkB
    rw [evalVStmt_seq1, evalVStmt_ifElse, hng, hf0]; simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [evalVStmt_ifElse, evalVExpr_var_eq, hrst]
    cases rst with
    | one =>
      simp only [ht1, ↓reduceIte, evalVStmt_seq2, evalVStmt_nonblock, evalVExpr]
      have hnb1 : vEnvGet? (writeVLhs env nb0 (.var "bp_reg_sync") (Bit4.natToBits 32 0)) "bp_reg_sync" =
          some (vResize 36 (Bit4.natToBits 32 0)) := by
        unfold writeVLhs
        rw [hnb0Bp, hget, hopt0]; simp [vEnvSet, vEnvGet?, hszBp]
      have hnb : vEnvGet? (writeVLhs env (writeVLhs env nb0 (.var "bp_reg_sync") (Bit4.natToBits 32 0))
          (.var "pl_reg_sync") (Bit4.natToBits 32 0)) "bp_reg_sync" = some (vResize 36 (Bit4.natToBits 32 0)) := by
        rw [writeVLhs_disjoint env _ (.var "pl_reg_sync") _ "bp_reg_sync" (by decide), hnb1]
      rw [vEnvGet_commitNB_of_get?_some _ _ _ _ hnb]
      exact ⟨by simp [vResize], hzeroSlice 36 hbwLe⟩
    | zero | x | z =>
      simp only [hf0, hfx, hfz, Bool.false_eq_true, ↓reduceIte]
      exact hceBranch (Or.inr rfl)

private theorem sdpbWriteRange_vSlice_eq (mem : Array Bit4) (base : Nat) (di : Array Bit4)
    (bw bi : Nat) (hbw : bi * 8 + 8 ≤ bw) (hbw32 : bw ≤ 32) (hdi : di.size = bw) :
    sdpbWriteRange mem base (vSlice (vResize 32 di) (bi * 8 + 7) (bi * 8)) 0 8 =
      sdpbWriteRange mem base di (bi * 8) 8 := by
  have haux : ∀ (m : Array Bit4) (k n : Nat), k + n ≤ 8 →
      sdpbWriteRangeAux m base (vSlice (vResize 32 di) (bi * 8 + 7) (bi * 8)) 0 k n =
      sdpbWriteRangeAux m base di (bi * 8) k n := by
    intro m k n
    induction n generalizing m k with
    | zero => intro _; rfl
    | succ n ih =>
      intro hkn
      unfold sdpbWriteRangeAux
      have hk8 : k < 8 := by omega
      have hbit : (vSlice (vResize 32 di) (bi * 8 + 7) (bi * 8)).getD (0 + k) .x =
          di.getD (bi * 8 + k) .x := by
        have hlt32 : bi * 8 + k < 32 := by omega
        have hltdi : bi * 8 + k < di.size := by omega
        have hszS : (vSlice (vResize 32 di) (bi * 8 + 7) (bi * 8)).size = 8 := by simp [vSlice]
        have hszR : (vResize 32 di).size = 32 := by simp [vResize]
        rw [Nat.zero_add, array_getD_of_lt _ _ _ (by omega), array_getD_of_lt _ _ _ hltdi]
        simp only [vSlice, Array.getElem_ofFn]
        rw [array_getD_of_lt _ _ _ (by omega)]
        simp only [vResize, Array.getElem_ofFn]
        rw [array_getD_of_lt _ _ _ hltdi]
      rw [hbit]
      exact ih _ (k + 1) (by omega)
  exact haux mem 0 8 (by omega)

private theorem evalSdpbByteWrite_sound (env nb : VEnv) (ada di curMem : VVal) (bw bi : Nat)
    (_hada : ada.size = 14) (hbw : bi * 8 + 8 ≤ bw) (hbw32 : bw ≤ 32) (hdi : di.size = bw)
    (hbi : bi < 4)
    (hadaE : vEnvGet env "ADA" = ada)
    (hdiE : vEnvGet env "DI" = vResize 32 di)
    (haddrSz : (vEnvGet env "addr_a").size = 14)
    (hmem : (vEnvGet? nb "ram_MEM" <|> vEnvGet? env "ram_MEM") = some curMem) :
    let res := evalVStmt env nb (expectedSdpbByteWrite bi)
    res.1 = env ∧
    (vEnvGet? res.2 "ram_MEM" <|> vEnvGet? env "ram_MEM") =
      some (match Bit4.bitsToOptionNat (vEnvGet env "addr_a") with
            | some base => sdpbByteStepGowin curMem base di (ada.getD bi .x) bi
            | none => curMem) ∧
    (∀ v, v ≠ "ram_MEM" → vEnvGet? res.2 v = vEnvGet? nb v) := by
  dsimp only
  unfold expectedSdpbByteWrite
  rw [evalVStmt_ifElse]
  have hbi32 : bi < 2 ^ 32 := by
    have : 4 < 2 ^ 32 := Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 32))
    omega
  have hcond : evalVExpr env (.binOp .logEq (.bitSel (.var "ADA") (.lit (Bit4.natToBits 32 bi))) (.lit #[.one])) =
      vLogEq #[ada.getD bi .x] #[.one] := by
    simp [evalVExpr, hadaE, vDynBitSelect, bitsToOptionNat_natToBits 32 bi hbi32]
  rw [hcond, vLogEq_bit]
  cases hbit : ada.getD bi .x with
  | one =>
    have ht1 : verilogIsTrue #[Bit4.one] = true := by simp [verilogIsTrue]
    rw [ht1]; simp only [↓reduceIte, evalVStmt_nonblock]
    have hrhsE : evalVExpr env (.partSel (.var "DI") (bi * 8 + 7) (bi * 8)) =
        vSlice (vResize 32 di) (bi * 8 + 7) (bi * 8) := by simp [evalVExpr, hdiE]
    have hrhsSz : 8 ≤ (vSlice (vResize 32 di) (bi * 8 + 7) (bi * 8)).size := by simp [vSlice]
    have hwr := writeVLhs_mkMemWriteConcat_gen env nb "ram_MEM" "addr_a" (by omega) (bi * 8) 8 (by omega)
      (vSlice (vResize 32 di) (bi * 8 + 7) (bi * 8)) hrhsSz ⟨curMem, hmem⟩
    dsimp only at hwr
    rw [hmem, Option.getD_some] at hwr
    refine ⟨trivial, ?_, ?_⟩
    · simp only [hrhsE, writeVLhs]
      rw [hwr.2.1]
      cases Bit4.bitsToOptionNat (vEnvGet env "addr_a") with
      | none => rfl
      | some base =>
        simp only [sdpbByteStepGowin]
        apply congrArg some
        exact sdpbWriteRange_vSlice_eq curMem (base + bi * 8) di bw bi hbw hbw32 hdi
    · intro v hne
      simp only [hrhsE, writeVLhs]
      exact hwr.2.2 v hne
  | zero | x | z =>
    have hf0 : verilogIsTrue #[Bit4.zero] = false := by simp [verilogIsTrue]
    have hfx : verilogIsTrue #[Bit4.x] = false := by simp [verilogIsTrue]
    simp only [hf0, hfx, Bool.false_eq_true, ↓reduceIte, evalVStmt_noop]
    refine ⟨trivial, ?_, fun _ _ => trivial⟩
    rw [hmem]
    cases Bit4.bitsToOptionNat (vEnvGet env "addr_a") <;> rfl

private theorem checkSdpbMod_extract (m : VModParsed) (h : checkSdpbMod m = .ok ()) :
    m.assigns = [
      (.var "DO", .ite (.binOp .logEq (.var "READ_MODE") (.lit #[.zero])) (.var "bp_reg") (.var "pl_reg")),
      (.var "pcea", .binOp .logAnd (.binOp .logAnd (.var "CEA") (.var "bs_ena")) (.var "grstn")),
      (.var "pceb", .binOp .logAnd (.var "CEB") (.var "bs_enb"))
    ] ∧
    ∃ init0 case0 case1 sBs sComb chainA chainB sA wrChain sRst rtBr sAsync asyncB sB,
      m.inits = [init0, .seq [case0, case1]] ∧
      m.always = [
        (sBs, expectedBlkSelBody),
        (sComb, .seq [chainA, chainB]),
        (sA, .seq [.ifElse (.var "pcea") (.seq [wrChain, .nonblockAssign (.var "mc") (.unOp .bitNot (.var "mc"))]) .noop]),
        (sRst, .seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) rtBr expectedSyncResetMuxElse]),
        (sAsync, asyncB),
        (sB, expectedSdpbSyncClkB)
      ] ∧
      checkCaseMap "bit_width_d0" "bit_width_a0" [(1, 14), (16, 10), (32, 9)] case0 = true ∧
      checkCaseMap "bit_width_d1" "bit_width_a1" [(1, 14), (16, 10), (32, 9)] case1 = true ∧
      checkWidthIfChain "bit_width_a0" expectedSdpbAddrABranches chainA = true ∧
      checkWidthIfChain "bit_width_a1" expectedSdpbAddrBBranches chainB = true ∧
      checkWidthIfChain "bit_width_d0" expectedSdpbWriteBranches wrChain = true := by
  unfold checkSdpbMod at h
  rcases bind_ok_unit h with ⟨_, h⟩
  rcases bind_ok_unit h with ⟨_, h⟩
  rcases bind_ok_unit h with ⟨hAss, h⟩
  have hassigns := beq_iff_eq.mp (checkCond_ok hAss)
  split at h
  · rename_i init0 case0 case1 sBs bsBody sComb combBody sA clkABody sRst rstMuxBody sAsync asyncB sB syncB hinits halw
    rcases bind_ok_unit h with ⟨_, h⟩
    rcases bind_ok_unit h with ⟨hCases, h⟩
    rcases bind_ok_unit h with ⟨hBs, h⟩
    have hCases' := checkCond_ok hCases
    simp only [Bool.and_eq_true] at hCases'
    have hBsEq : bsBody = expectedBlkSelBody := by
      have := checkCond_ok hBs; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
    have hcombEq : ∃ chainA chainB, combBody = .seq [chainA, chainB] := by
      cases combBody with
      | seq l =>
        cases l with
        | cons a l1 =>
          cases l1 with
          | cons b l2 =>
            cases l2 with
            | nil => exact ⟨a, b, rfl⟩
            | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
          | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
        | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    rcases hcombEq with ⟨chainA, chainB, rfl⟩
    simp only at h
    rcases bind_ok_unit h with ⟨hChA, h⟩
    rcases bind_ok_unit h with ⟨hChB, h⟩
    rcases bind_ok_unit h with ⟨_, h⟩
    have hclkAEq : ∃ wrChain,
        clkABody = .seq [.ifElse (.var "pcea") (.seq [wrChain, .nonblockAssign (.var "mc") (.unOp .bitNot (.var "mc"))]) .noop] := by
      cases clkABody with
      | seq l =>
        cases l with
        | cons s0 l1 =>
          cases l1 with
          | nil =>
            cases s0 with
            | ifElse c tb eb =>
              cases c with
              | var vn =>
                by_cases hvn : vn = "pcea"
                · subst hvn
                  cases tb with
                  | seq tl =>
                    cases tl with
                    | cons w0 tl1 =>
                      cases tl1 with
                      | cons m0 tl2 =>
                        cases tl2 with
                        | nil =>
                          by_cases hm0 : m0 = .nonblockAssign (.var "mc") (.unOp .bitNot (.var "mc"))
                          · subst hm0
                            cases eb with
                            | noop => exact ⟨w0, rfl⟩
                            | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                          · cases m0 <;> simp [hm0, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                        | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                      | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                    | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                  | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                · simp [hvn, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
              | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
            | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
          | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
        | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    rcases hclkAEq with ⟨wrChain, rfl⟩
    simp only at h
    rcases bind_ok_unit h with ⟨hWrCh, h⟩
    have hrstEq : ∃ rtBr relseBr,
        rstMuxBody = .seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) rtBr relseBr] := by
      cases rstMuxBody with
      | seq l =>
        cases l with
        | cons s0 l1 =>
          cases l1 with
          | nil =>
            cases s0 with
            | ifElse c tb eb =>
              cases c with
              | binOp op a b =>
                cases op <;> try (simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h; done)
                cases a with
                | var vn =>
                  by_cases hvn : vn = "RESET_MODE"
                  · subst hvn
                    cases b with
                    | strLit sv =>
                      by_cases hsv : sv = "ASYNC"
                      · subst hsv; exact ⟨tb, eb, rfl⟩
                      · simp [hsv, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                    | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                  · simp [hvn, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
              | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
            | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
          | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
        | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    rcases hrstEq with ⟨rtBr, relseBr, rfl⟩
    simp only at h
    rcases bind_ok_unit h with ⟨hRstElse, h⟩
    rcases bind_ok_unit h with ⟨_, hSync⟩
    have hElseEq : relseBr = expectedSyncResetMuxElse := by
      have := checkCond_ok hRstElse; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
    have hSyncEq : syncB = expectedSdpbSyncClkB := by
      have := checkCond_ok hSync; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
    have hChA' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hChA)).2
    subst hBsEq hElseEq hSyncEq
    exact ⟨hassigns, init0, case0, case1, sBs, sComb, chainA, chainB, sA, wrChain, sRst, rtBr, sAsync, asyncB, sB,
           hinits, halw, hCases'.1, hCases'.2, hChA', checkCond_ok hChB, checkCond_ok hWrCh⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem checkSdpbMod_sound (m : VModParsed) (h : checkSdpbMod m = .ok ()) :
    ∀ bw st, st.mem.size = 16384 → st.bpReg.size = bw →
      (bw = 1 ∨ bw = 16 ∨ bw = 32) →
      ∀ cea ceb rst ada adb di, ada.size = 14 → adb.size = 14 → di.size = bw →
        evalSdpbFromMod m bw st cea ceb rst ada adb di =
          sdpbNextGowin bw st cea ceb rst ada adb di := by
  rcases checkSdpbMod_extract m h with ⟨hassigns, init0, case0, case1, sBs, sComb, chainA, chainB, sA, wrChain,
    sRst, rtBr, sAsync, asyncB, sB, hinits, halw, hCase0, hCase1, hChA, hChB, hWrCh⟩
  intro bw st hmemSz hbpSz hbw cea ceb rst ada adb di hada hadb hdi
  unfold evalSdpbFromMod
  rw [hinits, halw]
  dsimp only
  have hpceaF : findAssign? m (.var "pcea") =
      some (.binOp .logAnd (.binOp .logAnd (.var "CEA") (.var "bs_ena")) (.var "grstn")) := by
    simp [findAssign?, hassigns]
  have hpcebF : findAssign? m (.var "pceb") = some (.binOp .logAnd (.var "CEB") (.var "bs_enb")) := by
    simp [findAssign?, hassigns]
  have hdoF : findAssign? m (.var "DO") =
      some (.ite (.binOp .logEq (.var "READ_MODE") (.lit #[.zero])) (.var "bp_reg") (.var "pl_reg")) := by
    simp [findAssign?, hassigns]
  rw [hpceaF, hpcebF, hdoF]
  let env0 : VEnv := [
    ("BIT_WIDTH_0", Bit4.natToBits 32 bw),
    ("BIT_WIDTH_1", Bit4.natToBits 32 bw),
    ("bit_width_d0", Bit4.natToBits 32 bw),
    ("bit_width_d1", Bit4.natToBits 32 bw),
    ("bit_width_a0", Bit4.natToBits 32 0),
    ("bit_width_a1", Bit4.natToBits 32 0),
    ("READ_MODE", #[.zero]),
    ("RESET_MODE", strToVVal "SYNC"),
    ("BLK_SEL_0", Bit4.natToBits 3 0),
    ("BLK_SEL_1", Bit4.natToBits 3 0),
    ("BLKSELA", Bit4.natToBits 3 0),
    ("BLKSELB", Bit4.natToBits 3 0),
    ("OCE", #[.zero]),
    ("grstn", #[.one]),
    ("CEA", #[cea]),
    ("CEB", #[ceb]),
    ("RESET", #[rst]),
    ("ADA", ada),
    ("ADB", adb),
    ("DI", vResize 32 di),
    ("ram_MEM", st.mem),
    ("bp_reg_sync", vResize 32 st.bpReg),
    ("bp_reg", vResize 32 st.bpReg),
    ("pl_reg_sync", Bit4.natToBits 32 0),
    ("pl_reg", Bit4.natToBits 32 0),
    ("addr_a", Bit4.natToBits 14 0),
    ("addr_b", Bit4.natToBits 14 0),
    ("mem_a", Bit4.allX 32),
    ("mem_b", Bit4.allX 32),
    ("bs_ena", #[.x]),
    ("bs_enb", #[.x]),
    ("mc", #[.zero])
  ]
  let aw := match bw with | 1 => 14 | 16 => 10 | _ => 9
  have hbw1 : 1 ≤ bw := by rcases hbw with rfl | rfl | rfl <;> omega
  have hbw32 : bw ≤ 32 := by rcases hbw with rfl | rfl | rfl <;> omega
  have hreq : [(1, 14), (16, 10), (32, 9)].find? (fun p => p.1 == bw) = some (bw, aw) := by
    rcases hbw with rfl | rfl | rfl <;> decide
  have henvW : evalCombAlways env0 (.seq [case0, case1]) =
      vEnvSet (vEnvSet env0 "bit_width_a0" (Bit4.natToBits 32 aw)) "bit_width_a1" (Bit4.natToBits 32 aw) := by
    apply evalCombAlways_of_no_nb
    rw [evalVStmt_seq2]
    have hc0 := evalVStmt_checkCaseMap env0 "bit_width_d0" "bit_width_a0" [(1, 14), (16, 10), (32, 9)] case0 hCase0
      bw aw (by omega) (by simp [env0, vEnvGet, vEnvGet?]) hreq
      ⟨Bit4.natToBits 32 0, by simp [env0, vEnvGet?], by simp [Bit4.natToBits]⟩
    rw [hc0]; dsimp only
    exact evalVStmt_checkCaseMap _ "bit_width_d1" "bit_width_a1" [(1, 14), (16, 10), (32, 9)] case1 hCase1
      bw aw (by omega) (by simp [env0, vEnvGet, vEnvSet, vEnvGet?]) hreq
      ⟨Bit4.natToBits 32 0, by simp [env0, vEnvSet, vEnvGet?], by simp [Bit4.natToBits]⟩
  let envW := vEnvSet (vEnvSet env0 "bit_width_a0" (Bit4.natToBits 32 aw)) "bit_width_a1" (Bit4.natToBits 32 aw)
  have h3eq : vLogEq (Bit4.natToBits 3 0) (Bit4.natToBits 3 0) = #[.one] := by
    have hsz3 : (Bit4.natToBits 3 0).size = 3 := by simp [Bit4.natToBits]
    simp [vLogEq, hsz3, vResize_of_size hsz3, bitsToOptionNat_natToBits 3 0 (by decide), Bit4.ofBool]
  have ht1 : verilogIsTrue #[Bit4.one] = true := by simp [verilogIsTrue]
  have hopt1 : ∀ {α : Type} (x : α) (y : Option α), (some x <|> y) = some x := fun _ _ => rfl
  have henvBs : evalCombAlways envW expectedBlkSelBody =
      vEnvSet (vEnvSet envW "bs_ena" (vResize 1 (Bit4.natToBits 32 1))) "bs_enb" (vResize 1 (Bit4.natToBits 32 1)) := by
    apply evalCombAlways_of_no_nb
    unfold expectedBlkSelBody
    have h1 : evalVStmt envW [] (.ifElse (.binOp .logEq (.var "BLKSELA") (.var "BLK_SEL_0"))
        (.seq [.blockAssign (.var "bs_ena") (.lit (Bit4.natToBits 32 1))])
        (.seq [.blockAssign (.var "bs_ena") (.lit (Bit4.natToBits 32 0))])) =
        (vEnvSet envW "bs_ena" (vResize 1 (Bit4.natToBits 32 1)), []) := by
      rw [evalVStmt_ifElse]
      have hc1 : evalVExpr envW (.binOp .logEq (.var "BLKSELA") (.var "BLK_SEL_0")) = #[.one] := by
        simp only [evalVExpr, envW, env0, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte, Option.getD]
        exact h3eq
      rw [hc1, ht1]; simp only [↓reduceIte, evalVStmt_seq1, evalVStmt_block]
      simp only [evalVExpr, writeVLhs, envW, env0, vEnvGet?, vEnvSet, String.reduceEq, beq_iff_eq, ↓reduceIte, hopt1]
      rfl
    rw [evalVStmt_seq2, h1]; dsimp only
    rw [evalVStmt_ifElse]
    have hc2 : evalVExpr (vEnvSet envW "bs_ena" (vResize 1 (Bit4.natToBits 32 1)))
        (.binOp .logEq (.var "BLKSELB") (.var "BLK_SEL_1")) = #[.one] := by
      simp only [evalVExpr, envW, env0, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte, Option.getD]
      exact h3eq
    rw [hc2, ht1]; simp only [↓reduceIte, evalVStmt_seq1, evalVStmt_block]
    simp only [evalVExpr, writeVLhs, envW, env0, vEnvGet?, vEnvSet, String.reduceEq, beq_iff_eq, ↓reduceIte, hopt1]
    rfl
  have hres1 : vResize 1 (Bit4.natToBits 32 1) = #[.one] := by decide
  let envBs := vEnvSet (vEnvSet envW "bs_ena" #[.one]) "bs_enb" #[.one]
  have henvBs' : evalCombAlways envW expectedBlkSelBody = envBs := by
    rw [henvBs, hres1]
  let envPcea := vEnvSet envBs "pcea" (vLogAnd (vLogAnd #[cea] #[.one]) #[.one])
  let envPceb := vEnvSet envPcea "pceb" (vLogAnd #[ceb] #[.one])
  have hpceaV : evalVExpr envBs (.binOp .logAnd (.binOp .logAnd (.var "CEA") (.var "bs_ena")) (.var "grstn")) =
      vLogAnd (vLogAnd #[cea] #[.one]) #[.one] := by
    simp [evalVExpr, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?]
  have hpcebV : evalVExpr envPcea (.binOp .logAnd (.var "CEB") (.var "bs_enb")) = vLogAnd #[ceb] #[.one] := by
    simp [evalVExpr, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?]
  -- Evaluate combBody = .seq [chainA, chainB]
  let addrAVal := match bw with
    | 1 => ada
    | 16 => vConcat [vSlice ada 13 4, Bit4.natToBits 4 0]
    | _ => vConcat [vSlice ada 13 5, Bit4.natToBits 5 0]
  let envPre := evalCombAlways envPceb (.seq [chainA, chainB])
  have hcombProps :
      vEnvGet envPre "addr_a" = addrAVal ∧
      addrAVal.size = 14 ∧
      vSlice (vEnvGet envPre "mem_b") (bw - 1) 0 = sdpbReadBitsGowin st.mem bw adb ∧
      vEnvGet envPre "bit_width_d0" = Bit4.natToBits 32 bw ∧
      vEnvGet envPre "BIT_WIDTH_1" = Bit4.natToBits 32 bw ∧
      vEnvGet envPre "grstn" = #[.one] ∧
      vEnvGet envPre "RESET" = #[rst] ∧
      vEnvGet envPre "OCE" = #[.zero] ∧
      vEnvGet envPre "ADA" = ada ∧
      vEnvGet envPre "DI" = vResize 32 di ∧
      vEnvGet envPre "ram_MEM" = st.mem ∧
      vEnvGet envPre "bp_reg_sync" = vResize 32 st.bpReg ∧
      vEnvGet envPre "bp_reg" = vResize 32 st.bpReg ∧
      vEnvGet envPre "pl_reg" = Bit4.natToBits 32 0 ∧
      vEnvGet envPre "RESET_MODE" = strToVVal "SYNC" ∧
      vEnvGet envPre "READ_MODE" = #[.zero] ∧
      vEnvGet envPre "pcea" = vLogAnd (vLogAnd #[cea] #[.one]) #[.one] ∧
      vEnvGet envPre "pceb" = vLogAnd #[ceb] #[.one] := by
    rcases hbw with rfl | rfl | rfl
    · -- bw = 1 (aw = 14)
      have haw : aw = 14 := rfl
      have hstA := checkWidthIfChainAux_eval envPceb [] "bit_width_a0" expectedSdpbAddrABranches [] chainA hChA
        14 (.seq [.blockAssign (.partSel "addr_a" 13 0) (.partSel (.var "ADA") 13 0),
                  .blockAssign (.bitSel "mem_a" (.lit (Bit4.natToBits 32 0))) (.bitSel (.var "ram_MEM") (.var "addr_a"))])
        (by decide) (by simp [envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?, haw]) (by decide) (by simp)
      have heA : evalVStmt envPceb [] chainA =
          let e1 := vEnvSet envPceb "addr_a" ada
          (vEnvSet e1 "mem_a" (vWriteBit (Bit4.allX 32) (Bit4.natToBits 32 0) ((vDynBitSelect st.mem ada).getD 0 .x)), []) := by
        rw [hstA, evalVStmt_seq2, evalVStmt_block, evalVStmt_block]
        have hvs : vSlice ada 13 0 = ada := vSlice_full (by omega)
        have hws : vWriteSlice (Bit4.natToBits 14 0) ada 13 0 = ada := vWriteSlice_full (by simp [Bit4.natToBits]) (by omega)
        simp only [evalVExpr, writeVLhs, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvGet?, vEnvSet,
                   String.reduceEq, beq_iff_eq, ↓reduceIte, hopt1, Option.getD, hvs, hws]
      let eA := vEnvSet (vEnvSet envPceb "addr_a" ada) "mem_a"
        (vWriteBit (Bit4.allX 32) (Bit4.natToBits 32 0) ((vDynBitSelect st.mem ada).getD 0 .x))
      have hstB := checkWidthIfChainAux_eval eA [] "bit_width_a1" expectedSdpbAddrBBranches [] chainB hChB
        14 (.seq [.blockAssign (.partSel "addr_b" 13 0) (.partSel (.var "ADB") 13 0),
                  .blockAssign (.bitSel "mem_b" (.lit (Bit4.natToBits 32 0))) (.bitSel (.var "ram_MEM") (.var "addr_b"))])
        (by decide) (by simp [eA, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?, haw]) (by decide) (by simp)
      have hePre : envPre =
          let e2 := vEnvSet eA "addr_b" adb
          vEnvSet e2 "mem_b" (vWriteBit (Bit4.allX 32) (Bit4.natToBits 32 0) ((vDynBitSelect st.mem adb).getD 0 .x)) := by
        apply evalCombAlways_of_no_nb
        rw [evalVStmt_seq2, heA]; dsimp only
        rw [hstB, evalVStmt_seq2, evalVStmt_block, evalVStmt_block]
        have hvs : vSlice adb 13 0 = adb := vSlice_full (by omega)
        have hws : vWriteSlice (Bit4.natToBits 14 0) adb 13 0 = adb := vWriteSlice_full (by simp [Bit4.natToBits]) (by omega)
        simp only [evalVExpr, writeVLhs, eA, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvGet?, vEnvSet,
                   String.reduceEq, beq_iff_eq, ↓reduceIte, hopt1, Option.getD, hvs, hws]
      rw [hePre]; dsimp only
      refine ⟨by simp [eA, addrAVal, vEnvGet, vEnvSet, vEnvGet?], hada, ?_,
              by simp [eA, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eA, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eA, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eA, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eA, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eA, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eA, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eA, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eA, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eA, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eA, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eA, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eA, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eA, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eA, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?]⟩
      rw [vEnvGet_set_self]
      simp only [sdpbReadBitsGowin]
      have hex0 : adb.extract 0 14 = adb := by
        apply Array.ext; · simp [hadb]
        · intro i h1 h2; simp
      rw [hex0]
      cases hadbN : Bit4.bitsToOptionNat adb with
      | none =>
        apply Array.ext; · simp [vSlice, Bit4.allX]
        · intro i h1 h2; have hi0 : i = 0 := by simp [vSlice] at h1; omega
          subst hi0; simp [vSlice, vWriteBit, bitsToOptionNat_natToBits 32 0 (by decide), vDynBitSelect, hadbN, Bit4.allX, Array.getD, Array.set!, Array.setIfInBounds]
      | some aVal =>
        apply Array.ext; · simp [vSlice]
        · intro i h1 h2; have hi0 : i = 0 := by simp [vSlice] at h1; omega
          subst hi0; simp [vSlice, vWriteBit, bitsToOptionNat_natToBits 32 0 (by decide), vDynBitSelect, hadbN, Bit4.allX, Array.getD, Array.set!, Array.setIfInBounds, Nat.shiftLeft_eq]
    · -- bw = 16 (aw = 10)
      have haw : aw = 10 := rfl
      have haddrASz : addrAVal.size = 14 := by simp [addrAVal, vConcat_pair, vSlice, Bit4.natToBits]
      let addrBVal := vConcat [vSlice adb 13 4, Bit4.natToBits 4 0]
      have haddrBSz : addrBVal.size = 14 := by simp [addrBVal, vConcat_pair, vSlice, Bit4.natToBits]
      have hstA := checkWidthIfChainAux_eval envPceb [] "bit_width_a0" expectedSdpbAddrABranches [] chainA hChA
        10 (.seq [.blockAssign (.partSel "addr_a" 13 0) (.concat [.partSel (.var "ADA") 13 4, .lit (Bit4.natToBits 4 0)]),
                  .blockAssign (.partSel "mem_a" 15 0) (.concat (mkMemReadConcat "ram_MEM" "addr_a" 0 16))])
        (by decide) (by simp [envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?, haw]) (by decide) (by simp)
      let eA1 := vEnvSet envPceb "addr_a" addrAVal
      let eA := vEnvSet eA1 "mem_a" (vWriteSlice (Bit4.allX 32) (evalVExpr eA1 (.concat (mkMemReadConcat "ram_MEM" "addr_a" 0 16))) 15 0)
      have heA : evalVStmt envPceb [] chainA = (eA, []) := by
        rw [hstA, evalVStmt_seq2, evalVStmt_block, evalVStmt_block]
        have hws : vWriteSlice (Bit4.natToBits 14 0) addrAVal 13 0 = addrAVal := vWriteSlice_full (by simp [Bit4.natToBits]) haddrASz
        have hev : evalVExpr envPceb (.concat [.partSel (.var "ADA") 13 4, .lit (Bit4.natToBits 4 0)]) = addrAVal := by
          simp only [evalVExpr, evalVExprList, addrAVal, envPceb, envPcea, envBs, envW, env0,
                     vEnvGet, vEnvGet?, vEnvSet, String.reduceEq, beq_iff_eq, ↓reduceIte, Option.getD]
        have hstep1 : writeVLhs envPceb envPceb (.partSel "addr_a" 13 0)
            (evalVExpr envPceb (.concat [.partSel (.var "ADA") 13 4, .lit (Bit4.natToBits 4 0)])) = eA1 := by
          rw [hev]
          have hgetA : vEnvGet? envPceb "addr_a" = some (Bit4.natToBits 14 0) := by
            simp [envPceb, envPcea, envBs, envW, env0, vEnvSet, vEnvGet?]
          simp only [writeVLhs, hgetA, hopt1, Option.getD_some, hws, eA1]
        rw [hstep1]
        have hmemA0 : vEnvGet? eA1 "mem_a" = some (Bit4.allX 32) := by
          simp [eA1, envPceb, envPcea, envBs, envW, env0, vEnvSet, vEnvGet?]
        simp only [writeVLhs, hmemA0, hopt1, Option.getD_some, eA]
      have hstB := checkWidthIfChainAux_eval eA [] "bit_width_a1" expectedSdpbAddrBBranches [] chainB hChB
        10 (.seq [.blockAssign (.partSel "addr_b" 13 0) (.concat [.partSel (.var "ADB") 13 4, .lit (Bit4.natToBits 4 0)]),
                  .blockAssign (.partSel "mem_b" 15 0) (.concat (mkMemReadConcat "ram_MEM" "addr_b" 0 16))])
        (by decide) (by simp [eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?, haw]) (by decide) (by simp)
      let eB1 := vEnvSet eA "addr_b" addrBVal
      have hePre : envPre =
          vEnvSet eB1 "mem_b" (vWriteSlice (Bit4.allX 32) (evalVExpr eB1 (.concat (mkMemReadConcat "ram_MEM" "addr_b" 0 16))) 15 0) := by
        apply evalCombAlways_of_no_nb
        rw [evalVStmt_seq2, heA]; dsimp only
        rw [hstB, evalVStmt_seq2, evalVStmt_block, evalVStmt_block]
        have hws : vWriteSlice (Bit4.natToBits 14 0) addrBVal 13 0 = addrBVal := vWriteSlice_full (by simp [Bit4.natToBits]) haddrBSz
        simp only [evalVExpr, evalVExprList, writeVLhs, eB1, eA, eA1, addrBVal, envPceb, envPcea, envBs, envW, env0,
                   vEnvGet, vEnvGet?, vEnvSet, String.reduceEq, beq_iff_eq, ↓reduceIte, hopt1, Option.getD, hws]
      rw [hePre]
      refine ⟨by simp [eB1, eA, eA1, vEnvGet, vEnvSet, vEnvGet?], haddrASz, ?_,
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?]⟩
      rw [vEnvGet_set_self]
      have haddrBE : vEnvGet eB1 "addr_b" = addrBVal := by simp [eB1, vEnvGet, vEnvSet, vEnvGet?]
      have hmemBE : vEnvGet eB1 "ram_MEM" = st.mem := by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?]
      have hmr := evalVExpr_mkMemReadConcat eB1 "ram_MEM" "addr_b" (by rw [haddrBE, haddrBSz]; decide) 0 16 (by decide)
      have hmrSz : (evalVExpr eB1 (.concat (mkMemReadConcat "ram_MEM" "addr_b" 0 16))).size = 16 := by
        rw [hmr, haddrBE]; cases Bit4.bitsToOptionNat addrBVal <;> simp [Bit4.allX]
      rw [vSlice_vWriteSlice_prefix (by simp [Bit4.allX]) hmrSz, hmr, haddrBE, hmemBE,
          bitsToOptionNat_aligned_concat adb hadb 4 (by decide) (by decide)]
      simp only [sdpbReadBitsGowin]
      cases Bit4.bitsToOptionNat (adb.extract 4 14) <;> simp
    · -- bw = 32 (aw = 9): COMPLETE `mem_b[31:0] = {ram_MEM[addr_b+31], ..., ram_MEM[addr_b]}`!
      have haw : aw = 9 := rfl
      have haddrASz : addrAVal.size = 14 := by simp [addrAVal, vConcat_pair, vSlice, Bit4.natToBits]
      let addrBVal := vConcat [vSlice adb 13 5, Bit4.natToBits 5 0]
      have haddrBSz : addrBVal.size = 14 := by simp [addrBVal, vConcat_pair, vSlice, Bit4.natToBits]
      have hstA := checkWidthIfChainAux_eval envPceb [] "bit_width_a0" expectedSdpbAddrABranches [] chainA hChA
        9 (.seq [.blockAssign (.partSel "addr_a" 13 0) (.concat [.partSel (.var "ADA") 13 5, .lit (Bit4.natToBits 5 0)]),
                 .blockAssign (.partSel "mem_a" 31 0) (.concat (mkMemReadConcat "ram_MEM" "addr_a" 0 32))])
        (by decide) (by simp [envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?, haw]) (by decide) (by simp)
      let eA1 := vEnvSet envPceb "addr_a" addrAVal
      let eA := vEnvSet eA1 "mem_a" (vWriteSlice (Bit4.allX 32) (evalVExpr eA1 (.concat (mkMemReadConcat "ram_MEM" "addr_a" 0 32))) 31 0)
      have heA : evalVStmt envPceb [] chainA = (eA, []) := by
        rw [hstA, evalVStmt_seq2, evalVStmt_block, evalVStmt_block]
        have hws : vWriteSlice (Bit4.natToBits 14 0) addrAVal 13 0 = addrAVal := vWriteSlice_full (by simp [Bit4.natToBits]) haddrASz
        have hev : evalVExpr envPceb (.concat [.partSel (.var "ADA") 13 5, .lit (Bit4.natToBits 5 0)]) = addrAVal := by
          simp only [evalVExpr, evalVExprList, addrAVal, envPceb, envPcea, envBs, envW, env0,
                     vEnvGet, vEnvGet?, vEnvSet, String.reduceEq, beq_iff_eq, ↓reduceIte, Option.getD]
        have hstep1 : writeVLhs envPceb envPceb (.partSel "addr_a" 13 0)
            (evalVExpr envPceb (.concat [.partSel (.var "ADA") 13 5, .lit (Bit4.natToBits 5 0)])) = eA1 := by
          rw [hev]
          have hgetA : vEnvGet? envPceb "addr_a" = some (Bit4.natToBits 14 0) := by
            simp [envPceb, envPcea, envBs, envW, env0, vEnvSet, vEnvGet?]
          simp only [writeVLhs, hgetA, hopt1, Option.getD_some, hws, eA1]
        rw [hstep1]
        have hmemA0 : vEnvGet? eA1 "mem_a" = some (Bit4.allX 32) := by
          simp [eA1, envPceb, envPcea, envBs, envW, env0, vEnvSet, vEnvGet?]
        simp only [writeVLhs, hmemA0, hopt1, Option.getD_some, eA]
      have hstB := checkWidthIfChainAux_eval eA [] "bit_width_a1" expectedSdpbAddrBBranches [] chainB hChB
        9 (.seq [.blockAssign (.partSel "addr_b" 13 0) (.concat [.partSel (.var "ADB") 13 5, .lit (Bit4.natToBits 5 0)]),
                 .blockAssign (.partSel "mem_b" 31 0) (.concat (mkMemReadConcat "ram_MEM" "addr_b" 0 32))])
        (by decide) (by simp [eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?, haw]) (by decide) (by simp)
      let eB1 := vEnvSet eA "addr_b" addrBVal
      have hePre : envPre =
          vEnvSet eB1 "mem_b" (vWriteSlice (Bit4.allX 32) (evalVExpr eB1 (.concat (mkMemReadConcat "ram_MEM" "addr_b" 0 32))) 31 0) := by
        apply evalCombAlways_of_no_nb
        rw [evalVStmt_seq2, heA]; dsimp only
        rw [hstB, evalVStmt_seq2, evalVStmt_block, evalVStmt_block]
        have hws : vWriteSlice (Bit4.natToBits 14 0) addrBVal 13 0 = addrBVal := vWriteSlice_full (by simp [Bit4.natToBits]) haddrBSz
        simp only [evalVExpr, evalVExprList, writeVLhs, eB1, eA, eA1, addrBVal, envPceb, envPcea, envBs, envW, env0,
                   vEnvGet, vEnvGet?, vEnvSet, String.reduceEq, beq_iff_eq, ↓reduceIte, hopt1, Option.getD, hws]
      rw [hePre]
      refine ⟨by simp [eB1, eA, eA1, vEnvGet, vEnvSet, vEnvGet?], haddrASz, ?_,
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?],
              by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?]⟩
      rw [vEnvGet_set_self]
      have haddrBE : vEnvGet eB1 "addr_b" = addrBVal := by simp [eB1, vEnvGet, vEnvSet, vEnvGet?]
      have hmemBE : vEnvGet eB1 "ram_MEM" = st.mem := by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?]
      have hmr := evalVExpr_mkMemReadConcat eB1 "ram_MEM" "addr_b" (by rw [haddrBE, haddrBSz]; decide) 0 32 (by decide)
      have hmrSz : (evalVExpr eB1 (.concat (mkMemReadConcat "ram_MEM" "addr_b" 0 32))).size = 32 := by
        rw [hmr, haddrBE]; cases Bit4.bitsToOptionNat addrBVal <;> simp [Bit4.allX]
      rw [vSlice_vWriteSlice_prefix (by simp [Bit4.allX]) hmrSz, hmr, haddrBE, hmemBE,
          bitsToOptionNat_aligned_concat adb hadb 5 (by decide) (by decide)]
      simp only [sdpbReadBitsGowin]
      cases Bit4.bitsToOptionNat (adb.extract 5 14) <;> simp
  rcases hcombProps with ⟨hAddrAE, hAddrASz, hMemBVal, hd0E, hbw1E, hgr, hrstE, hoceE,
    hadaE, hdiE, hramE, hbpsE, hbpE, hplE, hrmodeE, hrmE, hpceaE, hpcebE⟩
  -- Evaluate CLKA write block (`nbA`)
  let clkABody := VStmt.seq [.ifElse (.var "pcea") (.seq [wrChain, .nonblockAssign (.var "mc") (.unOp .bitNot (.var "mc"))]) .noop]
  let nbA := (evalVStmt envPre [] clkABody).2
  have hpceaT : verilogIsTrue (vEnvGet envPre "pcea") = (cea == .one) := by
    rw [hpceaE]; exact verilogIsTrue_pcea_bit cea
  have hpcebT : verilogIsTrue (vEnvGet envPre "pceb") = (ceb == .one) := by
    rw [hpcebE]; exact verilogIsTrue_vLogAnd_one_bit ceb
  have hmemGet : vEnvGet? envPre "ram_MEM" = some st.mem := by
    cases h' : vEnvGet? envPre "ram_MEM" with
    | none =>
      have h1 : vEnvGet envPre "ram_MEM" = #[.x] := by simp [vEnvGet, h']
      rw [h1] at hramE; have := congrArg Array.size hramE; simp at this; omega
    | some v => simp [vEnvGet, h'] at hramE; subst hramE; rfl
  have hnbAProps :
      (vEnvGet? nbA "ram_MEM" <|> vEnvGet? envPre "ram_MEM") = some (sdpbNextGowin bw st cea ceb rst ada adb di).mem ∧
      (∀ v, v ≠ "ram_MEM" → v ≠ "mc" → vEnvGet? nbA v = none) := by
    dsimp only [nbA, clkABody]
    rw [evalVStmt_seq1, evalVStmt_ifElse, evalVExpr_var_eq, hpceaT]
    cases cea with
    | zero | x | z =>
      have hF : (Bit4.zero == Bit4.one) = false ∧ (Bit4.x == Bit4.one) = false ∧ (Bit4.z == Bit4.one) = false := by decide
      simp only [hF, Bool.false_eq_true, ↓reduceIte, evalVStmt_noop, vEnvGet?, sdpbNextGowin]
      exact ⟨by rw [show (none <|> vEnvGet? envPre "ram_MEM") = vEnvGet? envPre "ram_MEM" from rfl, hmemGet],
             fun _ _ _ => trivial⟩
    | one =>
      simp only [beq_self_eq_true, ↓reduceIte, evalVStmt_seq2]
      have hmcDisj : ∀ (e n : VEnv) (v : String), v ≠ "mc" →
          vEnvGet? (evalVStmt e n (.nonblockAssign (.var "mc") (.unOp .bitNot (.var "mc")))).2 v = vEnvGet? n v := by
        intro e n v hne
        exact (evalVStmt_disjoint e n (.nonblockAssign (.var "mc") (.unOp .bitNot (.var "mc"))) v
          (by simp [vStmtAssignedVars, vLhsVars]; exact hne)).2
      rcases hbw with rfl | rfl | rfl
      · -- bw = 1 write
        have hwrStep := checkWidthIfChainAux_eval envPre [] "bit_width_d0" expectedSdpbWriteBranches [] wrChain hWrCh
          1 (.nonblockAssign (.bitSel "ram_MEM" (.var "addr_a")) (.bitSel (.var "DI") (.lit (Bit4.natToBits 32 0))))
          (by decide) hd0E (by decide) (by simp)
        rw [hwrStep]
        have hrhs0 : evalVExpr envPre (.bitSel (.var "DI") (.lit (Bit4.natToBits 32 0))) = #[di.getD 0 .x] := by
          have h0lt : 0 < di.size := by omega
          simp [evalVExpr, hdiE, vDynBitSelect, bitsToOptionNat_natToBits 32 0 (by decide), vResize, Array.getD, h0lt]
        refine ⟨?_, ?_⟩
        · rw [hmcDisj _ _ "ram_MEM" (by decide), evalVStmt_nonblock]
          simp only [writeVLhs, evalVExpr_var_eq, hAddrAE, addrAVal, hrhs0, vEnvGet?, hmemGet,
                     show (none <|> some st.mem) = some st.mem from rfl, Option.getD_some,
                     vEnvSet, vEnvGet?_cons_self, option_orElse_some, Option.some.injEq, sdpbNextGowin]
          unfold vWriteBit
          cases hadN : Bit4.bitsToOptionNat ada with
          | none => rfl
          | some adVal =>
            have hlt14 : adVal < 16384 := by
              have := bitsToOptionNat_lt hadN; rw [hada] at this
              have h14 : 2 ^ 14 = 16384 := by decide
              omega
            have hmask : adVal &&& 0x3FFF = adVal := by
              have h14 : 0x3FFF = 2 ^ 14 - 1 := by decide
              rw [h14, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
            simp [hmask, Array.getD]
        · intro v hneR hneM
          rw [hmcDisj _ _ v hneM, evalVStmt_nonblock]
          exact writeVLhs_disjoint envPre [] _ _ v (by simp [vLhsVars]; exact hneR)
      · -- bw = 16 write (2 byte lanes)
        have hwrStep := checkWidthIfChainAux_eval envPre [] "bit_width_d0" expectedSdpbWriteBranches [] wrChain hWrCh
          16 (.seq [expectedSdpbByteWrite 0, expectedSdpbByteWrite 1])
          (by decide) hd0E (by decide) (by simp)
        rw [hwrStep, evalVStmt_seq2]; dsimp only
        have hmem0 : (vEnvGet? [] "ram_MEM" <|> vEnvGet? envPre "ram_MEM") = some st.mem := hmemGet
        have hbw0 := evalSdpbByteWrite_sound envPre [] ada di st.mem 16 0 hada (by omega) (by omega) hdi (by omega)
          hadaE hdiE (by rw [hAddrAE]; exact hAddrASz) hmem0
        dsimp only at hbw0
        rw [hbw0.1]
        have hbw1' := evalSdpbByteWrite_sound envPre (evalVStmt envPre [] (expectedSdpbByteWrite 0)).2 ada di _ 16 1
          hada (by omega) (by omega) hdi (by omega) hadaE hdiE (by rw [hAddrAE]; exact hAddrASz) hbw0.2.1
        dsimp only at hbw1'
        refine ⟨?_, ?_⟩
        · rw [hmcDisj _ _ "ram_MEM" (by decide), hbw1'.2.1, hAddrAE]
          simp only [addrAVal]
          rw [bitsToOptionNat_aligned_concat ada hada 4 (by decide) (by decide)]
          simp only [sdpbNextGowin]
          cases Bit4.bitsToOptionNat (ada.extract 4 14) <;> rfl
        · intro v hneR hneM
          rw [hmcDisj _ _ v hneM, hbw1'.2.2 v hneR, hbw0.2.2 v hneR]; rfl
      · -- bw = 32 write (ALL 4 byte lanes!)
        have hwrStep := checkWidthIfChainAux_eval envPre [] "bit_width_d0" expectedSdpbWriteBranches [] wrChain hWrCh
          32 (.seq [expectedSdpbByteWrite 0, expectedSdpbByteWrite 1, expectedSdpbByteWrite 2, expectedSdpbByteWrite 3])
          (by decide) hd0E (by decide) (by simp)
        rw [hwrStep, evalVStmt_seq4]; dsimp only
        have hmem0 : (vEnvGet? [] "ram_MEM" <|> vEnvGet? envPre "ram_MEM") = some st.mem := hmemGet
        have hbw0 := evalSdpbByteWrite_sound envPre [] ada di st.mem 32 0 hada (by omega) (by omega) hdi (by omega)
          hadaE hdiE (by rw [hAddrAE]; exact hAddrASz) hmem0
        dsimp only at hbw0; rw [hbw0.1]
        have hbw1' := evalSdpbByteWrite_sound envPre _ ada di _ 32 1 hada (by omega) (by omega) hdi (by omega)
          hadaE hdiE (by rw [hAddrAE]; exact hAddrASz) hbw0.2.1
        dsimp only at hbw1'; rw [hbw1'.1]
        have hbw2 := evalSdpbByteWrite_sound envPre _ ada di _ 32 2 hada (by omega) (by omega) hdi (by omega)
          hadaE hdiE (by rw [hAddrAE]; exact hAddrASz) hbw1'.2.1
        dsimp only at hbw2; rw [hbw2.1]
        have hbw3 := evalSdpbByteWrite_sound envPre _ ada di _ 32 3 hada (by omega) (by omega) hdi (by omega)
          hadaE hdiE (by rw [hAddrAE]; exact hAddrASz) hbw2.2.1
        dsimp only at hbw3
        refine ⟨?_, ?_⟩
        · rw [hmcDisj _ _ "ram_MEM" (by decide), hbw3.2.1, hAddrAE]
          simp only [addrAVal]
          rw [bitsToOptionNat_aligned_concat ada hada 5 (by decide) (by decide)]
          simp only [sdpbNextGowin]
          cases Bit4.bitsToOptionNat (ada.extract 5 14) <;> rfl
        · intro v hneR hneM
          rw [hmcDisj _ _ v hneM, hbw3.2.2 v hneR, hbw2.2.2 v hneR, hbw1'.2.2 v hneR, hbw0.2.2 v hneR]; rfl
  -- Evaluate CLKB sync block on `nbA` -> `nbAB`
  have hclkB := evalBramSyncClkB_sound envPre nbA 32 bw st.bpReg (vEnvGet envPre "mem_b") ceb rst expectedSdpbSyncClkB
    (Or.inl ⟨rfl, rfl⟩) hbw1 hbw32 hbpSz hgr hrstE hoceE hpcebT hbw1E hbpsE rfl
    (hnbAProps.2 "bp_reg_sync" (by decide) (by decide))
  let nbAB := (evalVStmt envPre nbA expectedSdpbSyncClkB).2
  let envAfterClk := commitNB envPre nbAB
  have hdisjB : ∀ nm, (vStmtAssignedVars expectedSdpbSyncClkB).contains nm = false →
      vEnvGet? nbAB nm = vEnvGet? nbA nm := fun nm hnm =>
    (evalVStmt_disjoint envPre nbA expectedSdpbSyncClkB nm hnm).2
  have hramAfter : vEnvGet envAfterClk "ram_MEM" = (sdpbNextGowin bw st cea ceb rst ada adb di).mem := by
    simp only [envAfterClk, vEnvGet, commitNB, vEnvGet?_append]
    rw [hdisjB "ram_MEM" (by decide), hnbAProps.1]; rfl
  have hmode2 : vEnvGet envAfterClk "RESET_MODE" = strToVVal "SYNC" := by
    rw [vEnvGet_commitNB_of_get?_none _ _ _ (by rw [hdisjB "RESET_MODE" (by decide)]; exact hnbAProps.2 "RESET_MODE" (by decide) (by decide)), hrmodeE]
  have hrm2 : vEnvGet envAfterClk "READ_MODE" = #[.zero] := by
    rw [vEnvGet_commitNB_of_get?_none _ _ _ (by rw [hdisjB "READ_MODE" (by decide)]; exact hnbAProps.2 "READ_MODE" (by decide) (by decide)), hrmE]
  have hbp2 : vEnvGet envAfterClk "bp_reg" = vResize 32 st.bpReg := by
    rw [vEnvGet_commitNB_of_get?_none _ _ _ (by rw [hdisjB "bp_reg" (by decide)]; exact hnbAProps.2 "bp_reg" (by decide) (by decide)), hbpE]
  have hpl2 : vEnvGet envAfterClk "pl_reg" = Bit4.natToBits 32 0 := by
    rw [vEnvGet_commitNB_of_get?_none _ _ _ (by rw [hdisjB "pl_reg" (by decide)]; exact hnbAProps.2 "pl_reg" (by decide) (by decide)), hplE]
  have hdoEval := evalSyncResetMux_do envAfterClk
    (.seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) rtBr expectedSyncResetMuxElse])
    (.ite (.binOp .logEq (.var "READ_MODE") (.lit #[.zero])) (.var "bp_reg") (.var "pl_reg"))
    (vEnvGet envAfterClk "bp_reg_sync") 32 (by decide) hclkB.1 ⟨rtBr, rfl⟩ (Or.inr rfl)
    hmode2 hrm2 rfl (by rw [hbp2]; simp [vResize]) (by rw [hpl2]; simp [Bit4.natToBits])
  rw [show evalCombAlways env0 (.seq [case0, case1]) = envW from henvW]
  rw [show evalCombAlways envW expectedBlkSelBody = envBs from henvBs']
  dsimp only
  rw [hpceaV, hpcebV]
  dsimp only [envAfterClk, nbAB, nbA, envPre, envPceb, envPcea] at hramAfter hdoEval hclkB ⊢
  rw [hramAfter, hdoEval, hclkB.2, hMemBVal]
  cases rst <;> cases ceb <;> rfl

/-! ### `SDPX9B` Soundness (9-bit Reads & Writes) -/

private theorem evalSdpx9bAddrMul (ad : VVal) (had : ad.size = 14) :
    let prod := vMul (max (vSlice ad 13 3).size (Bit4.natToBits 32 9).size) (vSlice ad 13 3) (Bit4.natToBits 32 9)
    let addr := vWriteSlice (Bit4.natToBits 15 0) prod 14 0
    addr.size = 15 ∧
    Bit4.bitsToOptionNat addr = (Bit4.bitsToOptionNat (ad.extract 3 14)).map (· * 9) := by
  dsimp only
  have hvs : vSlice ad 13 3 = ad.extract 3 14 := vSlice_eq_extract ad 13 3 (by omega) (by decide)
  have hsz11 : (ad.extract 3 14).size = 11 := by simp [had]
  have hsz32 : (Bit4.natToBits 32 9).size = 32 := by simp [Bit4.natToBits]
  have hsz15 : (Bit4.natToBits 15 0).size = 15 := by simp [Bit4.natToBits]
  have hmax : max (vSlice ad 13 3).size (Bit4.natToBits 32 9).size = 32 := by rw [hvs, hsz11, hsz32]; decide
  refine ⟨by simp [vWriteSlice, Bit4.natToBits], ?_⟩
  rw [hmax, hvs]
  unfold vMul
  rw [vResize_of_size hsz32, bitsToOptionNat_natToBits 32 9 (by decide),
      bitsToOptionNat_vResize_ge (by omega : (ad.extract 3 14).size ≤ 32)]
  cases h : Bit4.bitsToOptionNat (ad.extract 3 14) with
  | none =>
    simp only [Option.map_none]
    rw [bitsToOptionNat_none_iff]
    refine ⟨0, by simp [vWriteSlice, Bit4.natToBits], Or.inl ?_⟩
    simp [vWriteSlice, Bit4.natToBits, Bit4.allX, Array.getD]
  | some wIdx =>
    simp only [Option.map_some]
    have hwlt : wIdx < 2048 := by
      have := bitsToOptionNat_lt h; rw [hsz11] at this
      have h11 : 2 ^ 11 = 2048 := by decide
      omega
    have hm15 : wIdx * 9 < 2 ^ 15 := by
      have h15 : 2 ^ 15 = 32768 := by decide
      omega
    have hm32 : wIdx * 9 < 2 ^ 32 := Nat.lt_of_lt_of_le hm15 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.mod_eq_of_lt hm32]
    have heq : vWriteSlice (Bit4.natToBits 15 0) (Bit4.natToBits 32 (wIdx * 9)) 14 0 = Bit4.natToBits 15 (wIdx * 9) := by
      apply Array.ext
      · simp [vWriteSlice, Bit4.natToBits]
      · intro i h1 h2
        have hi15 : i < 15 := by simp [Bit4.natToBits] at h2; exact h2
        have hi14 : i ≤ 14 := by omega
        have hi32 : i < 32 := by omega
        simp [vWriteSlice, Bit4.natToBits, Array.getD, hi14, hi32]
    rw [heq]
    exact bitsToOptionNat_natToBits 15 (wIdx * 9) hm15

private theorem checkSdpx9bMod_extract (m : VModParsed) (h : checkSdpx9bMod m = .ok ()) :
    m.assigns = [
      (.var "DO", .ite (.binOp .logEq (.var "READ_MODE") (.lit #[.zero])) (.var "bp_reg") (.var "pl_reg")),
      (.var "pcea", .binOp .logAnd (.binOp .logAnd (.var "CEA") (.var "bs_ena")) (.var "grstn")),
      (.var "pceb", .binOp .logAnd (.var "CEB") (.var "bs_enb"))
    ] ∧
    ∃ init0 case0 case1 sBs sComb chainA chainB sA wrChain sRst rtBr sAsync asyncB sB,
      m.inits = [init0, .seq [case0, case1]] ∧
      m.always = [
        (sBs, expectedBlkSelBody),
        (sComb, .seq [chainA, chainB]),
        (sA, .seq [.ifElse (.var "pcea") (.seq [wrChain, .nonblockAssign (.var "mc") (.unOp .bitNot (.var "mc"))]) .noop]),
        (sRst, .seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) rtBr expectedSyncResetMuxElse]),
        (sAsync, asyncB),
        (sB, expectedSdpx9bSyncClkB)
      ] ∧
      checkCaseMap "bit_width_d0" "bit_width_a0" [(9, 11)] case0 = true ∧
      checkCaseMap "bit_width_d1" "bit_width_a1" [(9, 11)] case1 = true ∧
      checkWidthIfChain "bit_width_a0" expectedSdpx9bAddrABranches chainA = true ∧
      checkWidthIfChain "bit_width_a1" expectedSdpx9bAddrBBranches chainB = true ∧
      checkWidthIfChain "bit_width_d0" expectedSdpx9bWriteBranches wrChain = true := by
  unfold checkSdpx9bMod at h
  rcases bind_ok_unit h with ⟨_, h⟩
  rcases bind_ok_unit h with ⟨_, h⟩
  rcases bind_ok_unit h with ⟨hAss, h⟩
  have hassigns := beq_iff_eq.mp (checkCond_ok hAss)
  split at h
  · rename_i init0 case0 case1 sBs bsBody sComb combBody sA clkABody sRst rstMuxBody sAsync asyncB sB syncB hinits halw
    rcases bind_ok_unit h with ⟨_, h⟩
    rcases bind_ok_unit h with ⟨hCases, h⟩
    rcases bind_ok_unit h with ⟨hBs, h⟩
    have hCases' := checkCond_ok hCases
    simp only [Bool.and_eq_true] at hCases'
    have hBsEq : bsBody = expectedBlkSelBody := by
      have := checkCond_ok hBs; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
    have hcombEq : ∃ chainA chainB, combBody = .seq [chainA, chainB] := by
      cases combBody with
      | seq l =>
        cases l with
        | cons a l1 =>
          cases l1 with
          | cons b l2 =>
            cases l2 with
            | nil => exact ⟨a, b, rfl⟩
            | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
          | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
        | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    rcases hcombEq with ⟨chainA, chainB, rfl⟩
    simp only at h
    rcases bind_ok_unit h with ⟨hChA, h⟩
    rcases bind_ok_unit h with ⟨hChB, h⟩
    rcases bind_ok_unit h with ⟨_, h⟩
    have hclkAEq : ∃ wrChain,
        clkABody = .seq [.ifElse (.var "pcea") (.seq [wrChain, .nonblockAssign (.var "mc") (.unOp .bitNot (.var "mc"))]) .noop] := by
      cases clkABody with
      | seq l =>
        cases l with
        | cons s0 l1 =>
          cases l1 with
          | nil =>
            cases s0 with
            | ifElse c tb eb =>
              cases c with
              | var vn =>
                by_cases hvn : vn = "pcea"
                · subst hvn
                  cases tb with
                  | seq tl =>
                    cases tl with
                    | cons w0 tl1 =>
                      cases tl1 with
                      | cons m0 tl2 =>
                        cases tl2 with
                        | nil =>
                          by_cases hm0 : m0 = .nonblockAssign (.var "mc") (.unOp .bitNot (.var "mc"))
                          · subst hm0
                            cases eb with
                            | noop => exact ⟨w0, rfl⟩
                            | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                          · cases m0 <;> simp [hm0, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                        | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                      | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                    | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                  | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                · simp [hvn, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
              | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
            | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
          | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
        | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    rcases hclkAEq with ⟨wrChain, rfl⟩
    simp only at h
    rcases bind_ok_unit h with ⟨hWrCh, h⟩
    have hrstEq : ∃ rtBr relseBr,
        rstMuxBody = .seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) rtBr relseBr] := by
      cases rstMuxBody with
      | seq l =>
        cases l with
        | cons s0 l1 =>
          cases l1 with
          | nil =>
            cases s0 with
            | ifElse c tb eb =>
              cases c with
              | binOp op a b =>
                cases op <;> try (simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h; done)
                cases a with
                | var vn =>
                  by_cases hvn : vn = "RESET_MODE"
                  · subst hvn
                    cases b with
                    | strLit sv =>
                      by_cases hsv : sv = "ASYNC"
                      · subst hsv; exact ⟨tb, eb, rfl⟩
                      · simp [hsv, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                    | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                  · simp [hvn, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
              | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
            | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
          | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
        | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    rcases hrstEq with ⟨rtBr, relseBr, rfl⟩
    simp only at h
    rcases bind_ok_unit h with ⟨hRstElse, h⟩
    rcases bind_ok_unit h with ⟨_, hSync⟩
    have hElseEq : relseBr = expectedSyncResetMuxElse := by
      have := checkCond_ok hRstElse; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
    have hSyncEq : syncB = expectedSdpx9bSyncClkB := by
      have := checkCond_ok hSync; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
    have hChA' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hChA)).2
    subst hBsEq hElseEq hSyncEq
    exact ⟨hassigns, init0, case0, case1, sBs, sComb, chainA, chainB, sA, wrChain, sRst, rtBr, sAsync, asyncB, sB,
           hinits, halw, hCases'.1, hCases'.2, hChA', checkCond_ok hChB, checkCond_ok hWrCh⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem checkSdpx9bMod_sound (m : VModParsed) (h : checkSdpx9bMod m = .ok ()) :
    ∀ st, st.mem.size = 18432 → st.bpReg.size = 9 →
      ∀ cea ceb rst ada adb di, ada.size = 14 → adb.size = 14 → di.size = 9 →
        evalSdpx9bFromMod m st cea ceb rst ada adb di =
          sdpx9bNextGowin st cea ceb rst ada adb di := by
  rcases checkSdpx9bMod_extract m h with ⟨hassigns, init0, case0, case1, sBs, sComb, chainA, chainB, sA, wrChain,
    sRst, rtBr, sAsync, asyncB, sB, hinits, halw, hCase0, hCase1, hChA, hChB, hWrCh⟩
  intro st hmemSz hbpSz cea ceb rst ada adb di hada hadb hdi
  unfold evalSdpx9bFromMod
  rw [hinits, halw]
  dsimp only
  have hpceaF : findAssign? m (.var "pcea") =
      some (.binOp .logAnd (.binOp .logAnd (.var "CEA") (.var "bs_ena")) (.var "grstn")) := by
    simp [findAssign?, hassigns]
  have hpcebF : findAssign? m (.var "pceb") = some (.binOp .logAnd (.var "CEB") (.var "bs_enb")) := by
    simp [findAssign?, hassigns]
  have hdoF : findAssign? m (.var "DO") =
      some (.ite (.binOp .logEq (.var "READ_MODE") (.lit #[.zero])) (.var "bp_reg") (.var "pl_reg")) := by
    simp [findAssign?, hassigns]
  rw [hpceaF, hpcebF, hdoF]
  let env0 : VEnv := [
    ("BIT_WIDTH_0", Bit4.natToBits 32 9),
    ("BIT_WIDTH_1", Bit4.natToBits 32 9),
    ("bit_width_d0", Bit4.natToBits 32 9),
    ("bit_width_d1", Bit4.natToBits 32 9),
    ("bit_width_a0", Bit4.natToBits 32 0),
    ("bit_width_a1", Bit4.natToBits 32 0),
    ("READ_MODE", #[.zero]),
    ("RESET_MODE", strToVVal "SYNC"),
    ("BLK_SEL_0", Bit4.natToBits 3 0),
    ("BLK_SEL_1", Bit4.natToBits 3 0),
    ("BLKSELA", Bit4.natToBits 3 0),
    ("BLKSELB", Bit4.natToBits 3 0),
    ("OCE", #[.zero]),
    ("grstn", #[.one]),
    ("CEA", #[cea]),
    ("CEB", #[ceb]),
    ("RESET", #[rst]),
    ("ADA", ada),
    ("ADB", adb),
    ("DI", vResize 36 di),
    ("ram_MEM", st.mem),
    ("bp_reg_sync", vResize 36 st.bpReg),
    ("bp_reg", vResize 36 st.bpReg),
    ("pl_reg_sync", Bit4.natToBits 36 0),
    ("pl_reg", Bit4.natToBits 36 0),
    ("addr_a", Bit4.natToBits 15 0),
    ("addr_b", Bit4.natToBits 15 0),
    ("mem_a", Bit4.allX 36),
    ("mem_b", Bit4.allX 36),
    ("bs_ena", #[.x]),
    ("bs_enb", #[.x]),
    ("mc", #[.zero])
  ]
  have henvW : evalCombAlways env0 (.seq [case0, case1]) =
      vEnvSet (vEnvSet env0 "bit_width_a0" (Bit4.natToBits 32 11)) "bit_width_a1" (Bit4.natToBits 32 11) := by
    apply evalCombAlways_of_no_nb
    rw [evalVStmt_seq2]
    have hc0 := evalVStmt_checkCaseMap env0 "bit_width_d0" "bit_width_a0" [(9, 11)] case0 hCase0
      9 11 (by decide) (by simp [env0, vEnvGet, vEnvGet?]) (by decide)
      ⟨Bit4.natToBits 32 0, by simp [env0, vEnvGet?], by simp [Bit4.natToBits]⟩
    rw [hc0]; dsimp only
    exact evalVStmt_checkCaseMap _ "bit_width_d1" "bit_width_a1" [(9, 11)] case1 hCase1
      9 11 (by decide) (by simp [env0, vEnvGet, vEnvSet, vEnvGet?]) (by decide)
      ⟨Bit4.natToBits 32 0, by simp [env0, vEnvSet, vEnvGet?], by simp [Bit4.natToBits]⟩
  let envW := vEnvSet (vEnvSet env0 "bit_width_a0" (Bit4.natToBits 32 11)) "bit_width_a1" (Bit4.natToBits 32 11)
  have h3eq : vLogEq (Bit4.natToBits 3 0) (Bit4.natToBits 3 0) = #[.one] := by
    have hsz3 : (Bit4.natToBits 3 0).size = 3 := by simp [Bit4.natToBits]
    simp [vLogEq, hsz3, vResize_of_size hsz3, bitsToOptionNat_natToBits 3 0 (by decide), Bit4.ofBool]
  have ht1 : verilogIsTrue #[Bit4.one] = true := by simp [verilogIsTrue]
  have hopt1 : ∀ {α : Type} (x : α) (y : Option α), (some x <|> y) = some x := fun _ _ => rfl
  have hres1 : vResize 1 (Bit4.natToBits 32 1) = #[.one] := by decide
  let envBs := vEnvSet (vEnvSet envW "bs_ena" #[.one]) "bs_enb" #[.one]
  have henvBs' : evalCombAlways envW expectedBlkSelBody = envBs := by
    dsimp only [envBs]; rw [← hres1]
    apply evalCombAlways_of_no_nb
    unfold expectedBlkSelBody
    have h1 : evalVStmt envW [] (.ifElse (.binOp .logEq (.var "BLKSELA") (.var "BLK_SEL_0"))
        (.seq [.blockAssign (.var "bs_ena") (.lit (Bit4.natToBits 32 1))])
        (.seq [.blockAssign (.var "bs_ena") (.lit (Bit4.natToBits 32 0))])) =
        (vEnvSet envW "bs_ena" (vResize 1 (Bit4.natToBits 32 1)), []) := by
      rw [evalVStmt_ifElse]
      have hc1 : evalVExpr envW (.binOp .logEq (.var "BLKSELA") (.var "BLK_SEL_0")) = #[.one] := by
        simp only [evalVExpr, envW, env0, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte, Option.getD]
        exact h3eq
      rw [hc1, ht1]; simp only [↓reduceIte, evalVStmt_seq1, evalVStmt_block]
      simp only [evalVExpr, writeVLhs, envW, env0, vEnvGet?, vEnvSet, String.reduceEq, beq_iff_eq, ↓reduceIte, hopt1]
      rfl
    rw [evalVStmt_seq2, h1]; dsimp only
    rw [evalVStmt_ifElse]
    have hc2 : evalVExpr (vEnvSet envW "bs_ena" (vResize 1 (Bit4.natToBits 32 1)))
        (.binOp .logEq (.var "BLKSELB") (.var "BLK_SEL_1")) = #[.one] := by
      simp only [evalVExpr, envW, env0, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte, Option.getD]
      exact h3eq
    rw [hc2, ht1]; simp only [↓reduceIte, evalVStmt_seq1, evalVStmt_block]
    simp only [evalVExpr, writeVLhs, envW, env0, vEnvGet?, vEnvSet, String.reduceEq, beq_iff_eq, ↓reduceIte, hopt1]
    rfl
  let envPcea := vEnvSet envBs "pcea" (vLogAnd (vLogAnd #[cea] #[.one]) #[.one])
  let envPceb := vEnvSet envPcea "pceb" (vLogAnd #[ceb] #[.one])
  have hpceaV : evalVExpr envBs (.binOp .logAnd (.binOp .logAnd (.var "CEA") (.var "bs_ena")) (.var "grstn")) =
      vLogAnd (vLogAnd #[cea] #[.one]) #[.one] := by
    simp [evalVExpr, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?]
  have hpcebV : evalVExpr envPcea (.binOp .logAnd (.var "CEB") (.var "bs_enb")) = vLogAnd #[ceb] #[.one] := by
    simp [evalVExpr, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?]
  let addrAVal := vWriteSlice (Bit4.natToBits 15 0) (vMul (max (vSlice ada 13 3).size (Bit4.natToBits 32 9).size) (vSlice ada 13 3) (Bit4.natToBits 32 9)) 14 0
  let addrBVal := vWriteSlice (Bit4.natToBits 15 0) (vMul (max (vSlice adb 13 3).size (Bit4.natToBits 32 9).size) (vSlice adb 13 3) (Bit4.natToBits 32 9)) 14 0
  have hmulA := evalSdpx9bAddrMul ada hada
  have hmulB := evalSdpx9bAddrMul adb hadb
  let eA1 := vEnvSet envPceb "addr_a" addrAVal
  let eA := vEnvSet eA1 "mem_a" (vWriteSlice (Bit4.allX 36) (evalVExpr eA1 (.concat (mkMemReadConcat "ram_MEM" "addr_a" 0 9))) 8 0)
  let eB1 := vEnvSet eA "addr_b" addrBVal
  let envPre := vEnvSet eB1 "mem_b" (vWriteSlice (Bit4.allX 36) (evalVExpr eB1 (.concat (mkMemReadConcat "ram_MEM" "addr_b" 0 9))) 8 0)
  have hePreEq : evalCombAlways envPceb (.seq [chainA, chainB]) = envPre := by
    have hstA := checkWidthIfChainAux_eval envPceb [] "bit_width_a0" expectedSdpx9bAddrABranches [] chainA hChA
      11 (.seq [.blockAssign (.partSel "addr_a" 14 0) (.binOp .mul (.partSel (.var "ADA") 13 3) (.var "bit_width_d0")),
                .blockAssign (.partSel "mem_a" 8 0) (.concat (mkMemReadConcat "ram_MEM" "addr_a" 0 9))])
      (by decide) (by simp [envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?]) (by decide) (by simp)
    have heA : evalVStmt envPceb [] chainA = (eA, []) := by
      rw [hstA, evalVStmt_seq2, evalVStmt_block, evalVStmt_block]
      simp only [evalVExpr, writeVLhs, eA, eA1, addrAVal, envPceb, envPcea, envBs, envW, env0,
                 vEnvGet, vEnvGet?, vEnvSet, String.reduceEq, beq_iff_eq, ↓reduceIte, hopt1, Option.getD]
    have hstB := checkWidthIfChainAux_eval eA [] "bit_width_a1" expectedSdpx9bAddrBBranches [] chainB hChB
      11 (.seq [.blockAssign (.partSel "addr_b" 14 0) (.binOp .mul (.partSel (.var "ADB") 13 3) (.var "bit_width_d1")),
                .blockAssign (.partSel "mem_b" 8 0) (.concat (mkMemReadConcat "ram_MEM" "addr_b" 0 9))])
      (by decide) (by simp [eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?]) (by decide) (by simp)
    apply evalCombAlways_of_no_nb
    rw [evalVStmt_seq2, heA]; dsimp only
    rw [hstB, evalVStmt_seq2, evalVStmt_block, evalVStmt_block]
    simp only [evalVExpr, writeVLhs, envPre, eB1, eA, eA1, addrBVal, envPceb, envPcea, envBs, envW, env0,
               vEnvGet, vEnvGet?, vEnvSet, String.reduceEq, beq_iff_eq, ↓reduceIte, hopt1, Option.getD]
  have hMemBVal : vSlice (vEnvGet envPre "mem_b") 8 0 =
      match Bit4.bitsToOptionNat (adb.extract 3 14) with
      | some wordIdx => Array.ofFn (n := 9) fun i => st.mem.getD (wordIdx * 9 + i.val) .x
      | none => Bit4.allX 9 := by
    simp only [envPre, vEnvGet_set_self]
    have haddrBE : vEnvGet eB1 "addr_b" = addrBVal := by simp [eB1, vEnvGet, vEnvSet, vEnvGet?]
    have hmemBE : vEnvGet eB1 "ram_MEM" = st.mem := by simp [eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?]
    have hmr := evalVExpr_mkMemReadConcat eB1 "ram_MEM" "addr_b" (by rw [haddrBE]; dsimp only [addrBVal]; have := hmulB.1; omega) 0 9 (by decide)
    have hmrSz : (evalVExpr eB1 (.concat (mkMemReadConcat "ram_MEM" "addr_b" 0 9))).size = 9 := by
      rw [hmr, haddrBE]; cases Bit4.bitsToOptionNat addrBVal <;> simp [Bit4.allX]
    rw [vSlice_vWriteSlice_prefix (by simp [Bit4.allX]) hmrSz, hmr, haddrBE, hmemBE, hmulB.2]
    cases Bit4.bitsToOptionNat (adb.extract 3 14) <;> simp
  -- Evaluate CLKA write block
  let clkABody := VStmt.seq [.ifElse (.var "pcea") (.seq [wrChain, .nonblockAssign (.var "mc") (.unOp .bitNot (.var "mc"))]) .noop]
  let nbA := (evalVStmt envPre [] clkABody).2
  have hpceaT : verilogIsTrue (vEnvGet envPre "pcea") = (cea == .one) := by
    have : vEnvGet envPre "pcea" = vLogAnd (vLogAnd #[cea] #[.one]) #[.one] := by
      simp [envPre, eB1, eA, eA1, envPceb, envPcea, vEnvGet, vEnvSet, vEnvGet?]
    rw [this]; exact verilogIsTrue_pcea_bit cea
  have hpcebT : verilogIsTrue (vEnvGet envPre "pceb") = (ceb == .one) := by
    have : vEnvGet envPre "pceb" = vLogAnd #[ceb] #[.one] := by
      simp [envPre, eB1, eA, eA1, envPceb, vEnvGet, vEnvSet, vEnvGet?]
    rw [this]; exact verilogIsTrue_vLogAnd_one_bit ceb
  have hmemGet : vEnvGet? envPre "ram_MEM" = some st.mem := by
    simp [envPre, eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvSet, vEnvGet?]
  have hnbAProps :
      (vEnvGet? nbA "ram_MEM" <|> vEnvGet? envPre "ram_MEM") = some (sdpx9bNextGowin st cea ceb rst ada adb di).mem ∧
      (∀ v, v ≠ "ram_MEM" → v ≠ "mc" → vEnvGet? nbA v = none) := by
    dsimp only [nbA, clkABody]
    rw [evalVStmt_seq1, evalVStmt_ifElse, evalVExpr_var_eq, hpceaT]
    cases cea with
    | zero | x | z =>
      have hF : (Bit4.zero == Bit4.one) = false ∧ (Bit4.x == Bit4.one) = false ∧ (Bit4.z == Bit4.one) = false := by decide
      simp only [hF, Bool.false_eq_true, ↓reduceIte, evalVStmt_noop, vEnvGet?, sdpx9bNextGowin]
      exact ⟨by rw [show (none <|> vEnvGet? envPre "ram_MEM") = vEnvGet? envPre "ram_MEM" from rfl, hmemGet],
             fun _ _ _ => trivial⟩
    | one =>
      simp only [beq_self_eq_true, ↓reduceIte, evalVStmt_seq2]
      have hmcDisj : ∀ (e n : VEnv) (v : String), v ≠ "mc" →
          vEnvGet? (evalVStmt e n (.nonblockAssign (.var "mc") (.unOp .bitNot (.var "mc")))).2 v = vEnvGet? n v := by
        intro e n v hne
        exact (evalVStmt_disjoint e n (.nonblockAssign (.var "mc") (.unOp .bitNot (.var "mc"))) v
          (by simp [vStmtAssignedVars, vLhsVars]; exact hne)).2
      have hwrStep := checkWidthIfChainAux_eval envPre [] "bit_width_d0" expectedSdpx9bWriteBranches [] wrChain hWrCh
        9 (.seq [.nonblockAssign (.concat (mkMemWriteConcat "ram_MEM" "addr_a" 0 9)) (.partSel (.var "DI") 8 0)])
        (by decide) (by simp [envPre, eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?])
        (by decide) (by simp)
      rw [hwrStep, evalVStmt_seq1]
      have hrhsE : evalVExpr envPre (.partSel (.var "DI") 8 0) = di := by
        have hdiE : vEnvGet envPre "DI" = vResize 36 di := by
          simp [envPre, eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?]
        simp only [evalVExpr, hdiE]
        exact vSlice_vResize_prefix (by omega) (by decide)
      have haddrAE : vEnvGet envPre "addr_a" = addrAVal := by
        simp [envPre, eB1, eA, eA1, vEnvGet, vEnvSet, vEnvGet?]
      have hmem0 : (vEnvGet? [] "ram_MEM" <|> vEnvGet? envPre "ram_MEM") = some st.mem := hmemGet
      have hwr := writeVLhs_mkMemWriteConcat_gen envPre [] "ram_MEM" "addr_a"
        (by rw [haddrAE]; dsimp only [addrAVal]; have := hmulA.1; omega) 0 9 (by decide) di (by omega)
        ⟨st.mem, hmem0⟩
      dsimp only at hwr
      rw [hmem0, Option.getD_some] at hwr
      refine ⟨?_, ?_⟩
      · rw [hmcDisj _ _ "ram_MEM" (by decide), evalVStmt_nonblock]
        simp only [hrhsE, writeVLhs]
        rw [hwr.2.1, haddrAE, hmulA.2]
        simp only [sdpx9bNextGowin]
        cases Bit4.bitsToOptionNat (ada.extract 3 14) <;> simp
      · intro v hneR hneM
        rw [hmcDisj _ _ v hneM, evalVStmt_nonblock]
        simp only [hrhsE, writeVLhs]
        exact hwr.2.2 v hneR
  -- Evaluate CLKB sync block on `nbA`
  have hclkB := evalBramSyncClkB_sound envPre nbA 36 9 st.bpReg (vEnvGet envPre "mem_b") ceb rst expectedSdpx9bSyncClkB
    (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) hbpSz
    (by simp [envPre, eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?])
    (by simp [envPre, eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?])
    (by simp [envPre, eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?])
    hpcebT
    (by simp [envPre, eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?])
    (by simp [envPre, eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?])
    rfl (hnbAProps.2 "bp_reg_sync" (by decide) (by decide))
  let nbAB := (evalVStmt envPre nbA expectedSdpx9bSyncClkB).2
  let envAfterClk := commitNB envPre nbAB
  have hdisjB : ∀ nm, (vStmtAssignedVars expectedSdpx9bSyncClkB).contains nm = false →
      vEnvGet? nbAB nm = vEnvGet? nbA nm := fun nm hnm =>
    (evalVStmt_disjoint envPre nbA expectedSdpx9bSyncClkB nm hnm).2
  have hramAfter : vEnvGet envAfterClk "ram_MEM" = (sdpx9bNextGowin st cea ceb rst ada adb di).mem := by
    simp only [envAfterClk, vEnvGet, commitNB, vEnvGet?_append]
    rw [hdisjB "ram_MEM" (by decide), hnbAProps.1]; rfl
  have hmode2 : vEnvGet envAfterClk "RESET_MODE" = strToVVal "SYNC" := by
    rw [vEnvGet_commitNB_of_get?_none _ _ _ (by rw [hdisjB "RESET_MODE" (by decide)]; exact hnbAProps.2 "RESET_MODE" (by decide) (by decide))]
    simp [envPre, eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?]
  have hrm2 : vEnvGet envAfterClk "READ_MODE" = #[.zero] := by
    rw [vEnvGet_commitNB_of_get?_none _ _ _ (by rw [hdisjB "READ_MODE" (by decide)]; exact hnbAProps.2 "READ_MODE" (by decide) (by decide))]
    simp [envPre, eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?]
  have hbp2 : vEnvGet envAfterClk "bp_reg" = vResize 36 st.bpReg := by
    rw [vEnvGet_commitNB_of_get?_none _ _ _ (by rw [hdisjB "bp_reg" (by decide)]; exact hnbAProps.2 "bp_reg" (by decide) (by decide))]
    simp [envPre, eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?]
  have hpl2 : vEnvGet envAfterClk "pl_reg" = Bit4.natToBits 36 0 := by
    rw [vEnvGet_commitNB_of_get?_none _ _ _ (by rw [hdisjB "pl_reg" (by decide)]; exact hnbAProps.2 "pl_reg" (by decide) (by decide))]
    simp [envPre, eB1, eA, eA1, envPceb, envPcea, envBs, envW, env0, vEnvGet, vEnvSet, vEnvGet?]
  have hdoEval := evalSyncResetMux_do envAfterClk
    (.seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) rtBr expectedSyncResetMuxElse])
    (.ite (.binOp .logEq (.var "READ_MODE") (.lit #[.zero])) (.var "bp_reg") (.var "pl_reg"))
    (vEnvGet envAfterClk "bp_reg_sync") 36 (by decide) hclkB.1 ⟨rtBr, rfl⟩ (Or.inr rfl)
    hmode2 hrm2 rfl (by rw [hbp2]; simp [vResize]) (by rw [hpl2]; simp [Bit4.natToBits])
  rw [show evalCombAlways env0 (.seq [case0, case1]) = envW from henvW]
  rw [show evalCombAlways envW expectedBlkSelBody = envBs from henvBs']
  dsimp only
  rw [hpceaV, hpcebV, hePreEq]
  dsimp only [envAfterClk, nbAB, nbA] at hramAfter hdoEval hclkB ⊢
  rw [hramAfter, hdoEval, hclkB.2, hMemBVal]
  cases rst <;> cases ceb <;> rfl

/-! ## 5. DSP Soundness (`MULT12X12`, `MULT27X36`, `MULTALU27X18`) -/

private theorem vResize_zero_eq_replicate (k : Nat) : vResize k #[.zero] = Array.replicate k .zero := by
  apply Array.ext
  · simp [vResize]
  · intro i hi1 hi2
    simp only [vResize, Array.getElem_ofFn, Array.getElem_replicate, Array.getD]
    by_cases h0 : i < 1
    · have : i = 0 := by omega
      subst this; simp
    · simp [h0]

private theorem vResize_vResize_zero (m n : Nat) : vResize m (vResize n #[.zero]) = vResize m #[.zero] := by
  rw [vResize_zero_eq_replicate, vResize_zero_eq_replicate]
  apply Array.ext
  · simp [vResize]
  · intro i hi1 hi2
    simp only [vResize, Array.getElem_ofFn, Array.getElem_replicate, Array.getD]
    by_cases h : i < n
    · simp [h]
    · simp [h]

private theorem vIte_one_eq (t f : VVal) (h : f.size ≤ t.size) : vIte #[.one] t f = t := by
  have h1 : (#[Bit4.one].any fun b => b == Bit4.one) = true := by simp
  simp only [vIte, h1, ↓reduceIte, Nat.max_eq_left h, vResize_of_size rfl]

private theorem vIte_zero_eq (t f : VVal) (h : t.size ≤ f.size) : vIte #[.zero] t f = f := by
  have h0a : (#[Bit4.zero].any fun b => b == Bit4.one) = false := by simp
  have h0b : (#[Bit4.zero].all fun b => b == Bit4.zero) = true := by simp
  simp only [vIte, h0a, h0b, Bool.false_eq_true, ↓reduceIte, Nat.max_eq_right h, vResize_of_size rfl]

private theorem vIte_one_zero_val (f : VVal) : vIte #[.one] #[.zero] f = vResize (max 1 f.size) #[.zero] := by
  simp [vIte]

private theorem vIte_zero_zero_val (t : VVal) : vIte #[.zero] t #[.zero] = vResize (max t.size 1) #[.zero] := by
  simp [vIte]

private theorem vResize_48_vIte_zero_nat0 (t : VVal) :
    vResize 48 (vIte #[.zero] t (Bit4.natToBits 48 0)) = Bit4.natToBits 48 0 := by
  have h0a : (#[Bit4.zero].any fun b => b == Bit4.one) = false := by simp
  have h0b : (#[Bit4.zero].all fun b => b == Bit4.zero) = true := by simp
  have hsz : (Bit4.natToBits 48 0).size = 48 := by simp [Bit4.natToBits]
  simp only [vIte, h0a, h0b, Bool.false_eq_true, ↓reduceIte, hsz]
  apply Array.ext
  · simp [vResize, Bit4.natToBits]
  · intro i hi1 hi2
    have hi : i < 48 := by simp [vResize] at hi1; exact hi1
    have hlt : i < max t.size 48 := by omega
    simp [vResize, Array.getD, hlt, hsz]

private theorem vConcat_replicate_one_size (n : Nat) (b : Bit4) :
    (vConcat (List.replicate n #[b])).size = n := by
  induction n with
  | zero => simp [vConcat]
  | succ k ih =>
    have hfold : vConcat (List.replicate (k + 1) #[b]) =
        vConcat (List.replicate k #[b]) ++ #[b] := by
      simp [vConcat, List.replicate_succ, List.foldl_append]
    rw [hfold, Array.size_append, ih]; simp

private theorem evalVExpr_mkSignExtExpr (env : VEnv) (nRepl : Nat) (src : String) (msb : Nat)
    (v : VVal) (hv : vEnvGet env src = v) (hmsb : msb < 2 ^ 32) :
    evalVExpr env (mkSignExtExpr nRepl src msb) =
      vConcat [vConcat (List.replicate nRepl #[v.getD msb .x]), vSlice v msb 0] := by
  simp [mkSignExtExpr, evalVExpr, evalVExprList, hv, vDynBitSelect,
        bitsToOptionNat_natToBits 32 msb hmsb]

private theorem evalVExpr_mkSignExtExpr_size (env : VEnv) (nRepl : Nat) (src : String) (msb : Nat)
    (hmsb : msb < 2 ^ 32) :
    (evalVExpr env (mkSignExtExpr nRepl src msb)).size = nRepl + (msb + 1) := by
  rw [evalVExpr_mkSignExtExpr env nRepl src msb (vEnvGet env src) rfl hmsb, vConcat_pair, Array.size_append,
      vConcat_replicate_one_size]
  simp [vSlice]; omega

private theorem vEnvGet_set_ne_str (env : VEnv) (k1 k2 : String) (v : VVal) (h : k2 ≠ k1) :
    vEnvGet (vEnvSet env k1 v) k2 = vEnvGet env k2 := by
  simp [vEnvGet, vEnvSet, vEnvGet?_cons_ne (beq_false_of_ne h)]

private theorem list_contains_mem {l : List String} {x : String} (h : l.contains x = true) : x ∈ l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact List.Mem.head _
    · exact List.Mem.tail _ (ih h)

private theorem runAlwaysBySens_dspBypassMux (m : VModParsed) (sens : List String)
    (param outVar bypassSrc regSrc : String) (isNb : Bool)
    (hmux : (match findAlwaysBySens? m sens with
             | some body => isDspBypassMux param outVar bypassSrc regSrc isNb body
             | none => false) = true)
    (env : VEnv) (pVal : String) (hp : vEnvGet env param = strToVVal pVal)
    (w : Nat) (hcur : ∃ cur, vEnvGet? env outVar = some cur ∧ cur.size = w)
    (hsrcSz : (vEnvGet env (if pVal == "BYPASS" then bypassSrc else regSrc)).size = w)
    (hpDec : pVal = "BYPASS" ∨ pVal = "CLK0") :
    runAlwaysBySens m sens env =
      vEnvSet env outVar (vEnvGet env (if pVal == "BYPASS" then bypassSrc else regSrc)) := by
  cases hf : findAlwaysBySens? m sens with
  | none => simp [hf] at hmux
  | some body =>
    simp only [hf, isDspBypassMux, beq_iff_eq] at hmux
    subst hmux
    unfold runAlwaysBySens
    rw [hf]
    dsimp only
    rcases hcur with ⟨cur, hcurGet, hcurSz⟩
    have hcond : evalVExpr env (.binOp .logEq (.var param) (.strLit "BYPASS")) =
        #[Bit4.ofBool (strToNat pVal == strToNat "BYPASS")] := by
      simp only [evalVExpr, hp]
      exact vLogEq_str pVal "BYPASS"
    rcases hpDec with rfl | rfl
    · have hEqT : (strToNat "BYPASS" == strToNat "BYPASS") = true := by decide
      have ht1 : verilogIsTrue #[Bit4.one] = true := by simp [verilogIsTrue]
      have hopt1 : (some cur <|> some cur) = some cur := rfl
      have hopt0 : (none <|> some cur) = some cur := rfl
      simp only [beq_self_eq_true, ↓reduceIte] at hsrcSz ⊢
      cases isNb with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply evalCombAlways_of_no_nb
        rw [evalVStmt_seq1, evalVStmt_ifElse, hcond, hEqT]
        simp only [Bit4.ofBool, ht1, ↓reduceIte, evalVStmt_seq1, evalVStmt_block, evalVExpr_var_eq]
        simp only [writeVLhs, hcurGet, hopt1, hcurSz, vResize_of_size hsrcSz]
      | true =>
        simp only [↓reduceIte]
        unfold evalCombAlways
        rw [evalVStmt_seq1, evalVStmt_ifElse, hcond, hEqT]
        simp only [Bit4.ofBool, ht1, ↓reduceIte, evalVStmt_seq1, evalVStmt_nonblock, evalVExpr_var_eq]
        simp only [writeVLhs, vEnvGet?, hcurGet, hopt0, hcurSz, vResize_of_size hsrcSz,
                   commitNB, vEnvSet, List.cons_append, List.nil_append]
    · have hEqF : (strToNat "CLK0" == strToNat "BYPASS") = false := by decide
      have hf0 : verilogIsTrue #[Bit4.zero] = false := by simp [verilogIsTrue]
      have hopt1 : (some cur <|> some cur) = some cur := rfl
      have hopt0 : (none <|> some cur) = some cur := rfl
      simp only [show ("CLK0" == "BYPASS") = false by decide, Bool.false_eq_true, ↓reduceIte] at hsrcSz ⊢
      cases isNb with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply evalCombAlways_of_no_nb
        rw [evalVStmt_seq1, evalVStmt_ifElse, hcond, hEqF]
        simp only [Bit4.ofBool, hf0, Bool.false_eq_true, ↓reduceIte, evalVStmt_seq1, evalVStmt_block, evalVExpr_var_eq]
        simp only [writeVLhs, hcurGet, hopt1, hcurSz, vResize_of_size hsrcSz]
      | true =>
        simp only [↓reduceIte]
        unfold evalCombAlways
        rw [evalVStmt_seq1, evalVStmt_ifElse, hcond, hEqF]
        simp only [Bit4.ofBool, hf0, Bool.false_eq_true, ↓reduceIte, evalVStmt_seq1, evalVStmt_nonblock, evalVExpr_var_eq]
        simp only [writeVLhs, vEnvGet?, hcurGet, hopt0, hcurSz, vResize_of_size hsrcSz,
                   commitNB, vEnvSet, List.cons_append, List.nil_append]

private theorem checkDspSyncResetMux_sound (body : VStmt) (protectedVars : List String)
    (hchk : checkDspSyncResetMux body protectedVars = true)
    (env : VEnv) (wa wb : Nat) (regA regB : VVal)
    (hmode : vEnvGet env "MULT_RESET_MODE" = strToVVal "SYNC")
    (hA : vEnvGet env "ina_reg_sync" = regA) (hB : vEnvGet env "inb_reg_sync" = regB)
    (hAsz : regA.size = wa) (hBsz : regB.size = wb)
    (hcurA : ∃ c, vEnvGet? env "ina_reg" = some c ∧ c.size = wa)
    (hcurB : ∃ c, vEnvGet? env "inb_reg" = some c ∧ c.size = wb) :
    let env' := evalCombAlways env body
    vEnvGet env' "ina_reg" = regA ∧
    vEnvGet env' "inb_reg" = regB ∧
    (∀ v, protectedVars.contains v = true → vEnvGet? env' v = vEnvGet? env v) := by
  dsimp only
  cases body with
  | seq ls =>
    cases ls with
    | cons s0 ls1 =>
      cases ls1 with
      | nil =>
        cases s0 with
        | ifElse c1 t1 e1 =>
          cases c1 with
          | binOp op1 l1 r1 =>
            cases op1 <;> try (simp [checkDspSyncResetMux] at hchk; done)
            cases l1 with
            | var v1 =>
              by_cases hv1 : v1 = "MULT_RESET_MODE"
              · subst hv1
                cases r1 with
                | strLit s1 =>
                  by_cases hs1 : s1 = "ASYNC"
                  · subst hs1
                    cases e1 with
                    | ifElse c2 t2 e2 =>
                      cases c2 with
                      | binOp op2 l2 r2 =>
                        cases op2 <;> try (simp [checkDspSyncResetMux] at hchk; done)
                        cases l2 with
                        | var v2 =>
                          by_cases hv2 : v2 = "MULT_RESET_MODE"
                          · subst hv2
                            cases r2 with
                            | strLit s2 =>
                              by_cases hs2 : s2 = "SYNC"
                              · subst hs2
                                cases t2 with
                                | seq syncStmts =>
                                  cases e2 with
                                  | noop =>
                                    simp only [checkDspSyncResetMux, Bool.and_eq_true] at hchk
                                    rcases hchk with ⟨⟨hHasA, hHasB⟩, hAll⟩
                                    have hAsyncF : evalVExpr env (.binOp .logEq (.var "MULT_RESET_MODE") (.strLit "ASYNC")) = #[.zero] := by
                                      simp only [evalVExpr, hmode]
                                      rw [vLogEq_str "SYNC" "ASYNC"]; decide
                                    have hSyncT : evalVExpr env (.binOp .logEq (.var "MULT_RESET_MODE") (.strLit "SYNC")) = #[.one] := by
                                      simp only [evalVExpr, hmode]
                                      rw [vLogEq_str "SYNC" "SYNC"]; decide
                                    have hf0 : verilogIsTrue #[Bit4.zero] = false := by simp [verilogIsTrue]
                                    have ht1 : verilogIsTrue #[Bit4.one] = true := by simp [verilogIsTrue]
                                    unfold evalCombAlways
                                    rw [evalVStmt_seq1, evalVStmt_ifElse, hAsyncF, hf0]
                                    simp only [Bool.false_eq_true, ↓reduceIte]
                                    rw [evalVStmt_ifElse, hSyncT, ht1]
                                    simp only [↓reduceIte, evalVStmt]
                                    -- Prove invariant over `evalVStmtSeq env nb syncStmts`
                                    rcases hcurA with ⟨cA, hcA, hcAsz⟩
                                    rcases hcurB with ⟨cB, hcB, hcBsz⟩
                                    have hSeq : ∀ (ss : List VStmt) (nb : VEnv),
                                        (vEnvGet? nb "ina_reg" = none ∨ vEnvGet? nb "ina_reg" = some regA) →
                                        (vEnvGet? nb "inb_reg" = none ∨ vEnvGet? nb "inb_reg" = some regB) →
                                        (ss.all fun s => match s with
                                          | .nonblockAssign (.var dst) (.var src) =>
                                            (dst != "ina_reg" || src == "ina_reg_sync") &&
                                            (dst != "inb_reg" || src == "inb_reg_sync") &&
                                            !(protectedVars.contains dst)
                                          | _ => false) = true →
                                        (evalVStmtSeq env nb ss).1 = env ∧
                                        (∀ v, protectedVars.contains v = true →
                                          vEnvGet? (evalVStmtSeq env nb ss).2 v = vEnvGet? nb v) ∧
                                        ((ss.contains (.nonblockAssign (.var "ina_reg") (.var "ina_reg_sync")) = true ∨
                                          vEnvGet? nb "ina_reg" = some regA) →
                                          vEnvGet? (evalVStmtSeq env nb ss).2 "ina_reg" = some regA) ∧
                                        ((ss.contains (.nonblockAssign (.var "inb_reg") (.var "inb_reg_sync")) = true ∨
                                          vEnvGet? nb "inb_reg" = some regB) →
                                          vEnvGet? (evalVStmtSeq env nb ss).2 "inb_reg" = some regB) := by
                                      intro ss
                                      induction ss with
                                      | nil =>
                                        intro nb _ _ _
                                        simp [evalVStmtSeq]
                                      | cons s rest ih =>
                                        intro nb hnbA hnbB hsAll
                                        simp only [List.all_cons, Bool.and_eq_true] at hsAll
                                        rcases hsAll with ⟨hs0, hsRest⟩
                                        cases s with
                                        | nonblockAssign lhs rhs =>
                                          cases lhs with
                                          | var dst =>
                                            cases rhs with
                                            | var src =>
                                              simp only [Bool.and_eq_true] at hs0
                                              rcases hs0 with ⟨⟨hOkA, hOkB⟩, hNotProt⟩
                                              simp only [evalVStmtSeq, evalVStmt_nonblock, evalVExpr_var_eq]
                                              have hWriteA : vEnvGet? (writeVLhs env nb (.var "ina_reg") (vEnvGet env "ina_reg_sync")) "ina_reg" = some regA := by
                                                simp only [writeVLhs, hA]
                                                rcases hnbA with hN | hS
                                                · rw [hN, hcA, show (none <|> some cA) = some cA from rfl]; dsimp only
                                                  rw [hcAsz, vResize_of_size hAsz]; simp [vEnvSet, vEnvGet?]
                                                · rw [hS, option_orElse_some]; dsimp only
                                                  rw [hAsz, vResize_of_size hAsz]; simp [vEnvSet, vEnvGet?]
                                              have hWriteB : vEnvGet? (writeVLhs env nb (.var "inb_reg") (vEnvGet env "inb_reg_sync")) "inb_reg" = some regB := by
                                                simp only [writeVLhs, hB]
                                                rcases hnbB with hN | hS
                                                · rw [hN, hcB, show (none <|> some cB) = some cB from rfl]; dsimp only
                                                  rw [hcBsz, vResize_of_size hBsz]; simp [vEnvSet, vEnvGet?]
                                                · rw [hS, option_orElse_some]; dsimp only
                                                  rw [hBsz, vResize_of_size hBsz]; simp [vEnvSet, vEnvGet?]
                                              have hnbA' : vEnvGet? (writeVLhs env nb (.var dst) (vEnvGet env src)) "ina_reg" = none ∨
                                                  vEnvGet? (writeVLhs env nb (.var dst) (vEnvGet env src)) "ina_reg" = some regA := by
                                                by_cases hdst : dst = "ina_reg"
                                                · subst hdst
                                                  simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at hOkA
                                                  subst hOkA; exact Or.inr hWriteA
                                                · rw [writeVLhs_disjoint env nb (.var dst) _ "ina_reg" (by simp [vLhsVars]; exact Ne.symm hdst)]
                                                  exact hnbA
                                              have hnbB' : vEnvGet? (writeVLhs env nb (.var dst) (vEnvGet env src)) "inb_reg" = none ∨
                                                  vEnvGet? (writeVLhs env nb (.var dst) (vEnvGet env src)) "inb_reg" = some regB := by
                                                by_cases hdst : dst = "inb_reg"
                                                · subst hdst
                                                  simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at hOkB
                                                  subst hOkB; exact Or.inr hWriteB
                                                · rw [writeVLhs_disjoint env nb (.var dst) _ "inb_reg" (by simp [vLhsVars]; exact Ne.symm hdst)]
                                                  exact hnbB
                                              have hstep := ih (writeVLhs env nb (.var dst) (vEnvGet env src)) hnbA' hnbB' hsRest
                                              refine ⟨hstep.1, ?_, ?_, ?_⟩
                                              · intro v hv
                                                rw [hstep.2.1 v hv]
                                                have hne : v ≠ dst := by
                                                  intro heq; subst heq; rw [hv] at hNotProt; exact Bool.noConfusion hNotProt
                                                exact writeVLhs_disjoint env nb (.var dst) _ v (by simp [vLhsVars]; exact hne)
                                              · intro hAIn
                                                apply hstep.2.2.1
                                                simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hAIn
                                                rcases hAIn with (hEq | hInRest) | hPrev
                                                · cases hEq; exact Or.inr hWriteA
                                                · exact Or.inl hInRest
                                                · right
                                                  by_cases hdst : dst = "ina_reg"
                                                  · subst hdst
                                                    simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at hOkA
                                                    subst hOkA; exact hWriteA
                                                  · rw [writeVLhs_disjoint env nb (.var dst) _ "ina_reg" (by simp [vLhsVars]; exact Ne.symm hdst)]
                                                    exact hPrev
                                              · intro hBIn
                                                apply hstep.2.2.2
                                                simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hBIn
                                                rcases hBIn with (hEq | hInRest) | hPrev
                                                · cases hEq; exact Or.inr hWriteB
                                                · exact Or.inl hInRest
                                                · right
                                                  by_cases hdst : dst = "inb_reg"
                                                  · subst hdst
                                                    simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at hOkB
                                                    subst hOkB; exact hWriteB
                                                  · rw [writeVLhs_disjoint env nb (.var dst) _ "inb_reg" (by simp [vLhsVars]; exact Ne.symm hdst)]
                                                    exact hPrev
                                            | _ => simp at hs0
                                          | _ => simp at hs0
                                        | _ => simp at hs0
                                    have hRun := hSeq syncStmts [] (Or.inl rfl) (Or.inl rfl) hAll
                                    have hResA := hRun.2.2.1 (Or.inl hHasA)
                                    have hResB := hRun.2.2.2 (Or.inl hHasB)
                                    refine ⟨?_, ?_, ?_⟩
                                    · rw [hRun.1]; exact vEnvGet_commitNB_of_get?_some _ _ _ _ hResA
                                    · rw [hRun.1]; exact vEnvGet_commitNB_of_get?_some _ _ _ _ hResB
                                    · intro v hv
                                      rw [hRun.1, commitNB, vEnvGet?_append, hRun.2.1 v hv]; rfl
                                  | _ => simp [checkDspSyncResetMux] at hchk
                                | _ => simp [checkDspSyncResetMux] at hchk
                              · simp [checkDspSyncResetMux, hs2] at hchk
                            | _ => simp [checkDspSyncResetMux] at hchk
                          · simp [checkDspSyncResetMux, hv2] at hchk
                        | _ => simp [checkDspSyncResetMux] at hchk
                      | _ => simp [checkDspSyncResetMux] at hchk
                    | _ => simp [checkDspSyncResetMux] at hchk
                  · simp [checkDspSyncResetMux, hs1] at hchk
                | _ => simp [checkDspSyncResetMux] at hchk
              · simp [checkDspSyncResetMux, hv1] at hchk
            | _ => simp [checkDspSyncResetMux] at hchk
          | _ => simp [checkDspSyncResetMux] at hchk
        | _ => simp [checkDspSyncResetMux] at hchk
      | _ => simp [checkDspSyncResetMux] at hchk
    | _ => simp [checkDspSyncResetMux] at hchk
  | _ => simp [checkDspSyncResetMux] at hchk

private theorem evalDspPinMux0_step (param val0 val1 target bus : String) (body : VStmt)
    (hpm : isDspPinMux0 param val0 val1 target bus body = true)
    (env : VEnv) (b0 : Bit4)
    (hp : vEnvGet env param = strToVVal val0)
    (hbus : vEnvGet env bus = #[b0, .zero])
    (hcur : ∃ c, vEnvGet? env target = some c ∧ c.size = 1) :
    evalCombAlways env body = vEnvSet env target #[b0] := by
  simp only [isDspPinMux0, beq_iff_eq] at hpm
  subst hpm
  rcases hcur with ⟨c, hc, hcsz⟩
  have hcond : evalVExpr env (.binOp .logEq (.var param) (.strLit val0)) = #[.one] := by
    simp only [evalVExpr, hp]
    rw [vLogEq_str val0 val0]; simp [Bit4.ofBool]
  have ht1 : verilogIsTrue #[Bit4.one] = true := by simp [verilogIsTrue]
  have hopt1 : (some c <|> some c) = some c := rfl
  apply evalCombAlways_of_no_nb
  rw [evalVStmt_seq1, evalVStmt_ifElse, hcond, ht1]
  simp only [↓reduceIte, evalVStmt_block]
  have hrhs : evalVExpr env (.bitSel (.var bus) (.lit (Bit4.natToBits 32 0))) = #[b0] := by
    simp [evalVExpr, hbus, vDynBitSelect, bitsToOptionNat_natToBits 32 0 (by decide), Array.getD]
  rw [hrhs]
  simp only [writeVLhs, hc, hopt1, hcsz, vResize_of_size (by rfl : (#[b0] : VVal).size = 1)]

private theorem evalDspPinMuxFold_sound (alws : List (List String × VStmt))
    (pinTargets : List String) (hasAsrc : Bool)
    (hTargets :
      pinTargets.contains "A_CE" = true ∧ pinTargets.contains "A_RESET" = true ∧
      pinTargets.contains "B_CE" = true ∧ pinTargets.contains "B_RESET" = true ∧
      pinTargets.contains "AREG_CE" = true ∧ pinTargets.contains "AREG_RESET" = true ∧
      pinTargets.contains "BREG_CE" = true ∧ pinTargets.contains "BREG_RESET" = true ∧
      pinTargets.contains "CE" = true ∧ pinTargets.contains "RESET" = true ∧
      pinTargets.contains "grstn" = true ∧ pinTargets.contains "A" = true ∧
      pinTargets.contains "B" = true ∧ pinTargets.contains "ina_reg_sync" = true ∧
      pinTargets.contains "inb_reg_sync" = true ∧
      (hasAsrc = true → pinTargets.contains "a_src" = true))
    (hAll : alws.all (fun (s, body) =>
      if s == ["CE"] || s == ["RESET"] then
        isDspPinMux0 "AREG_CE" "CE0" "CE1" "A_CE" "CE" body ||
        isDspPinMux0 "AREG_RESET" "RESET0" "RESET1" "A_RESET" "RESET" body ||
        isDspPinMux0 "BREG_CE" "CE0" "CE1" "B_CE" "CE" body ||
        isDspPinMux0 "BREG_RESET" "RESET0" "RESET1" "B_RESET" "RESET" body ||
        stmtDisjointFrom pinTargets body
      else true) = true)
    (env0 : VEnv) (ce rst : Bit4) (a b regA regB : VVal)
    (hInit :
      vEnvGet env0 "AREG_CE" = strToVVal "CE0" ∧ vEnvGet env0 "AREG_RESET" = strToVVal "RESET0" ∧
      vEnvGet env0 "BREG_CE" = strToVVal "CE0" ∧ vEnvGet env0 "BREG_RESET" = strToVVal "RESET0" ∧
      vEnvGet env0 "CE" = #[ce, .zero] ∧ vEnvGet env0 "RESET" = #[rst, .zero] ∧
      vEnvGet env0 "grstn" = #[.one] ∧ vEnvGet env0 "A" = a ∧ vEnvGet env0 "B" = b ∧
      (hasAsrc = true → vEnvGet env0 "a_src" = a) ∧
      vEnvGet env0 "ina_reg_sync" = regA ∧ vEnvGet env0 "inb_reg_sync" = regB ∧
      (∃ c, vEnvGet? env0 "A_CE" = some c ∧ c.size = 1) ∧
      (∃ c, vEnvGet? env0 "A_RESET" = some c ∧ c.size = 1) ∧
      (∃ c, vEnvGet? env0 "B_CE" = some c ∧ c.size = 1) ∧
      (∃ c, vEnvGet? env0 "B_RESET" = some c ∧ c.size = 1)) :
    let envF := alws.foldl (fun e (sens, body) =>
      if sens == ["CE"] || sens == ["RESET"] then evalCombAlways e body else e) env0
    vEnvGet envF "grstn" = #[.one] ∧
    vEnvGet envF "A" = a ∧ vEnvGet envF "B" = b ∧
    (hasAsrc = true → vEnvGet envF "a_src" = a) ∧
    vEnvGet envF "ina_reg_sync" = regA ∧ vEnvGet envF "inb_reg_sync" = regB ∧
    ((alws.any (fun (s, b) => s == ["CE"] && isDspPinMux0 "AREG_CE" "CE0" "CE1" "A_CE" "CE" b) = true ∨
      vEnvGet env0 "A_CE" = #[ce]) → vEnvGet envF "A_CE" = #[ce]) ∧
    ((alws.any (fun (s, b) => s == ["RESET"] && isDspPinMux0 "AREG_RESET" "RESET0" "RESET1" "A_RESET" "RESET" b) = true ∨
      vEnvGet env0 "A_RESET" = #[rst]) → vEnvGet envF "A_RESET" = #[rst]) ∧
    ((alws.any (fun (s, b) => s == ["CE"] && isDspPinMux0 "BREG_CE" "CE0" "CE1" "B_CE" "CE" b) = true ∨
      vEnvGet env0 "B_CE" = #[ce]) → vEnvGet envF "B_CE" = #[ce]) ∧
    ((alws.any (fun (s, b) => s == ["RESET"] && isDspPinMux0 "BREG_RESET" "RESET0" "RESET1" "B_RESET" "RESET" b) = true ∨
      vEnvGet env0 "B_RESET" = #[rst]) → vEnvGet envF "B_RESET" = #[rst]) := by
  induction alws generalizing env0 with
  | nil =>
    simp only [List.foldl_nil, List.any_nil, Bool.false_eq_true, false_or]
    exact ⟨hInit.2.2.2.2.2.2.1, hInit.2.2.2.2.2.2.2.1, hInit.2.2.2.2.2.2.2.2.1,
           hInit.2.2.2.2.2.2.2.2.2.1, hInit.2.2.2.2.2.2.2.2.2.2.1, hInit.2.2.2.2.2.2.2.2.2.2.2.1,
           id, id, id, id⟩
  | cons hd tl ih =>
    rcases hd with ⟨sens, body⟩
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases hAll with ⟨hHd, hTl⟩
    simp only [List.foldl_cons]
    by_cases hSens : (sens == ["CE"] || sens == ["RESET"]) = true
    · simp only [hSens, ↓reduceIte] at hHd ⊢
      have hDisjKeep : ∀ (e : VEnv) (s : VStmt), stmtDisjointFrom pinTargets s = true →
          ∀ nm, pinTargets.contains nm = true → vEnvGet? (evalCombAlways e s) nm = vEnvGet? e nm := by
        intro e s hsd nm hnm
        apply evalCombAlways_disjoint
        simp only [stmtDisjointFrom, List.all_eq_true, Bool.not_eq_true'] at hsd
        cases hc : (vStmtAssignedVars s).contains nm with
        | false => rfl
        | true =>
          have hmem : nm ∈ vStmtAssignedVars s := list_contains_mem hc
          have := hsd nm hmem
          rw [hnm] at this; exact Bool.noConfusion this
      have hDisjGet : ∀ (e : VEnv) (s : VStmt), stmtDisjointFrom pinTargets s = true →
          ∀ nm, pinTargets.contains nm = true → vEnvGet (evalCombAlways e s) nm = vEnvGet e nm := by
        intro e s hsd nm hnm; simp only [vEnvGet, hDisjKeep e s hsd nm hnm]
      have hPinNe : ∀ (p1 v01 v11 t1 b1 p2 v02 v12 t2 b2 : String) (s : VStmt),
          t1 ≠ t2 →
          isDspPinMux0 p1 v01 v11 t1 b1 s = true →
          isDspPinMux0 p2 v02 v12 t2 b2 s = true → False := by
        intro p1 v01 v11 t1 b1 p2 v02 v12 t2 b2 s hne h1 h2
        simp only [isDspPinMux0, beq_iff_eq] at h1 h2
        have hEq := congrArg (fun st => (vStmtAssignedVars st).contains t1) (h1.symm.trans h2)
        simp only [vStmtAssignedVars, vStmtListAssignedVars, vLhsVars, List.contains_cons,
                   List.contains_nil, List.append_nil, List.cons_append, List.nil_append,
                   beq_self_eq_true, Bool.or_false, Bool.or_self] at hEq
        exact hne (beq_iff_eq.mp hEq.symm)
      rcases hInit with ⟨hAC, hAR, hBC, hBR, hCE, hRST, hG, hA, hB, hAsrc, hRA, hRB, hcAC, hcAR, hcBC, hcBR⟩
      simp only [Bool.or_eq_true] at hHd
      have hStep :
          (vEnvGet (evalCombAlways env0 body) "AREG_CE" = strToVVal "CE0" ∧
           vEnvGet (evalCombAlways env0 body) "AREG_RESET" = strToVVal "RESET0" ∧
           vEnvGet (evalCombAlways env0 body) "BREG_CE" = strToVVal "CE0" ∧
           vEnvGet (evalCombAlways env0 body) "BREG_RESET" = strToVVal "RESET0" ∧
           vEnvGet (evalCombAlways env0 body) "CE" = #[ce, .zero] ∧
           vEnvGet (evalCombAlways env0 body) "RESET" = #[rst, .zero] ∧
           vEnvGet (evalCombAlways env0 body) "grstn" = #[.one] ∧
           vEnvGet (evalCombAlways env0 body) "A" = a ∧
           vEnvGet (evalCombAlways env0 body) "B" = b ∧
           (hasAsrc = true → vEnvGet (evalCombAlways env0 body) "a_src" = a) ∧
           vEnvGet (evalCombAlways env0 body) "ina_reg_sync" = regA ∧
           vEnvGet (evalCombAlways env0 body) "inb_reg_sync" = regB ∧
           (∃ c, vEnvGet? (evalCombAlways env0 body) "A_CE" = some c ∧ c.size = 1) ∧
           (∃ c, vEnvGet? (evalCombAlways env0 body) "A_RESET" = some c ∧ c.size = 1) ∧
           (∃ c, vEnvGet? (evalCombAlways env0 body) "B_CE" = some c ∧ c.size = 1) ∧
           (∃ c, vEnvGet? (evalCombAlways env0 body) "B_RESET" = some c ∧ c.size = 1)) ∧
          ((isDspPinMux0 "AREG_CE" "CE0" "CE1" "A_CE" "CE" body = true ∨ vEnvGet env0 "A_CE" = #[ce]) →
            vEnvGet (evalCombAlways env0 body) "A_CE" = #[ce]) ∧
          ((isDspPinMux0 "AREG_RESET" "RESET0" "RESET1" "A_RESET" "RESET" body = true ∨ vEnvGet env0 "A_RESET" = #[rst]) →
            vEnvGet (evalCombAlways env0 body) "A_RESET" = #[rst]) ∧
          ((isDspPinMux0 "BREG_CE" "CE0" "CE1" "B_CE" "CE" body = true ∨ vEnvGet env0 "B_CE" = #[ce]) →
            vEnvGet (evalCombAlways env0 body) "B_CE" = #[ce]) ∧
          ((isDspPinMux0 "BREG_RESET" "RESET0" "RESET1" "B_RESET" "RESET" body = true ∨ vEnvGet env0 "B_RESET" = #[rst]) →
            vEnvGet (evalCombAlways env0 body) "B_RESET" = #[rst]) := by
        rcases hHd with (((h1 | h2) | h3) | h4) | h5
        · rw [evalDspPinMux0_step _ _ _ _ _ body h1 env0 ce hAC hCE hcAC]
          refine ⟨⟨by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hAC,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hAR,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hBC,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hBR,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hCE,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hRST,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hG,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hA,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hB,
                   fun ha => by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hAsrc ha,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hRA,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hRB,
                   ⟨#[ce], by simp [vEnvSet, vEnvGet?], rfl⟩,
                   by rcases hcAR with ⟨c, h, hs⟩; exact ⟨c, by simp [vEnvSet, vEnvGet?, h], hs⟩,
                   by rcases hcBC with ⟨c, h, hs⟩; exact ⟨c, by simp [vEnvSet, vEnvGet?, h], hs⟩,
                   by rcases hcBR with ⟨c, h, hs⟩; exact ⟨c, by simp [vEnvSet, vEnvGet?, h], hs⟩⟩,
                  fun _ => by simp [vEnvGet, vEnvSet, vEnvGet?],
                  fun h => by rcases h with h' | h'; · exact absurd h' (fun hh => hPinNe _ _ _ _ _ _ _ _ _ _ body (by decide) h1 hh)
                              · rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact h',
                  fun h => by rcases h with h' | h'; · exact absurd h' (fun hh => hPinNe _ _ _ _ _ _ _ _ _ _ body (by decide) h1 hh)
                              · rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact h',
                  fun h => by rcases h with h' | h'; · exact absurd h' (fun hh => hPinNe _ _ _ _ _ _ _ _ _ _ body (by decide) h1 hh)
                              · rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact h'⟩
        · rw [evalDspPinMux0_step _ _ _ _ _ body h2 env0 rst hAR hRST hcAR]
          refine ⟨⟨by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hAC,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hAR,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hBC,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hBR,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hCE,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hRST,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hG,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hA,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hB,
                   fun ha => by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hAsrc ha,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hRA,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hRB,
                   by rcases hcAC with ⟨c, h, hs⟩; exact ⟨c, by simp [vEnvSet, vEnvGet?, h], hs⟩,
                   ⟨#[rst], by simp [vEnvSet, vEnvGet?], rfl⟩,
                   by rcases hcBC with ⟨c, h, hs⟩; exact ⟨c, by simp [vEnvSet, vEnvGet?, h], hs⟩,
                   by rcases hcBR with ⟨c, h, hs⟩; exact ⟨c, by simp [vEnvSet, vEnvGet?, h], hs⟩⟩,
                  fun h => by rcases h with h' | h'; · exact absurd h' (fun hh => hPinNe _ _ _ _ _ _ _ _ _ _ body (by decide) h2 hh)
                              · rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact h',
                  fun _ => by simp [vEnvGet, vEnvSet, vEnvGet?],
                  fun h => by rcases h with h' | h'; · exact absurd h' (fun hh => hPinNe _ _ _ _ _ _ _ _ _ _ body (by decide) h2 hh)
                              · rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact h',
                  fun h => by rcases h with h' | h'; · exact absurd h' (fun hh => hPinNe _ _ _ _ _ _ _ _ _ _ body (by decide) h2 hh)
                              · rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact h'⟩
        · rw [evalDspPinMux0_step _ _ _ _ _ body h3 env0 ce hBC hCE hcBC]
          refine ⟨⟨by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hAC,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hAR,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hBC,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hBR,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hCE,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hRST,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hG,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hA,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hB,
                   fun ha => by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hAsrc ha,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hRA,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hRB,
                   by rcases hcAC with ⟨c, h, hs⟩; exact ⟨c, by simp [vEnvSet, vEnvGet?, h], hs⟩,
                   by rcases hcAR with ⟨c, h, hs⟩; exact ⟨c, by simp [vEnvSet, vEnvGet?, h], hs⟩,
                   ⟨#[ce], by simp [vEnvSet, vEnvGet?], rfl⟩,
                   by rcases hcBR with ⟨c, h, hs⟩; exact ⟨c, by simp [vEnvSet, vEnvGet?, h], hs⟩⟩,
                  fun h => by rcases h with h' | h'; · exact absurd h' (fun hh => hPinNe _ _ _ _ _ _ _ _ _ _ body (by decide) h3 hh)
                              · rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact h',
                  fun h => by rcases h with h' | h'; · exact absurd h' (fun hh => hPinNe _ _ _ _ _ _ _ _ _ _ body (by decide) h3 hh)
                              · rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact h',
                  fun _ => by simp [vEnvGet, vEnvSet, vEnvGet?],
                  fun h => by rcases h with h' | h'; · exact absurd h' (fun hh => hPinNe _ _ _ _ _ _ _ _ _ _ body (by decide) h3 hh)
                              · rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact h'⟩
        · rw [evalDspPinMux0_step _ _ _ _ _ body h4 env0 rst hBR hRST hcBR]
          refine ⟨⟨by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hAC,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hAR,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hBC,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hBR,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hCE,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hRST,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hG,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hA,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hB,
                   fun ha => by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hAsrc ha,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hRA,
                   by rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact hRB,
                   by rcases hcAC with ⟨c, h, hs⟩; exact ⟨c, by simp [vEnvSet, vEnvGet?, h], hs⟩,
                   by rcases hcAR with ⟨c, h, hs⟩; exact ⟨c, by simp [vEnvSet, vEnvGet?, h], hs⟩,
                   by rcases hcBC with ⟨c, h, hs⟩; exact ⟨c, by simp [vEnvSet, vEnvGet?, h], hs⟩,
                   ⟨#[rst], by simp [vEnvSet, vEnvGet?], rfl⟩⟩,
                  fun h => by rcases h with h' | h'; · exact absurd h' (fun hh => hPinNe _ _ _ _ _ _ _ _ _ _ body (by decide) h4 hh)
                              · rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact h',
                  fun h => by rcases h with h' | h'; · exact absurd h' (fun hh => hPinNe _ _ _ _ _ _ _ _ _ _ body (by decide) h4 hh)
                              · rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact h',
                  fun h => by rcases h with h' | h'; · exact absurd h' (fun hh => hPinNe _ _ _ _ _ _ _ _ _ _ body (by decide) h4 hh)
                              · rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact h',
                  fun _ => by simp [vEnvGet, vEnvSet, vEnvGet?]⟩
        · refine ⟨⟨by rw [hDisjGet _ _ h5 _ hTargets.2.2.2.2.1]; exact hAC,
                   by rw [hDisjGet _ _ h5 _ hTargets.2.2.2.2.2.1]; exact hAR,
                   by rw [hDisjGet _ _ h5 _ hTargets.2.2.2.2.2.2.1]; exact hBC,
                   by rw [hDisjGet _ _ h5 _ hTargets.2.2.2.2.2.2.2.1]; exact hBR,
                   by rw [hDisjGet _ _ h5 _ hTargets.2.2.2.2.2.2.2.2.1]; exact hCE,
                   by rw [hDisjGet _ _ h5 _ hTargets.2.2.2.2.2.2.2.2.2.1]; exact hRST,
                   by rw [hDisjGet _ _ h5 _ hTargets.2.2.2.2.2.2.2.2.2.2.1]; exact hG,
                   by rw [hDisjGet _ _ h5 _ hTargets.2.2.2.2.2.2.2.2.2.2.2.1]; exact hA,
                   by rw [hDisjGet _ _ h5 _ hTargets.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hB,
                   fun ha => by rw [hDisjGet _ _ h5 _ (hTargets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ha)]; exact hAsrc ha,
                   by rw [hDisjGet _ _ h5 _ hTargets.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hRA,
                   by rw [hDisjGet _ _ h5 _ hTargets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hRB,
                   by rcases hcAC with ⟨c, h, hs⟩; exact ⟨c, by rw [hDisjKeep _ _ h5 _ hTargets.1, h], hs⟩,
                   by rcases hcAR with ⟨c, h, hs⟩; exact ⟨c, by rw [hDisjKeep _ _ h5 _ hTargets.2.1, h], hs⟩,
                   by rcases hcBC with ⟨c, h, hs⟩; exact ⟨c, by rw [hDisjKeep _ _ h5 _ hTargets.2.2.1, h], hs⟩,
                   by rcases hcBR with ⟨c, h, hs⟩; exact ⟨c, by rw [hDisjKeep _ _ h5 _ hTargets.2.2.2.1, h], hs⟩⟩,
                  fun h => by rcases h with h' | h'
                              · rw [evalDspPinMux0_step _ _ _ _ _ body h' env0 ce hAC hCE hcAC]; simp [vEnvGet, vEnvSet, vEnvGet?]
                              · rw [hDisjGet _ _ h5 _ hTargets.1]; exact h',
                  fun h => by rcases h with h' | h'
                              · rw [evalDspPinMux0_step _ _ _ _ _ body h' env0 rst hAR hRST hcAR]; simp [vEnvGet, vEnvSet, vEnvGet?]
                              · rw [hDisjGet _ _ h5 _ hTargets.2.1]; exact h',
                  fun h => by rcases h with h' | h'
                              · rw [evalDspPinMux0_step _ _ _ _ _ body h' env0 ce hBC hCE hcBC]; simp [vEnvGet, vEnvSet, vEnvGet?]
                              · rw [hDisjGet _ _ h5 _ hTargets.2.2.1]; exact h',
                  fun h => by rcases h with h' | h'
                              · rw [evalDspPinMux0_step _ _ _ _ _ body h' env0 rst hBR hRST hcBR]; simp [vEnvGet, vEnvSet, vEnvGet?]
                              · rw [hDisjGet _ _ h5 _ hTargets.2.2.2.1]; exact h'⟩
      have hRec := ih hTl (evalCombAlways env0 body) hStep.1
      refine ⟨hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, hRec.2.2.2.2.1, hRec.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · intro h; simp only [List.any_cons, Bool.or_eq_true, Bool.and_eq_true] at h
        apply hRec.2.2.2.2.2.2.1
        rcases h with (⟨_, h1⟩ | htl) | h0
        · exact Or.inr (hStep.2.1 (Or.inl h1))
        · exact Or.inl htl
        · exact Or.inr (hStep.2.1 (Or.inr h0))
      · intro h; simp only [List.any_cons, Bool.or_eq_true, Bool.and_eq_true] at h
        apply hRec.2.2.2.2.2.2.2.1
        rcases h with (⟨_, h1⟩ | htl) | h0
        · exact Or.inr (hStep.2.2.1 (Or.inl h1))
        · exact Or.inl htl
        · exact Or.inr (hStep.2.2.1 (Or.inr h0))
      · intro h; simp only [List.any_cons, Bool.or_eq_true, Bool.and_eq_true] at h
        apply hRec.2.2.2.2.2.2.2.2.1
        rcases h with (⟨_, h1⟩ | htl) | h0
        · exact Or.inr (hStep.2.2.2.1 (Or.inl h1))
        · exact Or.inl htl
        · exact Or.inr (hStep.2.2.2.1 (Or.inr h0))
      · intro h; simp only [List.any_cons, Bool.or_eq_true, Bool.and_eq_true] at h
        apply hRec.2.2.2.2.2.2.2.2.2
        rcases h with (⟨_, h1⟩ | htl) | h0
        · exact Or.inr (hStep.2.2.2.2 (Or.inl h1))
        · exact Or.inl htl
        · exact Or.inr (hStep.2.2.2.2 (Or.inr h0))
    · have hSensF : (sens == ["CE"] || sens == ["RESET"]) = false := by
        cases h : (sens == ["CE"] || sens == ["RESET"]) <;> simp_all
      simp only [hSensF, Bool.false_eq_true, ↓reduceIte]
      have hneCE : (sens == ["CE"]) = false := by simp only [Bool.or_eq_false_iff] at hSensF; exact hSensF.1
      have hneRST : (sens == ["RESET"]) = false := by simp only [Bool.or_eq_false_iff] at hSensF; exact hSensF.2
      have hRec := ih hTl env0 hInit
      refine ⟨hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, hRec.2.2.2.2.1, hRec.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · intro h; simp only [List.any_cons, hneCE, Bool.false_and, Bool.false_or] at h; exact hRec.2.2.2.2.2.2.1 h
      · intro h; simp only [List.any_cons, hneRST, Bool.false_and, Bool.false_or] at h; exact hRec.2.2.2.2.2.2.2.1 h
      · intro h; simp only [List.any_cons, hneCE, Bool.false_and, Bool.false_or] at h; exact hRec.2.2.2.2.2.2.2.2.1 h
      · intro h; simp only [List.any_cons, hneRST, Bool.false_and, Bool.false_or] at h; exact hRec.2.2.2.2.2.2.2.2.2 h

private theorem evalDspSyncReg_sound (rstVar ceVar regVar srcVar : String) (body : VStmt)
    (hreg : isDspSyncReg rstVar ceVar regVar srcVar body = true)
    (env nb0 : VEnv) (w : Nat) (rst ce : Bit4) (curReg srcVal : VVal)
    (_hw : w ≤ 36) (hcurSz : curReg.size = w) (hsrcSz : srcVal.size = w)
    (hgr : vEnvGet env "grstn" = #[.one])
    (hrst : vEnvGet env rstVar = #[rst]) (hce : vEnvGet env ceVar = #[ce])
    (_hcur : vEnvGet env regVar = curReg) (hsrc : vEnvGet env srcVar = srcVal)
    (hget : vEnvGet? env regVar = some curReg)
    (hnb0 : vEnvGet? nb0 regVar = none) :
    let nb1 := (evalVStmt env nb0 body).2
    (vEnvGet? nb1 regVar <|> vEnvGet? env regVar) =
      some (match rst with
            | .one => Array.replicate w .zero
            | _ => match ce with | .one => srcVal | _ => curReg) ∧
    (∀ v, v ≠ regVar → vEnvGet? nb1 v = vEnvGet? nb0 v) := by
  simp only [isDspSyncReg, beq_iff_eq] at hreg
  subst hreg
  dsimp only
  have hng : evalVExpr env (.unOp .logNot (.var "grstn")) = #[.zero] := by
    simp [evalVExpr, hgr, vLogNot]
  have hf0 : verilogIsTrue #[Bit4.zero] = false := by simp [verilogIsTrue]
  have ht1 : verilogIsTrue #[Bit4.one] = true := by simp [verilogIsTrue]
  have hfx : verilogIsTrue #[Bit4.x] = false := by simp [verilogIsTrue]
  have hopt0 : (none <|> some curReg) = some curReg := rfl
  have hzeroW : vResize w (Bit4.natToBits 32 0) = Array.replicate w .zero := by
    apply Array.ext
    · simp [vResize]
    · intro i h1 h2
      have hiw : i < w := by simp [vResize] at h1; exact h1
      simp only [vResize, Array.getElem_ofFn, Array.getElem_replicate]
      by_cases hi32 : i < 32
      · simp [Bit4.natToBits, Array.getD, hi32, Nat.testBit, Bit4.ofBool]
      · simp [Bit4.natToBits, Array.getD, hi32]
  rw [evalVStmt_seq1, evalVStmt_ifElse, hng, hf0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [evalVStmt_ifElse]
  have hrstC : evalVExpr env (.binOp .logEq (.var rstVar) (.lit #[.one])) = vLogEq #[rst] #[.one] := by
    simp [evalVExpr, hrst]
  rw [hrstC, vLogEq_bit]
  cases rst with
  | one =>
    simp only [ht1, ↓reduceIte, evalVStmt_seq1, evalVStmt_nonblock, evalVExpr]
    refine ⟨?_, ?_⟩
    · simp only [writeVLhs, hnb0, hget, hopt0, hcurSz, hzeroW, vEnvSet, vEnvGet?_cons_self, option_orElse_some]
    · intro v hne
      exact writeVLhs_disjoint env nb0 (.var regVar) _ v (by simp [vLhsVars]; exact hne)
  | zero | x | z =>
    simp only [hf0, hfx, Bool.false_eq_true, ↓reduceIte]
    rw [evalVStmt_ifElse]
    have hceC : evalVExpr env (.binOp .logEq (.var ceVar) (.lit #[.one])) = vLogEq #[ce] #[.one] := by
      simp [evalVExpr, hce]
    rw [hceC, vLogEq_bit]
    cases ce with
    | one =>
      simp only [ht1, ↓reduceIte, evalVStmt_seq1, evalVStmt_nonblock, evalVExpr_var_eq, hsrc]
      refine ⟨?_, ?_⟩
      · simp only [writeVLhs, hnb0, hget, hopt0, hcurSz, vResize_of_size hsrcSz, vEnvSet, vEnvGet?_cons_self, option_orElse_some]
      · intro v hne
        exact writeVLhs_disjoint env nb0 (.var regVar) _ v (by simp [vLhsVars]; exact hne)
    | zero | x | z =>
      simp only [hf0, hfx, Bool.false_eq_true, ↓reduceIte, evalVStmt_noop]
      exact ⟨by rw [hnb0, hget]; rfl, fun _ _ => trivial⟩

/-! ### `MULT12X12` Soundness -/

private theorem checkMult12Mod_sound (m : VModParsed) (h : checkMult12Mod m = .ok ()) :
    ∀ a b, a.size = 12 → b.size = 12 →
      evalMult12FromMod m a b = signedMul4 12 12 24 a b := by
  unfold checkMult12Mod at h
  rcases bind_ok_unit h with ⟨_, h⟩
  rcases bind_ok_unit h with ⟨hAss, h⟩
  rcases bind_ok_unit h with ⟨hA, h⟩
  rcases bind_ok_unit h with ⟨hB, h⟩
  rcases bind_ok_unit h with ⟨hP, h⟩
  rcases bind_ok_unit h with ⟨hO, _⟩
  have hassigns := beq_iff_eq.mp (checkCond_ok hAss)
  have hA' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hA)).2
  have hB' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hB)).2
  have hP' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hP)).2
  have hO' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hO)).2
  intro a b ha hb
  unfold evalMult12FromMod
  let env0 : VEnv := [
    ("AREG_CLK", strToVVal "BYPASS"), ("BREG_CLK", strToVVal "BYPASS"),
    ("PREG_CLK", strToVVal "BYPASS"), ("OREG_CLK", strToVVal "BYPASS"),
    ("A", a), ("B", b),
    ("ina", Bit4.allX 12), ("inb", Bit4.allX 12),
    ("a0", Bit4.allX 24), ("b0", Bit4.allX 24), ("mult_out0", Bit4.allX 24),
    ("out0", Bit4.allX 24), ("d_out", Bit4.allX 24)
  ]
  have he1 : runAlwaysBySens m ["A", "or", "ina_reg"] env0 = vEnvSet env0 "ina" a := by
    simpa [env0, vEnvGet, vEnvGet?] using
      runAlwaysBySens_dspBypassMux m ["A", "or", "ina_reg"] "AREG_CLK" "ina" "A" "ina_reg" false hA'
        env0 "BYPASS" (by simp [env0, vEnvGet, vEnvGet?]) 12
        ⟨Bit4.allX 12, by simp [env0, vEnvGet?], by simp [Bit4.allX]⟩
        (by simp [env0, vEnvGet, vEnvGet?, ha]) (Or.inl rfl)
  let e1 := vEnvSet env0 "ina" a
  have he2 : runAlwaysBySens m ["B", "or", "inb_reg"] e1 = vEnvSet e1 "inb" b := by
    simpa [e1, env0, vEnvGet, vEnvSet, vEnvGet?] using
      runAlwaysBySens_dspBypassMux m ["B", "or", "inb_reg"] "BREG_CLK" "inb" "B" "inb_reg" false hB'
        e1 "BYPASS" (by simp [e1, env0, vEnvGet, vEnvSet, vEnvGet?]) 12
        ⟨Bit4.allX 12, by simp [e1, env0, vEnvSet, vEnvGet?], by simp [Bit4.allX]⟩
        (by simp [e1, env0, vEnvGet, vEnvSet, vEnvGet?, hb]) (Or.inl rfl)
  let e2 := vEnvSet e1 "inb" b
  let extA := vConcat [vConcat (List.replicate 12 #[a.getD 11 .x]), vSlice a 11 0]
  let extB := vConcat [vConcat (List.replicate 12 #[b.getD 11 .x]), vSlice b 11 0]
  have hseA : extA.size = 24 := (signExt_concat_value a 12 24 (by decide) (by decide) ha).1
  have hseB : extB.size = 24 := (signExt_concat_value b 12 24 (by decide) (by decide) hb).1
  have hfa0 : findAssign? m (.partSel "a0" 23 0) = some (mkSignExtExpr 12 "ina" 11) := by simp [findAssign?, hassigns]
  have hfb0 : findAssign? m (.partSel "b0" 23 0) = some (mkSignExtExpr 12 "inb" 11) := by simp [findAssign?, hassigns]
  have hfmul : findAssign? m (.var "mult_out0") = some (.binOp .mul (.var "a0") (.var "b0")) := by simp [findAssign?, hassigns]
  have hfdo : findAssign? m (.var "DOUT") = some (.partSel (.var "d_out") 23 0) := by simp [findAssign?, hassigns]
  have he3 : runAssignByLhs m (.partSel "a0" 23 0) e2 = vEnvSet e2 "a0" extA := by
    unfold runAssignByLhs; rw [hfa0]; dsimp only; unfold evalAssign
    rw [evalVExpr_mkSignExtExpr e2 12 "ina" 11 a (by simp [e2, e1, vEnvGet, vEnvSet, vEnvGet?]) (by decide)]
    have hcur : vEnvGet? e2 "a0" = some (Bit4.allX 24) := by simp [e2, e1, env0, vEnvSet, vEnvGet?]
    have hws : vWriteSlice (Bit4.allX 24) extA 23 0 = extA := vWriteSlice_full (by simp [Bit4.allX]) hseA
    simp only [writeVLhs, hcur, option_orElse_some, Option.getD]
    exact congrArg (vEnvSet e2 "a0") hws
  let e3 := vEnvSet e2 "a0" extA
  have he4 : runAssignByLhs m (.partSel "b0" 23 0) e3 = vEnvSet e3 "b0" extB := by
    unfold runAssignByLhs; rw [hfb0]; dsimp only; unfold evalAssign
    rw [evalVExpr_mkSignExtExpr e3 12 "inb" 11 b (by simp [e3, e2, vEnvGet, vEnvSet, vEnvGet?]) (by decide)]
    have hcur : vEnvGet? e3 "b0" = some (Bit4.allX 24) := by simp [e3, e2, e1, env0, vEnvSet, vEnvGet?]
    have hws : vWriteSlice (Bit4.allX 24) extB 23 0 = extB := vWriteSlice_full (by simp [Bit4.allX]) hseB
    simp only [writeVLhs, hcur, option_orElse_some, Option.getD]
    exact congrArg (vEnvSet e3 "b0") hws
  let e4 := vEnvSet e3 "b0" extB
  let prod := signedMul4 12 12 24 a b
  have hprodEq : vMul 24 extA extB = prod :=
    vMul_signExt_eq_signedMul4 a b 12 12 24 (by decide) (by decide) (by decide) (by decide) ha hb
  have hprodSz : prod.size = 24 := by rw [← hprodEq]; unfold vMul; cases Bit4.bitsToOptionNat (vResize 24 extA) <;> try (cases Bit4.bitsToOptionNat (vResize 24 extB)) <;> simp [Bit4.allX, Bit4.natToBits]
  have he5 : runAssignByLhs m (.var "mult_out0") e4 = vEnvSet e4 "mult_out0" prod := by
    unfold runAssignByLhs; rw [hfmul]; dsimp only; unfold evalAssign
    have hev : evalVExpr e4 (.binOp .mul (.var "a0") (.var "b0")) = prod := by
      simp only [evalVExpr, e4, e3, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte,
                 Option.getD, hseA, hseB, Nat.max_self, hprodEq]
    rw [hev]
    have hcur : vEnvGet? e4 "mult_out0" = some (Bit4.allX 24) := by simp [e4, e3, e2, e1, env0, vEnvSet, vEnvGet?]
    simp [writeVLhs, hcur, option_orElse_some, Bit4.allX, vResize_of_size hprodSz]
  let e5 := vEnvSet e4 "mult_out0" prod
  have he6 : runAlwaysBySens m ["mult_out0", "or", "out0_reg"] e5 = vEnvSet e5 "out0" prod := by
    simpa [e5, vEnvGet, vEnvSet, vEnvGet?] using
      runAlwaysBySens_dspBypassMux m ["mult_out0", "or", "out0_reg"] "PREG_CLK" "out0" "mult_out0" "out0_reg" false hP'
        e5 "BYPASS" (by simp [e5, e4, e3, e2, e1, env0, vEnvGet, vEnvSet, vEnvGet?]) 24
        ⟨Bit4.allX 24, by simp [e5, e4, e3, e2, e1, env0, vEnvSet, vEnvGet?], by simp [Bit4.allX]⟩
        (by simp [e5, vEnvGet, vEnvSet, vEnvGet?, hprodSz]) (Or.inl rfl)
  let e6 := vEnvSet e5 "out0" prod
  have he7 : runAlwaysBySens m ["out0", "or", "out_reg"] e6 = vEnvSet e6 "d_out" prod := by
    simpa [e6, vEnvGet, vEnvSet, vEnvGet?] using
      runAlwaysBySens_dspBypassMux m ["out0", "or", "out_reg"] "OREG_CLK" "d_out" "out0" "out_reg" false hO'
        e6 "BYPASS" (by simp [e6, e5, e4, e3, e2, e1, env0, vEnvGet, vEnvSet, vEnvGet?]) 24
        ⟨Bit4.allX 24, by simp [e6, e5, e4, e3, e2, e1, env0, vEnvSet, vEnvGet?], by simp [Bit4.allX]⟩
        (by simp [e6, vEnvGet, vEnvSet, vEnvGet?, hprodSz]) (Or.inl rfl)
  dsimp only
  rw [he1, he2, he3, he4, he5, he6, he7, hfdo]
  simp only [evalVExpr, vEnvGet, vEnvSet, vEnvGet?, beq_self_eq_true, ↓reduceIte, Option.getD]
  exact vSlice_full (by omega)

/-! ### `MULT27X36` Soundness (Comb + Input Reg Update) -/

private theorem vResize_1_vResize_zero (n : Nat) : vResize 1 (vResize n #[.zero]) = #[.zero] := by
  apply Array.ext
  · simp [vResize]
  · intro i h1 _
    have hi : i = 0 := by simp [vResize] at h1; omega
    subst hi
    by_cases hn : 0 < n <;> simp [vResize, Array.getD, hn]

private theorem vLogEq_vResize_zero_zero (n : Nat) :
    vLogEq (vResize n #[.zero]) #[.zero] = #[.one] := by
  have hzero : ∀ k, Bit4.bitsToOptionNat (vResize k (vResize n #[.zero])) = some 0 := by
    intro k
    have heq : vResize k (vResize n #[.zero]) = Bit4.natToBits k 0 := by
      apply Array.ext
      · simp [vResize, Bit4.natToBits]
      · intro i h1 _
        have hik : i < k := by simp [vResize] at h1; exact h1
        simp only [vResize, Bit4.natToBits, Array.getElem_ofFn, Nat.testBit, Bit4.ofBool]
        by_cases hin : i < n
        · by_cases hi0 : i = 0
          · subst hi0; simp [Array.getD, hin]
          · simp [Array.getD]
        · simp [Array.getD, hin]
    rw [heq]
    exact bitsToOptionNat_natToBits k 0 (Nat.two_pow_pos k)
  have hzero1 : ∀ k, Bit4.bitsToOptionNat (vResize k #[.zero]) = some 0 := by
    intro k
    have heq : vResize k #[.zero] = Bit4.natToBits k 0 := by
      apply Array.ext
      · simp [vResize, Bit4.natToBits]
      · intro i h1 _
        have hik : i < k := by simp [vResize] at h1; exact h1
        simp only [vResize, Bit4.natToBits, Array.getElem_ofFn, Nat.testBit, Bit4.ofBool]
        by_cases hi0 : i = 0
        · subst hi0; simp [Array.getD]
        · simp [Array.getD, hi0]
    rw [heq]
    exact bitsToOptionNat_natToBits k 0 (Nat.two_pow_pos k)
  simp only [vLogEq, hzero, hzero1]; rfl

private theorem runAlwaysBySens_dspBypassMux_res (m : VModParsed) (sens : List String)
    (param outVar bypassSrc regSrc : String) (isNb : Bool)
    (hmux : (match findAlwaysBySens? m sens with
             | some body => isDspBypassMux param outVar bypassSrc regSrc isNb body
             | none => false) = true)
    (env : VEnv) (pVal : String) (hp : vEnvGet env param = strToVVal pVal)
    (w : Nat) (hcur : ∃ cur, vEnvGet? env outVar = some cur ∧ cur.size = w)
    (hpDec : pVal = "BYPASS" ∨ pVal = "CLK0") :
    runAlwaysBySens m sens env =
      vEnvSet env outVar (vResize w (vEnvGet env (if pVal == "BYPASS" then bypassSrc else regSrc))) := by
  cases hf : findAlwaysBySens? m sens with
  | none => simp [hf] at hmux
  | some body =>
    simp only [hf, isDspBypassMux, beq_iff_eq] at hmux
    subst hmux
    unfold runAlwaysBySens
    rw [hf]
    dsimp only
    rcases hcur with ⟨cur, hcurGet, hcurSz⟩
    have hcond : evalVExpr env (.binOp .logEq (.var param) (.strLit "BYPASS")) =
        #[Bit4.ofBool (strToNat pVal == strToNat "BYPASS")] := by
      simp only [evalVExpr, hp]
      exact vLogEq_str pVal "BYPASS"
    rcases hpDec with rfl | rfl
    · have hEqT : (strToNat "BYPASS" == strToNat "BYPASS") = true := by decide
      have ht1 : verilogIsTrue #[Bit4.one] = true := by simp [verilogIsTrue]
      have hopt1 : (some cur <|> some cur) = some cur := rfl
      have hopt0 : (none <|> some cur) = some cur := rfl
      simp only [beq_self_eq_true, ↓reduceIte]
      cases isNb with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply evalCombAlways_of_no_nb
        rw [evalVStmt_seq1, evalVStmt_ifElse, hcond, hEqT]
        simp only [Bit4.ofBool, ht1, ↓reduceIte, evalVStmt_seq1, evalVStmt_block, evalVExpr_var_eq]
        simp only [writeVLhs, hcurGet, hopt1, hcurSz]
      | true =>
        simp only [↓reduceIte]
        unfold evalCombAlways
        rw [evalVStmt_seq1, evalVStmt_ifElse, hcond, hEqT]
        simp only [Bit4.ofBool, ht1, ↓reduceIte, evalVStmt_seq1, evalVStmt_nonblock, evalVExpr_var_eq]
        simp only [writeVLhs, vEnvGet?, hcurGet, hopt0, hcurSz,
                   commitNB, vEnvSet, List.cons_append, List.nil_append]
    · have hEqF : (strToNat "CLK0" == strToNat "BYPASS") = false := by decide
      have hf0 : verilogIsTrue #[Bit4.zero] = false := by simp [verilogIsTrue]
      have hopt1 : (some cur <|> some cur) = some cur := rfl
      have hopt0 : (none <|> some cur) = some cur := rfl
      simp only [show ("CLK0" == "BYPASS") = false by decide, Bool.false_eq_true, ↓reduceIte]
      cases isNb with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply evalCombAlways_of_no_nb
        rw [evalVStmt_seq1, evalVStmt_ifElse, hcond, hEqF]
        simp only [Bit4.ofBool, hf0, Bool.false_eq_true, ↓reduceIte, evalVStmt_seq1, evalVStmt_block, evalVExpr_var_eq]
        simp only [writeVLhs, hcurGet, hopt1, hcurSz]
      | true =>
        simp only [↓reduceIte]
        unfold evalCombAlways
        rw [evalVStmt_seq1, evalVStmt_ifElse, hcond, hEqF]
        simp only [Bit4.ofBool, hf0, Bool.false_eq_true, ↓reduceIte, evalVStmt_seq1, evalVStmt_nonblock, evalVExpr_var_eq]
        simp only [writeVLhs, vEnvGet?, hcurGet, hopt0, hcurSz,
                   commitNB, vEnvSet, List.cons_append, List.nil_append]

private theorem evalAssign_zero_shape (env : VEnv) (nm : String) (e : VExpr)
    (hev : ∃ k : Nat, evalVExpr env e = vResize k #[.zero]) :
    ∃ n : Nat, evalAssign env (.var nm) e = vEnvSet env nm (vResize n #[.zero]) := by
  rcases hev with ⟨k, hk⟩
  unfold evalAssign; rw [hk]; simp only [writeVLhs]
  cases hc : vEnvGet? env nm with
  | none => exact ⟨k, rfl⟩
  | some c => exact ⟨c.size, by simp [option_orElse_some, vResize_vResize_zero]⟩

private theorem checkMult27Mod_sound (m : VModParsed) (h : checkMult27Mod m = .ok ()) :
    (∀ regA regB, regA.size = 27 → regB.size = 36 →
      evalMult27CombFromMod m regA regB = signedMul4 27 36 63 regA regB) ∧
    (∀ st, st.regA.size = 27 → st.regB.size = 36 →
      ∀ ce rst a b, a.size = 27 → b.size = 36 →
        evalMult27RegFromMod m st ce rst a b = dspNextGowin 27 36 st ce rst a b) := by
  unfold checkMult27Mod at h
  rcases bind_ok_unit h with ⟨_, h⟩
  rcases bind_ok_unit h with ⟨hPreadd, h⟩
  rcases bind_ok_unit h with ⟨hA0, h⟩
  rcases bind_ok_unit h with ⟨hB0, h⟩
  rcases bind_ok_unit h with ⟨hMul0, h⟩
  rcases bind_ok_unit h with ⟨hDo, h⟩
  rcases bind_ok_unit h with ⟨_, h⟩
  have hPreadd' := beq_iff_eq.mp (checkCond_ok hPreadd)
  have hA0' := beq_iff_eq.mp (checkCond_ok hA0)
  have hB0' := beq_iff_eq.mp (checkCond_ok hB0)
  have hMul0' := beq_iff_eq.mp (checkCond_ok hMul0)
  have hDo' := beq_iff_eq.mp (checkCond_ok hDo)
  cases halw : m.always with
  | nil =>
    rw [halw] at h; dsimp only at h
    simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  | cons hd0 rest0 =>
    rcases hd0 with ⟨sRst, rstMuxBody⟩
    rw [halw] at h; dsimp only at h
    rcases bind_ok_unit h with ⟨hRstMux, h⟩
    rcases bind_ok_unit h with ⟨_, h⟩
    rcases bind_ok_unit h with ⟨hAce, h⟩
    rcases bind_ok_unit h with ⟨hArst, h⟩
    rcases bind_ok_unit h with ⟨_, h⟩
    rcases bind_ok_unit h with ⟨hBce, h⟩
    rcases bind_ok_unit h with ⟨hBrst, h⟩
    rcases bind_ok_unit h with ⟨hRegA, h⟩
    rcases bind_ok_unit h with ⟨hRegB, h⟩
    rcases bind_ok_unit h with ⟨hIna, h⟩
    rcases bind_ok_unit h with ⟨hInb, h⟩
    rcases bind_ok_unit h with ⟨hPsel0, h⟩
    rcases bind_ok_unit h with ⟨hPreg, h⟩
    rcases bind_ok_unit h with ⟨hOreg, h⟩
    rcases bind_ok_unit h with ⟨hPreByp, h⟩
    rcases bind_ok_unit h with ⟨_, hPinAll⟩
    have hRstMux' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hRstMux)).2
    have hAce' := checkCond_ok hAce; have hArst' := checkCond_ok hArst
    have hBce' := checkCond_ok hBce; have hBrst' := checkCond_ok hBrst
    have hRegA' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hRegA)).2
    have hRegB' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hRegB)).2
    have hIna' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hIna)).2
    have hInb' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hInb)).2
    have hPsel0' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hPsel0)).2
    have hPreg' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hPreg)).2
    have hOreg' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hOreg)).2
    have hPreByp' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hPreByp)).2
    have hPinAll' := checkCond_ok hPinAll
    constructor
    · -- Part 1: Combinational output from `(regA, regB)`
      intro regA regB hA hB
      unfold evalMult27CombFromMod
      rw [halw]
      dsimp only
      let env0 : VEnv := [
        ("MULT_RESET_MODE", strToVVal "SYNC"),
        ("AREG_CLK", strToVVal "CLK0"), ("BREG_CLK", strToVVal "CLK0"),
        ("DREG_CLK", strToVVal "BYPASS"), ("PSEL_IREG_CLK", strToVVal "BYPASS"),
        ("PADDSUB_IREG_CLK", strToVVal "BYPASS"),
        ("PREG_CLK", strToVVal "BYPASS"), ("OREG_CLK", strToVVal "BYPASS"),
        ("DYN_P_SEL", strToVVal "FALSE"), ("P_SEL", #[.zero]),
        ("ina_reg_sync", regA), ("inb_reg_sync", regB),
        ("ina_reg", Bit4.allX 27), ("inb_reg", Bit4.allX 36),
        ("ina", Bit4.allX 27), ("inb", Bit4.allX 36),
        ("psel_0", #[.x]), ("a_in", Bit4.allX 27),
        ("a0", Bit4.allX 63), ("b0", Bit4.allX 63), ("mult_out0", Bit4.allX 63),
        ("out0", Bit4.allX 63), ("d_out", Bit4.allX 63)
      ]
      let e1 := evalCombAlways env0 rstMuxBody
      have he1 := checkDspSyncResetMux_sound rstMuxBody mult27ProtectedVars hRstMux' env0 27 36 regA regB
        (by simp [env0, vEnvGet, vEnvGet?]) (by simp [env0, vEnvGet, vEnvGet?]) (by simp [env0, vEnvGet, vEnvGet?])
        hA hB ⟨Bit4.allX 27, by simp [env0, vEnvGet?], by simp [Bit4.allX]⟩
        ⟨Bit4.allX 36, by simp [env0, vEnvGet?], by simp [Bit4.allX]⟩
      have hprot : ∀ nm, mult27ProtectedVars.contains nm = true → vEnvGet? e1 nm = vEnvGet? env0 nm := he1.2.2
      have hprotGet : ∀ nm, mult27ProtectedVars.contains nm = true → vEnvGet e1 nm = vEnvGet env0 nm := by
        intro nm hnm; simp only [vEnvGet, hprot nm hnm]
      have hClkNeByp : ("CLK0" == "BYPASS") = false := by decide
      have he2 : runAlwaysBySens m ["A", "or", "ina_reg"] e1 = vEnvSet e1 "ina" regA := by
        have h := runAlwaysBySens_dspBypassMux m ["A", "or", "ina_reg"] "AREG_CLK" "ina" "A" "ina_reg" false hIna'
          e1 "CLK0" (by rw [hprotGet "AREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?]) 27
          ⟨Bit4.allX 27, by rw [hprot "ina" (by decide)]; simp [env0, vEnvGet?], by simp [Bit4.allX]⟩
          (by simp only [hClkNeByp, Bool.false_eq_true, ↓reduceIte]; rw [he1.1]; exact hA) (Or.inr rfl)
        simp only [hClkNeByp, Bool.false_eq_true, ↓reduceIte] at h
        rw [he1.1] at h
        exact h
      let e2 := vEnvSet e1 "ina" regA
      have he3 : runAlwaysBySens m ["B", "or", "inb_reg"] e2 = vEnvSet e2 "inb" regB := by
        have hinbReg : vEnvGet e2 "inb_reg" = regB := by
          rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact he1.2.1
        have h := runAlwaysBySens_dspBypassMux m ["B", "or", "inb_reg"] "BREG_CLK" "inb" "B" "inb_reg" false hInb'
          e2 "CLK0" (by rw [vEnvGet_set_ne_str _ _ _ _ (by decide), hprotGet "BREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?]) 36
          ⟨Bit4.allX 36, by simp only [e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [hprot "inb" (by decide)]; simp [env0, vEnvGet?], by simp [Bit4.allX]⟩
          (by simp only [hClkNeByp, Bool.false_eq_true, ↓reduceIte, hinbReg]; exact hB) (Or.inr rfl)
        simp only [hClkNeByp, Bool.false_eq_true, ↓reduceIte, hinbReg] at h
        exact h
      let e3 := vEnvSet e2 "inb" regB
      have hevPre : ∃ k : Nat, evalVExpr e3 (.ite (.binOp .logEq (.var "DYN_P_SEL") (.strLit "TRUE")) (.var "PSEL")
          (.ite (.binOp .logEq (.var "P_SEL") (.lit #[.one])) (.lit #[.one]) (.lit #[.zero]))) = vResize k #[.zero] := by
        have hdps : vEnvGet e3 "DYN_P_SEL" = strToVVal "FALSE" := by
          rw [vEnvGet_set_ne_str _ _ _ _ (by decide), vEnvGet_set_ne_str _ _ _ _ (by decide),
              hprotGet "DYN_P_SEL" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
        have hps : vEnvGet e3 "P_SEL" = #[.zero] := by
          rw [vEnvGet_set_ne_str _ _ _ _ (by decide), vEnvGet_set_ne_str _ _ _ _ (by decide),
              hprotGet "P_SEL" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
        have hf1 : (strToNat "FALSE" == strToNat "TRUE") = false := by decide
        have hinner : vIte #[.zero] #[.one] #[.zero] = #[.zero] := vIte_zero_eq #[.one] #[.zero] (by decide)
        refine ⟨max (vEnvGet e3 "PSEL").size 1, ?_⟩
        simp only [evalVExpr, hdps, hps, vLogEq_str, vLogEq_bit, hf1, Bit4.ofBool, hinner, vIte_zero_zero_val]
      rcases evalAssign_zero_shape e3 "preadd_en" _ hevPre with ⟨nPre, hPreEq⟩
      have he4 : runAssignByLhs m (.var "preadd_en") e3 = vEnvSet e3 "preadd_en" (vResize nPre #[.zero]) := by
        unfold runAssignByLhs; rw [hPreadd']; exact hPreEq
      let e4 := vEnvSet e3 "preadd_en" (vResize nPre #[.zero])
      have he5 : runAlwaysBySens m ["preadd_en", "or", "psel_reg"] e4 = vEnvSet e4 "psel_0" #[.zero] := by
        have := runAlwaysBySens_dspBypassMux_res m ["preadd_en", "or", "psel_reg"] "PSEL_IREG_CLK" "psel_0" "preadd_en" "psel_reg" true hPsel0'
          e4 "BYPASS" (by simp only [e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [← vEnvGet, hprotGet "PSEL_IREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?])
          1 ⟨#[.x], by simp only [e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [hprot "psel_0" (by decide)]; simp [env0, vEnvGet?], rfl⟩ (Or.inl rfl)
        simpa [e4, vEnvGet, vEnvSet, vEnvGet?, vResize_1_vResize_zero] using this
      let e5 := vEnvSet e4 "psel_0" #[.zero]
      have he6 : runAlwaysBySens m ["ina_ext", "or", "ind_ext", "or", "ina", "or", "psel_0", "or", "paddsub_0"] e5 =
          vEnvSet e5 "a_in" regA := by
        cases hfp : findAlwaysBySens? m ["ina_ext", "or", "ind_ext", "or", "ina", "or", "psel_0", "or", "paddsub_0"] with
        | none => rw [hfp] at hPreByp'; exact Bool.noConfusion hPreByp'
        | some pbody =>
          rw [hfp] at hPreByp'
          cases pbody with
          | seq l =>
            cases l with
            | cons s0 l1 =>
              cases l1 with
              | nil =>
                cases s0 with
                | ifElse c tbr eb =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hPreByp'
                  rcases hPreByp' with ⟨rfl, rfl⟩
                  unfold runAlwaysBySens; rw [hfp]
                  apply evalCombAlways_of_no_nb
                  rw [evalVStmt_seq1, evalVStmt_ifElse]
                  have hcond : evalVExpr e5 (.binOp .logEq (.var "psel_0") (.lit #[.one])) = #[.zero] := by
                    simp [evalVExpr, e5, vEnvGet, vEnvSet, vEnvGet?, vLogEq_bit]
                  have hf0 : verilogIsTrue #[Bit4.zero] = false := by simp [verilogIsTrue]
                  rw [hcond, hf0]; simp only [Bool.false_eq_true, ↓reduceIte, evalVStmt_seq1, evalVStmt_block, evalVExpr_var_eq]
                  have hina : vEnvGet e5 "ina" = regA := by simp [e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?]
                  have hcur : vEnvGet? e5 "a_in" = some (Bit4.allX 27) := by
                    simp only [e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
                    rw [hprot "a_in" (by decide)]; simp [env0, vEnvGet?]
                  rw [hina]; simp [writeVLhs, hcur, option_orElse_some, Bit4.allX, vResize_of_size hA]
                | _ => simp at hPreByp'
              | _ => simp at hPreByp'
            | _ => simp at hPreByp'
          | _ => simp at hPreByp'
      let e6 := vEnvSet e5 "a_in" regA
      let extA := vConcat [vConcat (List.replicate 36 #[regA.getD 26 .x]), vSlice regA 26 0]
      let extB := vConcat [vConcat (List.replicate 27 #[regB.getD 35 .x]), vSlice regB 35 0]
      have hseA : extA.size = 63 := (signExt_concat_value regA 27 63 (by decide) (by decide) hA).1
      have hseB : extB.size = 63 := (signExt_concat_value regB 36 63 (by decide) (by decide) hB).1
      have he7 : runAssignByLhs m (.partSel "a0" 62 0) e6 = vEnvSet e6 "a0" extA := by
        unfold runAssignByLhs; rw [hA0']; dsimp only; unfold evalAssign
        rw [evalVExpr_mkSignExtExpr e6 36 "a_in" 26 regA (by simp [e6, vEnvGet, vEnvSet, vEnvGet?]) (by decide)]
        have hcur : vEnvGet? e6 "a0" = some (Bit4.allX 63) := by
          simp only [e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [hprot "a0" (by decide)]; simp [env0, vEnvGet?]
        have hws : vWriteSlice (Bit4.allX 63) extA 62 0 = extA := vWriteSlice_full (by simp [Bit4.allX]) hseA
        simp only [writeVLhs, hcur, option_orElse_some, Option.getD]
        exact congrArg (vEnvSet e6 "a0") hws
      let e7 := vEnvSet e6 "a0" extA
      have he8 : runAssignByLhs m (.partSel "b0" 62 0) e7 = vEnvSet e7 "b0" extB := by
        unfold runAssignByLhs; rw [hB0']; dsimp only; unfold evalAssign
        rw [evalVExpr_mkSignExtExpr e7 27 "inb" 35 regB (by simp [e7, e6, e5, e4, e3, vEnvGet, vEnvSet, vEnvGet?]) (by decide)]
        have hcur : vEnvGet? e7 "b0" = some (Bit4.allX 63) := by
          simp only [e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [hprot "b0" (by decide)]; simp [env0, vEnvGet?]
        have hws : vWriteSlice (Bit4.allX 63) extB 62 0 = extB := vWriteSlice_full (by simp [Bit4.allX]) hseB
        simp only [writeVLhs, hcur, option_orElse_some, Option.getD]
        exact congrArg (vEnvSet e7 "b0") hws
      let e8 := vEnvSet e7 "b0" extB
      let prod := signedMul4 27 36 63 regA regB
      have hprodEq : vMul 63 extA extB = prod :=
        vMul_signExt_eq_signedMul4 regA regB 27 36 63 (by decide) (by decide) (by decide) (by decide) hA hB
      have hprodSz : prod.size = 63 := by
        rw [← hprodEq]; unfold vMul
        cases Bit4.bitsToOptionNat (vResize 63 extA) <;> try (cases Bit4.bitsToOptionNat (vResize 63 extB)) <;> simp [Bit4.allX, Bit4.natToBits]
      have he9 : runAssignByLhs m (.var "mult_out0") e8 = vEnvSet e8 "mult_out0" prod := by
        unfold runAssignByLhs; rw [hMul0']; dsimp only; unfold evalAssign
        have hev : evalVExpr e8 (.binOp .mul (.var "a0") (.var "b0")) = prod := by
          simp only [evalVExpr, e8, e7, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte,
                     Option.getD, hseA, hseB, Nat.max_self, hprodEq]
        rw [hev]
        have hcur : vEnvGet? e8 "mult_out0" = some (Bit4.allX 63) := by
          simp only [e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [hprot "mult_out0" (by decide)]; simp [env0, vEnvGet?]
        simp [writeVLhs, hcur, option_orElse_some, Bit4.allX, vResize_of_size hprodSz]
      let e9 := vEnvSet e8 "mult_out0" prod
      have he10 : runAlwaysBySens m ["mult_out0", "or", "out0_reg"] e9 = vEnvSet e9 "out0" prod := by
        simpa [e9, vEnvGet, vEnvSet, vEnvGet?] using
          runAlwaysBySens_dspBypassMux m ["mult_out0", "or", "out0_reg"] "PREG_CLK" "out0" "mult_out0" "out0_reg" false hPreg'
            e9 "BYPASS" (by simp only [e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [← vEnvGet, hprotGet "PREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?])
            63 ⟨Bit4.allX 63, by simp only [e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [hprot "out0" (by decide)]; simp [env0, vEnvGet?], by simp [Bit4.allX]⟩
            (by simp [e9, vEnvGet, vEnvSet, vEnvGet?, hprodSz]) (Or.inl rfl)
      let e10 := vEnvSet e9 "out0" prod
      have he11 : runAlwaysBySens m ["out0", "or", "out_reg"] e10 = vEnvSet e10 "d_out" prod := by
        simpa [e10, vEnvGet, vEnvSet, vEnvGet?] using
          runAlwaysBySens_dspBypassMux m ["out0", "or", "out_reg"] "OREG_CLK" "d_out" "out0" "out_reg" false hOreg'
            e10 "BYPASS" (by simp only [e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [← vEnvGet, hprotGet "OREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?])
            63 ⟨Bit4.allX 63, by simp only [e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [hprot "d_out" (by decide)]; simp [env0, vEnvGet?], by simp [Bit4.allX]⟩
            (by simp [e10, vEnvGet, vEnvSet, vEnvGet?, hprodSz]) (Or.inl rfl)
      change (match findAssign? m (.var "DOUT") with | some e => evalVExpr _ e | none => Bit4.allX 63) = prod
      rw [he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, hDo']
      simp only [evalVExpr, vEnvGet, vEnvSet, vEnvGet?, beq_self_eq_true, ↓reduceIte, Option.getD]
      exact vSlice_full (by omega)
    · -- Part 2: Input register update `(ina_reg_sync, inb_reg_sync)`
      intro st hstA hstB ce rst a b ha hb
      unfold evalMult27RegFromMod
      rw [halw]
      let env0 : VEnv := [
        ("AREG_CLK", strToVVal "CLK0"), ("AREG_CE", strToVVal "CE0"), ("AREG_RESET", strToVVal "RESET0"),
        ("BREG_CLK", strToVVal "CLK0"), ("BREG_CE", strToVVal "CE0"), ("BREG_RESET", strToVVal "RESET0"),
        ("CE", #[ce, .zero]), ("RESET", #[rst, .zero]), ("grstn", #[.one]),
        ("A", a), ("B", b),
        ("A_CE", #[.x]), ("A_RESET", #[.x]), ("B_CE", #[.x]), ("B_RESET", #[.x]),
        ("ina_reg_sync", st.regA), ("inb_reg_sync", st.regB)
      ]
      let pinTargets := ["A_CE", "A_RESET", "B_CE", "B_RESET",
                         "AREG_CE", "AREG_RESET", "BREG_CE", "BREG_RESET",
                         "CE", "RESET", "grstn", "A", "B", "ina_reg_sync", "inb_reg_sync"]
      have hfold := evalDspPinMuxFold_sound ((sRst, rstMuxBody) :: rest0) pinTargets false
        (by decide) hPinAll' env0 ce rst a b st.regA st.regB
        ⟨by simp [env0, vEnvGet, vEnvGet?], by simp [env0, vEnvGet, vEnvGet?],
         by simp [env0, vEnvGet, vEnvGet?], by simp [env0, vEnvGet, vEnvGet?],
         by simp [env0, vEnvGet, vEnvGet?], by simp [env0, vEnvGet, vEnvGet?],
         by simp [env0, vEnvGet, vEnvGet?], by simp [env0, vEnvGet, vEnvGet?],
         by simp [env0, vEnvGet, vEnvGet?], (by intro hf; cases hf),
         by simp [env0, vEnvGet, vEnvGet?], by simp [env0, vEnvGet, vEnvGet?],
         ⟨#[.x], by simp [env0, vEnvGet?], rfl⟩, ⟨#[.x], by simp [env0, vEnvGet?], rfl⟩,
         ⟨#[.x], by simp [env0, vEnvGet?], rfl⟩, ⟨#[.x], by simp [env0, vEnvGet?], rfl⟩⟩
      let envMux := ((sRst, rstMuxBody) :: rest0).foldl (fun e (sens, body) =>
        if sens == ["CE"] || sens == ["RESET"] then evalCombAlways e body else e) env0
      have hG := hfold.1; have hAe := hfold.2.1; have hBe := hfold.2.2.1
      have hRAe := hfold.2.2.2.2.1; have hRBe := hfold.2.2.2.2.2.1
      have hACe := hfold.2.2.2.2.2.2.1 (Or.inl hAce')
      have hARe := hfold.2.2.2.2.2.2.2.1 (Or.inl hArst')
      have hBCe := hfold.2.2.2.2.2.2.2.2.1 (Or.inl hBce')
      have hBRe := hfold.2.2.2.2.2.2.2.2.2 (Or.inl hBrst')
      have hgetA : vEnvGet? envMux "ina_reg_sync" = some st.regA := by
        cases h' : vEnvGet? envMux "ina_reg_sync" with
        | none => have : vEnvGet envMux "ina_reg_sync" = #[.x] := by simp [vEnvGet, h']
                  rw [this] at hRAe; have := congrArg Array.size hRAe; simp at this; omega
        | some v =>
          rw [vEnvGet, h'] at hRAe
          exact congrArg some hRAe
      have hgetB : vEnvGet? envMux "inb_reg_sync" = some st.regB := by
        cases h' : vEnvGet? envMux "inb_reg_sync" with
        | none => have : vEnvGet envMux "inb_reg_sync" = #[.x] := by simp [vEnvGet, h']
                  rw [this] at hRBe; have := congrArg Array.size hRBe; simp at this; omega
        | some v =>
          rw [vEnvGet, h'] at hRBe
          exact congrArg some hRBe
      cases hfA : findAlwaysBySens? m ["posedge", "A_CLK", "or", "negedge", "grstn"] with
      | none => simp [hfA] at hRegA'
      | some bodyA =>
        simp only [hfA] at hRegA'
        cases hfB : findAlwaysBySens? m ["posedge", "B_CLK", "or", "negedge", "grstn"] with
        | none => simp [hfB] at hRegB'
        | some bodyB =>
          simp only [hfB] at hRegB'
          have hstepA := evalDspSyncReg_sound "A_RESET" "A_CE" "ina_reg_sync" "A" bodyA hRegA'
            envMux [] 27 rst ce st.regA a (by decide) hstA ha hG hARe hACe hRAe hAe hgetA rfl
          have hstepB := evalDspSyncReg_sound "B_RESET" "B_CE" "inb_reg_sync" "B" bodyB hRegB'
            envMux (evalVStmt envMux [] bodyA).2 36 rst ce st.regB b (by decide) hstB hb hG hBRe hBCe hRBe hBe hgetB
            (hstepA.2 "inb_reg_sync" (by decide))
          dsimp only
          have hAres : vEnvGet (commitNB envMux (evalVStmt envMux (evalVStmt envMux [] bodyA).2 bodyB).2) "ina_reg_sync" =
              (dspNextGowin 27 36 st ce rst a b).regA := by
            simp only [vEnvGet, commitNB, vEnvGet?_append]
            rw [hstepB.2 "ina_reg_sync" (by decide), hstepA.1]
            cases rst <;> cases ce <;> rfl
          have hBres : vEnvGet (commitNB envMux (evalVStmt envMux (evalVStmt envMux [] bodyA).2 bodyB).2) "inb_reg_sync" =
              (dspNextGowin 27 36 st ce rst a b).regB := by
            simp only [vEnvGet, commitNB, vEnvGet?_append]
            rw [hstepB.1]
            cases rst <;> cases ce <;> rfl
          rw [hAres, hBres]

/-! ### `MULTALU27X18` Soundness (Comb + Input Reg Update) -/

private theorem vAdd48_zero_three (m : VVal) (hm : m.size = 48)
    (hbin : (Bit4.bitsToOptionNat m).isSome ∨ m = Bit4.allX 48) :
    vAdd 48 (vAdd 48 (vAdd 48 (Bit4.natToBits 48 0) m) (Bit4.natToBits 48 0)) (Bit4.natToBits 48 0) = m := by
  have h1 := vAdd48_zero_left m hm
  cases hN : Bit4.bitsToOptionNat m with
  | some v =>
    rw [hN] at h1; rw [h1]
    have h2 := vAdd48_zero_right m hm; rw [hN] at h2; rw [h2, h2]
  | none =>
    rcases hbin with hs | rfl
    · simp [hN] at hs
    · have hszX : (Bit4.allX 48).size = 48 := by simp [Bit4.allX]
      rw [hN] at h1; rw [h1]
      have h2 := vAdd48_zero_right (Bit4.allX 48) hszX; rw [hN] at h2; rw [h2, h2]

private theorem signedMul4_bin_or_allX (wa wb wout : Nat) (a b : Array Bit4) :
    (Bit4.bitsToOptionNat (signedMul4 wa wb wout a b)).isSome ∨
    signedMul4 wa wb wout a b = Bit4.allX wout := by
  unfold signedMul4
  cases Bit4.bitsToOptionNat a with
  | none => exact Or.inr rfl
  | some av =>
    cases Bit4.bitsToOptionNat b with
    | none => exact Or.inr rfl
    | some bv =>
      left
      unfold intToBits
      have hpow : (1 <<< wout : Nat) = 2 ^ wout := by simp [Nat.shiftLeft_eq]
      rw [hpow]
      have hpos : (0 : Int) < ((2 ^ wout : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos wout)
      have hpos' : ((2 ^ wout : Nat) : Int) ≠ 0 := by omega
      have hmodLt : ((signExtendInt wa av * signExtendInt wb bv % ((2 ^ wout : Nat) : Int) + ((2 ^ wout : Nat) : Int)) % ((2 ^ wout : Nat) : Int)).toNat < 2 ^ wout := by
        have hlt := Int.emod_lt_of_pos (signExtendInt wa av * signExtendInt wb bv % ((2 ^ wout : Nat) : Int) + ((2 ^ wout : Nat) : Int)) hpos
        have hnn := Int.emod_nonneg (signExtendInt wa av * signExtendInt wb bv % ((2 ^ wout : Nat) : Int) + ((2 ^ wout : Nat) : Int)) hpos'
        omega
      dsimp only
      rw [bitsToOptionNat_natToBits wout _ hmodLt]; rfl

private theorem checkMultAluMod_sound (m : VModParsed) (h : checkMultAluMod m = .ok ()) :
    (∀ regA regB, regA.size = 27 → regB.size = 18 →
      evalMultAluCombFromMod m regA regB = signedMul4 27 18 48 regA regB) ∧
    (∀ st, st.regA.size = 27 → st.regB.size = 18 →
      ∀ ce rst a b, a.size = 27 → b.size = 18 →
        evalMultAluRegFromMod m st ce rst a b = dspNextGowin 27 18 st ce rst a b) := by
  unfold checkMultAluMod at h
  rcases bind_ok_unit h with ⟨_, h⟩
  rcases bind_ok_unit h with ⟨hAsel, h⟩
  rcases bind_ok_unit h with ⟨hPreadd, h⟩
  rcases bind_ok_unit h with ⟨hAccsel, h⟩
  rcases bind_ok_unit h with ⟨hCasisel, h⟩
  rcases bind_ok_unit h with ⟨hCsel, h⟩
  rcases bind_ok_unit h with ⟨hAdd0, h⟩
  rcases bind_ok_unit h with ⟨hAdd1, h⟩
  rcases bind_ok_unit h with ⟨hA0, h⟩
  rcases bind_ok_unit h with ⟨hB0, h⟩
  rcases bind_ok_unit h with ⟨hMul, h⟩
  rcases bind_ok_unit h with ⟨hMout0, h⟩
  rcases bind_ok_unit h with ⟨hAccLoad, h⟩
  rcases bind_ok_unit h with ⟨hDcasi, h⟩
  rcases bind_ok_unit h with ⟨hCsig, h⟩
  rcases bind_ok_unit h with ⟨hDo, h⟩
  have hAsel' := beq_iff_eq.mp (checkCond_ok hAsel)
  have hPreadd' := beq_iff_eq.mp (checkCond_ok hPreadd)
  have hAccsel' := beq_iff_eq.mp (checkCond_ok hAccsel)
  have hCasisel' := beq_iff_eq.mp (checkCond_ok hCasisel)
  have hCsel' := beq_iff_eq.mp (checkCond_ok hCsel)
  have hAdd0' := beq_iff_eq.mp (checkCond_ok hAdd0)
  have hAdd1' := beq_iff_eq.mp (checkCond_ok hAdd1)
  have hA0' := beq_iff_eq.mp (checkCond_ok hA0)
  have hB0' := beq_iff_eq.mp (checkCond_ok hB0)
  have hMul' := beq_iff_eq.mp (checkCond_ok hMul)
  have hMout0' := beq_iff_eq.mp (checkCond_ok hMout0)
  have hAccLoad' := beq_iff_eq.mp (checkCond_ok hAccLoad)
  have hDcasi' := beq_iff_eq.mp (checkCond_ok hDcasi)
  have hCsig' := beq_iff_eq.mp (checkCond_ok hCsig)
  have hDo' := beq_iff_eq.mp (checkCond_ok hDo)
  cases halw : m.always with
  | nil =>
    rw [halw] at h; dsimp only at h
    simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  | cons hd0 rest0 =>
    rcases hd0 with ⟨sRst, rstMuxBody⟩
    rw [halw] at h; dsimp only at h
    rcases bind_ok_unit h with ⟨hRstMux, h⟩
    rcases bind_ok_unit h with ⟨_, h⟩
    rcases bind_ok_unit h with ⟨hAce, h⟩
    rcases bind_ok_unit h with ⟨hArst, h⟩
    rcases bind_ok_unit h with ⟨_, h⟩
    rcases bind_ok_unit h with ⟨hBce, h⟩
    rcases bind_ok_unit h with ⟨hBrst, h⟩
    rcases bind_ok_unit h with ⟨hAsrcMux, h⟩
    rcases bind_ok_unit h with ⟨hRegA, h⟩
    rcases bind_ok_unit h with ⟨hRegB, h⟩
    rcases bind_ok_unit h with ⟨hIna, h⟩
    rcases bind_ok_unit h with ⟨hInb, h⟩
    rcases bind_ok_unit h with ⟨hPsel0, h⟩
    rcases bind_ok_unit h with ⟨hPreg, h⟩
    rcases bind_ok_unit h with ⟨hOreg, h⟩
    rcases bind_ok_unit h with ⟨hCasi0, h⟩
    rcases bind_ok_unit h with ⟨hCasi1, h⟩
    rcases bind_ok_unit h with ⟨hCs0, h⟩
    rcases bind_ok_unit h with ⟨hCs1, h⟩
    rcases bind_ok_unit h with ⟨hAs00, h⟩
    rcases bind_ok_unit h with ⟨hAs01, h⟩
    rcases bind_ok_unit h with ⟨hAs10, h⟩
    rcases bind_ok_unit h with ⟨hAs11, h⟩
    rcases bind_ok_unit h with ⟨hAccInt, h⟩
    rcases bind_ok_unit h with ⟨hAccInt0, h⟩
    rcases bind_ok_unit h with ⟨hAccInt1, h⟩
    rcases bind_ok_unit h with ⟨hPreByp, h⟩
    rcases bind_ok_unit h with ⟨hAlu00, h⟩
    rcases bind_ok_unit h with ⟨_, hPinAll⟩
    have hRstMux' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hRstMux)).2
    have hAce' := checkCond_ok hAce; have hArst' := checkCond_ok hArst
    have hBce' := checkCond_ok hBce; have hBrst' := checkCond_ok hBrst
    have hAsrcMux' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hAsrcMux)).2
    have hRegA' := checkCond_ok hRegA
    have hRegB' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hRegB)).2
    have hIna' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hIna)).2
    have hInb' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hInb)).2
    have hPsel0' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hPsel0)).2
    have hPreg' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hPreg)).2
    have hOreg' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hOreg)).2
    have hCasi0' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hCasi0)).2
    have hCasi1' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hCasi1)).2
    have hCs0' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hCs0)).2
    have hCs1' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hCs1)).2
    have hAs00' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hAs00)).2
    have hAs01' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hAs01)).2
    have hAs10' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hAs10)).2
    have hAs11' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hAs11)).2
    have hAccInt' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hAccInt)).2
    have hAccInt0' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hAccInt0)).2
    have hAccInt1' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hAccInt1)).2
    have hPreByp' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hPreByp)).2
    have hAlu00' := (Bool.and_eq_true _ _ |>.mp (checkCond_ok hAlu00)).2
    have hPinAll' := checkCond_ok hPinAll
    constructor
    · -- Part 1: Combinational output from `(regA, regB)`
      intro regA regB hA hB
      unfold evalMultAluCombFromMod
      rw [halw]
      dsimp only
      let env0 : VEnv := [
        ("MULT_RESET_MODE", strToVVal "SYNC"),
        ("MULT12X12_EN", strToVVal "FALSE"),
        ("AREG_CLK", strToVVal "CLK0"), ("BREG_CLK", strToVVal "CLK0"),
        ("DREG_CLK", strToVVal "BYPASS"), ("C_IREG_CLK", strToVVal "BYPASS"),
        ("C_PREG_CLK", strToVVal "BYPASS"), ("PSEL_IREG_CLK", strToVVal "BYPASS"),
        ("PADDSUB_IREG_CLK", strToVVal "BYPASS"),
        ("ADDSUB0_IREG_CLK", strToVVal "BYPASS"), ("ADDSUB1_IREG_CLK", strToVVal "BYPASS"),
        ("ADDSUB0_PREG_CLK", strToVVal "BYPASS"), ("ADDSUB1_PREG_CLK", strToVVal "BYPASS"),
        ("CSEL_IREG_CLK", strToVVal "BYPASS"), ("CSEL_PREG_CLK", strToVVal "BYPASS"),
        ("CASISEL_IREG_CLK", strToVVal "BYPASS"), ("CASISEL_PREG_CLK", strToVVal "BYPASS"),
        ("ACCSEL_IREG_CLK", strToVVal "BYPASS"), ("ACCSEL_PREG_CLK", strToVVal "BYPASS"),
        ("PREG_CLK", strToVVal "BYPASS"), ("OREG_CLK", strToVVal "BYPASS"),
        ("DYN_P_SEL", strToVVal "FALSE"), ("P_SEL", #[.zero]),
        ("DYN_A_SEL", strToVVal "FALSE"), ("A_SEL", #[.zero]),
        ("DYN_ADD_SUB_0", strToVVal "FALSE"), ("ADD_SUB_0", #[.zero]),
        ("DYN_ADD_SUB_1", strToVVal "FALSE"), ("ADD_SUB_1", #[.zero]),
        ("DYN_C_SEL", strToVVal "FALSE"), ("C_SEL", #[.zero]),
        ("DYN_CASI_SEL", strToVVal "FALSE"), ("CASI_SEL", #[.zero]),
        ("DYN_ACC_SEL", strToVVal "FALSE"), ("ACC_SEL", #[.zero]),
        ("PRE_LOAD", Bit4.natToBits 48 0),
        ("ina_reg_sync", regA), ("inb_reg_sync", regB),
        ("ina_reg", Bit4.allX 27), ("inb_reg", Bit4.allX 18),
        ("ina", Bit4.allX 27), ("inb", Bit4.allX 18),
        ("psel_0", #[.x]), ("a_in", Bit4.allX 27),
        ("a0", Bit4.allX 45), ("b0", Bit4.allX 45), ("mult_out", Bit4.allX 45),
        ("out0", Bit4.allX 45), ("m_out0", Bit4.allX 48),
        ("accsel_int", Bit4.allX 2), ("accsel_0", #[.x]), ("accsel_int0", Bit4.allX 2),
        ("accsel_1", #[.x]), ("accsel_int1", Bit4.allX 2),
        ("casisel_0", #[.x]), ("casisel_1", #[.x]),
        ("csel_0", #[.x]), ("csel_1", #[.x]),
        ("addsub0_0", #[.x]), ("addsub0_1", #[.x]),
        ("addsub1_0", #[.x]), ("addsub1_1", #[.x]),
        ("acc_load", Bit4.allX 48), ("d_casi", Bit4.allX 48), ("c_sig", Bit4.allX 48),
        ("alu_out", Bit4.allX 49), ("d_out", Bit4.allX 49)
      ]
      let e1 := evalCombAlways env0 rstMuxBody
      have he1 := checkDspSyncResetMux_sound rstMuxBody multAluProtectedVars hRstMux' env0 27 18 regA regB
        (by simp [env0, vEnvGet, vEnvGet?]) (by simp [env0, vEnvGet, vEnvGet?]) (by simp [env0, vEnvGet, vEnvGet?])
        hA hB ⟨Bit4.allX 27, by simp [env0, vEnvGet?], by simp [Bit4.allX]⟩
        ⟨Bit4.allX 18, by simp [env0, vEnvGet?], by simp [Bit4.allX]⟩
      have hprot : ∀ nm, multAluProtectedVars.contains nm = true → vEnvGet? e1 nm = vEnvGet? env0 nm := he1.2.2
      have hprotGet : ∀ nm, multAluProtectedVars.contains nm = true → vEnvGet e1 nm = vEnvGet env0 nm := by
        intro nm hnm; simp only [vEnvGet, hprot nm hnm]
      have ht1 : verilogIsTrue #[Bit4.one] = true := by simp [verilogIsTrue]
      have hf0 : verilogIsTrue #[Bit4.zero] = false := by simp [verilogIsTrue]
      have hFT : (strToNat "FALSE" == strToNat "TRUE") = false := by decide
      have hFF : (strToNat "FALSE" == strToNat "FALSE") = true := by decide
      -- e2..e6: ina, inb, preadd_en, psel_0, a_in
      have hClkNeByp : ("CLK0" == "BYPASS") = false := by decide
      have he2 : runAlwaysBySens m ["a_src", "or", "ina_reg"] e1 = vEnvSet e1 "ina" regA := by
        have h := runAlwaysBySens_dspBypassMux m ["a_src", "or", "ina_reg"] "AREG_CLK" "ina" "a_src" "ina_reg" false hIna'
          e1 "CLK0" (by rw [hprotGet "AREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?]) 27
          ⟨Bit4.allX 27, by rw [hprot "ina" (by decide)]; simp [env0, vEnvGet?], by simp [Bit4.allX]⟩
          (by simp only [hClkNeByp, Bool.false_eq_true, ↓reduceIte]; rw [he1.1]; exact hA) (Or.inr rfl)
        simp only [hClkNeByp, Bool.false_eq_true, ↓reduceIte] at h
        rw [he1.1] at h
        exact h
      let e2 := vEnvSet e1 "ina" regA
      have he3 : runAlwaysBySens m ["B", "or", "inb_reg"] e2 = vEnvSet e2 "inb" regB := by
        have hinbReg : vEnvGet e2 "inb_reg" = regB := by
          rw [vEnvGet_set_ne_str _ _ _ _ (by decide)]; exact he1.2.1
        have h := runAlwaysBySens_dspBypassMux m ["B", "or", "inb_reg"] "BREG_CLK" "inb" "B" "inb_reg" false hInb'
          e2 "CLK0" (by rw [vEnvGet_set_ne_str _ _ _ _ (by decide), hprotGet "BREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?]) 18
          ⟨Bit4.allX 18, by simp only [e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [hprot "inb" (by decide)]; simp [env0, vEnvGet?], by simp [Bit4.allX]⟩
          (by simp only [hClkNeByp, Bool.false_eq_true, ↓reduceIte, hinbReg]; exact hB) (Or.inr rfl)
        simp only [hClkNeByp, Bool.false_eq_true, ↓reduceIte, hinbReg] at h
        exact h
      let e3 := vEnvSet e2 "inb" regB
      have hevPre : ∃ k : Nat, evalVExpr e3 (.ite (.binOp .logEq (.var "DYN_P_SEL") (.strLit "TRUE")) (.var "PSEL") (.var "P_SEL")) = vResize k #[.zero] := by
        have h1 : vEnvGet e3 "DYN_P_SEL" = strToVVal "FALSE" := by
          rw [vEnvGet_set_ne_str _ _ _ _ (by decide), vEnvGet_set_ne_str _ _ _ _ (by decide),
              hprotGet "DYN_P_SEL" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
        have h2 : vEnvGet e3 "P_SEL" = #[.zero] := by
          rw [vEnvGet_set_ne_str _ _ _ _ (by decide), vEnvGet_set_ne_str _ _ _ _ (by decide),
              hprotGet "P_SEL" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
        refine ⟨max (vEnvGet e3 "PSEL").size 1, ?_⟩
        simp only [evalVExpr, h1, h2, vLogEq_str, hFT, Bit4.ofBool, vIte_zero_zero_val]
      rcases evalAssign_zero_shape e3 "preadd_en" _ hevPre with ⟨nPre, hPreEq⟩
      have he4 : runAssignByLhs m (.var "preadd_en") e3 = vEnvSet e3 "preadd_en" (vResize nPre #[.zero]) := by
        unfold runAssignByLhs; rw [hPreadd']; exact hPreEq
      let e4 := vEnvSet e3 "preadd_en" (vResize nPre #[.zero])
      have he5 : runAlwaysBySens m ["preadd_en", "or", "psel_reg"] e4 = vEnvSet e4 "psel_0" #[.zero] := by
        have := runAlwaysBySens_dspBypassMux_res m ["preadd_en", "or", "psel_reg"] "PSEL_IREG_CLK" "psel_0" "preadd_en" "psel_reg" true hPsel0'
          e4 "BYPASS" (by simp only [e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [← vEnvGet, hprotGet "PSEL_IREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?])
          1 ⟨#[.x], by simp only [e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [hprot "psel_0" (by decide)]; simp [env0, vEnvGet?], rfl⟩ (Or.inl rfl)
        simpa [e4, vEnvGet, vEnvSet, vEnvGet?, vResize_1_vResize_zero] using this
      let e5 := vEnvSet e4 "psel_0" #[.zero]
      have he6 : runAlwaysBySens m ["ina_ext", "or", "ind_ext", "or", "ina", "or", "psel_0", "or", "paddsub_0", "or", "ina_12_ext", "or", "ind_12_ext"] e5 =
          vEnvSet e5 "a_in" regA := by
        cases hfp : findAlwaysBySens? m ["ina_ext", "or", "ind_ext", "or", "ina", "or", "psel_0", "or", "paddsub_0", "or", "ina_12_ext", "or", "ind_12_ext"] with
        | none => rw [hfp] at hPreByp'; exact Bool.noConfusion hPreByp'
        | some pbody =>
          rw [hfp] at hPreByp'
          cases pbody with
          | seq l =>
            cases l with
            | cons s0 l1 =>
              cases l1 with
              | nil =>
                cases s0 with
                | ifElse c1 t1 e1' =>
                  cases t1 with
                  | seq tl =>
                    cases tl with
                    | cons ts0 tl1 =>
                      cases tl1 with
                      | nil =>
                        cases ts0 with
                        | ifElse c2 t2 eb2 =>
                          simp only [Bool.and_eq_true, beq_iff_eq] at hPreByp'
                          rcases hPreByp' with ⟨⟨rfl, rfl⟩, rfl⟩
                          unfold runAlwaysBySens; rw [hfp]
                          apply evalCombAlways_of_no_nb
                          rw [evalVStmt_seq1, evalVStmt_ifElse]
                          have hm12 : vEnvGet e5 "MULT12X12_EN" = strToVVal "FALSE" := by
                            simp only [e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
                            rw [← vEnvGet, hprotGet "MULT12X12_EN" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
                          have hc1 : evalVExpr e5 (.binOp .logEq (.var "MULT12X12_EN") (.strLit "FALSE")) = #[.one] := by
                            simp [evalVExpr, hm12, vLogEq_str, Bit4.ofBool]
                          rw [hc1, ht1]; simp only [↓reduceIte, evalVStmt_seq1, evalVStmt_ifElse]
                          have hc2 : evalVExpr e5 (.binOp .logEq (.var "psel_0") (.lit #[.one])) = #[.zero] := by
                            simp [evalVExpr, e5, vEnvGet, vEnvSet, vEnvGet?, vLogEq_bit]
                          rw [hc2, hf0]; simp only [Bool.false_eq_true, ↓reduceIte, evalVStmt_block, evalVExpr_var_eq]
                          have hina : vEnvGet e5 "ina" = regA := by simp [e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?]
                          have hcur : vEnvGet? e5 "a_in" = some (Bit4.allX 27) := by
                            simp only [e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
                            rw [hprot "a_in" (by decide)]; simp [env0, vEnvGet?]
                          rw [hina]; simp [writeVLhs, hcur, option_orElse_some, Bit4.allX, vResize_of_size hA]
                        | _ => simp at hPreByp'
                      | _ => simp at hPreByp'
                    | _ => simp at hPreByp'
                  | _ => simp at hPreByp'
                | _ => simp at hPreByp'
              | _ => simp at hPreByp'
            | _ => simp at hPreByp'
          | _ => simp at hPreByp'
      let e6 := vEnvSet e5 "a_in" regA
      -- e7..e11: a0, b0, mult_out, out0, m_out0
      let extA := vConcat [vConcat (List.replicate 18 #[regA.getD 26 .x]), vSlice regA 26 0]
      let extB := vConcat [vConcat (List.replicate 27 #[regB.getD 17 .x]), vSlice regB 17 0]
      have hseA : extA.size = 45 := (signExt_concat_value regA 27 45 (by decide) (by decide) hA).1
      have hseB : extB.size = 45 := (signExt_concat_value regB 18 45 (by decide) (by decide) hB).1
      have he7 : runAssignByLhs m (.partSel "a0" 44 0) e6 = vEnvSet e6 "a0" extA := by
        unfold runAssignByLhs; rw [hA0']; dsimp only; unfold evalAssign
        have hm12 : vEnvGet e6 "MULT12X12_EN" = strToVVal "FALSE" := by
          simp only [e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [← vEnvGet, hprotGet "MULT12X12_EN" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
        have hev : evalVExpr e6 (.ite (.binOp .logEq (.var "MULT12X12_EN") (.strLit "FALSE"))
            (mkSignExtExpr 18 "a_in" 26) (mkSignExtExpr 33 "a_12_in" 11)) = extA := by
          have hT : evalVExpr e6 (mkSignExtExpr 18 "a_in" 26) = extA :=
            evalVExpr_mkSignExtExpr e6 18 "a_in" 26 regA (by simp [e6, vEnvGet, vEnvSet, vEnvGet?]) (by decide)
          have hFsz : (evalVExpr e6 (mkSignExtExpr 33 "a_12_in" 11)).size = 45 :=
            evalVExpr_mkSignExtExpr_size e6 33 "a_12_in" 11 (by decide)
          simp only [evalVExpr, hm12, vLogEq_str, hFF, Bit4.ofBool]
          change vIte #[.one] (evalVExpr e6 (mkSignExtExpr 18 "a_in" 26)) (evalVExpr e6 (mkSignExtExpr 33 "a_12_in" 11)) = extA
          rw [hT]; exact vIte_one_eq extA _ (by omega)
        rw [hev]
        have hcur : vEnvGet? e6 "a0" = some (Bit4.allX 45) := by
          simp only [e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [hprot "a0" (by decide)]; simp [env0, vEnvGet?]
        have hws : vWriteSlice (Bit4.allX 45) extA 44 0 = extA := vWriteSlice_full (by simp [Bit4.allX]) hseA
        simp only [writeVLhs, hcur, option_orElse_some, Option.getD]
        exact congrArg (vEnvSet e6 "a0") hws
      let e7 := vEnvSet e6 "a0" extA
      have he8 : runAssignByLhs m (.partSel "b0" 44 0) e7 = vEnvSet e7 "b0" extB := by
        unfold runAssignByLhs; rw [hB0']; dsimp only; unfold evalAssign
        have hm12 : vEnvGet e7 "MULT12X12_EN" = strToVVal "FALSE" := by
          simp only [e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [← vEnvGet, hprotGet "MULT12X12_EN" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
        have hev : evalVExpr e7 (.ite (.binOp .logEq (.var "MULT12X12_EN") (.strLit "FALSE"))
            (mkSignExtExpr 27 "inb" 17) (mkSignExtExpr 33 "inb" 11)) = extB := by
          have hT : evalVExpr e7 (mkSignExtExpr 27 "inb" 17) = extB :=
            evalVExpr_mkSignExtExpr e7 27 "inb" 17 regB (by simp [e7, e6, e5, e4, e3, vEnvGet, vEnvSet, vEnvGet?]) (by decide)
          have hFsz : (evalVExpr e7 (mkSignExtExpr 33 "inb" 11)).size = 45 :=
            evalVExpr_mkSignExtExpr_size e7 33 "inb" 11 (by decide)
          simp only [evalVExpr, hm12, vLogEq_str, hFF, Bit4.ofBool]
          change vIte #[.one] (evalVExpr e7 (mkSignExtExpr 27 "inb" 17)) (evalVExpr e7 (mkSignExtExpr 33 "inb" 11)) = extB
          rw [hT]; exact vIte_one_eq extB _ (by omega)
        rw [hev]
        have hcur : vEnvGet? e7 "b0" = some (Bit4.allX 45) := by
          simp only [e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [hprot "b0" (by decide)]; simp [env0, vEnvGet?]
        have hws : vWriteSlice (Bit4.allX 45) extB 44 0 = extB := vWriteSlice_full (by simp [Bit4.allX]) hseB
        simp only [writeVLhs, hcur, option_orElse_some, Option.getD]
        exact congrArg (vEnvSet e7 "b0") hws
      let e8 := vEnvSet e7 "b0" extB
      let prod45 := signedMul4 27 18 45 regA regB
      have hprod45Eq : vMul 45 extA extB = prod45 :=
        vMul_signExt_eq_signedMul4 regA regB 27 18 45 (by decide) (by decide) (by decide) (by decide) hA hB
      have hprod45Sz : prod45.size = 45 := by
        rw [← hprod45Eq]; unfold vMul
        cases Bit4.bitsToOptionNat (vResize 45 extA) <;> try (cases Bit4.bitsToOptionNat (vResize 45 extB)) <;> simp [Bit4.allX, Bit4.natToBits]
      have he9 : runAssignByLhs m (.var "mult_out") e8 = vEnvSet e8 "mult_out" prod45 := by
        unfold runAssignByLhs; rw [hMul']; dsimp only; unfold evalAssign
        have hev : evalVExpr e8 (.binOp .mul (.var "a0") (.var "b0")) = prod45 := by
          simp only [evalVExpr, e8, e7, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte,
                     Option.getD, hseA, hseB, Nat.max_self, hprod45Eq]
        rw [hev]
        have hcur : vEnvGet? e8 "mult_out" = some (Bit4.allX 45) := by
          simp only [e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [hprot "mult_out" (by decide)]; simp [env0, vEnvGet?]
        simp [writeVLhs, hcur, option_orElse_some, Bit4.allX, vResize_of_size hprod45Sz]
      let e9 := vEnvSet e8 "mult_out" prod45
      have he10 : runAlwaysBySens m ["mult_out", "or", "out0_reg"] e9 = vEnvSet e9 "out0" prod45 := by
        simpa [e9, vEnvGet, vEnvSet, vEnvGet?] using
          runAlwaysBySens_dspBypassMux m ["mult_out", "or", "out0_reg"] "PREG_CLK" "out0" "mult_out" "out0_reg" false hPreg'
            e9 "BYPASS" (by simp only [e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [← vEnvGet, hprotGet "PREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?])
            45 ⟨Bit4.allX 45, by simp only [e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [hprot "out0" (by decide)]; simp [env0, vEnvGet?], by simp [Bit4.allX]⟩
            (by simp [e9, vEnvGet, vEnvSet, vEnvGet?, hprod45Sz]) (Or.inl rfl)
      let e10 := vEnvSet e9 "out0" prod45
      let prod48 := signedMul4 27 18 48 regA regB
      have hprod48Eq : vConcat [vConcat (List.replicate 3 #[prod45.getD 44 .x]), vSlice prod45 44 0] = prod48 :=
        signExt45_to_48_signedMul4 regA regB hA hB
      have hprod48Sz : prod48.size = 48 := by
        rw [← hprod48Eq]; exact (signExt_concat_value prod45 45 48 (by decide) (by decide) hprod45Sz).1
      have he11 : runAssignByLhs m (.var "m_out0") e10 = vEnvSet e10 "m_out0" prod48 := by
        unfold runAssignByLhs; rw [hMout0']; dsimp only; unfold evalAssign
        rw [evalVExpr_mkSignExtExpr e10 3 "out0" 44 prod45 (by simp [e10, vEnvGet, vEnvSet, vEnvGet?]) (by decide), hprod48Eq]
        have hcur : vEnvGet? e10 "m_out0" = some (Bit4.allX 48) := by
          simp only [e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [hprot "m_out0" (by decide)]; simp [env0, vEnvGet?]
        simp [writeVLhs, hcur, option_orElse_some, Bit4.allX, vResize_of_size hprod48Sz]
      let e11 := vEnvSet e10 "m_out0" prod48
      -- e12..e16: accsel_sig, casisel_sig, csel_sig, addsub0_sig, addsub1_sig (all 0!)
      have hev12 : ∃ k : Nat, evalVExpr e11 (.ite (.binOp .logEq (.var "DYN_ACC_SEL") (.strLit "FALSE")) (.var "ACC_SEL") (.var "ACCSEL")) = vResize k #[.zero] := by
        have h1 : vEnvGet e11 "DYN_ACC_SEL" = strToVVal "FALSE" := by
          simp only [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [← vEnvGet, hprotGet "DYN_ACC_SEL" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
        have h2 : vEnvGet e11 "ACC_SEL" = #[.zero] := by
          simp only [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [← vEnvGet, hprotGet "ACC_SEL" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
        refine ⟨max 1 (vEnvGet e11 "ACCSEL").size, ?_⟩
        simp only [evalVExpr, h1, h2, vLogEq_str, hFF, Bit4.ofBool, vIte_one_zero_val]
      rcases evalAssign_zero_shape e11 "accsel_sig" _ hev12 with ⟨n12, h12Eq⟩
      have he12 : runAssignByLhs m (.var "accsel_sig") e11 = vEnvSet e11 "accsel_sig" (vResize n12 #[.zero]) := by
        unfold runAssignByLhs; rw [hAccsel']; exact h12Eq
      let e12 := vEnvSet e11 "accsel_sig" (vResize n12 #[.zero])
      have hev13 : ∃ k : Nat, evalVExpr e12 (.ite (.binOp .logEq (.var "DYN_CASI_SEL") (.strLit "FALSE")) (.var "CASI_SEL") (.var "CASISEL")) = vResize k #[.zero] := by
        have h1 : vEnvGet e12 "DYN_CASI_SEL" = strToVVal "FALSE" := by
          simp only [e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [← vEnvGet, hprotGet "DYN_CASI_SEL" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
        have h2 : vEnvGet e12 "CASI_SEL" = #[.zero] := by
          simp only [e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [← vEnvGet, hprotGet "CASI_SEL" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
        refine ⟨max 1 (vEnvGet e12 "CASISEL").size, ?_⟩
        simp only [evalVExpr, h1, h2, vLogEq_str, hFF, Bit4.ofBool, vIte_one_zero_val]
      rcases evalAssign_zero_shape e12 "casisel_sig" _ hev13 with ⟨n13, h13Eq⟩
      have he13 : runAssignByLhs m (.var "casisel_sig") e12 = vEnvSet e12 "casisel_sig" (vResize n13 #[.zero]) := by
        unfold runAssignByLhs; rw [hCasisel']; exact h13Eq
      let e13 := vEnvSet e12 "casisel_sig" (vResize n13 #[.zero])
      have hev14 : ∃ k : Nat, evalVExpr e13 (.ite (.binOp .logEq (.var "DYN_C_SEL") (.strLit "FALSE")) (.var "C_SEL") (.var "CSEL")) = vResize k #[.zero] := by
        have h1 : vEnvGet e13 "DYN_C_SEL" = strToVVal "FALSE" := by
          simp only [e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [← vEnvGet, hprotGet "DYN_C_SEL" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
        have h2 : vEnvGet e13 "C_SEL" = #[.zero] := by
          simp only [e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [← vEnvGet, hprotGet "C_SEL" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
        refine ⟨max 1 (vEnvGet e13 "CSEL").size, ?_⟩
        simp only [evalVExpr, h1, h2, vLogEq_str, hFF, Bit4.ofBool, vIte_one_zero_val]
      rcases evalAssign_zero_shape e13 "csel_sig" _ hev14 with ⟨n14, h14Eq⟩
      have he14 : runAssignByLhs m (.var "csel_sig") e13 = vEnvSet e13 "csel_sig" (vResize n14 #[.zero]) := by
        unfold runAssignByLhs; rw [hCsel']; exact h14Eq
      let e14 := vEnvSet e13 "csel_sig" (vResize n14 #[.zero])
      have hev15 : ∃ k : Nat, evalVExpr e14 (.ite (.binOp .logEq (.var "DYN_ADD_SUB_0") (.strLit "FALSE")) (.var "ADD_SUB_0") (.bitSel (.var "ADDSUB") (.lit (Bit4.natToBits 32 0)))) = vResize k #[.zero] := by
        have h1 : vEnvGet e14 "DYN_ADD_SUB_0" = strToVVal "FALSE" := by
          simp only [e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [← vEnvGet, hprotGet "DYN_ADD_SUB_0" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
        have h2 : vEnvGet e14 "ADD_SUB_0" = #[.zero] := by
          simp only [e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [← vEnvGet, hprotGet "ADD_SUB_0" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
        refine ⟨max 1 (vDynBitSelect (vEnvGet e14 "ADDSUB") (Bit4.natToBits 32 0)).size, ?_⟩
        simp only [evalVExpr, h1, h2, vLogEq_str, hFF, Bit4.ofBool, vIte_one_zero_val]
      rcases evalAssign_zero_shape e14 "addsub0_sig" _ hev15 with ⟨n15, h15Eq⟩
      have he15 : runAssignByLhs m (.var "addsub0_sig") e14 = vEnvSet e14 "addsub0_sig" (vResize n15 #[.zero]) := by
        unfold runAssignByLhs; rw [hAdd0']; exact h15Eq
      let e15 := vEnvSet e14 "addsub0_sig" (vResize n15 #[.zero])
      have hev16 : ∃ k : Nat, evalVExpr e15 (.ite (.binOp .logEq (.var "DYN_ADD_SUB_1") (.strLit "FALSE")) (.var "ADD_SUB_1") (.bitSel (.var "ADDSUB") (.lit (Bit4.natToBits 32 1)))) = vResize k #[.zero] := by
        have h1 : vEnvGet e15 "DYN_ADD_SUB_1" = strToVVal "FALSE" := by
          simp only [e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [← vEnvGet, hprotGet "DYN_ADD_SUB_1" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
        have h2 : vEnvGet e15 "ADD_SUB_1" = #[.zero] := by
          simp only [e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [← vEnvGet, hprotGet "ADD_SUB_1" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
        refine ⟨max 1 (vDynBitSelect (vEnvGet e15 "ADDSUB") (Bit4.natToBits 32 1)).size, ?_⟩
        simp only [evalVExpr, h1, h2, vLogEq_str, hFF, Bit4.ofBool, vIte_one_zero_val]
      rcases evalAssign_zero_shape e15 "addsub1_sig" _ hev16 with ⟨n16, h16Eq⟩
      have he16 : runAssignByLhs m (.var "addsub1_sig") e15 = vEnvSet e15 "addsub1_sig" (vResize n16 #[.zero]) := by
        unfold runAssignByLhs; rw [hAdd1']; exact h16Eq
      let e16 := vEnvSet e15 "addsub1_sig" (vResize n16 #[.zero])
      -- e17..e19: accsel_int, accsel_0/accsel_int0, accsel_1/accsel_int1
      have he17 : runAlwaysBySens m ["accsel_sig"] e16 = vEnvSet e16 "accsel_int" #[.one, .zero] := by
        cases hf17 : findAlwaysBySens? m ["accsel_sig"] with
        | none => rw [hf17] at hAccInt'; exact Bool.noConfusion hAccInt'
        | some b17 =>
          rw [hf17] at hAccInt'
          cases b17 with
          | seq l =>
            cases l with
            | cons s0 l1 =>
              cases l1 with
              | nil =>
                cases s0 with
                | ifElse c tb ebr =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hAccInt'
                  rcases hAccInt' with ⟨rfl, rfl⟩
                  unfold runAlwaysBySens; rw [hf17]
                  apply evalCombAlways_of_no_nb
                  rw [evalVStmt_seq1, evalVStmt_ifElse]
                  have hsig : vEnvGet e16 "accsel_sig" = vResize n12 #[.zero] := by
                    simp [e16, e15, e14, e13, e12, vEnvGet, vEnvSet, vEnvGet?]
                  have hcond : evalVExpr e16 (.binOp .logEq (.var "accsel_sig") (.lit #[.zero])) = #[.one] := by
                    simp only [evalVExpr, hsig]; exact vLogEq_vResize_zero_zero n12
                  rw [hcond, ht1]; simp only [↓reduceIte, evalVStmt_seq1, evalVStmt_block, evalVExpr]
                  have hcur : vEnvGet? e16 "accsel_int" = some (Bit4.allX 2) := by
                    simp only [e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
                    rw [hprot "accsel_int" (by decide)]; simp [env0, vEnvGet?]
                  simp [writeVLhs, hcur, option_orElse_some, Bit4.allX, vResize_of_size (by rfl : (#[Bit4.one, Bit4.zero] : VVal).size = 2)]
                | _ => simp at hAccInt'
              | _ => simp at hAccInt'
            | _ => simp at hAccInt'
          | _ => simp at hAccInt'
      let e17 := vEnvSet e16 "accsel_int" #[.one, .zero]
      have he18 : runAlwaysBySens m ["accsel_sig", "or", "accsel0_reg", "or", "accsel_int", "or", "accsel_int0_reg"] e17 =
          vEnvSet (vEnvSet e17 "accsel_0" #[.zero]) "accsel_int0" #[.one, .zero] := by
        cases hf18 : findAlwaysBySens? m ["accsel_sig", "or", "accsel0_reg", "or", "accsel_int", "or", "accsel_int0_reg"] with
        | none => rw [hf18] at hAccInt0'; exact Bool.noConfusion hAccInt0'
        | some b18 =>
          rw [hf18] at hAccInt0'
          cases b18 with
          | seq l =>
            cases l with
            | cons s0 l1 =>
              cases l1 with
              | nil =>
                cases s0 with
                | ifElse c tb ebr =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hAccInt0'
                  rcases hAccInt0' with ⟨rfl, rfl⟩
                  unfold runAlwaysBySens; rw [hf18]; dsimp only; unfold evalCombAlways
                  rw [evalVStmt_seq1, evalVStmt_ifElse]
                  have hclk : vEnvGet e17 "ACCSEL_IREG_CLK" = strToVVal "BYPASS" := by
                    simp only [e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
                    rw [← vEnvGet, hprotGet "ACCSEL_IREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
                  have hcond : evalVExpr e17 (.binOp .logEq (.var "ACCSEL_IREG_CLK") (.strLit "BYPASS")) = #[.one] := by
                    simp [evalVExpr, hclk, vLogEq_str, Bit4.ofBool]
                  rw [hcond, ht1]; simp only [↓reduceIte, evalVStmt_seq2, evalVStmt_nonblock, evalVExpr_var_eq]
                  have hsig : vEnvGet e17 "accsel_sig" = vResize n12 #[.zero] := by
                    simp [e17, e16, e15, e14, e13, e12, vEnvGet, vEnvSet, vEnvGet?]
                  have hint : vEnvGet e17 "accsel_int" = #[.one, .zero] := by simp [e17, vEnvGet, vEnvSet, vEnvGet?]
                  have hcur0 : vEnvGet? e17 "accsel_0" = some #[.x] := by
                    simp only [e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
                    rw [hprot "accsel_0" (by decide)]; simp [env0, vEnvGet?]
                  have hcurI : vEnvGet? e17 "accsel_int0" = some (Bit4.allX 2) := by
                    simp only [e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
                    rw [hprot "accsel_int0" (by decide)]; simp [env0, vEnvGet?]
                  have hopt0 : ∀ {α : Type} (x : α), (none <|> some x) = some x := fun _ => rfl
                  rw [hsig, hint]
                  simp only [writeVLhs, vEnvGet?, hcur0, hopt0, Array.size_singleton, vResize_1_vResize_zero,
                             vEnvSet, String.reduceEq, beq_iff_eq, ↓reduceIte, hcurI, Bit4.allX,
                             Array.size_replicate, vResize_of_size (by rfl : (#[Bit4.one, Bit4.zero] : VVal).size = 2),
                             commitNB, List.cons_append, List.nil_append]
                | _ => simp at hAccInt0'
              | _ => simp at hAccInt0'
            | _ => simp at hAccInt0'
          | _ => simp at hAccInt0'
      let e18 := vEnvSet (vEnvSet e17 "accsel_0" #[.zero]) "accsel_int0" #[.one, .zero]
      have he19 : runAlwaysBySens m ["accsel_0", "or", "accsel1_reg", "or", "accsel_int0", "or", "accsel_int1_reg"] e18 =
          vEnvSet (vEnvSet e18 "accsel_1" #[.zero]) "accsel_int1" #[.one, .zero] := by
        cases hf19 : findAlwaysBySens? m ["accsel_0", "or", "accsel1_reg", "or", "accsel_int0", "or", "accsel_int1_reg"] with
        | none => rw [hf19] at hAccInt1'; exact Bool.noConfusion hAccInt1'
        | some b19 =>
          rw [hf19] at hAccInt1'
          cases b19 with
          | seq l =>
            cases l with
            | cons s0 l1 =>
              cases l1 with
              | nil =>
                cases s0 with
                | ifElse c tb ebr =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hAccInt1'
                  rcases hAccInt1' with ⟨rfl, rfl⟩
                  unfold runAlwaysBySens; rw [hf19]; dsimp only; unfold evalCombAlways
                  rw [evalVStmt_seq1, evalVStmt_ifElse]
                  have hclk : vEnvGet e18 "ACCSEL_PREG_CLK" = strToVVal "BYPASS" := by
                    simp only [e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
                    rw [← vEnvGet, hprotGet "ACCSEL_PREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
                  have hcond : evalVExpr e18 (.binOp .logEq (.var "ACCSEL_PREG_CLK") (.strLit "BYPASS")) = #[.one] := by
                    simp [evalVExpr, hclk, vLogEq_str, Bit4.ofBool]
                  rw [hcond, ht1]; simp only [↓reduceIte, evalVStmt_seq2, evalVStmt_nonblock, evalVExpr_var_eq]
                  have hs0 : vEnvGet e18 "accsel_0" = #[.zero] := by simp [e18, vEnvGet, vEnvSet, vEnvGet?]
                  have hi0 : vEnvGet e18 "accsel_int0" = #[.one, .zero] := by simp [e18, vEnvGet, vEnvSet, vEnvGet?]
                  have hcur1 : vEnvGet? e18 "accsel_1" = some #[.x] := by
                    simp only [e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
                    rw [hprot "accsel_1" (by decide)]; simp [env0, vEnvGet?]
                  have hcurI1 : vEnvGet? e18 "accsel_int1" = some (Bit4.allX 2) := by
                    simp only [e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
                    rw [hprot "accsel_int1" (by decide)]; simp [env0, vEnvGet?]
                  have hopt0 : ∀ {α : Type} (x : α), (none <|> some x) = some x := fun _ => rfl
                  rw [hs0, hi0]
                  simp only [writeVLhs, vEnvGet?, hcur1, hopt0, Array.size_singleton,
                             vResize_of_size (by rfl : (#[Bit4.zero] : VVal).size = 1),
                             vEnvSet, String.reduceEq, beq_iff_eq, ↓reduceIte, hcurI1, Bit4.allX,
                             Array.size_replicate, vResize_of_size (by rfl : (#[Bit4.one, Bit4.zero] : VVal).size = 2),
                             commitNB, List.cons_append, List.nil_append]
                | _ => simp at hAccInt1'
              | _ => simp at hAccInt1'
            | _ => simp at hAccInt1'
          | _ => simp at hAccInt1'
      let e19 := vEnvSet (vEnvSet e18 "accsel_1" #[.zero]) "accsel_int1" #[.one, .zero]
      -- e20..e27: casisel_0/1, csel_0/1, addsub0_0/1, addsub1_0/1 (all 8 bypass muxes -> #[.zero]!)
      have he20 : runAlwaysBySens m ["casisel_sig", "or", "casisel0_reg"] e19 = vEnvSet e19 "casisel_0" #[.zero] := by
        have := runAlwaysBySens_dspBypassMux_res m ["casisel_sig", "or", "casisel0_reg"] "CASISEL_IREG_CLK" "casisel_0" "casisel_sig" "casisel0_reg" true hCasi0'
          e19 "BYPASS" (by simp only [e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [← vEnvGet, hprotGet "CASISEL_IREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?])
          1 ⟨#[.x], by simp only [e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [hprot "casisel_0" (by decide)]; simp [env0, vEnvGet?], rfl⟩ (Or.inl rfl)
        simpa [e19, e18, e17, e16, e15, e14, e13, vEnvGet, vEnvSet, vEnvGet?, vResize_1_vResize_zero] using this
      let e20 := vEnvSet e19 "casisel_0" #[.zero]
      have he21 : runAlwaysBySens m ["casisel_0", "or", "casisel1_reg"] e20 = vEnvSet e20 "casisel_1" #[.zero] := by
        have := runAlwaysBySens_dspBypassMux m ["casisel_0", "or", "casisel1_reg"] "CASISEL_PREG_CLK" "casisel_1" "casisel_0" "casisel1_reg" true hCasi1'
          e20 "BYPASS" (by simp only [e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [← vEnvGet, hprotGet "CASISEL_PREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?])
          1 ⟨#[.x], by simp only [e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [hprot "casisel_1" (by decide)]; simp [env0, vEnvGet?], rfl⟩
          (by simp [e20, vEnvGet, vEnvSet, vEnvGet?]) (Or.inl rfl)
        simpa [e20, vEnvGet, vEnvSet, vEnvGet?] using this
      let e21 := vEnvSet e20 "casisel_1" #[.zero]
      have he22 : runAlwaysBySens m ["csel_sig", "or", "csel0_reg"] e21 = vEnvSet e21 "csel_0" #[.zero] := by
        have := runAlwaysBySens_dspBypassMux_res m ["csel_sig", "or", "csel0_reg"] "CSEL_IREG_CLK" "csel_0" "csel_sig" "csel0_reg" true hCs0'
          e21 "BYPASS" (by simp only [e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [← vEnvGet, hprotGet "CSEL_IREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?])
          1 ⟨#[.x], by simp only [e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [hprot "csel_0" (by decide)]; simp [env0, vEnvGet?], rfl⟩ (Or.inl rfl)
        simpa [e21, e20, e19, e18, e17, e16, e15, e14, vEnvGet, vEnvSet, vEnvGet?, vResize_1_vResize_zero] using this
      let e22 := vEnvSet e21 "csel_0" #[.zero]
      have he23 : runAlwaysBySens m ["csel_0", "or", "csel1_reg"] e22 = vEnvSet e22 "csel_1" #[.zero] := by
        have := runAlwaysBySens_dspBypassMux m ["csel_0", "or", "csel1_reg"] "CSEL_PREG_CLK" "csel_1" "csel_0" "csel1_reg" true hCs1'
          e22 "BYPASS" (by simp only [e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [← vEnvGet, hprotGet "CSEL_PREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?])
          1 ⟨#[.x], by simp only [e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [hprot "csel_1" (by decide)]; simp [env0, vEnvGet?], rfl⟩
          (by simp [e22, vEnvGet, vEnvSet, vEnvGet?]) (Or.inl rfl)
        simpa [e22, vEnvGet, vEnvSet, vEnvGet?] using this
      let e23 := vEnvSet e22 "csel_1" #[.zero]
      have he24 : runAlwaysBySens m ["addsub0_sig", "or", "addsub0_reg0"] e23 = vEnvSet e23 "addsub0_0" #[.zero] := by
        have := runAlwaysBySens_dspBypassMux_res m ["addsub0_sig", "or", "addsub0_reg0"] "ADDSUB0_IREG_CLK" "addsub0_0" "addsub0_sig" "addsub0_reg0" true hAs00'
          e23 "BYPASS" (by simp only [e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [← vEnvGet, hprotGet "ADDSUB0_IREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?])
          1 ⟨#[.x], by simp only [e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [hprot "addsub0_0" (by decide)]; simp [env0, vEnvGet?], rfl⟩ (Or.inl rfl)
        simpa [e23, e22, e21, e20, e19, e18, e17, e16, e15, vEnvGet, vEnvSet, vEnvGet?, vResize_1_vResize_zero] using this
      let e24 := vEnvSet e23 "addsub0_0" #[.zero]
      have he25 : runAlwaysBySens m ["addsub0_0", "or", "addsub0_reg1"] e24 = vEnvSet e24 "addsub0_1" #[.zero] := by
        have := runAlwaysBySens_dspBypassMux m ["addsub0_0", "or", "addsub0_reg1"] "ADDSUB0_PREG_CLK" "addsub0_1" "addsub0_0" "addsub0_reg1" true hAs01'
          e24 "BYPASS" (by simp only [e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [← vEnvGet, hprotGet "ADDSUB0_PREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?])
          1 ⟨#[.x], by simp only [e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [hprot "addsub0_1" (by decide)]; simp [env0, vEnvGet?], rfl⟩
          (by simp [e24, vEnvGet, vEnvSet, vEnvGet?]) (Or.inl rfl)
        simpa [e24, vEnvGet, vEnvSet, vEnvGet?] using this
      let e25 := vEnvSet e24 "addsub0_1" #[.zero]
      have he26 : runAlwaysBySens m ["addsub1_sig", "or", "addsub1_reg0"] e25 = vEnvSet e25 "addsub1_0" #[.zero] := by
        have := runAlwaysBySens_dspBypassMux_res m ["addsub1_sig", "or", "addsub1_reg0"] "ADDSUB1_IREG_CLK" "addsub1_0" "addsub1_sig" "addsub1_reg0" true hAs10'
          e25 "BYPASS" (by simp only [e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [← vEnvGet, hprotGet "ADDSUB1_IREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?])
          1 ⟨#[.x], by simp only [e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [hprot "addsub1_0" (by decide)]; simp [env0, vEnvGet?], rfl⟩ (Or.inl rfl)
        simpa [e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, vEnvGet, vEnvSet, vEnvGet?, vResize_1_vResize_zero] using this
      let e26 := vEnvSet e25 "addsub1_0" #[.zero]
      have he27 : runAlwaysBySens m ["addsub1_0", "or", "addsub1_reg1"] e26 = vEnvSet e26 "addsub1_1" #[.zero] := by
        have := runAlwaysBySens_dspBypassMux m ["addsub1_0", "or", "addsub1_reg1"] "ADDSUB1_PREG_CLK" "addsub1_1" "addsub1_0" "addsub1_reg1" true hAs11'
          e26 "BYPASS" (by simp only [e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [← vEnvGet, hprotGet "ADDSUB1_PREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?])
          1 ⟨#[.x], by simp only [e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [hprot "addsub1_1" (by decide)]; simp [env0, vEnvGet?], rfl⟩
          (by simp [e26, vEnvGet, vEnvSet, vEnvGet?]) (Or.inl rfl)
        simpa [e26, vEnvGet, vEnvSet, vEnvGet?] using this
      let e27 := vEnvSet e26 "addsub1_1" #[.zero]
      -- e28..e30: acc_load = 48'd0, d_casi = 48'd0, c_sig = 48'd0
      have hsz48 : (Bit4.natToBits 48 0).size = 48 := by simp [Bit4.natToBits]
      have he28 : runAssignByLhs m (.var "acc_load") e27 = vEnvSet e27 "acc_load" (Bit4.natToBits 48 0) := by
        unfold runAssignByLhs; rw [hAccLoad']; dsimp only; unfold evalAssign
        have hai1 : vEnvGet e27 "accsel_int1" = #[.one, .zero] := by
          simp [e27, e26, e25, e24, e23, e22, e21, e20, e19, vEnvGet, vEnvSet, vEnvGet?]
        have hpl : vEnvGet e27 "PRE_LOAD" = Bit4.natToBits 48 0 := by
          simp only [e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [← vEnvGet, hprotGet "PRE_LOAD" (by decide)]; simp [env0, vEnvGet, vEnvGet?]
        have h12 : vLogEq #[Bit4.one, Bit4.zero] (Bit4.natToBits 2 2) = #[.zero] := by
          have hs1 : (#[Bit4.one, Bit4.zero] : VVal).size = 2 := rfl
          have hs2 : (Bit4.natToBits 2 2).size = 2 := by simp [Bit4.natToBits]
          have hb1 : Bit4.bitsToOptionNat #[Bit4.one, Bit4.zero] = some 1 := by
            have : (#[Bit4.one, Bit4.zero] : VVal) = Bit4.natToBits 2 1 := by decide
            rw [this]; exact bitsToOptionNat_natToBits 2 1 (by decide)
          simp [vLogEq, hs1, hs2, vResize_of_size hs1, vResize_of_size hs2, hb1, bitsToOptionNat_natToBits 2 2 (by decide), Bit4.ofBool]
        have h13 : vLogEq #[Bit4.one, Bit4.zero] (Bit4.natToBits 2 3) = #[.zero] := by
          have hs1 : (#[Bit4.one, Bit4.zero] : VVal).size = 2 := rfl
          have hs3 : (Bit4.natToBits 2 3).size = 2 := by simp [Bit4.natToBits]
          have hb1 : Bit4.bitsToOptionNat #[Bit4.one, Bit4.zero] = some 1 := by
            have : (#[Bit4.one, Bit4.zero] : VVal) = Bit4.natToBits 2 1 := by decide
            rw [this]; exact bitsToOptionNat_natToBits 2 1 (by decide)
          simp [vLogEq, hs1, hs3, vResize_of_size hs1, vResize_of_size hs3, hb1, bitsToOptionNat_natToBits 2 3 (by decide), Bit4.ofBool]
        have h11 : vLogEq #[Bit4.one, Bit4.zero] (Bit4.natToBits 2 1) = #[.one] := by
          have hs1 : (#[Bit4.one, Bit4.zero] : VVal).size = 2 := rfl
          have hs1' : (Bit4.natToBits 2 1).size = 2 := by simp [Bit4.natToBits]
          have hb1 : Bit4.bitsToOptionNat #[Bit4.one, Bit4.zero] = some 1 := by
            have : (#[Bit4.one, Bit4.zero] : VVal) = Bit4.natToBits 2 1 := by decide
            rw [this]; exact bitsToOptionNat_natToBits 2 1 (by decide)
          simp [vLogEq, hs1, hs1', vResize_of_size hs1, vResize_of_size hs1', hb1, bitsToOptionNat_natToBits 2 1 (by decide), Bit4.ofBool]
        have hor0 : vLogOr #[Bit4.zero] #[Bit4.zero] = #[Bit4.zero] := by simp [vLogOr, Bit4.or]
        have hcur : vEnvGet? e27 "acc_load" = some (Bit4.allX 48) := by
          simp only [e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [hprot "acc_load" (by decide)]; simp [env0, vEnvGet?]
        have hinner : vIte #[.one] (Bit4.natToBits 48 0) (Bit4.natToBits 48 0) = Bit4.natToBits 48 0 :=
          vIte_one_eq _ _ (Nat.le_refl _)
        simp only [writeVLhs, hcur, option_orElse_some, Bit4.allX, Array.size_replicate,
                   evalVExpr, hai1, hpl, h12, h13, h11, hor0, hinner, vResize_48_vIte_zero_nat0]
      let e28 := vEnvSet e27 "acc_load" (Bit4.natToBits 48 0)
      have he29 : runAssignByLhs m (.var "d_casi") e28 = vEnvSet e28 "d_casi" (Bit4.natToBits 48 0) := by
        unfold runAssignByLhs; rw [hDcasi']; dsimp only; unfold evalAssign
        have hc1 : vEnvGet e28 "casisel_1" = #[.zero] := by
          simp [e28, e27, e26, e25, e24, e23, e22, e21, vEnvGet, vEnvSet, vEnvGet?]
        have hcur : vEnvGet? e28 "d_casi" = some (Bit4.allX 48) := by
          simp only [e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [hprot "d_casi" (by decide)]; simp [env0, vEnvGet?]
        simp only [writeVLhs, hcur, option_orElse_some, Bit4.allX, Array.size_replicate,
                   evalVExpr, hc1, vLogEq_bit, vResize_48_vIte_zero_nat0]
      let e29 := vEnvSet e28 "d_casi" (Bit4.natToBits 48 0)
      have he30 : runAssignByLhs m (.var "c_sig") e29 = vEnvSet e29 "c_sig" (Bit4.natToBits 48 0) := by
        unfold runAssignByLhs; rw [hCsig']; dsimp only; unfold evalAssign
        have hc1 : vEnvGet e29 "csel_1" = #[.zero] := by
          simp [e29, e28, e27, e26, e25, e24, e23, vEnvGet, vEnvSet, vEnvGet?]
        have hcur : vEnvGet? e29 "c_sig" = some (Bit4.allX 48) := by
          simp only [e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
          rw [hprot "c_sig" (by decide)]; simp [env0, vEnvGet?]
        simp only [writeVLhs, hcur, option_orElse_some, Bit4.allX, Array.size_replicate,
                   evalVExpr, hc1, vLogEq_bit, vResize_48_vIte_zero_nat0]
      let e30 := vEnvSet e29 "c_sig" (Bit4.natToBits 48 0)
      -- e31: ALU `00` branch: alu_out = acc_load + m_out0 + c_sig + d_casi = vResize 49 prod48
      have he31 : runAlwaysBySens m ["acc_load", "or", "m_out0", "or", "d_casi", "or", "c_sig", "or", "addsub0_1", "or", "addsub1_1"] e30 =
          vEnvSet e30 "alu_out" (vResize 49 prod48) := by
        cases hfa : findAlwaysBySens? m ["acc_load", "or", "m_out0", "or", "d_casi", "or", "c_sig", "or", "addsub0_1", "or", "addsub1_1"] with
        | none => rw [hfa] at hAlu00'; exact Bool.noConfusion hAlu00'
        | some abody =>
          rw [hfa] at hAlu00'
          cases abody with
          | seq l =>
            cases l with
            | cons s0 l1 =>
              cases l1 with
              | nil =>
                cases s0 with
                | ifElse c tb ebr =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hAlu00'
                  rcases hAlu00' with ⟨rfl, rfl⟩
                  unfold runAlwaysBySens; rw [hfa]
                  apply evalCombAlways_of_no_nb
                  rw [evalVStmt_seq1, evalVStmt_ifElse]
                  have has0 : vEnvGet e30 "addsub0_1" = #[.zero] := by
                    simp [e30, e29, e28, e27, e26, e25, vEnvGet, vEnvSet, vEnvGet?]
                  have has1 : vEnvGet e30 "addsub1_1" = #[.zero] := by
                    simp [e30, e29, e28, e27, vEnvGet, vEnvSet, vEnvGet?]
                  have hcond : evalVExpr e30 (.binOp .logAnd (.binOp .logEq (.var "addsub0_1") (.lit #[.zero]))
                      (.binOp .logEq (.var "addsub1_1") (.lit #[.zero]))) = #[.one] := by
                    simp [evalVExpr, has0, has1, vLogEq_bit, vLogAnd, Bit4.and]
                  rw [hcond, ht1]; simp only [↓reduceIte, evalVStmt_seq1, evalVStmt_block]
                  have hal : vEnvGet e30 "acc_load" = Bit4.natToBits 48 0 := by simp [e30, e29, e28, vEnvGet, vEnvSet, vEnvGet?]
                  have hdc : vEnvGet e30 "d_casi" = Bit4.natToBits 48 0 := by simp [e30, e29, vEnvGet, vEnvSet, vEnvGet?]
                  have hcs : vEnvGet e30 "c_sig" = Bit4.natToBits 48 0 := by simp [e30, vEnvGet, vEnvSet, vEnvGet?]
                  have hmo : vEnvGet e30 "m_out0" = prod48 := by
                    simp [e30, e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, vEnvGet, vEnvSet, vEnvGet?]
                  have haddSz : ∀ x y, (vAdd 48 x y).size = 48 := by
                    intro x y; unfold vAdd; cases Bit4.bitsToOptionNat (vResize 48 x) <;> try (cases Bit4.bitsToOptionNat (vResize 48 y)) <;> simp [Bit4.allX, Bit4.natToBits]
                  have hsum : evalVExpr e30 (.binOp .add (.binOp .add (.binOp .add (.var "acc_load") (.var "m_out0")) (.var "c_sig")) (.var "d_casi")) = prod48 := by
                    simp only [evalVExpr, hal, hmo, hcs, hdc, hsz48, hprod48Sz, Nat.max_self, haddSz]
                    exact vAdd48_zero_three prod48 hprod48Sz (signedMul4_bin_or_allX 27 18 48 regA regB)
                  rw [hsum]
                  have hcur : vEnvGet? e30 "alu_out" = some (Bit4.allX 49) := by
                    simp only [e30, e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]
                    rw [hprot "alu_out" (by decide)]; simp [env0, vEnvGet?]
                  simp [writeVLhs, hcur, option_orElse_some, Bit4.allX]
                | _ => simp at hAlu00'
              | _ => simp at hAlu00'
            | _ => simp at hAlu00'
          | _ => simp at hAlu00'
      let e31 := vEnvSet e30 "alu_out" (vResize 49 prod48)
      have he32 : runAlwaysBySens m ["alu_out", "or", "out_reg"] e31 = vEnvSet e31 "d_out" (vResize 49 prod48) := by
        simpa [e31, vEnvGet, vEnvSet, vEnvGet?] using
          runAlwaysBySens_dspBypassMux m ["alu_out", "or", "out_reg"] "OREG_CLK" "d_out" "alu_out" "out_reg" false hOreg'
            e31 "BYPASS" (by simp only [e31, e30, e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvGet, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [← vEnvGet, hprotGet "OREG_CLK" (by decide)]; simp [env0, vEnvGet, vEnvGet?])
            49 ⟨Bit4.allX 49, by simp only [e31, e30, e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, vEnvSet, vEnvGet?, String.reduceEq, beq_iff_eq, ↓reduceIte]; rw [hprot "d_out" (by decide)]; simp [env0, vEnvGet?], by simp [Bit4.allX]⟩
            (by simp [e31, vEnvGet, vEnvSet, vEnvGet?, vResize]) (Or.inl rfl)
      change (match findAssign? m (.var "DOUT") with | some e => evalVExpr _ e | none => Bit4.allX 48) = prod48
      rw [he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12, he13, he14, he15, he16, he17, he18, he19,
          he20, he21, he22, he23, he24, he25, he26, he27, he28, he29, he30, he31, he32, hDo']
      simp only [evalVExpr, vEnvGet, vEnvSet, vEnvGet?, beq_self_eq_true, ↓reduceIte, Option.getD]
      exact vSlice_vResize_prefix (by omega) (by decide)
    · -- Part 2: Input register update `(ina_reg_sync, inb_reg_sync)`
      intro st hstA hstB ce rst a b ha hb
      unfold evalMultAluRegFromMod
      have hAsrcEq := beq_iff_eq.mp hAsrcMux'
      let env0 : VEnv := [
        ("AREG_CLK", strToVVal "CLK0"), ("AREG_CE", strToVVal "CE0"), ("AREG_RESET", strToVVal "RESET0"),
        ("BREG_CLK", strToVVal "CLK0"), ("BREG_CE", strToVVal "CE0"), ("BREG_RESET", strToVVal "RESET0"),
        ("DYN_A_SEL", strToVVal "FALSE"), ("A_SEL", #[.zero]),
        ("CE", #[ce, .zero]), ("RESET", #[rst, .zero]), ("grstn", #[.one]),
        ("A", a), ("B", b), ("a_src", Bit4.allX 27),
        ("A_CE", #[.x]), ("A_RESET", #[.x]), ("B_CE", #[.x]), ("B_RESET", #[.x]),
        ("ina_reg_sync", st.regA), ("inb_reg_sync", st.regB)
      ]
      have hFT : (strToNat "FALSE" == strToNat "TRUE") = false := by decide
      have ht1 : verilogIsTrue #[Bit4.one] = true := by simp [verilogIsTrue]
      have heAsel : runAssignByLhs m (.var "a_sel_sig") env0 = vEnvSet env0 "a_sel_sig" #[.zero] := by
        unfold runAssignByLhs; rw [hAsel']; dsimp only; unfold evalAssign
        have hev : evalVExpr env0 (.ite (.binOp .logEq (.var "DYN_A_SEL") (.strLit "TRUE")) (.var "ASEL") (.var "A_SEL")) = #[.zero] := by
          have hI : vIte #[.zero] #[.x] #[.zero] = #[.zero] := vIte_zero_eq #[.x] #[.zero] (by decide)
          simp [evalVExpr, env0, vEnvGet, vEnvGet?, vLogEq_str, hFT, Bit4.ofBool, hI]
        rw [hev]
        simp [writeVLhs, env0, vEnvGet?]
      let eAsel := vEnvSet env0 "a_sel_sig" #[.zero]
      have heAsrc : runAlwaysBySens m ["A", "or", "SIA", "or", "a_sel_sig"] eAsel = vEnvSet eAsel "a_src" a := by
        unfold runAlwaysBySens; rw [hAsrcEq]; dsimp only
        apply evalCombAlways_of_no_nb
        rw [evalVStmt_seq1, evalVStmt_ifElse]
        have hcond : evalVExpr eAsel (.binOp .logEq (.var "a_sel_sig") (.lit #[.zero])) = #[.one] := by
          simp [evalVExpr, eAsel, vEnvGet, vEnvSet, vEnvGet?, vLogEq_bit]
        rw [hcond, ht1]; simp only [↓reduceIte, evalVStmt_seq1, evalVStmt_block, evalVExpr_var_eq]
        have hA' : vEnvGet eAsel "A" = a := by simp [eAsel, env0, vEnvGet, vEnvSet, vEnvGet?]
        have hcur : vEnvGet? eAsel "a_src" = some (Bit4.allX 27) := by simp [eAsel, env0, vEnvSet, vEnvGet?]
        rw [hA']; simp [writeVLhs, hcur, option_orElse_some, Bit4.allX, vResize_of_size ha]
      let eAsrc := vEnvSet eAsel "a_src" a
      let pinTargets := ["A_CE", "A_RESET", "B_CE", "B_RESET",
                         "AREG_CE", "AREG_RESET", "BREG_CE", "BREG_RESET",
                         "CE", "RESET", "grstn", "A", "a_src", "B", "ina_reg_sync", "inb_reg_sync"]
      rw [halw]
      have hfold := evalDspPinMuxFold_sound ((sRst, rstMuxBody) :: rest0) pinTargets true
        (by decide) hPinAll' eAsrc ce rst a b st.regA st.regB
        ⟨by simp [eAsrc, eAsel, env0, vEnvGet, vEnvSet, vEnvGet?],
         by simp [eAsrc, eAsel, env0, vEnvGet, vEnvSet, vEnvGet?],
         by simp [eAsrc, eAsel, env0, vEnvGet, vEnvSet, vEnvGet?],
         by simp [eAsrc, eAsel, env0, vEnvGet, vEnvSet, vEnvGet?],
         by simp [eAsrc, eAsel, env0, vEnvGet, vEnvSet, vEnvGet?],
         by simp [eAsrc, eAsel, env0, vEnvGet, vEnvSet, vEnvGet?],
         by simp [eAsrc, eAsel, env0, vEnvGet, vEnvSet, vEnvGet?],
         by simp [eAsrc, eAsel, env0, vEnvGet, vEnvSet, vEnvGet?],
         by simp [eAsrc, eAsel, env0, vEnvGet, vEnvSet, vEnvGet?],
         fun _ => by simp [eAsrc, vEnvGet, vEnvSet, vEnvGet?],
         by simp [eAsrc, eAsel, env0, vEnvGet, vEnvSet, vEnvGet?],
         by simp [eAsrc, eAsel, env0, vEnvGet, vEnvSet, vEnvGet?],
         ⟨#[.x], by simp [eAsrc, eAsel, env0, vEnvSet, vEnvGet?], rfl⟩,
         ⟨#[.x], by simp [eAsrc, eAsel, env0, vEnvSet, vEnvGet?], rfl⟩,
         ⟨#[.x], by simp [eAsrc, eAsel, env0, vEnvSet, vEnvGet?], rfl⟩,
         ⟨#[.x], by simp [eAsrc, eAsel, env0, vEnvSet, vEnvGet?], rfl⟩⟩
      let envMux := ((sRst, rstMuxBody) :: rest0).foldl (fun e (sens, body) =>
        if sens == ["CE"] || sens == ["RESET"] then evalCombAlways e body else e) eAsrc
      have hG := hfold.1; have hBe := hfold.2.2.1; have hAsrcE := hfold.2.2.2.1 rfl
      have hRAe := hfold.2.2.2.2.1; have hRBe := hfold.2.2.2.2.2.1
      have hACe := hfold.2.2.2.2.2.2.1 (Or.inl hAce')
      have hARe := hfold.2.2.2.2.2.2.2.1 (Or.inl hArst')
      have hBCe := hfold.2.2.2.2.2.2.2.2.1 (Or.inl hBce')
      have hBRe := hfold.2.2.2.2.2.2.2.2.2 (Or.inl hBrst')
      have hgetA : vEnvGet? envMux "ina_reg_sync" = some st.regA := by
        cases h' : vEnvGet? envMux "ina_reg_sync" with
        | none => have : vEnvGet envMux "ina_reg_sync" = #[.x] := by simp [vEnvGet, h']
                  rw [this] at hRAe; have := congrArg Array.size hRAe; simp at this; omega
        | some v =>
          rw [vEnvGet, h'] at hRAe
          exact congrArg some hRAe
      have hgetB : vEnvGet? envMux "inb_reg_sync" = some st.regB := by
        cases h' : vEnvGet? envMux "inb_reg_sync" with
        | none => have : vEnvGet envMux "inb_reg_sync" = #[.x] := by simp [vEnvGet, h']
                  rw [this] at hRBe; have := congrArg Array.size hRBe; simp at this; omega
        | some v =>
          rw [vEnvGet, h'] at hRBe
          exact congrArg some hRBe
      cases hfA : findAlwaysBySens? m ["posedge", "A_CLK", "or", "negedge", "grstn"] with
      | none => simp [hfA] at hRegA'
      | some bodyA =>
        simp only [hfA] at hRegA'
        cases hfB : findAlwaysBySens? m ["posedge", "B_CLK", "or", "negedge", "grstn"] with
        | none => simp [hfB] at hRegB'
        | some bodyB =>
          simp only [hfB] at hRegB'
          have hstepA := evalDspSyncReg_sound "A_RESET" "A_CE" "ina_reg_sync" "a_src" bodyA hRegA'
            envMux [] 27 rst ce st.regA a (by decide) hstA ha hG hARe hACe hRAe hAsrcE hgetA rfl
          have hstepB := evalDspSyncReg_sound "B_RESET" "B_CE" "inb_reg_sync" "B" bodyB hRegB'
            envMux (evalVStmt envMux [] bodyA).2 18 rst ce st.regB b (by decide) hstB hb hG hBRe hBCe hRBe hBe hgetB
            (hstepA.2 "inb_reg_sync" (by decide))
          dsimp only
          rw [heAsel, heAsrc]
          have hAres : vEnvGet (commitNB envMux (evalVStmt envMux (evalVStmt envMux [] bodyA).2 bodyB).2) "ina_reg_sync" =
              (dspNextGowin 27 18 st ce rst a b).regA := by
            simp only [vEnvGet, commitNB, vEnvGet?_append]
            rw [hstepB.2 "ina_reg_sync" (by decide), hstepA.1]
            cases rst <;> cases ce <;> rfl
          have hBres : vEnvGet (commitNB envMux (evalVStmt envMux (evalVStmt envMux [] bodyA).2 bodyB).2) "inb_reg_sync" =
              (dspNextGowin 27 18 st ce rst a b).regB := by
            simp only [vEnvGet, commitNB, vEnvGet?_append]
            rw [hstepB.1]
            cases rst <;> cases ce <;> rfl
          rw [hAres, hBres]

/-! ## 6. Master Pure-Kernel Soundness Theorem (`checkVerilogPrimLib_sound`) -/

/-- **Master Pure-Kernel Soundness Theorem**:
    If `checkVerilogPrimLib lib = .ok ()`, then the **source-derived** behavioral Verilog
    primitive semantics `lib.toPrimSemantics` (which directly executes the parsed ASTs of all
    25 Gowin GW5A primitives via the total IEEE-1364 interpreter `VerilogSem`) satisfies
    `PrimLibSound lib.toPrimSemantics`.

    Zero `native_decide`, zero custom axioms, zero substring token checks. -/
theorem checkVerilogPrimLib_sound (lib : VerilogPrimLib)
    (h : checkVerilogPrimLib lib = .ok ()) :
    PrimLibSound lib.toPrimSemantics := by
  unfold checkVerilogPrimLib at h
  rcases bind_ok_unit h with ⟨hSimple, h⟩
  rcases bind_ok_unit h with ⟨hMuxLut, h⟩
  rcases bind_ok_unit h with ⟨hAlu, h⟩
  rcases bind_ok_unit h with ⟨hDff, h⟩
  rcases bind_ok_unit h with ⟨hRam16, h⟩
  rcases bind_ok_unit h with ⟨hProm, h⟩
  rcases bind_ok_unit h with ⟨hSdpb, h⟩
  rcases bind_ok_unit h with ⟨hSdpx9b, h⟩
  rcases bind_ok_unit h with ⟨hMult12, h⟩
  rcases bind_ok_unit h with ⟨hMult27, hMultAlu⟩
  have sSimple := checkSimpleCombLib_sound lib hSimple
  have sMuxLut := checkMuxAndLutLib_sound lib hMuxLut
  have sAlu    := checkAluMod_sound lib.aluMod hAlu
  have sDff    := checkDffLib_sound lib hDff
  have sRam16  := checkRam16Mod_sound lib.ram16Mod hRam16
  have sProm   := checkPromMod_sound lib.promMod hProm
  have sSdpb   := checkSdpbMod_sound lib.sdpbMod hSdpb
  have sSdpx9b := checkSdpx9bMod_sound lib.sdpx9bMod hSdpx9b
  have sMult12 := checkMult12Mod_sound lib.mult12Mod hMult12
  have sMult27 := checkMult27Mod_sound lib.mult27Mod hMult27
  have sMultAlu := checkMultAluMod_sound lib.multAluMod hMultAlu
  refine {
    vcc_le := by rw [sSimple.1]; exact Bit4.le_refl _
    gnd_le := by rw [sSimple.2.1]; exact Bit4.le_refl _
    ibuf_bin := sSimple.2.2.1
    obuf_bin := sSimple.2.2.2.1
    inv_le := fun a => by rw [sSimple.2.2.2.2]; exact Bit4.le_refl _
    lut2_le := fun init a b => by rw [sMuxLut.2.1]; exact Bit4.le_refl _
    lut3_le := fun init a b c => by rw [sMuxLut.2.2.1]; exact Bit4.le_refl _
    lut4_le := fun init a b c d => by rw [sMuxLut.2.2.2]; exact Bit4.le_refl _
    mux2_le := fun a b s => by rw [sMuxLut.1]; exact Bit4.le_refl _
    alu_le := fun mode hm a b d ci => by
      dsimp [VerilogPrimLib.toPrimSemantics]; rw [sAlu mode hm a b d ci]; exact evalAlu_le_gowin mode a b d ci
    mult12_le := fun a b ha hb => by
      dsimp [VerilogPrimLib.toPrimSemantics]; rw [sMult12 a b ha hb]; exact arrayLe_refl _
    mult27_le := fun a b ha hb => by
      dsimp [VerilogPrimLib.toPrimSemantics]; rw [sMult27.1 a b ha hb]; exact arrayLe_refl _
    multAlu_le := fun a b ha hb => by
      dsimp [VerilogPrimLib.toPrimSemantics]; rw [sMultAlu.1 a b ha hb]; exact arrayLe_refl _
    dffSync_le := fun rv q d ce rst => by rw [sDff.1]; exact dffSyncNext_le_gowin rv q d ce rst
    dffAsyncPh_le := fun av q ctrl => by rw [sDff.2.1]; exact dffRstOverride_le_gowin av q ctrl
    dffAsyncRs_le := fun av q d ce ctrl => by rw [sDff.2.2]; exact dffSyncNext_le_gowin av q d ce ctrl
    ram16Rd_le := fun mem rad hmem hrad => by
      dsimp [VerilogPrimLib.toPrimSemantics]; rw [sRam16.1 mem rad hmem hrad]; exact arrayLe_refl _
    ram16Wr_sz := fun mem hmem wre wad di hwad hdi => by
      dsimp [VerilogPrimLib.toPrimSemantics]; rw [sRam16.2 mem wre wad di hmem hwad hdi]
      exact ram16Write_size_gowin mem hmem wre wad di
    ram16Wr_le := fun mem hmem wre wad di hwad hdi => by
      dsimp [VerilogPrimLib.toPrimSemantics]; rw [sRam16.2 mem wre wad di hmem hwad hdi]
      exact ram16Write_le_gowin mem hmem wre wad di
    prom_sz := fun rows bw bp hbp hbw ce rst ad had => by
      dsimp [VerilogPrimLib.toPrimSemantics]; rw [sProm rows bw bp hbp hbw ce rst ad had]
      exact promNext_size_gowin rows bw bp hbp ce rst ad
    prom_le := fun rows bw bp hbp hbw ce rst ad had => by
      dsimp [VerilogPrimLib.toPrimSemantics]; rw [sProm rows bw bp hbp hbw ce rst ad had]
      exact promNext_le_gowin rows bw bp hbp ce rst ad
    sdpb_sz := fun bw st hm hb hbw cea ceb rst ada adb di hada hadb hdi => by
      dsimp [VerilogPrimLib.toPrimSemantics]; rw [sSdpb bw st hm hb hbw cea ceb rst ada adb di hada hadb hdi]
      exact sdpbNext_size_gowin bw st hm hb cea ceb rst ada adb di
    sdpb_le := fun bw st hm hb hbw cea ceb rst ada adb di hada hadb hdi => by
      dsimp [VerilogPrimLib.toPrimSemantics]; rw [sSdpb bw st hm hb hbw cea ceb rst ada adb di hada hadb hdi]
      exact sdpbNext_le_gowin bw st hm hb cea ceb rst ada adb di
    sdpx9b_sz := fun st hm hb cea ceb rst ada adb di hada hadb hdi => by
      dsimp [VerilogPrimLib.toPrimSemantics]; rw [sSdpx9b st hm hb cea ceb rst ada adb di hada hadb hdi]
      exact sdpx9bNext_size_gowin st hm hb cea ceb rst ada adb di
    sdpx9b_le := fun st hm hb cea ceb rst ada adb di hada hadb hdi => by
      dsimp [VerilogPrimLib.toPrimSemantics]; rw [sSdpx9b st hm hb cea ceb rst ada adb di hada hadb hdi]
      exact sdpx9bNext_le_gowin st hm hb cea ceb rst ada adb di
    dsp_sz := fun wa wb st ha hb hw ce rst a b hsa hsb => by
      dsimp [VerilogPrimLib.toPrimSemantics]
      rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rw [sMult27.2 st ha hb ce rst a b hsa hsb]; exact dspNext_size_gowin 27 36 st ha hb ce rst a b hsa hsb
      · simp only [show (27 == 27 && 18 == 36) = false by decide, Bool.false_eq_true, ↓reduceIte]
        rw [sMultAlu.2 st ha hb ce rst a b hsa hsb]; exact dspNext_size_gowin 27 18 st ha hb ce rst a b hsa hsb
    dsp_le := fun wa wb st ha hb hw ce rst a b hsa hsb => by
      dsimp [VerilogPrimLib.toPrimSemantics]
      rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rw [sMult27.2 st ha hb ce rst a b hsa hsb]; exact dspNext_le_gowin 27 36 st ha hb ce rst a b hsa hsb
      · simp only [show (27 == 27 && 18 == 36) = false by decide, Bool.false_eq_true, ↓reduceIte]
        rw [sMultAlu.2 st ha hb ce rst a b hsa hsb]; exact dspNext_le_gowin 27 18 st ha hb ce rst a b hsa hsb
  }

/-! ## 7. In-Lean Fail-Closed Negative Rejection Theorems -/

/-- Corrupting `ALU` (`SUM = S & CIN` instead of `S ^ CIN`) is rejected by `checkAluMod`. -/
theorem primVerify_rejects_bad_alu :
    let badAlu : VModParsed := {
      name := "ALU", regInits := [], wireInits := [], inits := [], insts := [],
      assigns := [
        (.var "SUM", .binOp .bitAnd (.var "S") (.var "CIN")),
        (.var "COUT", .ite (.var "S") (.var "CIN") (.var "C"))
      ],
      always := [(["*"], .noop)]
    }
    (checkAluMod badAlu).isOk = false := by
  dsimp only
  cases h : checkAluMod {
      name := "ALU", regInits := [], wireInits := [], inits := [], insts := [],
      assigns := [
        (.var "SUM", .binOp .bitAnd (.var "S") (.var "CIN")),
        (.var "COUT", .ite (.var "S") (.var "CIN") (.var "C"))
      ],
      always := [(["*"], .noop)]
    } with
  | error _ => rfl
  | ok u =>
    cases u
    have hs := checkAluMod_sound _ h 0 (by decide) .zero .zero .zero .one
    simp [evalAluFromMod, evalCombAlways, evalVStmt_noop, commitNB, evalAssignBit,
          findAssign?, evalVExpr, vBitBin, evalAluGowin, Bit4.xor, Bit4.and,
          vEnvGet, vEnvGet?, Array.getD] at hs

/-- Corrupting `RAM16SDP4` (dropping bit 3 write `mem3[WAD] <= DI[3]`) is rejected by `checkRam16Mod`. -/
theorem primVerify_rejects_bad_ram16 :
    let badRam16 : VModParsed := {
      name := "RAM16SDP4", regInits := [], wireInits := [], inits := [], insts := [],
      assigns := expectedRam16Assigns,
      always := [(["posedge", "CLK"], .seq [.ifElse (.var "WRE") (.seq [
        .nonblockAssign (.bitSel "mem0" (.var "WAD")) (.bitSel (.var "DI") (.lit (Bit4.natToBits 32 0))),
        .nonblockAssign (.bitSel "mem1" (.var "WAD")) (.bitSel (.var "DI") (.lit (Bit4.natToBits 32 1))),
        .nonblockAssign (.bitSel "mem2" (.var "WAD")) (.bitSel (.var "DI") (.lit (Bit4.natToBits 32 2)))
      ]) .noop])]
    }
    (checkRam16Mod badRam16).isOk = false := by
  decide

/-- **Reviewer's Exact `SDPB` 32-bit Read Mutation** (`mem_b[31:0] = 32'h00000000` instead of
    `{ram_MEM[addr_b+31], ..., ram_MEM[addr_b]}`): provably rejected by `checkSdpbMod`! -/
theorem primVerify_rejects_sdpb_rd32_zero :
    let badAddrB : VStmt :=
      .ifElse (.binOp .logEq (.var "bit_width_a1") (.lit (Bit4.natToBits 32 14)))
        (expectedSdpbAddrBBranches[0]!.2)
        (.ifElse (.binOp .logEq (.var "bit_width_a1") (.lit (Bit4.natToBits 32 10)))
          (expectedSdpbAddrBBranches[1]!.2)
          (.ifElse (.binOp .logEq (.var "bit_width_a1") (.lit (Bit4.natToBits 32 9)))
            (.seq [
              .blockAssign (.partSel "addr_b" 13 0) (.concat [.partSel (.var "ADB") 13 5, .lit (Bit4.natToBits 5 0)]),
              .blockAssign (.partSel "mem_b" 31 0) (.lit (Bit4.natToBits 32 0))
            ])
            .noop))
    checkWidthIfChain "bit_width_a1" expectedSdpbAddrBBranches badAddrB = false := by
  dsimp only
  simp only [checkWidthIfChain, checkWidthIfChainAux,
             bitsToOptionNat_natToBits 32 14 (by decide),
             bitsToOptionNat_natToBits 32 10 (by decide),
             bitsToOptionNat_natToBits 32 9 (by decide)]
  decide

/-- Corrupting `SDPB` 32-bit write (omitting byte lane 2 `ADA[2]` / `DI[23:16]`) is provably rejected! -/
theorem primVerify_rejects_sdpb_wr32_missing_lane :
    let badWr : VStmt :=
      .ifElse (.binOp .logEq (.var "bit_width_d0") (.lit (Bit4.natToBits 32 1)))
        (expectedSdpbWriteBranches[0]!.2)
        (.ifElse (.binOp .logEq (.var "bit_width_d0") (.lit (Bit4.natToBits 32 16)))
          (expectedSdpbWriteBranches[1]!.2)
          (.ifElse (.binOp .logEq (.var "bit_width_d0") (.lit (Bit4.natToBits 32 32)))
            (.seq [expectedSdpbByteWrite 0, expectedSdpbByteWrite 1, expectedSdpbByteWrite 3])
            .noop))
    checkWidthIfChain "bit_width_d0" expectedSdpbWriteBranches badWr = false := by
  dsimp only
  simp only [checkWidthIfChain, checkWidthIfChainAux,
             bitsToOptionNat_natToBits 32 1 (by decide),
             bitsToOptionNat_natToBits 32 16 (by decide),
             bitsToOptionNat_natToBits 32 32 (by decide)]
  decide

/-- **Audit #492 Re-Audit Witness 1 (Resolved Pad Drivers)**:
    For ANY `VerilogPrimLib` whose `OBUF` has ANY `wire` initializer (such as `wire O = 1'b0;`
    alongside `buf OB (O, I);`), `checkVerilogPrimLib` rejects it fail-closed in the pure kernel! -/
theorem primVerify_rejects_obuf_second_driver (lib : VerilogPrimLib)
    (hne : lib.obufMod.wireInits ≠ []) :
    (checkVerilogPrimLib lib).isOk = false := by
  cases h : checkVerilogPrimLib lib with
  | error _ => rfl
  | ok u =>
    cases u
    unfold checkVerilogPrimLib at h
    rcases bind_ok_unit h with ⟨hSimple, _⟩
    unfold checkSimpleCombLib at hSimple
    rcases bind_ok_unit hSimple with ⟨_, hSimple⟩
    rcases bind_ok_unit hSimple with ⟨_, hSimple⟩
    rcases bind_ok_unit hSimple with ⟨_, hSimple⟩
    rcases bind_ok_unit hSimple with ⟨hObuf, _⟩
    have hObuf' := checkCond_ok hObuf
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hObuf'
    exact absurd hObuf'.1.1.1.1.1.2 hne

/-- **Audit #492 Re-Audit Witness 2 (Event Controls / Missing `mc` Sensitivity)**:
    For ANY `SDPB` module whose combinational read `always` sensitivity list omits `mc`
    (`["ADA", ",", "ADB", ",", "bit_width_a0", ",", "bit_width_a1"]`), `checkSdpbMod`
    rejects it fail-closed in the pure kernel! -/
theorem primVerify_rejects_sdpb_missing_mc_sens (m : VModParsed)
    (hnoMc : ∀ b0 b1 b2 b3 b4 b5, m.always = [b0, b1, b2, b3, b4, b5] → b1.1 ≠ expectedSdpbCombSens) :
    (checkSdpbMod m).isOk = false := by
  cases h : checkSdpbMod m with
  | error _ => rfl
  | ok u =>
    cases u
    unfold checkSdpbMod at h
    rcases bind_ok_unit h with ⟨_, h⟩
    rcases bind_ok_unit h with ⟨_, h⟩
    rcases bind_ok_unit h with ⟨_, h⟩
    cases hi : m.inits with
    | nil => simp [hi, throw, throwThe, MonadExceptOf.throw] at h
    | cons i0 ir1 =>
      cases ir1 with
      | nil => simp [hi, throw, throwThe, MonadExceptOf.throw] at h
      | cons i1 ir2 =>
        cases ir2 with
        | cons _ _ => simp [hi, throw, throwThe, MonadExceptOf.throw] at h
        | nil =>
          cases i1 with
          | seq il =>
            cases il with
            | nil => simp [hi, throw, throwThe, MonadExceptOf.throw] at h
            | cons c0 il1 =>
              cases il1 with
              | nil => simp [hi, throw, throwThe, MonadExceptOf.throw] at h
              | cons c1 il2 =>
                cases il2 with
                | cons _ _ => simp [hi, throw, throwThe, MonadExceptOf.throw] at h
                | nil =>
                  cases ha : m.always with
                  | nil => simp [hi, ha, throw, throwThe, MonadExceptOf.throw] at h
                  | cons a0 ar1 =>
                    cases ar1 with
                    | nil => simp [hi, ha, throw, throwThe, MonadExceptOf.throw] at h
                    | cons a1 ar2 =>
                      cases ar2 with
                      | nil => simp [hi, ha, throw, throwThe, MonadExceptOf.throw] at h
                      | cons a2 ar3 =>
                        cases ar3 with
                        | nil => simp [hi, ha, throw, throwThe, MonadExceptOf.throw] at h
                        | cons a3 ar4 =>
                          cases ar4 with
                          | nil => simp [hi, ha, throw, throwThe, MonadExceptOf.throw] at h
                          | cons a4 ar5 =>
                            cases ar5 with
                            | nil => simp [hi, ha, throw, throwThe, MonadExceptOf.throw] at h
                            | cons a5 ar6 =>
                              cases ar6 with
                              | cons _ _ => simp [hi, ha, throw, throwThe, MonadExceptOf.throw] at h
                              | nil =>
                                rcases a0 with ⟨s0, b0⟩; rcases a1 with ⟨s1, b1⟩
                                rcases a2 with ⟨s2, b2⟩; rcases a3 with ⟨s3, b3⟩
                                rcases a4 with ⟨s4, b4⟩; rcases a5 with ⟨s5, b5⟩
                                simp only [hi, ha] at h
                                rcases bind_ok_unit h with ⟨_, h⟩
                                rcases bind_ok_unit h with ⟨_, h⟩
                                rcases bind_ok_unit h with ⟨_, h⟩
                                cases b1 with
                                | seq cl =>
                                  cases cl with
                                  | nil => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                                  | cons chA cl1 =>
                                    cases cl1 with
                                    | nil => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                                    | cons chB cl2 =>
                                      cases cl2 with
                                      | cons _ _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
                                      | nil =>
                                        simp only at h
                                        rcases bind_ok_unit h with ⟨hChA, _⟩
                                        have hChA' := checkCond_ok hChA
                                        simp only [Bool.and_eq_true, beq_iff_eq] at hChA'
                                        exact False.elim (hnoMc (s0, b0) (s1, .seq [chA, chB]) (s2, b2) (s3, b3) (s4, b4) (s5, b5) ha hChA'.1)
                                | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
          | _ => simp [hi, throw, throwThe, MonadExceptOf.throw] at h

/-- **Audit #492 Re-Audit Witness 3 (Declaration Widths / Narrowed `bp_reg`)**:
    For ANY `SDPB` module declaring `bp_reg` with packed range `[7:0]` (instead of `[31:0]`),
    `checkSdpbMod` rejects it fail-closed in the pure kernel! -/
theorem primVerify_rejects_sdpb_narrow_bp_reg (m : VModParsed)
    (hnarrow : { kind := .reg, name := "bp_reg", range := .const 7 0 } ∈ m.decls) :
    (checkSdpbMod m).isOk = false := by
  cases h : checkSdpbMod m with
  | error _ => rfl
  | ok u =>
    cases u
    unfold checkSdpbMod at h
    rcases bind_ok_unit h with ⟨hHdr, _⟩
    have hHdr' := checkCond_ok hHdr
    simp only [Bool.and_eq_true] at hHdr'
    have hDecls := hHdr'.1.1.1.1.1.1.1.1.1.2
    unfold checkDecls at hDecls
    have hbp : hasDecl m .reg "bp_reg" (.const 31 0) = true :=
      List.all_eq_true.mp hDecls (.reg, "bp_reg", .const 31 0) (by decide)
    unfold hasDecl declWidthConsistent at hbp
    have hcons := (Bool.and_eq_true _ _ |>.mp hbp).2
    have hbad := List.all_eq_true.mp hcons { kind := .reg, name := "bp_reg", range := .const 7 0 } hnarrow
    simp at hbad

/-- **Audit #492 Re-Audit Witness 4 (Parameter Packed Ranges / Narrowed `LUT2.INIT`)**:
    For ANY `VerilogPrimLib` whose `LUT2` declares a packed range on any parameter
    (such as `parameter [0:0] INIT = 4'h0;`), `checkVerilogPrimLib` rejects it
    fail-closed in the pure kernel! -/
theorem primVerify_rejects_lut2_narrow_init (lib : VerilogPrimLib)
    (hnarrow : ∃ p ∈ lib.lut2Mod.params, p.range ≠ none) :
    (checkVerilogPrimLib lib).isOk = false := by
  cases h : checkVerilogPrimLib lib with
  | error _ => rfl
  | ok u =>
    cases u
    unfold checkVerilogPrimLib at h
    rcases bind_ok_unit h with ⟨_, h⟩
    rcases bind_ok_unit h with ⟨hMuxLut, _⟩
    unfold checkMuxAndLutLib at hMuxLut
    dsimp only at hMuxLut
    rcases bind_ok_unit hMuxLut with ⟨_, hMuxLut⟩
    rcases bind_ok_unit hMuxLut with ⟨_, hMuxLut⟩
    rcases bind_ok_unit hMuxLut with ⟨_, hMuxLut⟩
    rcases bind_ok_unit hMuxLut with ⟨_, hMuxLut⟩
    rcases bind_ok_unit hMuxLut with ⟨_, hMuxLut⟩
    rcases bind_ok_unit hMuxLut with ⟨_, hMuxLut⟩
    rcases bind_ok_unit hMuxLut with ⟨hL2, _⟩
    have hL2' := checkCond_ok hL2
    simp only [Bool.and_eq_true] at hL2'
    have hUnranged : allParamsUnranged lib.lut2Mod = true := hL2'.1.2.1.1.1.1.1
    rcases hnarrow with ⟨p, hpMem, hpRng⟩
    have hp := List.all_eq_true.mp hUnranged p hpMem
    simp only [beq_iff_eq] at hp
    exact absurd hp hpRng

end Stories260k.Proof.PrimVerifySound
