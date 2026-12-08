/-
  Full 4-state monotonicity theorem for the structural `Netlist` evaluator.

  Proves (with zero `sorry` and only standard Lean axioms) that for EVERY
  `net : Netlist`, `roms`, `inputs`, and ANY two states `s1, s2` satisfying
  `StateLe s1 s2`:
    - `evalCombWithInputs` preserves `StateLe` and `Bit4.arrayLe` on all wires,
    - `stepSeqEdge` preserves `StateLe`,
    - `evalObservedRise` preserves `StateLe` on next state and `Bit4.arrayLe` on
      both `preWires` and `postWires`.

  Combined with `allXState_le`, evaluating `evalObservedRise` once from
  `allXState net` soundly bounds EVERY arbitrary cold power-up state!
-/

import Stories260k.Bit4
import Stories260k.Primitives
import Stories260k.Netlist

namespace Stories260k.Proof.Monotonicity

open Stories260k
open Stories260k.Primitives
open Stories260k.Netlist

/-! ## Array & Helper Monotonicity Lemmas -/

theorem arrayLe_getD {a b : Array Bit4} (h : Bit4.arrayLe a b) (i : Nat) :
    a.getD i .x ≤ b.getD i .x := by
  rcases h with ⟨hsz, hget⟩
  simp only [Array.getD]
  split
  · rename_i hi
    have hi' : i < b.size := by omega
    simp only [hi', ↓reduceDIte]
    exact hget i hi hi'
  · exact Bit4.x_le _

theorem arrayLe_set! {a b : Array Bit4} (h : Bit4.arrayLe a b) (i : Nat)
    {v1 v2 : Bit4} (hv : v1 ≤ v2) :
    Bit4.arrayLe (a.set! i v1) (b.set! i v2) := by
  rcases h with ⟨hsz, hget⟩
  refine ⟨by simp [hsz], fun j hj1 hj2 => ?_⟩
  simp only [Array.size_set!] at hj1 hj2
  by_cases hi : i < a.size
  · have hi' : i < b.size := by omega
    simp only [Array.set!, Array.setIfInBounds, hi, hi', ↓reduceDIte]
    by_cases hji : j = i
    · subst hji
      simp only [Array.getElem_set_self]
      exact hv
    · rw [Array.getElem_set_ne hi hj1 (Ne.symm hji), Array.getElem_set_ne hi' hj2 (Ne.symm hji)]
      exact hget j hj1 hj2
  · have hi' : ¬ i < b.size := by omega
    simp only [Array.set!, Array.setIfInBounds, hi, hi', ↓reduceDIte]
    exact hget j hj1 hj2

theorem arrayLe_ofFn {n : Nat} {f g : Fin n → Bit4}
    (h : ∀ i : Fin n, f i ≤ g i) :
    Bit4.arrayLe (Array.ofFn f) (Array.ofFn g) := by
  refine ⟨by simp, fun i ha hb => ?_⟩
  simp only [Array.getElem_ofFn]
  exact h ⟨i, by simpa using ha⟩

theorem arrayLe_extract {a b : Array Bit4} (h : Bit4.arrayLe a b) (lo hi : Nat) :
    Bit4.arrayLe (a.extract lo hi) (b.extract lo hi) := by
  rcases h with ⟨hsz, hget⟩
  refine ⟨by simp [Array.size_extract, hsz], fun i h1 h2 => ?_⟩
  simp only [Array.getElem_extract]
  exact hget (lo + i) (by simp only [Array.size_extract] at h1; omega)
                      (by simp only [Array.size_extract] at h2; omega)

theorem getWires_mono {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2) (ids : Array WireId) :
    Bit4.arrayLe (getWires w1 ids) (getWires w2 ids) := by
  refine ⟨by simp [getWires], fun i h1 h2 => ?_⟩
  simp only [getWires, Array.getElem_map]
  exact arrayLe_getD hw _

theorem setWiresAux_mono {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    (ids : Array WireId) {v1 v2 : Array Bit4} (hv : Bit4.arrayLe v1 v2) (i rem : Nat) :
    Bit4.arrayLe (setWiresAux w1 ids v1 i rem) (setWiresAux w2 ids v2 i rem) := by
  induction rem generalizing w1 w2 i with
  | zero => exact hw
  | succ rem ih =>
    simp only [setWiresAux]
    have hsz : w1.size = w2.size := hw.1
    rw [← hsz]
    split
    · exact ih (arrayLe_set! hw _ (arrayLe_getD hv i)) (i + 1)
    · exact ih hw (i + 1)

theorem setWires_mono {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    (ids : Array WireId) {v1 v2 : Array Bit4} (hv : Bit4.arrayLe v1 v2) :
    Bit4.arrayLe (setWires w1 ids v1) (setWires w2 ids v2) := by
  unfold setWires
  rw [hv.1]
  exact setWiresAux_mono hw ids hv 0 (min ids.size v2.size)

theorem bitsToOptionNatAux_mono {a b : Array Bit4} (h : Bit4.arrayLe a b) (i acc : Nat)
    {v : Nat} (hv : Bit4.bitsToOptionNatAux a i acc = some v) :
    Bit4.bitsToOptionNatAux b i acc = some v := by
  unfold Bit4.bitsToOptionNatAux at hv ⊢
  rcases h with ⟨hsz, hget⟩
  split at hv
  · rename_i hi
    have hi' : i < b.size := by omega
    simp only [hi', ↓reduceDIte]
    have hbit := hget i hi hi'
    cases ha : a[i] <;> rw [ha] at hv hbit
    · have hb : b[i] = .zero := Bit4.eq_of_zero_le hbit
      rw [hb]
      exact bitsToOptionNatAux_mono ⟨hsz, hget⟩ (i + 1) acc hv
    · have hb : b[i] = .one := Bit4.eq_of_one_le hbit
      rw [hb]
      exact bitsToOptionNatAux_mono ⟨hsz, hget⟩ (i + 1) (acc ||| (1 <<< i)) hv
    · cases hv
    · cases hv
  · rename_i hi
    have hi' : ¬ i < b.size := by omega
    simp only [hi', ↓reduceDIte]
    exact hv
termination_by a.size - i

theorem bitsToOptionNat_mono {a b : Array Bit4} (h : Bit4.arrayLe a b) {v : Nat}
    (hv : Bit4.bitsToOptionNat a = some v) :
    Bit4.bitsToOptionNat b = some v :=
  bitsToOptionNatAux_mono h 0 0 hv

/-! ## Primitive Monotonicity Lemmas -/

theorem signedMul4_mono (wa wb wout : Nat) {a1 a2 b1 b2 : Array Bit4}
    (ha : Bit4.arrayLe a1 a2) (hb : Bit4.arrayLe b1 b2) :
    Bit4.arrayLe (signedMul4 wa wb wout a1 b1) (signedMul4 wa wb wout a2 b2) := by
  unfold signedMul4
  cases h1 : Bit4.bitsToOptionNat a1 with
  | none =>
    exact Bit4.allX_arrayLe (by
      cases Bit4.bitsToOptionNat a2 <;> cases Bit4.bitsToOptionNat b2 <;>
        simp [intToBits, Bit4.natToBits, Bit4.allX])
  | some av =>
    cases h2 : Bit4.bitsToOptionNat b1 with
    | none =>
      exact Bit4.allX_arrayLe (by
        cases Bit4.bitsToOptionNat a2 <;> cases Bit4.bitsToOptionNat b2 <;>
          simp [intToBits, Bit4.natToBits, Bit4.allX])
    | some bv =>
      rw [bitsToOptionNat_mono ha h1, bitsToOptionNat_mono hb h2]
      exact Bit4.arrayLe_refl _

theorem ram16Read_mono {m1 m2 r1 r2 : Array Bit4}
    (hm : Bit4.arrayLe m1 m2) (hr : Bit4.arrayLe r1 r2) :
    Bit4.arrayLe (ram16Read m1 r1) (ram16Read m2 r2) := by
  unfold ram16Read
  cases h1 : Bit4.bitsToOptionNat r1 with
  | none =>
    exact Bit4.allX_arrayLe (by cases Bit4.bitsToOptionNat r2 <;> simp [Bit4.allX])
  | some addr =>
    rw [bitsToOptionNat_mono hr h1]
    dsimp only
    refine ⟨rfl, fun i h1' h2' => ?_⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at h1'; omega
    rcases this with rfl | rfl | rfl | rfl <;> exact arrayLe_getD hm _

theorem ram16Write_size (mem : Array Bit4) (hm : mem.size = 64)
    (wre : Bit4) (wad di : Array Bit4) :
    (ram16Write mem wre wad di).size = 64 := by
  unfold ram16Write
  cases wre <;> try simp [Bit4.allX, hm]
  cases Bit4.bitsToOptionNat wad <;> simp [hm]

theorem ram16Write_mono {m1 m2 wad1 wad2 di1 di2 : Array Bit4} {w1 w2 : Bit4}
    (hm : Bit4.arrayLe m1 m2) (hm2 : m2.size = 64)
    (hw : w1 ≤ w2) (hwa : Bit4.arrayLe wad1 wad2) (hdi : Bit4.arrayLe di1 di2) :
    Bit4.arrayLe (ram16Write m1 w1 wad1 di1) (ram16Write m2 w2 wad2 di2) := by
  unfold ram16Write
  cases w1 with
  | zero =>
    rw [Bit4.eq_of_zero_le hw]
    exact hm
  | one =>
    rw [Bit4.eq_of_one_le hw]
    cases h1 : Bit4.bitsToOptionNat wad1 with
    | none =>
      exact Bit4.allX_arrayLe (by
        cases Bit4.bitsToOptionNat wad2 <;> simp [Bit4.allX, hm2])
    | some addr =>
      rw [bitsToOptionNat_mono hwa h1]
      exact arrayLe_set! (arrayLe_set! (arrayLe_set! (arrayLe_set! hm _ (arrayLe_getD hdi 0))
        _ (arrayLe_getD hdi 1)) _ (arrayLe_getD hdi 2)) _ (arrayLe_getD hdi 3)
  | x | z =>
    exact Bit4.allX_arrayLe (ram16Write_size m2 hm2 w2 wad2 di2)

theorem promLookup_mono (rows : Array Nat) (bw : Nat) {a1 a2 : Array Bit4}
    (ha : Bit4.arrayLe a1 a2) :
    Bit4.arrayLe (promLookup rows bw a1) (promLookup rows bw a2) := by
  unfold promLookup
  cases h1 : Bit4.bitsToOptionNat a1 with
  | none =>
    exact Bit4.allX_arrayLe (by cases Bit4.bitsToOptionNat a2 <;> simp [Bit4.allX])
  | some adVal =>
    rw [bitsToOptionNat_mono ha h1]
    exact Bit4.arrayLe_refl _

theorem promNext_size (rows : Array Nat) (bw : Nat) (bp : Array Bit4) (hbp : bp.size = bw)
    (ce rst : Bit4) (ad : Array Bit4) :
    (promNext rows bw bp ce rst ad).size = bw := by
  unfold promNext
  cases rst <;> try simp [Bit4.allX]
  cases ce <;> simp [Bit4.allX, hbp, promLookup]
  cases Bit4.bitsToOptionNat ad <;> simp

theorem promNext_mono (rows : Array Nat) (bw : Nat)
    {bp1 bp2 ad1 ad2 : Array Bit4} {ce1 ce2 rst1 rst2 : Bit4}
    (hbp : Bit4.arrayLe bp1 bp2) (hbp2 : bp2.size = bw)
    (hce : ce1 ≤ ce2) (hrst : rst1 ≤ rst2) (had : Bit4.arrayLe ad1 ad2) :
    Bit4.arrayLe (promNext rows bw bp1 ce1 rst1 ad1) (promNext rows bw bp2 ce2 rst2 ad2) := by
  unfold promNext
  cases rst1 with
  | one =>
    rw [Bit4.eq_of_one_le hrst]
    exact Bit4.arrayLe_refl _
  | zero =>
    rw [Bit4.eq_of_zero_le hrst]
    cases ce1 with
    | zero => rw [Bit4.eq_of_zero_le hce]; exact hbp
    | one  => rw [Bit4.eq_of_one_le hce]; exact promLookup_mono rows bw had
    | x | z =>
      exact Bit4.allX_arrayLe (by
        cases ce2 <;> simp [Bit4.allX, hbp2, promLookup]
        cases Bit4.bitsToOptionNat ad2 <;> simp)
  | x | z =>
    exact Bit4.allX_arrayLe (promNext_size rows bw bp2 hbp2 ce2 rst2 ad2)

theorem sdpbWriteRangeAux_size (mem : Array Bit4) (base : Nat) (di : Array Bit4)
    (diOff k rem : Nat) :
    (sdpbWriteRangeAux mem base di diOff k rem).size = mem.size := by
  induction rem generalizing mem k with
  | zero => rfl
  | succ rem ih =>
    simp only [sdpbWriteRangeAux]
    rw [ih]
    split <;> simp

theorem sdpbWriteRangeAux_mono {m1 m2 di1 di2 : Array Bit4}
    (hm : Bit4.arrayLe m1 m2) (hdi : Bit4.arrayLe di1 di2)
    (base diOff k rem : Nat) :
    Bit4.arrayLe (sdpbWriteRangeAux m1 base di1 diOff k rem)
                 (sdpbWriteRangeAux m2 base di2 diOff k rem) := by
  induction rem generalizing m1 m2 k with
  | zero => exact hm
  | succ rem ih =>
    simp only [sdpbWriteRangeAux]
    have hsz : m1.size = m2.size := hm.1
    rw [← hsz]
    split
    · exact ih (arrayLe_set! hm _ (arrayLe_getD hdi _)) (k + 1)
    · exact ih hm (k + 1)

theorem sdpbInvalidateRangeAux_size (mem : Array Bit4) (base k rem : Nat) :
    (sdpbInvalidateRangeAux mem base k rem).size = mem.size := by
  induction rem generalizing mem k with
  | zero => rfl
  | succ rem ih =>
    simp only [sdpbInvalidateRangeAux]
    rw [ih]
    split <;> simp

theorem sdpbInvalidateRangeAux_le_self (m1 m2 : Array Bit4) (hm : Bit4.arrayLe m1 m2)
    (base k rem : Nat) :
    Bit4.arrayLe (sdpbInvalidateRangeAux m1 base k rem) m2 := by
  induction rem generalizing m1 k with
  | zero => exact hm
  | succ rem ih =>
    simp only [sdpbInvalidateRangeAux]
    split
    · rename_i hlt
      have hset : Bit4.arrayLe (m1.set! (base + k) .x) m2 := by
        rcases hm with ⟨hsz, hget⟩
        refine ⟨by simp [hsz], fun j hj1 hj2 => ?_⟩
        simp only [Array.size_set!] at hj1
        simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]
        by_cases hje : j = base + k
        · subst hje; simp only [Array.getElem_set_self]; exact Bit4.x_le _
        · rw [Array.getElem_set_ne hlt hj1 (Ne.symm hje)]; exact hget j hj1 hj2
      exact ih (m1.set! (base + k) .x) hset (k + 1)
    · exact ih m1 hm (k + 1)

theorem sdpbInvalidateRangeAux_le_write {m1 m2 di : Array Bit4} (hm : Bit4.arrayLe m1 m2)
    (base diOff k rem : Nat) :
    Bit4.arrayLe (sdpbInvalidateRangeAux m1 base k rem)
                 (sdpbWriteRangeAux m2 base di diOff k rem) := by
  induction rem generalizing m1 m2 k with
  | zero => exact hm
  | succ rem ih =>
    simp only [sdpbInvalidateRangeAux, sdpbWriteRangeAux]
    have hsz : m1.size = m2.size := hm.1
    rw [← hsz]
    split
    · exact ih (arrayLe_set! hm _ (Bit4.x_le _)) (k + 1)
    · exact ih hm (k + 1)

theorem sdpbInvalidateRangeAux_mono {m1 m2 : Array Bit4} (hm : Bit4.arrayLe m1 m2)
    (base k rem : Nat) :
    Bit4.arrayLe (sdpbInvalidateRangeAux m1 base k rem)
                 (sdpbInvalidateRangeAux m2 base k rem) := by
  induction rem generalizing m1 m2 k with
  | zero => exact hm
  | succ rem ih =>
    simp only [sdpbInvalidateRangeAux]
    have hsz : m1.size = m2.size := hm.1
    rw [← hsz]
    split
    · exact ih (arrayLe_set! hm _ (Bit4.le_refl .x)) (k + 1)
    · exact ih hm (k + 1)

theorem sdpbByteStep_size (m : Array Bit4) (base : Nat) (di : Array Bit4)
    (en : Bit4) (byteIdx : Nat) :
    (sdpbByteStep m base di en byteIdx).size = m.size := by
  unfold sdpbByteStep
  cases en <;> simp [sdpbWriteRange, sdpbInvalidateRange, sdpbWriteRangeAux_size, sdpbInvalidateRangeAux_size]

theorem sdpbByteStep_mono {m1 m2 di1 di2 : Array Bit4} {e1 e2 : Bit4}
    (hm : Bit4.arrayLe m1 m2) (hdi : Bit4.arrayLe di1 di2) (he : e1 ≤ e2)
    (base byteIdx : Nat) :
    Bit4.arrayLe (sdpbByteStep m1 base di1 e1 byteIdx)
                 (sdpbByteStep m2 base di2 e2 byteIdx) := by
  unfold sdpbByteStep
  cases e1 with
  | zero =>
    have heq := Bit4.eq_of_zero_le he; subst heq; exact hm
  | one  =>
    have heq := Bit4.eq_of_one_le he; subst heq
    exact sdpbWriteRangeAux_mono hm hdi (base + byteIdx * 8) (byteIdx * 8) 0 8
  | x | z =>
    cases e2 with
    | zero => exact sdpbInvalidateRangeAux_le_self m1 m2 hm _ 0 8
    | one  => exact sdpbInvalidateRangeAux_le_write hm _ _ 0 8
    | x | z => exact sdpbInvalidateRangeAux_mono hm _ 0 8

theorem sdpbReadBits_mono {m1 m2 adb1 adb2 : Array Bit4} (bw : Nat)
    (hm : Bit4.arrayLe m1 m2) (ha : Bit4.arrayLe adb1 adb2) :
    Bit4.arrayLe (sdpbReadBits m1 bw adb1) (sdpbReadBits m2 bw adb2) := by
  unfold sdpbReadBits
  cases h1 : Bit4.bitsToOptionNat adb1 with
  | none =>
    exact Bit4.allX_arrayLe (by cases Bit4.bitsToOptionNat adb2 <;> simp [Bit4.allX])
  | some adVal =>
    rw [bitsToOptionNat_mono ha h1]
    exact arrayLe_ofFn fun i => arrayLe_getD hm _

theorem sdpbNext_mem_size (bw : Nat) (st : SdpbState) (hm : st.mem.size = 16384)
    (cea ceb rst : Bit4) (ada adb di : Array Bit4) :
    (sdpbNext bw st cea ceb rst ada adb di).mem.size = 16384 := by
  unfold sdpbNext
  dsimp only
  cases cea <;> try simp [Bit4.allX, hm]
  match bw with
  | 1 =>
    cases Bit4.bitsToOptionNat ada <;> try simp
    split <;> simp [hm]
  | 16 =>
    cases Bit4.bitsToOptionNat (ada.extract 4 14) with
    | none => simp
    | some hi =>
      simp [sdpbByteStep_size, hm]
  | 32 =>
    cases Bit4.bitsToOptionNat (ada.extract 5 14) with
    | none => simp
    | some hi =>
      simp [sdpbByteStep_size, hm]
  | _ =>
    split <;> try simp
    · cases Bit4.bitsToOptionNat ada <;> try simp
      split <;> simp [hm]
    · cases Bit4.bitsToOptionNat (ada.extract 4 14) <;> simp [sdpbByteStep_size, hm]
    · cases Bit4.bitsToOptionNat (ada.extract 5 14) <;> simp [sdpbByteStep_size, hm]

theorem sdpbNext_bp_size (bw : Nat) (st : SdpbState) (hbp : st.bpReg.size = bw)
    (cea ceb rst : Bit4) (ada adb di : Array Bit4) :
    (sdpbNext bw st cea ceb rst ada adb di).bpReg.size = bw := by
  unfold sdpbNext
  dsimp only
  cases rst <;> try simp [Bit4.allX]
  cases ceb <;> simp [Bit4.allX, hbp, sdpbReadBits]
  cases Bit4.bitsToOptionNat adb <;> simp

theorem sdpbNext_mono (bw : Nat) {s1 s2 : SdpbState}
    (hm : Bit4.arrayLe s1.mem s2.mem) (hbp : Bit4.arrayLe s1.bpReg s2.bpReg)
    (hm2 : s2.mem.size = 16384) (hbp2 : s2.bpReg.size = bw)
    {cea1 cea2 ceb1 ceb2 rst1 rst2 : Bit4}
    {ada1 ada2 adb1 adb2 di1 di2 : Array Bit4}
    (hcea : cea1 ≤ cea2) (hceb : ceb1 ≤ ceb2) (hrst : rst1 ≤ rst2)
    (hada : Bit4.arrayLe ada1 ada2) (hadb : Bit4.arrayLe adb1 adb2) (hdi : Bit4.arrayLe di1 di2) :
    Bit4.arrayLe (sdpbNext bw s1 cea1 ceb1 rst1 ada1 adb1 di1).mem
                 (sdpbNext bw s2 cea2 ceb2 rst2 ada2 adb2 di2).mem ∧
    Bit4.arrayLe (sdpbNext bw s1 cea1 ceb1 rst1 ada1 adb1 di1).bpReg
                 (sdpbNext bw s2 cea2 ceb2 rst2 ada2 adb2 di2).bpReg := by
  constructor
  · -- mem monotonicity
    unfold sdpbNext; dsimp only
    cases cea1 with
    | zero => rw [Bit4.eq_of_zero_le hcea]; exact hm
    | one =>
      rw [Bit4.eq_of_one_le hcea]
      dsimp only
      split
      · cases h1 : Bit4.bitsToOptionNat ada1 with
        | none =>
          exact Bit4.allX_arrayLe (by
            cases Bit4.bitsToOptionNat ada2 <;> try simp [Bit4.allX]
            split <;> simp [hm2])
        | some adVal =>
          rw [bitsToOptionNat_mono hada h1]
          dsimp only
          have hsz : s1.mem.size = s2.mem.size := hm.1
          by_cases hlt : (adVal &&& 0x3FFF) < s1.mem.size
          · have hlt2 : (adVal &&& 0x3FFF) < s2.mem.size := by omega
            simp only [hlt, hlt2, ↓reduceIte]
            exact arrayLe_set! hm _ (arrayLe_getD hdi 0)
          · have hlt2 : ¬ (adVal &&& 0x3FFF) < s2.mem.size := by omega
            simp only [hlt, hlt2, ↓reduceIte]
            exact hm
      · cases h1 : Bit4.bitsToOptionNat (ada1.extract 4 14) with
        | none =>
          exact Bit4.allX_arrayLe (by
            cases Bit4.bitsToOptionNat (ada2.extract 4 14) with
            | none => simp [Bit4.allX]
            | some hi => simp [sdpbByteStep_size, hm2])
        | some hi =>
          rw [bitsToOptionNat_mono (arrayLe_extract hada 4 14) h1]
          dsimp only
          have h0 := sdpbByteStep_mono hm hdi (arrayLe_getD hada 0) (hi <<< 4) 0
          exact sdpbByteStep_mono h0 hdi (arrayLe_getD hada 1) (hi <<< 4) 1
      · cases h1 : Bit4.bitsToOptionNat (ada1.extract 5 14) with
        | none =>
          exact Bit4.allX_arrayLe (by
            cases Bit4.bitsToOptionNat (ada2.extract 5 14) with
            | none => simp [Bit4.allX]
            | some hi => simp [sdpbByteStep_size, hm2])
        | some hi =>
          rw [bitsToOptionNat_mono (arrayLe_extract hada 5 14) h1]
          dsimp only
          have h0 := sdpbByteStep_mono hm hdi (arrayLe_getD hada 0) (hi <<< 5) 0
          have h1' := sdpbByteStep_mono h0 hdi (arrayLe_getD hada 1) (hi <<< 5) 1
          have h2' := sdpbByteStep_mono h1' hdi (arrayLe_getD hada 2) (hi <<< 5) 2
          exact sdpbByteStep_mono h2' hdi (arrayLe_getD hada 3) (hi <<< 5) 3
      · exact Bit4.arrayLe_refl _
    | x | z =>
      exact Bit4.allX_arrayLe (sdpbNext_mem_size bw s2 hm2 cea2 ceb2 rst2 ada2 adb2 di2)
  · -- bpReg monotonicity
    unfold sdpbNext; dsimp only
    cases rst1 with
    | one => rw [Bit4.eq_of_one_le hrst]; exact Bit4.arrayLe_refl _
    | zero =>
      rw [Bit4.eq_of_zero_le hrst]
      cases ceb1 with
      | zero => rw [Bit4.eq_of_zero_le hceb]; exact hbp
      | one  => rw [Bit4.eq_of_one_le hceb]; exact sdpbReadBits_mono bw hm hadb
      | x | z =>
        exact Bit4.allX_arrayLe (by
          cases ceb2 <;> simp [Bit4.allX, hbp2, sdpbReadBits]
          cases Bit4.bitsToOptionNat adb2 <;> simp)
    | x | z =>
      exact Bit4.allX_arrayLe (sdpbNext_bp_size bw s2 hbp2 cea2 ceb2 rst2 ada2 adb2 di2)

theorem sdpx9bNext_mem_size (st : Sdpx9bState) (hm : st.mem.size = 18432)
    (cea ceb rst : Bit4) (ada adb di : Array Bit4) :
    (sdpx9bNext st cea ceb rst ada adb di).mem.size = 18432 := by
  unfold sdpx9bNext; dsimp only
  cases cea <;> try simp [Bit4.allX, hm]
  cases Bit4.bitsToOptionNat (ada.extract 3 14) <;>
    simp [sdpbWriteRange, sdpbWriteRangeAux_size, hm]

theorem sdpx9bNext_bp_size (st : Sdpx9bState) (hbp : st.bpReg.size = 9)
    (cea ceb rst : Bit4) (ada adb di : Array Bit4) :
    (sdpx9bNext st cea ceb rst ada adb di).bpReg.size = 9 := by
  unfold sdpx9bNext; dsimp only
  cases rst <;> try simp [Bit4.allX]
  cases ceb <;> try simp [hbp]
  cases Bit4.bitsToOptionNat (adb.extract 3 14) <;> simp

theorem sdpx9bNext_mono {s1 s2 : Sdpx9bState}
    (hm : Bit4.arrayLe s1.mem s2.mem) (hbp : Bit4.arrayLe s1.bpReg s2.bpReg)
    (hm2 : s2.mem.size = 18432) (hbp2 : s2.bpReg.size = 9)
    {cea1 cea2 ceb1 ceb2 rst1 rst2 : Bit4}
    {ada1 ada2 adb1 adb2 di1 di2 : Array Bit4}
    (hcea : cea1 ≤ cea2) (hceb : ceb1 ≤ ceb2) (hrst : rst1 ≤ rst2)
    (hada : Bit4.arrayLe ada1 ada2) (hadb : Bit4.arrayLe adb1 adb2) (hdi : Bit4.arrayLe di1 di2) :
    Bit4.arrayLe (sdpx9bNext s1 cea1 ceb1 rst1 ada1 adb1 di1).mem
                 (sdpx9bNext s2 cea2 ceb2 rst2 ada2 adb2 di2).mem ∧
    Bit4.arrayLe (sdpx9bNext s1 cea1 ceb1 rst1 ada1 adb1 di1).bpReg
                 (sdpx9bNext s2 cea2 ceb2 rst2 ada2 adb2 di2).bpReg := by
  constructor
  · unfold sdpx9bNext; dsimp only
    cases cea1 with
    | zero => rw [Bit4.eq_of_zero_le hcea]; exact hm
    | one =>
      rw [Bit4.eq_of_one_le hcea]
      cases h1 : Bit4.bitsToOptionNat (ada1.extract 3 14) with
      | none =>
        exact Bit4.allX_arrayLe (by
          cases Bit4.bitsToOptionNat (ada2.extract 3 14) <;>
            simp [Bit4.allX, sdpbWriteRange, sdpbWriteRangeAux_size, hm2])
      | some wordIdx =>
        rw [bitsToOptionNat_mono (arrayLe_extract hada 3 14) h1]
        exact sdpbWriteRangeAux_mono hm hdi (wordIdx * 9) 0 0 9
    | x | z =>
      exact Bit4.allX_arrayLe (sdpx9bNext_mem_size s2 hm2 cea2 ceb2 rst2 ada2 adb2 di2)
  · unfold sdpx9bNext; dsimp only
    cases rst1 with
    | one => rw [Bit4.eq_of_one_le hrst]; exact Bit4.arrayLe_refl _
    | zero =>
      rw [Bit4.eq_of_zero_le hrst]
      cases ceb1 with
      | zero => rw [Bit4.eq_of_zero_le hceb]; exact hbp
      | one =>
        rw [Bit4.eq_of_one_le hceb]
        cases h1 : Bit4.bitsToOptionNat (adb1.extract 3 14) with
        | none =>
          exact Bit4.allX_arrayLe (by
            cases Bit4.bitsToOptionNat (adb2.extract 3 14) <;> simp [Bit4.allX])
        | some wordIdx =>
          rw [bitsToOptionNat_mono (arrayLe_extract hadb 3 14) h1]
          exact arrayLe_ofFn fun i => arrayLe_getD hm _
      | x | z =>
        exact Bit4.allX_arrayLe (by
          cases ceb2 <;> try simp [Bit4.allX, hbp2]
          cases Bit4.bitsToOptionNat (adb2.extract 3 14) <;> simp)
    | x | z =>
      exact Bit4.allX_arrayLe (sdpx9bNext_bp_size s2 hbp2 cea2 ceb2 rst2 ada2 adb2 di2)

theorem dspNext_sizes (wa wb : Nat) (st : DspRegState)
    (ha : st.regA.size = wa) (hb : st.regB.size = wb)
    (ce rst : Bit4) (a b : Array Bit4) (has : a.size = wa) (hbs : b.size = wb) :
    (dspNext wa wb st ce rst a b).regA.size = wa ∧ (dspNext wa wb st ce rst a b).regB.size = wb := by
  unfold dspNext
  cases rst <;> try simp [dspAllX, Bit4.allX]
  cases ce <;> simp [ha, hb, has, hbs]

theorem dspNext_mono (wa wb : Nat) {s1 s2 : DspRegState}
    (ha : Bit4.arrayLe s1.regA s2.regA) (hb : Bit4.arrayLe s1.regB s2.regB)
    (ha2 : s2.regA.size = wa) (hb2 : s2.regB.size = wb)
    {ce1 ce2 rst1 rst2 : Bit4} {a1 a2 b1 b2 : Array Bit4}
    (hce : ce1 ≤ ce2) (hrst : rst1 ≤ rst2)
    (hina : Bit4.arrayLe a1 a2) (hinb : Bit4.arrayLe b1 b2)
    (ha2s : a2.size = wa) (hb2s : b2.size = wb) :
    Bit4.arrayLe (dspNext wa wb s1 ce1 rst1 a1 b1).regA (dspNext wa wb s2 ce2 rst2 a2 b2).regA ∧
    Bit4.arrayLe (dspNext wa wb s1 ce1 rst1 a1 b1).regB (dspNext wa wb s2 ce2 rst2 a2 b2).regB := by
  have hsz := dspNext_sizes wa wb s2 ha2 hb2 ce2 rst2 a2 b2 ha2s hb2s
  unfold dspNext
  cases rst1 with
  | one => rw [Bit4.eq_of_one_le hrst]; exact ⟨Bit4.arrayLe_refl _, Bit4.arrayLe_refl _⟩
  | zero =>
    rw [Bit4.eq_of_zero_le hrst]
    cases ce1 with
    | zero => rw [Bit4.eq_of_zero_le hce]; exact ⟨ha, hb⟩
    | one  => rw [Bit4.eq_of_one_le hce]; exact ⟨hina, hinb⟩
    | x | z =>
      cases ce2 <;> simp [dspAllX, Bit4.allX_arrayLe, Bit4.arrayLe_refl, ha2, hb2, ha2s, hb2s]
  | x | z =>
    exact ⟨Bit4.allX_arrayLe hsz.1, Bit4.allX_arrayLe hsz.2⟩

/-! ## Netlist Evaluator Monotonicity -/

theorem evalCombCell_mono {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2) (cell : CombCell) :
    Bit4.arrayLe (evalCombCell s1 w1 cell) (evalCombCell s2 w2 cell) := by
  have hwsz : w1.size = w2.size := hw.1
  cases cell with
  | vcc out =>
    simp only [evalCombCell, ← hwsz]; split
    · exact arrayLe_set! hw out (Bit4.le_refl .one)
    · exact hw
  | gnd out =>
    simp only [evalCombCell, ← hwsz]; split
    · exact arrayLe_set! hw out (Bit4.le_refl .zero)
    · exact hw
  | buf out inp =>
    simp only [evalCombCell, ← hwsz]; split
    · exact arrayLe_set! hw out (arrayLe_getD hw inp)
    · exact hw
  | inv out inp =>
    simp only [evalCombCell, ← hwsz]; split
    · exact arrayLe_set! hw out (Bit4.not_mono (arrayLe_getD hw inp))
    · exact hw
  | lut2 init out i0 i1 =>
    simp only [evalCombCell, ← hwsz]; split
    · exact arrayLe_set! hw out (Bit4.lut2_mono init (arrayLe_getD hw i0) (arrayLe_getD hw i1))
    · exact hw
  | lut3 init out i0 i1 i2 =>
    simp only [evalCombCell, ← hwsz]; split
    · exact arrayLe_set! hw out (Bit4.lut3_mono init (arrayLe_getD hw i0) (arrayLe_getD hw i1) (arrayLe_getD hw i2))
    · exact hw
  | lut4 init out i0 i1 i2 i3 =>
    simp only [evalCombCell, ← hwsz]; split
    · exact arrayLe_set! hw out (Bit4.lut4_mono init (arrayLe_getD hw i0) (arrayLe_getD hw i1) (arrayLe_getD hw i2) (arrayLe_getD hw i3))
    · exact hw
  | mux2 out i0 i1 s0 =>
    simp only [evalCombCell, ← hwsz]; split
    · exact arrayLe_set! hw out (Bit4.mux2_mono (arrayLe_getD hw i0) (arrayLe_getD hw i1) (arrayLe_getD hw s0))
    · exact hw
  | alu mode sum cout i0 i1 i3 cin =>
    simp only [evalCombCell]
    have halu := evalAlu_mono mode (arrayLe_getD hw i0) (arrayLe_getD hw i1) (arrayLe_getD hw i3) (arrayLe_getD hw cin)
    have hset : ∀ {u1 u2 : Array Bit4} (hu : Bit4.arrayLe u1 u2) (idx : Nat) {v1 v2 : Bit4} (_ : v1 ≤ v2),
        Bit4.arrayLe (if idx < u1.size then u1.set! idx v1 else u1)
                     (if idx < u2.size then u2.set! idx v2 else u2) := by
      intro u1 u2 hu idx v1 v2 hv
      have husz : u1.size = u2.size := hu.1
      by_cases hlt : idx < u1.size
      · have hlt2 : idx < u2.size := by omega
        simp only [hlt, hlt2, ↓reduceIte]
        exact arrayLe_set! hu idx hv
      · have hlt2 : ¬ idx < u2.size := by omega
        simp only [hlt, hlt2, ↓reduceIte]
        exact hu
    exact hset (hset hw sum halu.1) cout halu.2
  | mult12 dout a b =>
    simp only [evalCombCell]
    exact setWires_mono hw dout (signedMul4_mono 12 12 24 (getWires_mono hw a) (getWires_mono hw b))
  | ram16Rd ramIdx dout rad =>
    simp only [evalCombCell]
    have hm : Bit4.arrayLe (s1.ram16s.getD ramIdx (Bit4.allX 64)) (s2.ram16s.getD ramIdx (Bit4.allX 64)) := by
      rcases hs with ⟨_, hsz, hget, _⟩
      by_cases hi : ramIdx < s1.ram16s.size
      · have hi2 : ramIdx < s2.ram16s.size := by omega
        simp only [Array.getD, hi, hi2, ↓reduceDIte]; exact hget ramIdx hi hi2
      · have hi2 : ¬ ramIdx < s2.ram16s.size := by omega
        simp only [Array.getD, hi, hi2, ↓reduceDIte]; exact Bit4.arrayLe_refl _
    exact setWires_mono hw dout (ram16Read_mono hm (getWires_mono hw rad))
  | mult27Rd dspIdx dout =>
    simp only [evalCombCell]
    have hdsp : Bit4.arrayLe (s1.dsps.getD dspIdx (dspAllX 27 36)).regA (s2.dsps.getD dspIdx (dspAllX 27 36)).regA ∧
                Bit4.arrayLe (s1.dsps.getD dspIdx (dspAllX 27 36)).regB (s2.dsps.getD dspIdx (dspAllX 27 36)).regB := by
      rcases hs with ⟨_, _, _, _, _, _, _, _, _, hsz, hget⟩
      by_cases hi : dspIdx < s1.dsps.size
      · have hi2 : dspIdx < s2.dsps.size := by omega
        simp only [Array.getD, hi, hi2, ↓reduceDIte]; exact hget dspIdx hi hi2
      · have hi2 : ¬ dspIdx < s2.dsps.size := by omega
        simp only [Array.getD, hi, hi2, ↓reduceDIte]; exact ⟨Bit4.arrayLe_refl _, Bit4.arrayLe_refl _⟩
    exact setWires_mono hw dout (signedMul4_mono 27 36 63 hdsp.1 hdsp.2)
  | multAluRd dspIdx dout =>
    simp only [evalCombCell]
    have hdsp : Bit4.arrayLe (s1.dsps.getD dspIdx (dspAllX 27 18)).regA (s2.dsps.getD dspIdx (dspAllX 27 18)).regA ∧
                Bit4.arrayLe (s1.dsps.getD dspIdx (dspAllX 27 18)).regB (s2.dsps.getD dspIdx (dspAllX 27 18)).regB := by
      rcases hs with ⟨_, _, _, _, _, _, _, _, _, hsz, hget⟩
      by_cases hi : dspIdx < s1.dsps.size
      · have hi2 : dspIdx < s2.dsps.size := by omega
        simp only [Array.getD, hi, hi2, ↓reduceDIte]; exact hget dspIdx hi hi2
      · have hi2 : ¬ dspIdx < s2.dsps.size := by omega
        simp only [Array.getD, hi, hi2, ↓reduceDIte]; exact ⟨Bit4.arrayLe_refl _, Bit4.arrayLe_refl _⟩
    exact setWires_mono hw dout (signedMul4_mono 27 18 48 hdsp.1 hdsp.2)

theorem evalCombAll_mono (net : Netlist) {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2) :
    Bit4.arrayLe (evalCombAll net s1 w1) (evalCombAll net s2 w2) := by
  unfold evalCombAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  generalize net.combCells.toList = cs
  induction cs generalizing w1 w2 with
  | nil => exact hw
  | cons c cs ih =>
    simp only [List.foldl_cons]
    exact ih (evalCombCell_mono hs hw c)

theorem seedInputs_mono {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    (inputs : Array (WireId × Bit4)) :
    Bit4.arrayLe (seedInputs w1 inputs) (seedInputs w2 inputs) := by
  unfold seedInputs
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  generalize inputs.toList = ins
  induction ins generalizing w1 w2 with
  | nil => exact hw
  | cons p ins ih =>
    simp only [List.foldl_cons]
    have hsz : w1.size = w2.size := hw.1
    rw [← hsz]; split
    · exact ih (arrayLe_set! hw p.1 (Bit4.le_refl p.2))
    · exact ih hw

theorem seedDffsAux_mono (net : Netlist) {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2) (i rem : Nat) :
    Bit4.arrayLe (seedDffsAux net s1 w1 i rem) (seedDffsAux net s2 w2 i rem) := by
  induction rem generalizing w1 w2 i with
  | zero => exact hw
  | succ rem ih =>
    simp only [seedDffsAux]
    have hsz : w1.size = w2.size := hw.1
    rw [← hsz]; split
    · exact ih (arrayLe_set! hw _ (arrayLe_getD hs.1 i)) (i + 1)
    · exact ih hw (i + 1)

theorem seedPromsAux_mono (net : Netlist) {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2) (i rem : Nat) :
    Bit4.arrayLe (seedPromsAux net s1 w1 i rem) (seedPromsAux net s2 w2 i rem) := by
  induction rem generalizing w1 w2 i with
  | zero => exact hw
  | succ rem ih =>
    simp only [seedPromsAux]
    have hbp : Bit4.arrayLe (s1.promBps.getD i (Bit4.allX (net.proms.getD i default).bitWidth))
                            (s2.promBps.getD i (Bit4.allX (net.proms.getD i default).bitWidth)) := by
      rcases hs with ⟨_, _, _, hsz, hget, _⟩
      by_cases hi : i < s1.promBps.size
      · have hi2 : i < s2.promBps.size := by omega
        simp only [Array.getD, hi, hi2, ↓reduceDIte]; exact hget i hi hi2
      · have hi2 : ¬ i < s2.promBps.size := by omega
        simp only [Array.getD, hi, hi2, ↓reduceDIte]; exact Bit4.arrayLe_refl _
    exact ih (setWires_mono hw _ hbp) (i + 1)

theorem seedSdpbsAux_mono (net : Netlist) {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2) (i rem : Nat) :
    Bit4.arrayLe (seedSdpbsAux net s1 w1 i rem) (seedSdpbsAux net s2 w2 i rem) := by
  induction rem generalizing w1 w2 i with
  | zero => exact hw
  | succ rem ih =>
    simp only [seedSdpbsAux]
    have hbp : Bit4.arrayLe (s1.sdpbs.getD i (sdpbAllX (net.sdpbs.getD i default).bitWidth)).bpReg
                            (s2.sdpbs.getD i (sdpbAllX (net.sdpbs.getD i default).bitWidth)).bpReg := by
      rcases hs with ⟨_, _, _, _, _, hsz, hget, _⟩
      by_cases hi : i < s1.sdpbs.size
      · have hi2 : i < s2.sdpbs.size := by omega
        simp only [Array.getD, hi, hi2, ↓reduceDIte]; exact (hget i hi hi2).2
      · have hi2 : ¬ i < s2.sdpbs.size := by omega
        simp only [Array.getD, hi, hi2, ↓reduceDIte]; exact Bit4.arrayLe_refl _
    exact ih (setWires_mono hw _ hbp) (i + 1)

theorem seedSdpx9bsAux_mono (net : Netlist) {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2) (i rem : Nat) :
    Bit4.arrayLe (seedSdpx9bsAux net s1 w1 i rem) (seedSdpx9bsAux net s2 w2 i rem) := by
  induction rem generalizing w1 w2 i with
  | zero => exact hw
  | succ rem ih =>
    simp only [seedSdpx9bsAux]
    have hbp : Bit4.arrayLe (s1.sdpx9bs.getD i sdpx9bAllX).bpReg
                            (s2.sdpx9bs.getD i sdpx9bAllX).bpReg := by
      rcases hs with ⟨_, _, _, _, _, _, _, hsz, hget, _⟩
      by_cases hi : i < s1.sdpx9bs.size
      · have hi2 : i < s2.sdpx9bs.size := by omega
        simp only [Array.getD, hi, hi2, ↓reduceDIte]; exact (hget i hi hi2).2
      · have hi2 : ¬ i < s2.sdpx9bs.size := by omega
        simp only [Array.getD, hi, hi2, ↓reduceDIte]; exact Bit4.arrayLe_refl _
    exact ih (setWires_mono hw _ hbp) (i + 1)

theorem applyAsyncPass_mono (net : Netlist) {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2) :
    StateLe (applyAsyncPass net s1 w1) (applyAsyncPass net s2 w2) := by
  rcases hs with ⟨hd, hr, hrs, hp, hps, hsb, hsbs, hx, hxs, hdsp, hdsps⟩
  refine ⟨?_, hr, hrs, hp, hps, hsb, hsbs, hx, hxs, hdsp, hdsps⟩
  unfold applyAsyncPass
  dsimp only
  apply arrayLe_ofFn
  intro i
  cases (net.dffs[i]!).kind with
  | dffce => exact dffAsyncPhase_mono false (arrayLe_getD hd i.val) (arrayLe_getD hw _)
  | dffpe => exact dffAsyncPhase_mono true  (arrayLe_getD hd i.val) (arrayLe_getD hw _)
  | dffre | dffse => exact arrayLe_getD hd i.val

theorem applyAsyncPass_shape (net : Netlist) {st : CircuitState} (h : StateShape net st)
    (wires : Array Bit4) :
    StateShape net (applyAsyncPass net st wires) := by
  rcases h with ⟨_, hr, hrs, hp, hps, hsb, hsbs, hx, hxs, hdsp, hdsps⟩
  exact ⟨by simp [applyAsyncPass], hr, hrs, hp, hps, hsb, hsbs, hx, hxs, hdsp, hdsps⟩

theorem evalCombWithInputs_mono (net : Netlist) {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    (inputs : Array (WireId × Bit4)) :
    StateLe (evalCombWithInputs net s1 inputs).1 (evalCombWithInputs net s2 inputs).1 ∧
    Bit4.arrayLe (evalCombWithInputs net s1 inputs).2 (evalCombWithInputs net s2 inputs).2 := by
  unfold evalCombWithInputs
  dsimp only
  have h0 : Bit4.arrayLe
      (evalCombAll net s1 (seedDffs net s1 (seedInputs (Bit4.allX net.numWires) inputs)))
      (evalCombAll net s2 (seedDffs net s2 (seedInputs (Bit4.allX net.numWires) inputs))) :=
    evalCombAll_mono net hs (seedDffsAux_mono net hs (seedInputs_mono (Bit4.arrayLe_refl _) inputs) 0 _)
  have ha := applyAsyncPass_mono net hs h0
  refine ⟨ha, ?_⟩
  apply evalCombAll_mono net ha
  apply seedSdpx9bsAux_mono net ha
  apply seedSdpbsAux_mono net ha
  apply seedPromsAux_mono net ha
  apply seedDffsAux_mono net ha
  exact seedInputs_mono (Bit4.arrayLe_refl _) inputs

/-- Well-formedness of DSP pin widths in a `Netlist`. -/
def NetlistDspWellFormed (net : Netlist) : Prop :=
  ∀ i (h : i < net.dsps.size), net.dsps[i].a.size = net.dsps[i].wa ∧ net.dsps[i].b.size = net.dsps[i].wb

theorem stepSeqEdge_mono (net : Netlist) (hwf : NetlistDspWellFormed net) (roms : Array (Array Nat))
    {s1 s2 : CircuitState} (hs : StateLe s1 s2) (hsh2 : StateShape net s2)
    {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2) (edgeNeg : Bool) :
    StateLe (stepSeqEdge net roms s1 w1 edgeNeg) (stepSeqEdge net roms s2 w2 edgeNeg) := by
  rcases hs with ⟨hd, hr, hrs, hp, hps, hsb, hsbs, hx, hxs, hdsp, hdsps⟩
  rcases hsh2 with ⟨_, hr2, hrs2, hp2, hps2, hsb2, hsbs2, hx2, hxs2, hdsp2, hdsps2⟩
  have hDff : Bit4.arrayLe
      (Array.ofFn (n := net.dffs.size) fun i =>
        let dff := net.dffs[i]!
        let q := s1.dffs.getD i.val .x
        let d := w1.getD dff.d .x
        let ce := w1.getD dff.ce .x
        let ctrl := w1.getD dff.ctrl .x
        if dff.negEdge == edgeNeg then
          match dff.kind with
          | .dffre => dffSyncNext false q d ce ctrl
          | .dffse => dffSyncNext true  q d ce ctrl
          | .dffce => dffAsyncRise false q d ce ctrl
          | .dffpe => dffAsyncRise true  q d ce ctrl
        else
          match dff.kind with
          | .dffce => dffAsyncPhase false q ctrl
          | .dffpe => dffAsyncPhase true  q ctrl
          | _      => q)
      (Array.ofFn (n := net.dffs.size) fun i =>
        let dff := net.dffs[i]!
        let q := s2.dffs.getD i.val .x
        let d := w2.getD dff.d .x
        let ce := w2.getD dff.ce .x
        let ctrl := w2.getD dff.ctrl .x
        if dff.negEdge == edgeNeg then
          match dff.kind with
          | .dffre => dffSyncNext false q d ce ctrl
          | .dffse => dffSyncNext true  q d ce ctrl
          | .dffce => dffAsyncRise false q d ce ctrl
          | .dffpe => dffAsyncRise true  q d ce ctrl
        else
          match dff.kind with
          | .dffce => dffAsyncPhase false q ctrl
          | .dffpe => dffAsyncPhase true  q ctrl
          | _      => q) := by
    apply arrayLe_ofFn; intro i
    dsimp only
    split
    · cases (net.dffs[i]!).kind with
      | dffre => exact dffSyncNext_mono false (arrayLe_getD hd i.val) (arrayLe_getD hw _) (arrayLe_getD hw _) (arrayLe_getD hw _)
      | dffse => exact dffSyncNext_mono true  (arrayLe_getD hd i.val) (arrayLe_getD hw _) (arrayLe_getD hw _) (arrayLe_getD hw _)
      | dffce => exact dffAsyncRise_mono false (arrayLe_getD hd i.val) (arrayLe_getD hw _) (arrayLe_getD hw _) (arrayLe_getD hw _)
      | dffpe => exact dffAsyncRise_mono true  (arrayLe_getD hd i.val) (arrayLe_getD hw _) (arrayLe_getD hw _) (arrayLe_getD hw _)
    · cases (net.dffs[i]!).kind with
      | dffce => exact dffAsyncPhase_mono false (arrayLe_getD hd i.val) (arrayLe_getD hw _)
      | dffpe => exact dffAsyncPhase_mono true  (arrayLe_getD hd i.val) (arrayLe_getD hw _)
      | dffre | dffse => exact arrayLe_getD hd i.val
  unfold stepSeqEdge
  cases edgeNeg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hDff, by simp, ?_, by simp, ?_, by simp, ?_, by simp, ?_, by simp, ?_⟩
    · intro i h1 h2
      simp only [Array.getElem_ofFn]
      have hi1 : i < s1.ram16s.size := by simp at h1; omega
      have hi2 : i < s2.ram16s.size := by omega
      have hmem : Bit4.arrayLe (s1.ram16s.getD i (Bit4.allX 64)) (s2.ram16s.getD i (Bit4.allX 64)) := by
        simp only [Array.getD, hi1, hi2, ↓reduceDIte]; exact hrs i hi1 hi2
      have hmsz : (s2.ram16s.getD i (Bit4.allX 64)).size = 64 := by
        simp only [Array.getD, hi2, ↓reduceDIte]; exact hrs2 i hi2
      exact ram16Write_mono hmem hmsz (arrayLe_getD hw _) (getWires_mono hw _) (getWires_mono hw _)
    · intro i h1 h2
      simp only [Array.getElem_ofFn]
      have hiN : i < net.proms.size := by simp at h1; exact h1
      have hi1 : i < s1.promBps.size := by omega
      have hi2 : i < s2.promBps.size := by omega
      have hbp : Bit4.arrayLe (s1.promBps.getD i (Bit4.allX (net.proms[i]!).bitWidth))
                              (s2.promBps.getD i (Bit4.allX (net.proms[i]!).bitWidth)) := by
        simp only [Array.getD, hi1, hi2, ↓reduceDIte]; exact hps i hi1 hi2
      have hbpsz : (s2.promBps.getD i (Bit4.allX (net.proms[i]!).bitWidth)).size = (net.proms[i]!).bitWidth := by
        simp only [Array.getD, hi2, ↓reduceDIte, getElem!_pos net.proms i hiN]; exact hps2 i hi2 hiN
      exact promNext_mono _ _ hbp hbpsz (arrayLe_getD hw _) (arrayLe_getD hw _) (getWires_mono hw _)
    · intro i h1 h2
      simp only [Array.getElem_ofFn]
      have hiN : i < net.sdpbs.size := by simp at h1; exact h1
      have hi1 : i < s1.sdpbs.size := by omega
      have hi2 : i < s2.sdpbs.size := by omega
      have hsub : Bit4.arrayLe (s1.sdpbs.getD i (sdpbAllX (net.sdpbs[i]!).bitWidth)).mem
                               (s2.sdpbs.getD i (sdpbAllX (net.sdpbs[i]!).bitWidth)).mem ∧
                  Bit4.arrayLe (s1.sdpbs.getD i (sdpbAllX (net.sdpbs[i]!).bitWidth)).bpReg
                               (s2.sdpbs.getD i (sdpbAllX (net.sdpbs[i]!).bitWidth)).bpReg := by
        simp only [Array.getD, hi1, hi2, ↓reduceDIte]; exact hsbs i hi1 hi2
      have hsz2 : (s2.sdpbs.getD i (sdpbAllX (net.sdpbs[i]!).bitWidth)).mem.size = 16384 ∧
                  (s2.sdpbs.getD i (sdpbAllX (net.sdpbs[i]!).bitWidth)).bpReg.size = (net.sdpbs[i]!).bitWidth := by
        simp only [Array.getD, hi2, ↓reduceDIte, getElem!_pos net.sdpbs i hiN]; exact hsbs2 i hi2 hiN
      exact sdpbNext_mono _ hsub.1 hsub.2 hsz2.1 hsz2.2
        (arrayLe_getD hw _) (arrayLe_getD hw _) (arrayLe_getD hw _)
        (getWires_mono hw _) (getWires_mono hw _) (getWires_mono hw _)
    · intro i h1 h2
      simp only [Array.getElem_ofFn]
      have hiN : i < net.sdpx9bs.size := by simp at h1; exact h1
      have hi1 : i < s1.sdpx9bs.size := by omega
      have hi2 : i < s2.sdpx9bs.size := by omega
      have hsub : Bit4.arrayLe (s1.sdpx9bs.getD i sdpx9bAllX).mem (s2.sdpx9bs.getD i sdpx9bAllX).mem ∧
                  Bit4.arrayLe (s1.sdpx9bs.getD i sdpx9bAllX).bpReg (s2.sdpx9bs.getD i sdpx9bAllX).bpReg := by
        simp only [Array.getD, hi1, hi2, ↓reduceDIte]; exact hxs i hi1 hi2
      have hsz2 : (s2.sdpx9bs.getD i sdpx9bAllX).mem.size = 18432 ∧
                  (s2.sdpx9bs.getD i sdpx9bAllX).bpReg.size = 9 := by
        simp only [Array.getD, hi2, ↓reduceDIte]; exact hxs2 i hi2
      exact sdpx9bNext_mono hsub.1 hsub.2 hsz2.1 hsz2.2
        (arrayLe_getD hw _) (arrayLe_getD hw _) (arrayLe_getD hw _)
        (getWires_mono hw _) (getWires_mono hw _) (getWires_mono hw _)
    · intro i h1 h2
      simp only [Array.getElem_ofFn]
      have hiN : i < net.dsps.size := by simp at h1; exact h1
      have hi1 : i < s1.dsps.size := by omega
      have hi2 : i < s2.dsps.size := by omega
      have hsub : Bit4.arrayLe (s1.dsps.getD i (dspAllX (net.dsps[i]!).wa (net.dsps[i]!).wb)).regA
                               (s2.dsps.getD i (dspAllX (net.dsps[i]!).wa (net.dsps[i]!).wb)).regA ∧
                  Bit4.arrayLe (s1.dsps.getD i (dspAllX (net.dsps[i]!).wa (net.dsps[i]!).wb)).regB
                               (s2.dsps.getD i (dspAllX (net.dsps[i]!).wa (net.dsps[i]!).wb)).regB := by
        simp only [Array.getD, hi1, hi2, ↓reduceDIte]; exact hdsps i hi1 hi2
      have hsz2 : (s2.dsps.getD i (dspAllX (net.dsps[i]!).wa (net.dsps[i]!).wb)).regA.size = (net.dsps[i]!).wa ∧
                  (s2.dsps.getD i (dspAllX (net.dsps[i]!).wa (net.dsps[i]!).wb)).regB.size = (net.dsps[i]!).wb := by
        simp only [Array.getD, hi2, ↓reduceDIte, getElem!_pos net.dsps i hiN]; exact hdsps2 i hi2 hiN
      have hwfI := hwf i hiN
      exact dspNext_mono _ _ hsub.1 hsub.2 hsz2.1 hsz2.2
        (arrayLe_getD hw _) (arrayLe_getD hw _) (getWires_mono hw _) (getWires_mono hw _)
        (by simp [getWires, getElem!_pos net.dsps i hiN, hwfI.1])
        (by simp [getWires, getElem!_pos net.dsps i hiN, hwfI.2])
  · simp only [↓reduceIte]
    exact ⟨hDff, hr, hrs, hp, hps, hsb, hsbs, hx, hxs, hdsp, hdsps⟩

/-- **Master 4-State Netlist Monotonicity Theorem**:
    For ANY `net` with well-formed DSP pin widths, ANY `roms`, ANY `inputs`,
    and ANY two states `s1 ≤ s2` (with `StateShape net s2`),
    one observed rising clock edge preserves `StateLe` on the next state and
    `Bit4.arrayLe` on BOTH the pre-edge and post-edge wire snapshots! -/
theorem evalObservedRise_mono (net : Netlist) (hwf : NetlistDspWellFormed net)
    (roms : Array (Array Nat)) {s1 s2 : CircuitState}
    (hs : StateLe s1 s2) (hsh2 : StateShape net s2)
    (inputs : Array (WireId × Bit4)) :
    let r1 := evalObservedRise net roms s1 inputs
    let r2 := evalObservedRise net roms s2 inputs
    StateLe r1.1 r2.1 ∧ Bit4.arrayLe r1.2.1 r2.2.1 ∧ Bit4.arrayLe r1.2.2 r2.2.2 := by
  unfold evalObservedRise
  dsimp only
  have hLow := evalCombWithInputs_mono net hs inputs
  have hshLow2 : StateShape net (evalCombWithInputs net s2 inputs).1 := by
    unfold evalCombWithInputs; exact applyAsyncPass_shape net hsh2 _
  have hHigh := stepSeqEdge_mono net hwf roms hLow.1 hshLow2 hLow.2 false
  have hPost := evalCombWithInputs_mono net hHigh inputs
  exact ⟨hPost.1, hLow.2, hPost.2⟩

/-- Corollary: any wire that evaluates to a concrete binary value (`ofBool v`) from
    `allXState net` MUST evaluate to that exact `ofBool v` from EVERY arbitrary
    well-shaped `CircuitState` `powerup`! -/
theorem allX_pre_wire_forces_all_powerups (net : Netlist) (hwf : NetlistDspWellFormed net)
    (roms : Array (Array Nat)) (inputs : Array (WireId × Bit4)) (wid : WireId) (v : Bool)
    (hallX : (evalObservedRise net roms (allXState net) inputs).2.1.getD wid .x = Bit4.ofBool v)
    (powerup : CircuitState) (hsh : StateShape net powerup) :
    (evalObservedRise net roms powerup inputs).2.1.getD wid .x = Bit4.ofBool v := by
  have hm := (evalObservedRise_mono net hwf roms (allXState_le net powerup hsh) hsh inputs).2.1
  have hle := arrayLe_getD hm wid
  rw [hallX] at hle
  exact Bit4.ofBool_le_eq hle

theorem allX_post_wire_forces_all_powerups (net : Netlist) (hwf : NetlistDspWellFormed net)
    (roms : Array (Array Nat)) (inputs : Array (WireId × Bit4)) (wid : WireId) (v : Bool)
    (hallX : (evalObservedRise net roms (allXState net) inputs).2.2.getD wid .x = Bit4.ofBool v)
    (powerup : CircuitState) (hsh : StateShape net powerup) :
    (evalObservedRise net roms powerup inputs).2.2.getD wid .x = Bit4.ofBool v := by
  have hm := (evalObservedRise_mono net hwf roms (allXState_le net powerup hsh) hsh inputs).2.2
  have hle := arrayLe_getD hm wid
  rw [hallX] at hle
  exact Bit4.ofBool_le_eq hle

theorem allX_dff_forces_all_powerups (net : Netlist) (hwf : NetlistDspWellFormed net)
    (roms : Array (Array Nat)) (inputs : Array (WireId × Bit4)) (dffIdx : Nat) (v : Bool)
    (hallX : (evalObservedRise net roms (allXState net) inputs).1.dffs.getD dffIdx .x = Bit4.ofBool v)
    (powerup : CircuitState) (hsh : StateShape net powerup) :
    (evalObservedRise net roms powerup inputs).1.dffs.getD dffIdx .x = Bit4.ofBool v := by
  have hm := (evalObservedRise_mono net hwf roms (allXState_le net powerup hsh) hsh inputs).1.1
  have hle := arrayLe_getD hm dffIdx
  rw [hallX] at hle
  exact Bit4.ofBool_le_eq hle

end Stories260k.Proof.Monotonicity
