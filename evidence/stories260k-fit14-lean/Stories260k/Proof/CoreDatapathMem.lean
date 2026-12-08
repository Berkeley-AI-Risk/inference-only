/-
  Gate-level sequential memory refinement & observer contact bridge for `stories260k_core`
  inside the flattened 16,102-wire `serviceNetlist`:
    1. Pure-kernel 1-cycle update lemmas for Gowin `DFFRE`, `RAM16SDP4`, `SDPB` (bw=1/16/32),
       and `pROM` (bw=1/16), bridging directly to `RomBinding.decodeRotaryWord` and
       `RomBinding.decodeWeightWord`.
    2. Verified `native_decide` pin checkers for ALL 22 `serviceRam16s`, ALL 87 `serviceSdpbs`,
       ALL 161 `serviceProms[0..160]`, and ALL 21 core datapath DFF banks (928 DFFs).
    3. Exact observer helpers bridging `wireBitsEq` → `evalProbeWord` / `laneWord` /
       `logextInt` / `logheadNat`.
-/

import Stories260k.Bit4
import Stories260k.Primitives
import Stories260k.Netlist
import Stories260k.Observer
import Stories260k.Proof.ConeEngine
import Stories260k.Proof.AssertedReset
import Stories260k.Proof.RomBinding
import Stories260k.Proof.CoreControl
import Stories260k.Proof.CoreDatapathCones
import Stories260k.Proof.CoreDatapathMux

namespace Stories260k.Proof.CoreDatapathMem

open Stories260k Stories260k.Primitives Stories260k.Netlist Stories260k.Spec
open Stories260k.Generated.RomData Stories260k.Generated.Service Stories260k.Generated.ObserverContacts
open Stories260k.Observer
open Stories260k.Proof.Monotonicity Stories260k.Proof.AssertedReset
open Stories260k.Proof.ConeEngine Stories260k.Proof.RomBinding
open Stories260k.Proof.CoreControlCones Stories260k.Proof.CoreControl
open Stories260k.Proof.CoreDatapathCones Stories260k.Proof.CoreDatapathMux

private theorem ite_T {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_F {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (d : α) (hi : i < n) :
    (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [Array.getD, hi]

private theorem array_getD_of_lt {α : Type} (a : Array α) (i : Nat) (d : α) (h : i < a.size) :
    a.getD i d = a[i]'h := by
  simp [Array.getD, h]

private theorem array_getD_of_not_lt {α : Type} (a : Array α) (i : Nat) (d : α) (h : ¬ i < a.size) :
    a.getD i d = d := by
  simp [Array.getD, h]

private theorem idx1_inj {bnk : Bank} {i j : Nat} (h : Addr.idx1 bnk i = Addr.idx1 bnk j) : i = j := by
  cases h; rfl

private theorem idx2_inj {bnk : Bank} {i1 j1 i2 j2 : Nat}
    (h : Addr.idx2 bnk i1 j1 = Addr.idx2 bnk i2 j2) : i1 = i2 ∧ j1 = j2 := by
  cases h; exact ⟨rfl, rfl⟩

private theorem applyAsyncPass_dff_dffre (net : Netlist) (s : CircuitState) (w : Array Bit4)
    (idx : Nat) (hi : idx < net.dffs.size) (hkind : (net.dffs[idx]'hi).kind = .dffre) :
    (applyAsyncPass net s w).dffs.getD idx .x = s.dffs.getD idx .x := by
  unfold applyAsyncPass
  simp only [Array.getD, Array.size_ofFn, hi, ↓reduceDIte]
  change (Array.ofFn (n := net.dffs.size) fun i =>
    let dff := net.dffs[i]!
    let q := s.dffs.getD i.val .x
    match dff.kind with
    | .dffce => dffAsyncPhase false q (w.getD dff.ctrl .x)
    | .dffpe => dffAsyncPhase true  q (w.getD dff.ctrl .x)
    | _      => q)[idx]'(by simp [hi]) = s.dffs.getD idx .x
  rw [Array.getElem_ofFn]
  have hdi : net.dffs[(⟨idx, hi⟩ : Fin net.dffs.size)]! = net.dffs[idx]'hi :=
    getElem!_pos net.dffs idx hi
  dsimp only
  rw [hdi, hkind]

/-! ## 1. `Bit4.bitsToOptionNat` & 1-Cycle Sequential Primitive Lemmas -/

private theorem bitsToOptionNatAux_of_ofBool (arr : Array Bit4) (rem acc : Nat)
    (hle : rem ≤ arr.size)
    (h : ∀ j, arr.size - rem ≤ j → j < arr.size → ∃ b : Bool, arr.getD j .x = Bit4.ofBool b) :
    ∃ v : Nat,
      Bit4.bitsToOptionNatAux arr (arr.size - rem) acc = some v ∧
      ∀ j, v.testBit j =
        if arr.size - rem ≤ j ∧ j < arr.size then acc.testBit j || (arr.getD j .x == .one)
        else acc.testBit j := by
  induction rem generalizing acc with
  | zero =>
    unfold Bit4.bitsToOptionNatAux
    simp only [Nat.sub_zero, Nat.lt_irrefl, ↓reduceDIte]
    refine ⟨acc, rfl, fun j => ?_⟩
    have hno : ¬ (arr.size ≤ j ∧ j < arr.size) := by omega
    simp only [hno, ↓reduceIte]
  | succ rem ih =>
    have hkLt : arr.size - (rem + 1) < arr.size := by omega
    have hnext : arr.size - (rem + 1) + 1 = arr.size - rem := by omega
    rcases h (arr.size - (rem + 1)) (by omega) hkLt with ⟨b, hb⟩
    have hget : arr[arr.size - (rem + 1)] = arr.getD (arr.size - (rem + 1)) .x := by
      simp [Array.getD, hkLt]
    unfold Bit4.bitsToOptionNatAux
    simp only [hkLt, ↓reduceDIte, hget, hb, hnext]
    cases b
    · simp only [Bit4.ofBool]
      rcases ih acc (by omega) (fun j hj1 hj2 => h j (by omega) hj2) with ⟨v, hvEq, hvBits⟩
      refine ⟨v, hvEq, fun j => ?_⟩
      rw [hvBits j]
      by_cases hEq : j = arr.size - (rem + 1)
      · subst hEq
        have hno : ¬ (arr.size - rem ≤ arr.size - (rem + 1) ∧ arr.size - (rem + 1) < arr.size) := by omega
        have hyes : arr.size - (rem + 1) ≤ arr.size - (rem + 1) ∧ arr.size - (rem + 1) < arr.size := by omega
        rw [ite_F hno, ite_T hyes, hb]
        have h01 : (Bit4.ofBool false == Bit4.one) = false := rfl
        rw [h01, Bool.or_false]
      · have hiff : (arr.size - rem ≤ j ∧ j < arr.size) ↔ (arr.size - (rem + 1) ≤ j ∧ j < arr.size) := by omega
        by_cases h1 : arr.size - rem ≤ j ∧ j < arr.size
        · rw [ite_T h1, ite_T (hiff.mp h1)]
        · rw [ite_F h1, ite_F (fun h2 => h1 (hiff.mpr h2))]
    · simp only [Bit4.ofBool]
      rcases ih (acc ||| (1 <<< (arr.size - (rem + 1)))) (by omega)
        (fun j hj1 hj2 => h j (by omega) hj2) with ⟨v, hvEq, hvBits⟩
      refine ⟨v, hvEq, fun j => ?_⟩
      rw [hvBits j, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hEq : j = arr.size - (rem + 1)
      · subst hEq
        have hno : ¬ (arr.size - rem ≤ arr.size - (rem + 1) ∧ arr.size - (rem + 1) < arr.size) := by omega
        have hyes : arr.size - (rem + 1) ≤ arr.size - (rem + 1) ∧ arr.size - (rem + 1) < arr.size := by omega
        rw [ite_F hno, ite_T hyes, hb]
        simp only [Nat.le_refl, decide_true, Bool.true_and, Nat.sub_self]
        have h10 : (1 : Nat).testBit 0 = true := rfl
        have h11 : (Bit4.ofBool true == Bit4.one) = true := rfl
        rw [h10, h11]
      · have hiff : (arr.size - rem ≤ j ∧ j < arr.size) ↔ (arr.size - (rem + 1) ≤ j ∧ j < arr.size) := by omega
        have hbit : (decide (arr.size - (rem + 1) ≤ j) && (1 : Nat).testBit (j - (arr.size - (rem + 1)))) = false := by
          by_cases hlt : arr.size - (rem + 1) ≤ j
          · have hpos : j - (arr.size - (rem + 1)) ≥ 1 := by omega
            have : (1 : Nat).testBit (j - (arr.size - (rem + 1))) = false := by
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
                  Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hpos))]
              rfl
            simp [this]
          · simp [hlt]
        rw [hbit, Bool.or_false]
        by_cases h1 : arr.size - rem ≤ j ∧ j < arr.size
        · rw [ite_T h1, ite_T (hiff.mp h1)]
        · rw [ite_F h1, ite_F (fun h2 => h1 (hiff.mpr h2))]

theorem bitsToOptionNat_of_ofBool_bv {n : Nat} (arr : Array Bit4) (bv : BitVec n)
    (hsz : arr.size = n) (h : ∀ k < n, arr.getD k .x = Bit4.ofBool (bv.getLsbD k)) :
    Bit4.bitsToOptionNat arr = some bv.toNat := by
  unfold Bit4.bitsToOptionNat
  have hsub : arr.size - arr.size = 0 := Nat.sub_self _
  rcases bitsToOptionNatAux_of_ofBool arr arr.size 0 (Nat.le_refl _)
    (fun j _ hj => ⟨bv.getLsbD j, h j (by omega)⟩) with ⟨v, hvEq, hvBits⟩
  rw [hsub] at hvEq hvBits
  rw [hvEq]
  congr 1
  apply Nat.eq_of_testBit_eq; intro j
  rw [hvBits j, Nat.zero_testBit]
  by_cases hj : j < n
  · have hcond : 0 ≤ j ∧ j < arr.size := by omega
    rw [ite_T hcond, Bool.false_or, h j hj]
    cases hbv : bv.getLsbD j <;> simp [BitVec.getLsbD] at hbv ⊢ <;> exact hbv.symm
  · have hcond : ¬ (0 ≤ j ∧ j < arr.size) := by omega
    rw [ite_F hcond]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le bv.isLt (Nat.pow_le_pow_right (by omega) (by omega)))]
    rfl

theorem bitsToOptionNat_of_ofBool_nat (arr : Array Bit4) (n v : Nat)
    (hsz : arr.size = n) (hv : v < 2 ^ n)
    (h : ∀ k < n, arr.getD k .x = Bit4.ofBool (v.testBit k)) :
    Bit4.bitsToOptionNat arr = some v := by
  have hbv := bitsToOptionNat_of_ofBool_bv arr (BitVec.ofNat n v) hsz fun k hk => by
    rw [h k hk, BitVec.getLsbD_ofNat]; simp [hk]
  rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

theorem getWires_size (W : Array Bit4) (wids : Array WireId) : (getWires W wids).size = wids.size := by
  simp [getWires]

theorem getWires_getD (W : Array Bit4) (wids : Array WireId) (k : Nat) (hk : k < wids.size) :
    (getWires W wids).getD k .x = W.getD (wids.getD k 0) .x := by
  simp [getWires, Array.getD, hk]

theorem bitsToOptionNat_getWires_bv {n : Nat} (W : Array Bit4) (wids : Array WireId) (bv : BitVec n)
    (hsz : wids.size = n) (heq : wireBitsEq W wids bv) :
    Bit4.bitsToOptionNat (getWires W wids) = some bv.toNat :=
  bitsToOptionNat_of_ofBool_bv (getWires W wids) bv (by rw [getWires_size, hsz]) fun k hk => by
    rw [getWires_getD W wids k (by omega)]; exact heq k hk

private theorem array_setIfInBounds_getD {α : Type} (a : Array α) (idx j : Nat) (v d : α)
    (hi : idx < a.size) (hj : j < a.size) :
    (a.set! idx v).getD j d = if j = idx then v else a.getD j d := by
  have hj' : j < (a.setIfInBounds idx v).size := by simpa using hj
  simp only [Array.set!, Array.getD, hj', hj, ↓reduceDIte]
  change (a.setIfInBounds idx v)[j] = if j = idx then v else a[j]
  rw [Array.getElem_setIfInBounds]
  by_cases hji : j = idx
  · subst hji; simp
  · simp [hji, Ne.symm hji]
  exact hj

/-- Pure-kernel 1-cycle update for `ram16Write` (`wre = .zero` holds, `wre = .one` writes 4-bit nibble). -/
theorem ram16Write_zero (mem : Array Bit4) (wad di : Array Bit4) :
    ram16Write mem .zero wad di = mem := rfl

theorem ram16Write_one_getD (mem : Array Bit4) (hsz : mem.size = 64)
    (wad di : Array Bit4) (addr : Nat) (hwad : Bit4.bitsToOptionNat wad = some addr)
    (e : Nat) (he : e < 16) (b : Nat) (hb : b < 4) :
    (ram16Write mem .one wad di).getD (e * 4 + b) .x =
      if e = addr % 16 then di.getD b .x else mem.getD (e * 4 + b) .x := by
  unfold ram16Write
  rw [hwad]
  dsimp only
  let base := addr % 16 * 4
  let m1 := mem.set! base (di.getD 0 .x)
  let m2 := m1.set! (base + 1) (di.getD 1 .x)
  let m3 := m2.set! (base + 2) (di.getD 2 .x)
  let m4 := m3.set! (base + 3) (di.getD 3 .x)
  change m4.getD (e * 4 + b) .x = _
  have h1 : m1.size = 64 := by simp [m1, hsz]
  have h2 : m2.size = 64 := by simp [m2, h1]
  have h3 : m3.size = 64 := by simp [m3, h2]
  rw [show m4.getD (e * 4 + b) .x = if e * 4 + b = base + 3 then di.getD 3 .x else m3.getD (e * 4 + b) .x from
        array_setIfInBounds_getD m3 (base + 3) (e * 4 + b) (di.getD 3 .x) .x (by omega) (by omega)]
  rw [show m3.getD (e * 4 + b) .x = if e * 4 + b = base + 2 then di.getD 2 .x else m2.getD (e * 4 + b) .x from
        array_setIfInBounds_getD m2 (base + 2) (e * 4 + b) (di.getD 2 .x) .x (by omega) (by omega)]
  rw [show m2.getD (e * 4 + b) .x = if e * 4 + b = base + 1 then di.getD 1 .x else m1.getD (e * 4 + b) .x from
        array_setIfInBounds_getD m1 (base + 1) (e * 4 + b) (di.getD 1 .x) .x (by omega) (by omega)]
  rw [show m1.getD (e * 4 + b) .x = if e * 4 + b = base then di.getD 0 .x else mem.getD (e * 4 + b) .x from
        array_setIfInBounds_getD mem base (e * 4 + b) (di.getD 0 .x) .x (by omega) (by omega)]
  by_cases hEq : e = addr % 16
  · subst hEq
    match b with
    | 0 => simp [base]
    | 1 => simp [base]
    | 2 => simp [base]
    | 3 => simp [base]
    | _ + 4 => omega
  · have hne0 : e * 4 + b ≠ base := by omega
    have hne1 : e * 4 + b ≠ base + 1 := by omega
    have hne2 : e * 4 + b ≠ base + 2 := by omega
    have hne3 : e * 4 + b ≠ base + 3 := by omega
    simp [hEq, hne0, hne1, hne2, hne3]

theorem ram16Read_getD (mem : Array Bit4) (rad : Array Bit4) (addr : Nat)
    (hrad : Bit4.bitsToOptionNat rad = some addr) (b : Nat) (hb : b < 4) :
    (ram16Read mem rad).getD b .x = mem.getD ((addr % 16) * 4 + b) .x := by
  unfold ram16Read
  rw [hrad]
  match b with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => omega

private theorem sdpbWriteRangeAux_size (mem : Array Bit4) (base : Nat) (di : Array Bit4) (diOff k rem : Nat) :
    (sdpbWriteRangeAux mem base di diOff k rem).size = mem.size := by
  induction rem generalizing mem k with
  | zero => rfl
  | succ rem ih =>
    unfold sdpbWriteRangeAux
    rw [ih]
    split <;> simp [Array.set!]

private theorem sdpbWriteRangeAux_getD (mem : Array Bit4) (base : Nat) (di : Array Bit4) (diOff k rem idx : Nat)
    (hsz : mem.size = 16384) (hidx : idx < 16384) :
    (sdpbWriteRangeAux mem base di diOff k rem).getD idx .x =
      if base + k ≤ idx ∧ idx < base + k + rem then di.getD (diOff + (idx - base)) .x
      else mem.getD idx .x := by
  induction rem generalizing mem k with
  | zero =>
    unfold sdpbWriteRangeAux
    simp only [show ¬ (base + k ≤ idx ∧ idx < base + k + 0) by omega, ↓reduceIte]
  | succ rem ih =>
    unfold sdpbWriteRangeAux
    have hsz' : (if base + k < mem.size then mem.set! (base + k) (di.getD (diOff + k) .x) else mem).size = 16384 := by
      split <;> simp [Array.set!, hsz]
    rw [ih _ (k + 1) hsz']
    by_cases hhi : base + (k + 1) ≤ idx ∧ idx < base + (k + 1) + rem
    · have hfull : base + k ≤ idx ∧ idx < base + k + (rem + 1) := by omega
      rw [ite_T hhi, ite_T hfull]
    · rw [ite_F hhi]
      by_cases heq : idx = base + k
      · subst heq
        have hlt : base + k < mem.size := by omega
        have hyes : base + k ≤ base + k ∧ base + k < base + k + (rem + 1) := by omega
        rw [ite_T hlt, ite_T hyes]
        rw [array_setIfInBounds_getD mem (base + k) (base + k) (di.getD (diOff + k) .x) Bit4.x hlt hlt]
        rw [ite_T rfl]
        exact congrArg (fun j => di.getD j Bit4.x) (by omega)
      · have hno : ¬ (base + k ≤ idx ∧ idx < base + k + (rem + 1)) := by omega
        rw [ite_F hno]
        split
        · rename_i hlt
          rw [array_setIfInBounds_getD mem (base + k) idx (di.getD (diOff + k) .x) Bit4.x hlt (by omega)]
          simp only [heq, ↓reduceIte]
        · rfl

theorem sdpbWriteRange_getD (mem : Array Bit4) (base : Nat) (di : Array Bit4) (diOff count idx : Nat)
    (hsz : mem.size = 16384) (hidx : idx < 16384) :
    (sdpbWriteRange mem base di diOff count).getD idx .x =
      if base ≤ idx ∧ idx < base + count then di.getD (diOff + (idx - base)) .x
      else mem.getD idx .x := by
  simpa [sdpbWriteRange] using sdpbWriteRangeAux_getD mem base di diOff 0 count idx hsz hidx

theorem sdpbWriteRange_size (mem : Array Bit4) (base : Nat) (di : Array Bit4) (diOff count : Nat) :
    (sdpbWriteRange mem base di diOff count).size = mem.size :=
  sdpbWriteRangeAux_size mem base di diOff 0 count

/-- Exact 1-cycle `sdpbNext` update for `bitWidth = 1` (`kc0, kc1, vc0, vc1`). -/
theorem sdpbNext_bw1_step (sb : SdpbState) (hsz : sb.mem.size = 16384)
    (cea ceb : Bool) (ada adb di : Array Bit4)
    (waddr raddr : Nat)
    (hada : cea = true → Bit4.bitsToOptionNat ada = some waddr ∧ waddr < 16384)
    (hadb : ceb = true → Bit4.bitsToOptionNat adb = some raddr ∧ raddr < 16384) :
    let sb' := sdpbNext 1 sb (Bit4.ofBool cea) (Bit4.ofBool ceb) .zero ada adb di
    sb'.mem.size = 16384 ∧
    (∀ idx < 16384, sb'.mem.getD idx .x =
      if cea = true ∧ idx = waddr then di.getD 0 .x else sb.mem.getD idx .x) ∧
    (sb'.bpReg.getD 0 .x = if ceb = true then sb.mem.getD raddr .x else sb.bpReg.getD 0 .x) := by
  dsimp only
  unfold sdpbNext
  refine ⟨?_, ?_, ?_⟩
  · cases cea
    · exact hsz
    · rcases hada rfl with ⟨h1, h2⟩
      simp only [Bit4.ofBool, h1]
      have hmask : waddr &&& 0x3FFF = waddr := by
        have : 0x3FFF = 2 ^ 14 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h2]
      rw [hmask]; split <;> simp [Array.set!, hsz]
  · intro idx hidx
    cases cea
    · simp [Bit4.ofBool]
    · rcases hada rfl with ⟨h1, h2⟩
      simp only [Bit4.ofBool, h1, true_and]
      have hmask : waddr &&& 0x3FFF = waddr := by
        have : 0x3FFF = 2 ^ 14 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h2]
      rw [hmask]
      have hlt : waddr < sb.mem.size := by omega
      simp only [hlt, ↓reduceIte]
      exact array_setIfInBounds_getD sb.mem waddr idx (di.getD 0 Bit4.x) Bit4.x hlt (by omega)
  · cases ceb
    · simp [Bit4.ofBool]
    · rcases hadb rfl with ⟨h1, h2⟩
      simp only [Bit4.ofBool, ↓reduceIte, sdpbReadBits, h1]
      have hmask : ((raddr &&& 0x3FFF) >>> 0) <<< 0 = raddr := by
        have : 0x3FFF = 2 ^ 14 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h2]
        simp
      rw [hmask]; rfl

/-- Exact 1-cycle `sdpbNext` update for `bitWidth = 16` (`score, prob, x, n`). -/
theorem sdpbNext_bw16_step (sb : SdpbState) (hsz : sb.mem.size = 16384)
    (cea ceb : Bool) (ada adb di : Array Bit4)
    (waddr raddr : Nat)
    (hada : cea = true →
      ada.getD 0 .x = .one ∧ ada.getD 1 .x = .one ∧
      Bit4.bitsToOptionNat (ada.extract 4 14) = some waddr ∧ waddr < 1024)
    (hadb : ceb = true → Bit4.bitsToOptionNat adb = some (raddr * 16) ∧ raddr < 1024) :
    let sb' := sdpbNext 16 sb (Bit4.ofBool cea) (Bit4.ofBool ceb) .zero ada adb di
    sb'.mem.size = 16384 ∧
    (∀ idx < 16384, sb'.mem.getD idx .x =
      if cea = true ∧ waddr * 16 ≤ idx ∧ idx < waddr * 16 + 16 then di.getD (idx - waddr * 16) .x
      else sb.mem.getD idx .x) ∧
    (∀ b < 16, sb'.bpReg.getD b .x =
      if ceb = true then sb.mem.getD (raddr * 16 + b) .x else sb.bpReg.getD b .x) := by
  dsimp only
  unfold sdpbNext
  refine ⟨?_, ?_, ?_⟩
  · cases cea
    · exact hsz
    · rcases hada rfl with ⟨h0, h1, hhi, _⟩
      simp only [Bit4.ofBool, hhi, sdpbByteStep, h0, h1, sdpbWriteRange_size, hsz]
  · intro idx hidx
    cases cea
    · simp [Bit4.ofBool]
    · rcases hada rfl with ⟨h0, h1, hhi, hwLt⟩
      simp only [Bit4.ofBool, hhi, sdpbByteStep, h0, h1, true_and]
      have hsh : waddr <<< 4 = waddr * 16 := by rw [Nat.shiftLeft_eq]
      rw [hsh]
      have hsz1 : (sdpbWriteRange sb.mem (waddr * 16 + 0 * 8) di (0 * 8) 8).size = 16384 := by
        rw [sdpbWriteRange_size, hsz]
      rw [sdpbWriteRange_getD _ (waddr * 16 + 1 * 8) di (1 * 8) 8 idx hsz1 hidx]
      rw [sdpbWriteRange_getD _ (waddr * 16 + 0 * 8) di (0 * 8) 8 idx hsz hidx]
      by_cases hhi8 : waddr * 16 + 1 * 8 ≤ idx ∧ idx < waddr * 16 + 1 * 8 + 8
      · have hfull : waddr * 16 ≤ idx ∧ idx < waddr * 16 + 16 := by omega
        rw [ite_T hhi8, ite_T hfull]
        exact congrArg (fun j => di.getD j Bit4.x) (by omega)
      · rw [ite_F hhi8]
        by_cases hlo8 : waddr * 16 + 0 * 8 ≤ idx ∧ idx < waddr * 16 + 0 * 8 + 8
        · have hfull : waddr * 16 ≤ idx ∧ idx < waddr * 16 + 16 := by omega
          rw [ite_T hlo8, ite_T hfull]
          exact congrArg (fun j => di.getD j Bit4.x) (by omega)
        · have hnfull : ¬ (waddr * 16 ≤ idx ∧ idx < waddr * 16 + 16) := by omega
          rw [ite_F hlo8, ite_F hnfull]
  · intro b hb
    cases ceb
    · simp [Bit4.ofBool]
    · rcases hadb rfl with ⟨h1, hrLt⟩
      simp only [Bit4.ofBool, ↓reduceIte, sdpbReadBits, h1]
      have halign : ((raddr * 16 &&& 0x3FFF) >>> 4) <<< 4 = raddr * 16 := by
        have hlt : raddr * 16 < 2 ^ 14 := by omega
        have : 0x3FFF = 2 ^ 14 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt,
            Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        omega
      rw [halign]
      simp [Array.getD, hb]

/-- Exact 1-cycle `sdpbNext` update for `bitWidth = 32` (`logit, gate, up, att, q, out, k, v`). -/
theorem sdpbNext_bw32_step (sb : SdpbState) (hsz : sb.mem.size = 16384)
    (cea ceb : Bool) (ada adb di : Array Bit4)
    (waddr raddr : Nat)
    (hada : cea = true →
      ada.getD 0 .x = .one ∧ ada.getD 1 .x = .one ∧ ada.getD 2 .x = .one ∧ ada.getD 3 .x = .one ∧
      Bit4.bitsToOptionNat (ada.extract 5 14) = some waddr ∧ waddr < 512)
    (hadb : ceb = true → Bit4.bitsToOptionNat adb = some (raddr * 32) ∧ raddr < 512) :
    let sb' := sdpbNext 32 sb (Bit4.ofBool cea) (Bit4.ofBool ceb) .zero ada adb di
    sb'.mem.size = 16384 ∧
    (∀ idx < 16384, sb'.mem.getD idx .x =
      if cea = true ∧ waddr * 32 ≤ idx ∧ idx < waddr * 32 + 32 then di.getD (idx - waddr * 32) .x
      else sb.mem.getD idx .x) ∧
    (∀ b < 32, sb'.bpReg.getD b .x =
      if ceb = true then sb.mem.getD (raddr * 32 + b) .x else sb.bpReg.getD b .x) := by
  dsimp only
  unfold sdpbNext
  refine ⟨?_, ?_, ?_⟩
  · cases cea
    · exact hsz
    · rcases hada rfl with ⟨h0, h1, h2, h3, hhi, _⟩
      simp only [Bit4.ofBool, hhi, sdpbByteStep, h0, h1, h2, h3, sdpbWriteRange_size, hsz]
  · intro idx hidx
    cases cea
    · simp [Bit4.ofBool]
    · rcases hada rfl with ⟨h0, h1, h2, h3, hhi, hwLt⟩
      simp only [Bit4.ofBool, hhi, sdpbByteStep, h0, h1, h2, h3, true_and]
      have hsh : waddr <<< 5 = waddr * 32 := by rw [Nat.shiftLeft_eq]
      rw [hsh]
      have hsz1 : (sdpbWriteRange sb.mem (waddr * 32 + 0 * 8) di (0 * 8) 8).size = 16384 := by rw [sdpbWriteRange_size, hsz]
      have hsz2 : (sdpbWriteRange (sdpbWriteRange sb.mem (waddr * 32 + 0 * 8) di (0 * 8) 8) (waddr * 32 + 1 * 8) di (1 * 8) 8).size = 16384 := by rw [sdpbWriteRange_size, hsz1]
      have hsz3 : (sdpbWriteRange (sdpbWriteRange (sdpbWriteRange sb.mem (waddr * 32 + 0 * 8) di (0 * 8) 8) (waddr * 32 + 1 * 8) di (1 * 8) 8) (waddr * 32 + 2 * 8) di (2 * 8) 8).size = 16384 := by rw [sdpbWriteRange_size, hsz2]
      rw [sdpbWriteRange_getD _ (waddr * 32 + 3 * 8) di (3 * 8) 8 idx hsz3 hidx]
      rw [sdpbWriteRange_getD _ (waddr * 32 + 2 * 8) di (2 * 8) 8 idx hsz2 hidx]
      rw [sdpbWriteRange_getD _ (waddr * 32 + 1 * 8) di (1 * 8) 8 idx hsz1 hidx]
      rw [sdpbWriteRange_getD _ (waddr * 32 + 0 * 8) di (0 * 8) 8 idx hsz hidx]
      by_cases c3 : waddr * 32 + 3 * 8 ≤ idx ∧ idx < waddr * 32 + 3 * 8 + 8
      · have hfull : waddr * 32 ≤ idx ∧ idx < waddr * 32 + 32 := by omega
        rw [ite_T c3, ite_T hfull]
        exact congrArg (fun j => di.getD j Bit4.x) (by omega)
      · rw [ite_F c3]
        by_cases c2 : waddr * 32 + 2 * 8 ≤ idx ∧ idx < waddr * 32 + 2 * 8 + 8
        · have hfull : waddr * 32 ≤ idx ∧ idx < waddr * 32 + 32 := by omega
          rw [ite_T c2, ite_T hfull]
          exact congrArg (fun j => di.getD j Bit4.x) (by omega)
        · rw [ite_F c2]
          by_cases c1 : waddr * 32 + 1 * 8 ≤ idx ∧ idx < waddr * 32 + 1 * 8 + 8
          · have hfull : waddr * 32 ≤ idx ∧ idx < waddr * 32 + 32 := by omega
            rw [ite_T c1, ite_T hfull]
            exact congrArg (fun j => di.getD j Bit4.x) (by omega)
          · rw [ite_F c1]
            by_cases c0 : waddr * 32 + 0 * 8 ≤ idx ∧ idx < waddr * 32 + 0 * 8 + 8
            · have hfull : waddr * 32 ≤ idx ∧ idx < waddr * 32 + 32 := by omega
              rw [ite_T c0, ite_T hfull]
              exact congrArg (fun j => di.getD j Bit4.x) (by omega)
            · have hnfull : ¬ (waddr * 32 ≤ idx ∧ idx < waddr * 32 + 32) := by omega
              rw [ite_F c0, ite_F hnfull]
  · intro b hb
    cases ceb
    · simp [Bit4.ofBool]
    · rcases hadb rfl with ⟨h1, hrLt⟩
      simp only [Bit4.ofBool, ↓reduceIte, sdpbReadBits, h1]
      have halign : ((raddr * 32 &&& 0x3FFF) >>> 5) <<< 5 = raddr * 32 := by
        have hlt : raddr * 32 < 2 ^ 14 := by omega
        have : 0x3FFF = 2 ^ 14 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt,
            Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        omega
      rw [halign]
      simp [Array.getD, hb]

/-- `BitVec.ofInt bits (signExtendNat bits raw)` equals `BitVec.ofNat bits raw` for any `raw < 2 ^ bits`. -/
theorem bitVec_ofInt_signExtendNat (bits raw : Nat) (hraw : raw < 2 ^ bits) :
    BitVec.ofInt bits (signExtendNat bits raw) = BitVec.ofNat bits raw := by
  unfold signExtendNat
  have hsh : 1 <<< bits = 2 ^ bits := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hsh]
  by_cases hc : (raw &&& (1 <<< (bits - 1)) != 0) = true
  · simp only [hc, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraw, Int.ofNat_eq_natCast]
    have hmod : ((raw : Int) - (2 ^ bits : Nat)) % (2 ^ bits : Nat) = (raw : Int) := by
      have h1 : (raw : Int) - (2 ^ bits : Nat) = (raw : Int) + (-1) * (2 ^ bits : Nat) := by omega
      rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]; rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact BitVec.ofInt_natCast bits raw

/-- Exact 1-cycle `promNext` for `rotary_rom` (`serviceProms[0]`, `bitWidth = 16`):
    every bit `b < 16` matches `(BitVec.ofInt 16 (decodeRotaryWord addr)).getLsbD b`! -/
theorem promNext_rotary_step (bp : Array Bit4) (ad : Array Bit4) (addr : Nat)
    (had : Bit4.bitsToOptionNat ad = some (addr * 16)) :
    let bp' := promNext (serviceRoms.getD 0 #[]) 16 bp .one .zero ad
    ∀ b < 16, bp'.getD b .x = Bit4.ofBool ((BitVec.ofInt 16 (decodeRotaryWord addr)).getLsbD b) := by
  intro bp' b hb
  dsimp only [bp', promNext, promLookup]
  rw [had]
  unfold decodeRotaryWord
  generalize serviceRoms = R
  rw [getD_ofFn _ b Bit4.x hb]
  have halign : ((addr * 16) >>> 4) <<< 4 = addr * 16 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
  simp only
  rw [halign]
  congr 1
  have hrawLt : (((R.getD 0 #[]).getD (addr / 16) 0) >>> (16 * (addr % 16)) &&& 0xFFFF) < 2 ^ 16 := by
    have : (((R.getD 0 #[]).getD (addr / 16) 0) >>> (16 * (addr % 16)) &&& 0xFFFF) ≤ 0xFFFF := Nat.and_le_right
    omega
  rw [bitVec_ofInt_signExtendNat 16 _ hrawLt, BitVec.getLsbD_ofNat,
      decide_eq_true hb, Bool.true_and, Nat.testBit_and, Nat.testBit_shiftRight]
  have hmask : (0xFFFF : Nat).testBit b = true := by
    have : 0xFFFF = 2 ^ 16 - 1 := rfl
    rw [this, Nat.testBit_two_pow_sub_one]; simp [hb]
  rw [hmask, Bool.and_true]
  have hrow : (addr * 16 + b) / 256 = addr / 16 := by omega
  have hcol : (addr * 16 + b) % 256 = 16 * (addr % 16) + b := by omega
  rw [hrow, hcol]

/-- Exact 1-cycle `promNext` for `weight_rom` (`serviceProms[1 + 10*bank + b]`, `bitWidth = 1`):
    matches `(BitVec.ofInt 10 (decodeWeightWord (bank * 16384 + inBank))).getLsbD b`! -/
private def assembleWeight (R : Array (Array Nat)) (row bitPos baseRom : Nat) : Nat → Nat → Nat
  | i, acc =>
    if _ : i < 10 then
      let rowVal := (R.getD (baseRom + i) #[]).getD row 0
      let bit := (rowVal >>> bitPos) &&& 1
      assembleWeight R row bitPos baseRom (i + 1) (acc ||| (bit <<< i))
    else acc
termination_by i _ => 10 - i

private theorem assembleWeight_eq_decode (row bitPos baseRom i acc : Nat) :
    decodeWeightWord.assemble row bitPos baseRom i acc = assembleWeight serviceRoms row bitPos baseRom i acc := by
  have haux : ∀ rem acc, rem ≤ 10 →
      decodeWeightWord.assemble row bitPos baseRom (10 - rem) acc =
        assembleWeight serviceRoms row bitPos baseRom (10 - rem) acc := by
    intro rem; induction rem with
    | zero => intro acc _; unfold decodeWeightWord.assemble assembleWeight; simp
    | succ rem ih =>
      intro acc hle
      unfold decodeWeightWord.assemble assembleWeight
      have hlt : 10 - (rem + 1) < 10 := by omega
      simp only [hlt, ↓reduceDIte]
      have hsub : 10 - (rem + 1) + 1 = 10 - rem := by omega
      rw [hsub]; exact ih _ (by omega)
  by_cases hi : i ≤ 10
  · have heq : 10 - (10 - i) = i := by omega
    rw [← heq]; exact haux (10 - i) acc (by omega)
  · unfold decodeWeightWord.assemble assembleWeight
    simp [show ¬ (i < 10) by omega]

private theorem assembleWeight_lt_pow10 (R : Array (Array Nat)) (row bitPos baseRom : Nat) :
    assembleWeight R row bitPos baseRom 0 0 < 2 ^ 10 := by
  have haux : ∀ rem acc, rem ≤ 10 → acc < 2 ^ (10 - rem) →
      assembleWeight R row bitPos baseRom (10 - rem) acc < 2 ^ 10 := by
    intro rem; induction rem with
    | zero => intro acc _ hlt; unfold assembleWeight; simpa using hlt
    | succ rem ih =>
      intro acc hle hlt
      unfold assembleWeight
      have hlt10 : 10 - (rem + 1) < 10 := by omega
      simp only [hlt10, ↓reduceDIte]
      have hsub : 10 - (rem + 1) + 1 = 10 - rem := by omega
      rw [hsub]
      apply ih _ (by omega)
      have hbit : (((R.getD (baseRom + (10 - (rem + 1))) #[]).getD row 0) >>> bitPos &&& 1) ≤ 1 :=
        Nat.and_le_right
      have hsh : (((R.getD (baseRom + (10 - (rem + 1))) #[]).getD row 0) >>> bitPos &&& 1) <<< (10 - (rem + 1)) < 2 ^ (10 - rem) := by
        rw [Nat.shiftLeft_eq]
        have hp : 2 ^ (10 - rem) = 2 * 2 ^ (10 - (rem + 1)) := by rw [← hsub, Nat.pow_succ]; omega
        have := Nat.mul_le_mul_right (2 ^ (10 - (rem + 1))) hbit
        have hpos : 0 < 2 ^ (10 - (rem + 1)) := Nat.pow_pos (by omega)
        omega
      exact Nat.or_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))) hsh
  exact haux 10 0 (by omega) (by omega)

private theorem assembleWeight_testBit (R : Array (Array Nat)) (row bitPos baseRom b : Nat) (hb : b < 10) :
    (assembleWeight R row bitPos baseRom 0 0).testBit b =
      ((R.getD (baseRom + b) #[]).getD row 0).testBit bitPos := by
  have haux : ∀ rem acc, rem ≤ 10 →
      (assembleWeight R row bitPos baseRom (10 - rem) acc).testBit b =
        if b < 10 - rem then acc.testBit b
        else acc.testBit b || ((R.getD (baseRom + b) #[]).getD row 0).testBit bitPos := by
    intro rem; induction rem with
    | zero =>
      intro acc _; unfold assembleWeight
      simp only [Nat.sub_zero, Nat.lt_irrefl, ↓reduceDIte, hb, ↓reduceIte]
    | succ rem ih =>
      intro acc hle
      unfold assembleWeight
      have hlt : 10 - (rem + 1) < 10 := by omega
      simp only [hlt, ↓reduceDIte]
      have hsub : 10 - (rem + 1) + 1 = 10 - rem := by omega
      rw [hsub, ih _ (by omega), Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hlt1 : b < 10 - (rem + 1)
      · simp only [show b < 10 - rem by omega, hlt1, ↓reduceIte, decide_eq_false (by omega : ¬ (10 - (rem + 1) ≤ b)), Bool.false_and, Bool.or_false]
      · by_cases heq : b = 10 - (rem + 1)
        · simp only [show b < 10 - rem by omega, hlt1, ↓reduceIte, decide_eq_true (by omega : 10 - (rem + 1) ≤ b), Bool.true_and,
              show b - (10 - (rem + 1)) = 0 by omega, Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_zero]
          have h1 : (1 : Nat).testBit 0 = true := rfl
          rw [h1, Bool.and_true, ← heq]
        · have hpos : b - (10 - (rem + 1)) ≥ 1 := by omega
          have h1 : (1 : Nat).testBit (b - (10 - (rem + 1))) = false := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
              Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hpos))]
            rfl
          simp only [show ¬ (b < 10 - rem) by omega, hlt1, ↓reduceIte, Nat.testBit_and, h1, Bool.and_false, Bool.or_false]
  simpa using haux 10 0 (by omega)

theorem promNext_weight_step (bp : Array Bit4) (ad : Array Bit4) (bank inBank b : Nat)
    (hin : inBank < 16384) (hb : b < 10)
    (had : Bit4.bitsToOptionNat ad = some inBank) :
    let bp' := promNext (serviceRoms.getD (1 + bank * 10 + b) #[]) 1 bp .one .zero ad
    bp'.getD 0 .x = Bit4.ofBool ((BitVec.ofInt 10 (decodeWeightWord (bank * 16384 + inBank))).getLsbD b) := by
  dsimp only [promNext, promLookup]
  rw [had]
  unfold decodeWeightWord
  have hdiv : (bank * 16384 + inBank) / 16384 = bank := by omega
  have hmod : (bank * 16384 + inBank) % 16384 = inBank := by omega
  dsimp only
  rw [hdiv, hmod, assembleWeight_eq_decode]
  generalize serviceRoms = R
  rw [getD_ofFn _ 0 Bit4.x (by omega)]
  simp only [Nat.shiftRight_zero, Nat.shiftLeft_zero, Nat.add_zero]
  congr 1
  rw [bitVec_ofInt_signExtendNat 10 _ (assembleWeight_lt_pow10 R _ _ _), BitVec.getLsbD_ofNat,
      decide_eq_true hb, Bool.true_and, assembleWeight_testBit R _ _ _ b hb]

/-! ## 2. Verified `native_decide` Pin Checkers for ALL 22 RAM16s, ALL 87 SDPBs, ALL 161 pROMs -/

private def checkCoreRam16Specs (net : Netlist) : Bool :=
  decide (net.ram16s.size == 22) &&
  (Array.ofFn (n := 12) fun k =>
    let r := net.ram16s.getD k.val default
    let cIdx := maxRam16RdIndices.getD k.val 0
    let c := net.combCells.getD cIdx (.gnd 0)
    let rdOut := Array.ofFn (n := 4) fun b => 5443 + 4 * k.val + b.val
    r.wre == 5175 &&
    r.wad == #[5178, 5177, 5176, 1241] &&
    r.di == resultWires.extract (4 * k.val) (4 * k.val + 4) &&
    combCellBeq c (.ram16Rd k.val rdOut #[2122, 2124, 2125, 1241])).all id &&
  (Array.ofFn (n := 10) fun k =>
    let r := net.ram16s.getD (12 + k.val) default
    let cIdx := sumRam16RdIndices.getD k.val 0
    let c := net.combCells.getD cIdx (.gnd 0)
    let rdOut := Array.ofFn (n := 4) fun b => 5491 + 4 * k.val + b.val
    r.wre == 2121 &&
    r.wad == #[2116, 2119, 2120, 1241] &&
    r.di == resultWires.extract (4 * k.val) (4 * k.val + 4) &&
    combCellBeq c (.ram16Rd (12 + k.val) rdOut #[2023, 2022, 2020, 1241])).all id

theorem coreRam16Specs_valid : checkCoreRam16Specs serviceNetlist = true := by native_decide

private def padTo14 (pfx mid : Array WireId) : Array WireId :=
  let a := pfx ++ mid
  a ++ Array.replicate (14 - a.size) 1241

private def padSlice (arr : Array WireId) (lo len : Nat) : Array WireId :=
  let s := arr.extract lo (min arr.size (lo + len))
  s ++ Array.replicate (len - s.size) 1241

private def scratchSdpbTable : Array (Nat × Nat × WireId × WireId × Array WireId × Array WireId × Array WireId × Nat) := #[
  (64, 16, 5224, 5276, scoreWaWires, scoreRaWires, scoreRdWires, 0),
  (65, 16, 5224, 5276, scoreWaWires, scoreRaWires, scoreRdWires, 16),
  (66, 16, 5224, 5276, scoreWaWires, scoreRaWires, scoreRdWires, 32),
  (67, 16, 5326, 5275, probWaWires,  probRaWires,  probRdWires,  0),
  (68, 16, 5326, 5275, probWaWires,  probRaWires,  probRdWires,  16),
  (69, 32, 5333, 1974, logitWaWires, logitRaWires, logitRdWires, 0),
  (70, 32, 5333, 1974, logitWaWires, logitRaWires, logitRdWires, 32),
  (71, 32, 5332, 5319, gateWaWires,  gateRaWires,  gateRdWires,  0),
  (72, 32, 5332, 5319, gateWaWires,  gateRaWires,  gateRdWires,  32),
  (73, 32, 5214, 5356, upWaWires,    upRaWires,    upRdWires,    0),
  (74, 32, 5214, 5356, upWaWires,    upRaWires,    upRdWires,    32),
  (75, 32, 5170, 5325, attWaWires,   attRaWires,   attRdWires,   0),
  (76, 32, 5170, 5325, attWaWires,   attRaWires,   attRdWires,   32),
  (77, 32, 5331, 1950, qWaWires,     qRaWires,     qRdWires,     0),
  (78, 32, 5331, 1950, qWaWires,     qRaWires,     qRdWires,     32),
  (79, 32, 5330, 1957, outWaWires,   outRaWires,   outRdWires,   0),
  (80, 32, 5330, 1957, outWaWires,   outRaWires,   outRdWires,   32),
  (81, 32, 5329, 1954, kWaWires,     kRaWires,     kRdWires,     0),
  (82, 32, 5329, 1954, kWaWires,     kRaWires,     kRdWires,     32),
  (83, 32, 5187, 5277, vWaWires,     vRaWires,     vRdWires,     0),
  (84, 32, 5187, 5277, vWaWires,     vRaWires,     vRdWires,     32),
  (85, 16, 5328, 5364, xWaWires,     xRaWires,     xRdWires,     0),
  (86, 16, 5195, 5270, nWaWires,     nRaWires,     nRdWires,     0)
]

private def checkCoreSdpbSpecs (net : Netlist) : Bool :=
  decide (net.sdpbs.size == 87) &&
  (Array.ofFn (n := 16) fun p =>
    let s0 := net.sdpbs.getD p.val default
    let s1 := net.sdpbs.getD (16 + p.val) default
    let s2 := net.sdpbs.getD (32 + p.val) default
    let s3 := net.sdpbs.getD (48 + p.val) default
    let rw := resultWires.getD p.val 0
    s0.bitWidth == 1 && s0.cea == 5294 && s0.ceb == 543 && s0.rst == 1241 &&
      s0.ada == kcWaWires && s0.adb == kcRaWires && s0.di == #[rw] && s0.dout == #[kc0RdWires.getD p.val 0] &&
    s1.bitWidth == 1 && s1.cea == 5293 && s1.ceb == 546 && s1.rst == 1241 &&
      s1.ada == kcWaWires && s1.adb == kcRaWires && s1.di == #[rw] && s1.dout == #[kc1RdWires.getD p.val 0] &&
    s2.bitWidth == 1 && s2.cea == 5261 && s2.ceb == 547 && s2.rst == 1241 &&
      s2.ada == vcWaWires && s2.adb == vcRaWires && s2.di == #[rw] && s2.dout == #[vc0RdWires.getD p.val 0] &&
    s3.bitWidth == 1 && s3.cea == 5259 && s3.ceb == 549 && s3.rst == 1241 &&
      s3.ada == vcWaWires && s3.adb == vcRaWires && s3.di == #[rw] && s3.dout == #[vc1RdWires.getD p.val 0]).all id &&
  scratchSdpbTable.all fun (idx, bw, cea, ceb, wa, ra, rdW, off) =>
    let s := net.sdpbs.getD idx default
    let adaPfx := if bw == 16 then #[5637, 5637, 1241, 1241] else #[5637, 5637, 5637, 5637, 1241]
    let adbPfx := if bw == 16 then #[1241, 1241, 1241, 1241] else #[1241, 1241, 1241, 1241, 1241]
    let activeBits := min bw (rdW.size - off)
    let expDi := padSlice (resultWires.extract 0 rdW.size) off bw
    s.bitWidth == bw && s.cea == cea && s.ceb == ceb && s.rst == 1241 &&
    s.ada == padTo14 adaPfx wa &&
    s.adb == padTo14 adbPfx ra &&
    s.di == expDi &&
    s.dout.extract 0 activeBits == rdW.extract off (off + activeBits)

theorem coreSdpbSpecs_valid : checkCoreSdpbSpecs serviceNetlist = true := by native_decide

private def weightBankRdWiresArr : Array (Array WireId) := #[
  weightBank0RdWires, weightBank1RdWires, weightBank2RdWires, weightBank3RdWires,
  weightBank4RdWires, weightBank5RdWires, weightBank6RdWires, weightBank7RdWires,
  weightBank8RdWires, weightBank9RdWires, weightBank10RdWires, weightBank11RdWires,
  weightBank12RdWires, weightBank13RdWires, weightBank14RdWires, weightBank15RdWires
]

private def checkCorePromSpecs (net : Netlist) : Bool :=
  decide (net.proms.size == 169) &&
  let p0 := net.proms.getD 0 default
  p0.bitWidth == 16 && p0.romIdx == 0 && p0.ce == 5235 && p0.rst == 1241 &&
  p0.ad == #[1241, 1241, 1241, 1241] ++ rotaryRaWires && p0.dout == rotaryRdWires &&
  (Array.ofFn (n := 16) fun bank =>
    let ceW := wromBankEnWires.getD bank.val 0
    let rdArr := weightBankRdWiresArr.getD bank.val #[]
    (Array.ofFn (n := 10) fun bit =>
      let idx := 1 + bank.val * 10 + bit.val
      let pr := net.proms.getD idx default
      pr.bitWidth == 1 && pr.romIdx == idx && pr.ce == ceW && pr.rst == 1241 &&
      pr.ad == wromRaWires && pr.dout == #[rdArr.getD bit.val 0]).all id).all id

theorem corePromSpecs_valid : checkCorePromSpecs serviceNetlist = true := by native_decide

private def checkDffBankUniform (specs : Array DffPinSpec) (ceW : WireId)
    (dWires qWires : Array WireId) : Bool :=
  specs.size == dWires.size && specs.size == qWires.size &&
  (Array.ofFn (n := specs.size) fun i =>
    let s := specs[i]
    s.kind == .dffre && s.ctrl == 1241 && s.ce == ceW &&
    s.d == dWires.getD i.val 0 && s.q == qWires.getD i.val 0).all id

def dffQWires (sp : Array DffPinSpec) : Array WireId := sp.map (·.q)

private def checkCoreDffBankPatterns : Bool :=
  let res := fun n => resultWires.extract 0 n
  checkDffBankUniform tokenQDffs  5327 (res 10) (dffQWires tokenQDffs) &&
  checkDffBankUniform tokenOpDffs 5262 (dffQWires tokenQDffs) tokenRdWires &&
  checkDffBankUniform ssQDffs     1167 (res 48) (dffQWires ssQDffs) &&
  checkDffBankUniform ssOpDffs    5357 (dffQWires ssQDffs) ssRdWires &&
  checkDffBankUniform denQDffs    5335 (res 48) (dffQWires denQDffs) &&
  checkDffBankUniform denOpDffs   2229 (dffQWires denQDffs) denRdWires &&
  checkDffBankUniform aQDffs      1172 (res 64) (dffQWires aQDffs) &&
  checkDffBankUniform aOpDffs     2225 (dffQWires aQDffs) aRdWires &&
  checkDffBankUniform bQDffs      1176 (res 64) (dffQWires bQDffs) &&
  checkDffBankUniform bOpDffs     5271 (dffQWires bQDffs) bRdWires &&
  checkDffBankUniform cQDffs      1180 (res 64) (dffQWires cQDffs) &&
  checkDffBankUniform cOpDffs     5272 (dffQWires cQDffs) cRdWires &&
  checkDffBankUniform eQDffs      5336 (res 32) (dffQWires eQDffs) &&
  checkDffBankUniform eOpDffs     5273 (dffQWires eQDffs) eRdWires &&
  checkDffBankUniform bestQDffs   1184 (res 48) (dffQWires bestQDffs) &&
  checkDffBankUniform bestOpDffs  2224 (dffQWires bestQDffs) bestRdWires &&
  checkDffBankUniform winnerQDffs 5334 (res 10) (dffQWires winnerQDffs) &&
  checkDffBankUniform winnerOpDffs 2223 (dffQWires winnerQDffs) winnerRdWires &&
  ((dffQWires winnerQDffs).extract 0 9 == dpWinnerOutWires) &&
  checkDffBankUniform simpleValDffs 5439 simpleDWires simpleQWires &&
  checkDffBankUniform maxQDffs 5274 (Array.ofFn (n := 48) fun i => 5443 + i.val) maxRdWires &&
  checkDffBankUniform sumQDffs 5278 (Array.ofFn (n := 40) fun i => 5491 + i.val) sumRdWires &&
  ((bOpDffs.getD 1 default).idx == 279 && (bOpDffs.getD 1 default).q == 3980)

theorem coreDffBankPatterns_valid : checkCoreDffBankPatterns = true := by native_decide

/-! ## 3. Generic `DFFRE` Bank Stepping Helper -/

theorem dffBank_q_dual (specs : Array DffPinSpec) (hval : checkDffSpecs serviceNetlist specs = true)
    (ceW : WireId) (dWires qWires : Array WireId)
    (hpat : checkDffBankUniform specs ceW dWires qWires = true)
    (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    {n : Nat} (bv : BitVec n) (known : Bool) (hsz : specs.size = n)
    (hdff : ∀ k, k < n → ofDual (bv.getLsbD k) known ≤ st.dffs.getD (specs.getD k default).idx .x) :
    wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) qWires bv known := by
  intro k hk
  unfold checkDffBankUniform at hpat
  simp only [Bool.and_eq_true, beq_iff_eq] at hpat
  have h1 := Array.all_eq_true.mp hpat.2 k (by simp [hsz, hk])
  simp only [Array.getElem_ofFn, id_eq, Bool.and_eq_true, beq_iff_eq] at h1
  have hq := dffSpec_q_wire specs hval k (by omega) st hsh rst rx
  have hget : specs.getD k default = specs[k]'(by omega) := by simp [Array.getD, show k < specs.size by omega]
  have hqEq : qWires.getD k 0 = (specs[k]'(by omega)).q := h1.2.symm
  rw [hqEq, hq]
  simpa [hget] using hdff k hk

theorem dffBank_step_dual (specs : Array DffPinSpec) (hval : checkDffSpecs serviceNetlist specs = true)
    (ceW : WireId) (dWires qWires : Array WireId)
    (hpat : checkDffBankUniform specs ceW dWires qWires = true)
    (roms : Array (Array Nat)) (st : CircuitState) (preW : Array Bit4)
    {n : Nat} (bvOld bvNew : BitVec n) (kOld kNew ce : Bool) (hsz : specs.size = n)
    (hce : preW.getD ceW .x = Bit4.ofBool ce)
    (hctrl : preW.getD 1241 .x = .zero)
    (hold : ∀ k < n, ofDual (bvOld.getLsbD k) kOld ≤ st.dffs.getD (specs.getD k default).idx .x)
    (hnew : ce = true → wireBitsDual preW dWires bvNew kNew) :
    ∀ k < n,
      ofDual ((if ce then bvNew else bvOld).getLsbD k) (if ce then kNew else kOld) ≤
        (stepSeqEdge serviceNetlist roms st preW false).dffs.getD (specs.getD k default).idx .x := by
  intro k hk
  unfold checkDffBankUniform at hpat
  simp only [Bool.and_eq_true, beq_iff_eq] at hpat
  have h1 := Array.all_eq_true.mp hpat.2 k (by simp [hsz, hk])
  simp only [Array.getElem_ofFn, id_eq, Bool.and_eq_true, beq_iff_eq] at h1
  have hget : specs.getD k default = specs[k]'(by omega) := by simp [Array.getD, show k < specs.size by omega]
  rw [hget]
  have hnxt := dffSpec_next specs hval k (by omega) roms st preW
  have hkind : (specs[k]'(by omega)).kind = .dffre := by
    have hk' : ((specs[k]'(by omega)).kind == .dffre) = true := h1.1.1.1.1
    cases hkk : (specs[k]'(by omega)).kind <;> rw [hkk] at hk' <;>
      first | rfl | exact absurd hk' (by decide)
  have hctrlEq : (specs[k]'(by omega)).ctrl = 1241 := h1.1.1.1.2
  have hceEq : (specs[k]'(by omega)).ce = ceW := h1.1.1.2
  have hdEq : (specs[k]'(by omega)).d = dWires.getD k 0 := h1.1.2
  rw [hnxt, hkind, hceEq, hctrlEq, hdEq, hce, hctrl]
  cases ce
  · simp only [Bool.false_eq_true, ↓reduceIte, Bit4.ofBool, dffSyncNext, dffRstOverride, dffCeStep]
    simpa [hget] using hold k hk
  · simp only [↓reduceIte, Bit4.ofBool, dffSyncNext, dffRstOverride, dffCeStep]
    have hnd := hnew rfl k hk
    cases hdw : preW.getD (dWires.getD k 0) Bit4.x
    · simp_all
    · simp_all
    · simp only [hdw] at hnd ⊢
      cases kNew
      · exact Bit4.le_refl _
      · cases hb : bvNew.getLsbD k <;> rw [hb] at hnd <;> exact absurd hnd (by decide)
    · simp only [hdw] at hnd ⊢
      cases kNew
      · exact Bit4.le_refl _
      · cases hb : bvNew.getLsbD k <;> rw [hb] at hnd <;> exact absurd hnd (by decide)

/-! ## 4. Observer Probe Bridge Lemmas -/

theorem evalProbeWord_of_wireBitsEq {n : Nat} {W : Array Bit4} {wids : Array WireId} {bv : BitVec n}
    (hsz : wids.size = n) (heq : wireBitsEq W wids bv) :
    evalProbeWord W (wids.map ProbeBit.wire) = some bv.toNat := by
  unfold evalProbeWord
  have hmap : (wids.map ProbeBit.wire).map (evalProbeBit W) = getWires W wids := by
    apply Array.ext
    · simp [getWires]
    · intro i h1 h2; simp [getWires, evalProbeBit]
  rw [hmap]
  exact bitsToOptionNat_getWires_bv W wids bv hsz heq

theorem logextInt_bitVec_toNat {n : Nat} (hn : 1 ≤ n) (bv : BitVec n) :
    logextInt n bv.toNat = bv.toInt := by
  unfold logextInt
  have hn0 : (n == 0) = false := by simp [show n ≠ 0 by omega]
  rw [hn0]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hsh1 : 1 <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hsh2 : 1 <<< (n - 1) = 2 ^ (n - 1) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hsh1, hsh2, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt bv.isLt]
  rw [BitVec.toInt_eq_toNat_cond]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.pow_succ]; omega
  by_cases hlt : 2 * bv.toNat < 2 ^ n
  · have hlt' : bv.toNat < 2 ^ (n - 1) := by omega
    have hand : bv.toNat &&& 2 ^ (n - 1) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : n - 1 = i
      · subst hi; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt']; rfl
      · simp [hi]
    simp [hlt, hand]
  · have hge : 2 ^ (n - 1) ≤ bv.toNat := by omega
    have htb : bv.toNat.testBit (n - 1) = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt_le (k := 1) (by omega) (by have := bv.isLt; omega)]
      rfl
    have hne : (bv.toNat &&& 2 ^ (n - 1)) ≠ 0 := by
      intro h0
      have := congrArg (fun x => x.testBit (n - 1)) h0
      rw [Nat.testBit_and, Nat.testBit_two_pow, htb] at this
      simp at this
    simp [hlt, bne_iff_ne, hne]

theorem logheadNat_of_toInt {n : Nat} (bv : BitVec n) :
    logheadNat n bv.toInt = bv.toNat := by
  unfold logheadNat
  have hsh : 1 <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hsh, BitVec.toInt_eq_toNat_cond]
  have hlt := bv.isLt
  simp only [Int.ofNat_eq_natCast]
  split
  · have h1 : (bv.toNat : Int) % (2 ^ n : Nat) = (bv.toNat : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have h2 : ((bv.toNat : Int) + (2 ^ n : Nat)) % (2 ^ n : Nat) = (bv.toNat : Int) := by
      rw [Int.add_emod_right]; exact h1
    rw [h1, h2]; rfl
  · have h1 : ((bv.toNat : Int) - (2 ^ n : Nat)) % (2 ^ n : Nat) = (bv.toNat : Int) := by
      have : (bv.toNat : Int) - (2 ^ n : Nat) = (bv.toNat : Int) + (-1) * (2 ^ n : Nat) := by omega
      rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have h2 : ((bv.toNat : Int) + (2 ^ n : Nat)) % (2 ^ n : Nat) = (bv.toNat : Int) := by
      rw [Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [h1, h2]; rfl

/-! ## 5. Sequential Memory Refinement (`CoreMemHwState` & 1-Cycle Step) -/

private theorem bit4_beq_eq {a b : Bit4} : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem stepSeqEdge_ram16_getD (net : Netlist) (roms : Array (Array Nat))
    (st : CircuitState) (preW : Array Bit4) (i : Nat) (hi : i < net.ram16s.size) :
    (stepSeqEdge net roms st preW false).ram16s.getD i (Bit4.allX 64) =
      let r := net.ram16s[i]
      ram16Write (st.ram16s.getD i (Bit4.allX 64)) (preW.getD r.wre .x)
        (getWires preW r.wad) (getWires preW r.di) := by
  unfold stepSeqEdge
  simp only [Bool.false_eq_true, ↓reduceIte, Array.getD, Array.size_ofFn, hi, ↓reduceDIte]
  have hElem : (Array.ofFn (n := net.ram16s.size) fun j =>
      let r := net.ram16s[j]!
      ram16Write (st.ram16s.getD j.val (Bit4.allX 64)) (preW.getD r.wre .x)
        (getWires preW r.wad) (getWires preW r.di))[i]'(by simp [hi]) =
      ram16Write (st.ram16s.getD i (Bit4.allX 64)) (preW.getD net.ram16s[i].wre .x)
        (getWires preW net.ram16s[i].wad) (getWires preW net.ram16s[i].di) := by
    rw [Array.getElem_ofFn]
    have hri : net.ram16s[(⟨i, hi⟩ : Fin net.ram16s.size)]! = net.ram16s[i] := getElem!_pos net.ram16s i hi
    simp only [hri]
  exact hElem

private theorem stepSeqEdge_prom_getD (net : Netlist) (roms : Array (Array Nat))
    (st : CircuitState) (preW : Array Bit4) (i : Nat) (hi : i < net.proms.size) :
    (stepSeqEdge net roms st preW false).promBps.getD i (Bit4.allX net.proms[i].bitWidth) =
      let p := net.proms[i]
      promNext (roms.getD p.romIdx #[]) p.bitWidth
        (st.promBps.getD i (Bit4.allX p.bitWidth))
        (preW.getD p.ce .x) (preW.getD p.rst .x) (getWires preW p.ad) := by
  unfold stepSeqEdge
  simp only [Bool.false_eq_true, ↓reduceIte, Array.getD, Array.size_ofFn, hi, ↓reduceDIte]
  have hElem : (Array.ofFn (n := net.proms.size) fun j =>
      let p := net.proms[j]!
      promNext (roms.getD p.romIdx #[]) p.bitWidth
        (st.promBps.getD j.val (Bit4.allX p.bitWidth))
        (preW.getD p.ce .x) (preW.getD p.rst .x) (getWires preW p.ad))[i]'(by simp [hi]) =
      promNext (roms.getD net.proms[i].romIdx #[]) net.proms[i].bitWidth
        (st.promBps.getD i (Bit4.allX net.proms[i].bitWidth))
        (preW.getD net.proms[i].ce .x) (preW.getD net.proms[i].rst .x) (getWires preW net.proms[i].ad) := by
    rw [Array.getElem_ofFn]
    have hpi : net.proms[(⟨i, hi⟩ : Fin net.proms.size)]! = net.proms[i] := getElem!_pos net.proms i hi
    simp only [hpi]
  exact hElem

private theorem stepSeqEdge_sdpb_getD (net : Netlist) (roms : Array (Array Nat))
    (st : CircuitState) (preW : Array Bit4) (i : Nat) (hi : i < net.sdpbs.size) :
    (stepSeqEdge net roms st preW false).sdpbs.getD i (sdpbAllX net.sdpbs[i].bitWidth) =
      let s := net.sdpbs[i]
      sdpbNext s.bitWidth (st.sdpbs.getD i (sdpbAllX s.bitWidth))
        (preW.getD s.cea .x) (preW.getD s.ceb .x) (preW.getD s.rst .x)
        (getWires preW s.ada) (getWires preW s.adb) (getWires preW s.di) := by
  unfold stepSeqEdge
  simp only [Bool.false_eq_true, ↓reduceIte, Array.getD, Array.size_ofFn, hi, ↓reduceDIte]
  have hElem : (Array.ofFn (n := net.sdpbs.size) fun j =>
      let s := net.sdpbs[j]!
      sdpbNext s.bitWidth (st.sdpbs.getD j.val (sdpbAllX s.bitWidth))
        (preW.getD s.cea .x) (preW.getD s.ceb .x) (preW.getD s.rst .x)
        (getWires preW s.ada) (getWires preW s.adb) (getWires preW s.di))[i]'(by simp [hi]) =
      sdpbNext net.sdpbs[i].bitWidth (st.sdpbs.getD i (sdpbAllX net.sdpbs[i].bitWidth))
        (preW.getD net.sdpbs[i].cea .x) (preW.getD net.sdpbs[i].ceb .x) (preW.getD net.sdpbs[i].rst .x)
        (getWires preW net.sdpbs[i].ada) (getWires preW net.sdpbs[i].adb) (getWires preW net.sdpbs[i].di) := by
    rw [Array.getElem_ofFn]
    have hsi : net.sdpbs[(⟨i, hi⟩ : Fin net.sdpbs.size)]! = net.sdpbs[i] := getElem!_pos net.sdpbs i hi
    simp only [hsi]
  exact hElem

private theorem bitsToOptionNat_padZeros {n : Nat} (W : Array Bit4) (wids : Array WireId)
    (bv : BitVec n) (p s : Nat) (hsz : wids.size = n)
    (h1241 : W.getD 1241 .x = .zero) (heq : wireBitsEq W wids bv) :
    Bit4.bitsToOptionNat (getWires W (Array.replicate p 1241 ++ wids ++ Array.replicate s 1241)) =
      some (bv.toNat * 2 ^ p) := by
  have hlt : bv.toNat * 2 ^ p < 2 ^ (p + n + s) := by
    have h1 : bv.toNat * 2 ^ p < 2 ^ n * 2 ^ p :=
      Nat.mul_lt_mul_of_pos_right bv.isLt (Nat.pow_pos (by omega))
    have h2 : 2 ^ n * 2 ^ p = 2 ^ (p + n) := by rw [Nat.mul_comm, Nat.pow_add]
    have h3 : 2 ^ (p + n) ≤ 2 ^ (p + n + s) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine bitsToOptionNat_of_ofBool_nat _ (p + n + s) (bv.toNat * 2 ^ p)
    (by simp [getWires, hsz]; omega) hlt fun k hk => ?_
  have hszArr : (Array.replicate p 1241 ++ wids ++ Array.replicate s 1241).size = p + n + s := by
    simp [hsz]; omega
  rw [getWires_getD W _ k (by omega)]
  have hsh : bv.toNat * 2 ^ p = bv.toNat <<< p := (Nat.shiftLeft_eq _ _).symm
  rw [hsh, Nat.testBit_shiftLeft]
  by_cases hkp : k < p
  · have hwid : (Array.replicate p 1241 ++ wids ++ Array.replicate s 1241).getD k 0 = 1241 := by
      simp only [Array.getD, hszArr, hk, ↓reduceDIte]
      change (Array.replicate p 1241 ++ wids ++ Array.replicate s 1241)[k]'(by omega) = 1241
      rw [Array.getElem_append_left (by simp [hsz]; omega)]
      rw [Array.getElem_append_left (by simp; omega)]
      simp
    rw [hwid, h1241]
    simp [show ¬ (p ≤ k) by omega, Bit4.ofBool]
  · by_cases hkpn : k < p + n
    · have hkp' : k - p < wids.size := by omega
      have hwid : (Array.replicate p 1241 ++ wids ++ Array.replicate s 1241).getD k 0 = wids.getD (k - p) 0 := by
        simp only [Array.getD, hszArr, hk, ↓reduceDIte, hkp']
        change (Array.replicate p 1241 ++ wids ++ Array.replicate s 1241)[k]'(by omega) = wids[k - p]'hkp'
        rw [Array.getElem_append_left (by simp [hsz]; omega)]
        rw [Array.getElem_append_right (by simp; omega)]
        simp
      rw [hwid, heq (k - p) (by omega)]
      simp only [show p ≤ k by omega, decide_true, Bool.true_and, BitVec.getLsbD]
    · have hwid : (Array.replicate p 1241 ++ wids ++ Array.replicate s 1241).getD k 0 = 1241 := by
        simp only [Array.getD, hszArr, hk, ↓reduceDIte]
        change (Array.replicate p 1241 ++ wids ++ Array.replicate s 1241)[k]'(by omega) = 1241
        rw [Array.getElem_append_right (by simp [hsz]; omega)]
        simp
      rw [hwid, h1241]
      have htb : bv.toNat.testBit (k - p) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le bv.isLt (Nat.pow_le_pow_right (by omega) (by omega)))]
        rfl
      simp [htb, Bit4.ofBool]

/-! ### 5A. Scalar DFF Pairs (`_q` / `_operand`), `dff 279`, & `simple_value_q` -/

def DffScalarPairHw (st : CircuitState) (qSpecs opSpecs : Array DffPinSpec)
    (bits : Nat) (val : Int) (written : Bool) (latVal : BitVec bits) (latK : Bool) : Prop :=
  (∀ k < bits, ofDual ((BitVec.ofInt bits val).getLsbD k) written ≤ st.dffs.getD (qSpecs.getD k default).idx .x) ∧
  (∀ k < bits, ofDual (latVal.getLsbD k) latK ≤ st.dffs.getD (opSpecs.getD k default).idx .x)

theorem dffScalarPair_q_dual (qSpecs opSpecs : Array DffPinSpec) (hOpVal : checkDffSpecs serviceNetlist opSpecs = true)
    (rceW : WireId) (rdWires : Array WireId)
    (hOpPat : checkDffBankUniform opSpecs rceW (dffQWires qSpecs) rdWires = true)
    (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    {bits : Nat} {val : Int} {wr : Bool} {latVal : BitVec bits} {latK : Bool}
    (hsz : opSpecs.size = bits)
    (hw : DffScalarPairHw st qSpecs opSpecs bits val wr latVal latK) :
    wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      rdWires latVal latK :=
  dffBank_q_dual opSpecs hOpVal rceW (dffQWires qSpecs) rdWires hOpPat st hsh rst rx latVal latK hsz hw.2

theorem dffScalarPair_step (qSpecs opSpecs : Array DffPinSpec)
    (hQVal : checkDffSpecs serviceNetlist qSpecs = true)
    (hOpVal : checkDffSpecs serviceNetlist opSpecs = true)
    (wceW rceW : WireId) (rdWires : Array WireId) {bits : Nat}
    (hQPat : checkDffBankUniform qSpecs wceW (resultWires.extract 0 bits) (dffQWires qSpecs) = true)
    (hOpPat : checkDffBankUniform opSpecs rceW (dffQWires qSpecs) rdWires = true)
    (hQSz : qSpecs.size = bits) (hOpSz : opSpecs.size = bits) (hbits64 : bits ≤ 64)
    (roms : Array (Array Nat)) (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (val val' : Int) (wr wr' : Bool) (latVal : BitVec bits) (latK : Bool)
    (we re : Bool) (resBv : BitVec 64)
    (h1241 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 1241 .x = .zero)
    (hwe : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD wceW .x = Bit4.ofBool we)
    (hre : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD rceW .x = Bit4.ofBool re)
    (hres : we = true → wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) resultWires resBv)
    (hvalSame : we = false → val' = val ∧ wr' = wr)
    (hvalWr : we = true → BitVec.ofInt bits val' = resBv.truncate bits ∧ wr' = true)
    (hw : DffScalarPairHw st qSpecs opSpecs bits val wr latVal latK) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))
    DffScalarPairHw (stepSeqEdge serviceNetlist roms st preW false) qSpecs opSpecs bits val' wr'
      (if re then BitVec.ofInt bits val else latVal) (if re then wr else latK) := by
  intro preW
  have hqW : wireBitsDual preW (dffQWires qSpecs) (BitVec.ofInt bits val) wr :=
    dffBank_q_dual qSpecs hQVal wceW (resultWires.extract 0 bits) (dffQWires qSpecs) hQPat
      st hsh rst rx (BitVec.ofInt bits val) wr hQSz hw.1
  constructor
  · have hstep := dffBank_step_dual qSpecs hQVal wceW (resultWires.extract 0 bits) (dffQWires qSpecs)
      hQPat roms st preW (BitVec.ofInt bits val) (BitVec.ofInt bits val') wr wr' we hQSz hwe h1241 hw.1
      (fun hweT => by
        rcases hvalWr hweT with ⟨hEq, hwrT⟩
        rw [hEq, hwrT]
        intro k hk
        have hr := hres hweT k (by omega)
        have hget : (resultWires.extract 0 bits).getD k 0 = resultWires.getD k 0 := by
          have h64 : resultWires.size = 64 := rfl
          simp [Array.getD, Array.getElem_extract, show k < resultWires.size by omega,
                show k < min bits resultWires.size by omega]
        rw [hget, hr, BitVec.truncate, BitVec.getLsbD_setWidth]
        simp [hk, ofDual, Bit4.le_refl])
    intro k hk
    have hk' := hstep k hk
    cases hweB : we
    · rcases hvalSame hweB with ⟨rfl, rfl⟩
      simpa [hweB] using hk'
    · simpa [hweB] using hk'
  · exact dffBank_step_dual opSpecs hOpVal rceW (dffQWires qSpecs) rdWires hOpPat roms st preW
      latVal (BitVec.ofInt bits val) latK wr re hOpSz hre h1241 hw.2 (fun _ => hqW)

/-- Asserted reset preserves `dff 279` (`b_operand[1]`) because `b_re = wire 5271 = 0` and `1241 = 0`. -/
private def checkAllXResetBRe (rx : Bool) : Bool :=
  let (_st1, preW, _postW) := evalObservedRise serviceNetlist serviceRoms (allXState serviceNetlist) (serviceInputs false rx)
  preW.getD 5271 .x == .zero && preW.getD 1241 .x == .zero

private theorem allX_reset_bRe_zero (rx : Bool) : checkAllXResetBRe rx = true := by
  cases rx <;> native_decide

theorem dff279_preserved_on_reset (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup)
    (rx b1 : Bool) (h279 : powerup.dffs.getD 279 .x = Bit4.ofBool b1) :
    (evalObservedRise serviceNetlist serviceRoms powerup (serviceInputs false rx)).1.dffs.getD 279 .x =
      Bit4.ofBool b1 := by
  have hX := allX_reset_bRe_zero rx
  simp only [checkAllXResetBRe, Bool.and_eq_true, bit4_beq_eq] at hX
  have h5271 : (evalObservedRise serviceNetlist serviceRoms powerup (serviceInputs false rx)).2.1.getD 5271 .x = .zero :=
    allX_pre_wire_forces_all_powerups serviceNetlist serviceNetlist_dsp_wf serviceRoms
      (serviceInputs false rx) 5271 false hX.1 powerup hsh
  have h1241 : (evalObservedRise serviceNetlist serviceRoms powerup (serviceInputs false rx)).2.1.getD 1241 .x = .zero :=
    allX_pre_wire_forces_all_powerups serviceNetlist serviceNetlist_dsp_wf serviceRoms
      (serviceInputs false rx) 1241 false hX.2 powerup hsh
  have hsp : (bOpDffs[1]'(by decide)) = { idx := 279, kind := .dffre, q := 3980, d := 8305, ce := 5271, ctrl := 1241 } := rfl
  have hchk := checkDffSpecs_sound serviceNetlist bOpDffs bOpDffs_valid 1 (by decide)
  rw [hsp] at hchk
  rcases hchk with ⟨hi, hkind, _, _, hce, hctrl, hneg⟩
  have hasync : ∀ (s : CircuitState) (w : Array Bit4),
      (applyAsyncPass serviceNetlist s w).dffs.getD 279 .x = s.dffs.getD 279 .x :=
    fun s w => applyAsyncPass_dff_dffre serviceNetlist s w 279 hi hkind
  unfold evalObservedRise at h5271 h1241 ⊢
  dsimp only at h5271 h1241 ⊢
  have hstep1 : (evalCombWithInputs serviceNetlist (stepSeqEdge serviceNetlist serviceRoms
        (evalCombWithInputs serviceNetlist powerup (serviceInputs false rx)).1
        (evalCombWithInputs serviceNetlist powerup (serviceInputs false rx)).2 false) (serviceInputs false rx)).1.dffs.getD 279 .x =
      (stepSeqEdge serviceNetlist serviceRoms
        (evalCombWithInputs serviceNetlist powerup (serviceInputs false rx)).1
        (evalCombWithInputs serviceNetlist powerup (serviceInputs false rx)).2 false).dffs.getD 279 .x := by
    unfold evalCombWithInputs; dsimp only; exact hasync _ _
  rw [hstep1, stepSeqEdge_dff_getD serviceNetlist serviceRoms _ _ 279 hi hneg]
  dsimp only
  rw [hkind, hce, hctrl, h5271, h1241]
  have hlow : (evalCombWithInputs serviceNetlist powerup (serviceInputs false rx)).1.dffs.getD 279 .x =
      Bit4.ofBool b1 := by
    unfold evalCombWithInputs; dsimp only; rw [hasync, h279]
  rw [hlow]
  rfl

/-- Post-reset 1-cycle step for `dff 279` (`b_operand[1]`). -/
theorem bOpBit1_step (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (bVal : Int) (bWr : Bool) (latB : BitVec 64) (re : Bool)
    (h1241 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 1241 .x = .zero)
    (hre : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 5271 .x = Bit4.ofBool re)
    (hbq : ofDual ((BitVec.ofInt 64 bVal).getLsbD 1) bWr ≤ st.dffs.getD (bQDffs.getD 1 default).idx .x)
    (h279 : st.dffs.getD 279 .x = Bit4.ofBool (latB.getLsbD 1))
    (hwr : re = true → bWr = true) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))
    (stepSeqEdge serviceNetlist roms st preW false).dffs.getD 279 .x =
      Bit4.ofBool ((if re then BitVec.ofInt 64 bVal else latB).getLsbD 1) := by
  intro preW
  have hn := dffSpec_next bOpDffs bOpDffs_valid 1 (by decide) roms st preW
  have hsp : (bOpDffs[1]'(by decide)) = { idx := 279, kind := .dffre, q := 3980, d := 8305, ce := 5271, ctrl := 1241 } := rfl
  dsimp only at hn; rw [hsp] at hn; dsimp only at hn
  rw [hn, h279, hre, h1241]
  cases re
  · rfl
  · have hqW := dffSpec_q_wire bQDffs bQDffs_valid 1 (by decide) st hsh rst rx
    have hqSp : (bQDffs[1]'(by decide)).q = 8305 := rfl
    have hqIdx : (bQDffs[1]'(by decide)).idx = (bQDffs.getD 1 default).idx := rfl
    rw [hqSp, hqIdx] at hqW
    have hwrT := hwr rfl
    rw [hwrT] at hbq
    have hd : preW.getD 8305 .x = Bit4.ofBool ((BitVec.ofInt 64 bVal).getLsbD 1) := by
      rw [hqW]; exact eq_of_ofDual_le hbq
    rw [hd]
    simp only [↓reduceIte]
    generalize (BitVec.ofInt 64 bVal).getLsbD 1 = b1
    cases b1 <;> rfl

theorem bOpBit1_q_wire (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (latB : BitVec 64) (h279 : st.dffs.getD 279 .x = Bit4.ofBool (latB.getLsbD 1)) :
    (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 3980 .x =
      Bit4.ofBool (latB.getLsbD 1) := by
  have h := dffSpec_q_wire bOpDffs bOpDffs_valid 1 (by decide) st hsh rst rx
  have hsp : (bOpDffs[1]'(by decide)) = { idx := 279, kind := .dffre, q := 3980, d := 8305, ce := 5271, ctrl := 1241 } := rfl
  rw [hsp] at h; exact h.trans h279

theorem winnerOut_q_dual (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (val : Int) (wr : Bool) (latVal : BitVec 10) (latK : Bool)
    (hw : DffScalarPairHw st winnerQDffs winnerOpDffs 10 val wr latVal latK) :
    wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      dpWinnerOutWires ((BitVec.ofInt 10 val).truncate 9) wr := by
  have hpat : checkDffBankUniform winnerQDffs 5334 (resultWires.extract 0 10) (dffQWires winnerQDffs) = true := by
    have h := coreDffBankPatterns_valid
    unfold checkCoreDffBankPatterns at h; simp only [Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.2
  have h10 := dffBank_q_dual winnerQDffs winnerQDffs_valid 5334 (resultWires.extract 0 10)
    (dffQWires winnerQDffs) hpat st hsh rst rx (BitVec.ofInt 10 val) wr (by decide) hw.1
  have hEq : (dffQWires winnerQDffs).extract 0 9 = dpWinnerOutWires := by
    have h := coreDffBankPatterns_valid
    unfold checkCoreDffBankPatterns at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1.2
  rw [← hEq]
  intro k hk
  have h := wireBitsDual_slice h10 0 9 (by omega) k hk
  simpa [BitVec.getLsbD_extractLsb', BitVec.truncate, BitVec.getLsbD_setWidth, hk] using h

def SimpleValHw (st : CircuitState) (val : BitVec 64) (known : Bool) : Prop :=
  ∀ k < 64, ofDual (val.getLsbD k) known ≤ st.dffs.getD (simpleValDffs.getD k default).idx .x

theorem simpleVal_q_dual (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (val : BitVec 64) (known : Bool) (hw : SimpleValHw st val known) :
    wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      simpleQWires val known := by
  have hpat : checkDffBankUniform simpleValDffs 5439 simpleDWires simpleQWires = true := by
    have h := coreDffBankPatterns_valid
    unfold checkCoreDffBankPatterns at h; simp only [Bool.and_eq_true] at h
    exact h.1.1.1.2
  exact dffBank_q_dual simpleValDffs simpleValDffs_valid 5439 simpleDWires simpleQWires hpat
    st hsh rst rx val known (by decide) hw

theorem simpleVal_step (roms : Array (Array Nat)) (st : CircuitState) (preW : Array Bit4)
    (valOld valNew : BitVec 64) (kOld kNew ce : Bool)
    (hce : preW.getD 5439 .x = Bit4.ofBool ce) (h1241 : preW.getD 1241 .x = .zero)
    (hold : SimpleValHw st valOld kOld)
    (hnew : ce = true → wireBitsDual preW simpleDWires valNew kNew) :
    SimpleValHw (stepSeqEdge serviceNetlist roms st preW false)
      (if ce then valNew else valOld) (if ce then kNew else kOld) := by
  have hpat : checkDffBankUniform simpleValDffs 5439 simpleDWires simpleQWires = true := by
    have h := coreDffBankPatterns_valid
    unfold checkCoreDffBankPatterns at h; simp only [Bool.and_eq_true] at h
    exact h.1.1.1.2
  exact dffBank_step_dual simpleValDffs simpleValDffs_valid 5439 simpleDWires simpleQWires hpat
    roms st preW valOld valNew kOld kNew ce (by decide) hce h1241 hold hnew

/-! ### 5B. RAM16SDP4 Banks (`max` and `sum`) -/

def Ram16BankHw (st : CircuitState) (ramOffset nNibbles : Nat) (qSpecs : Array DffPinSpec)
    (ram : RamState) (written : Addr → Bool) (mkAddr : Nat → Addr)
    (latVal : BitVec (4 * nNibbles)) (latK : Bool) : Prop :=
  (∀ e < 8, ∀ k < nNibbles, ∀ b < 4,
    ofDual ((BitVec.ofInt (4 * nNibbles) (ram (mkAddr e))).getLsbD (4 * k + b)) (written (mkAddr e)) ≤
      (st.ram16s.getD (ramOffset + k) (Bit4.allX 64)).getD (e * 4 + b) .x) ∧
  (∀ k < 4 * nNibbles,
    ofDual (latVal.getLsbD k) latK ≤ st.dffs.getD (qSpecs.getD k default).idx .x)

private theorem ram16_spec_extract (isSum : Bool) (k : Nat) (hk : k < if isSum then 10 else 12) :
    let ramIdx := (if isSum then 12 else 0) + k
    let r := serviceNetlist.ram16s.getD ramIdx default
    let cIdx := (if isSum then sumRam16RdIndices else maxRam16RdIndices).getD k 0
    let rdOut := Array.ofFn (n := 4) fun b => (if isSum then 5491 else 5443) + 4 * k + b.val
    ramIdx < serviceNetlist.ram16s.size ∧
    r.wre = (if isSum then 2121 else 5175) ∧
    r.wad = (if isSum then #[2116, 2119, 2120, 1241] else #[5178, 5177, 5176, 1241]) ∧
    r.di = resultWires.extract (4 * k) (4 * k + 4) ∧
    ∃ (hc : cIdx < serviceNetlist.combCells.size),
      serviceNetlist.combCells[cIdx] =
        .ram16Rd ramIdx rdOut (if isSum then #[2023, 2022, 2020, 1241] else #[2122, 2124, 2125, 1241]) := by
  have hv := coreRam16Specs_valid
  unfold checkCoreRam16Specs at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  rcases hv with ⟨⟨hsz, hmax⟩, hsum⟩
  cases isSum
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hk ⊢
    have h1 := Array.all_eq_true.mp hmax k (by simpa using hk)
    simp only [Array.getElem_ofFn, id_eq, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨⟨⟨hwre, hwad⟩, hdi⟩, hcomb⟩
    have hcEq := combCellBeq_eq hcomb
    have hcLt : maxRam16RdIndices.getD k 0 < serviceNetlist.combCells.size := by
      by_cases hlt : maxRam16RdIndices.getD k 0 < serviceNetlist.combCells.size
      · exact hlt
      · have hdef : serviceNetlist.combCells.getD (maxRam16RdIndices.getD k 0) (.gnd 0) = .gnd 0 :=
          array_getD_of_not_lt serviceNetlist.combCells _ (.gnd 0) hlt
        rw [hdef] at hcEq; cases hcEq
    have hgetC : serviceNetlist.combCells.getD (maxRam16RdIndices.getD k 0) (.gnd 0) =
        serviceNetlist.combCells[maxRam16RdIndices.getD k 0] :=
      array_getD_of_lt serviceNetlist.combCells _ (.gnd 0) hcLt
    rw [hgetC] at hcEq
    exact ⟨by omega, hwre, hwad, hdi, hcLt, hcEq⟩
  · simp only [↓reduceIte] at hk ⊢
    have h1 := Array.all_eq_true.mp hsum k (by simpa using hk)
    simp only [Array.getElem_ofFn, id_eq, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨⟨⟨hwre, hwad⟩, hdi⟩, hcomb⟩
    have hcEq := combCellBeq_eq hcomb
    have hcLt : sumRam16RdIndices.getD k 0 < serviceNetlist.combCells.size := by
      by_cases hlt : sumRam16RdIndices.getD k 0 < serviceNetlist.combCells.size
      · exact hlt
      · have hdef : serviceNetlist.combCells.getD (sumRam16RdIndices.getD k 0) (.gnd 0) = .gnd 0 :=
          array_getD_of_not_lt serviceNetlist.combCells _ (.gnd 0) hlt
        rw [hdef] at hcEq; cases hcEq
    have hgetC : serviceNetlist.combCells.getD (sumRam16RdIndices.getD k 0) (.gnd 0) =
        serviceNetlist.combCells[sumRam16RdIndices.getD k 0] :=
      array_getD_of_lt serviceNetlist.combCells _ (.gnd 0) hcLt
    rw [hgetC] at hcEq
    exact ⟨by omega, hwre, hwad, hdi, hcLt, hcEq⟩

private def maxRam16RdCells : Array CombCell :=
  Array.ofFn (n := 12) fun k =>
    .ram16Rd k.val (Array.ofFn (n := 4) fun b => 5443 + 4 * k.val + b.val) #[2122, 2124, 2125, 1241]

private def sumRam16RdCells : Array CombCell :=
  Array.ofFn (n := 10) fun k =>
    .ram16Rd (12 + k.val) (Array.ofFn (n := 4) fun b => 5491 + 4 * k.val + b.val) #[2023, 2022, 2020, 1241]

private theorem maxRam16RdConeValid : checkConeCells serviceNetlist maxRam16RdIndices maxRam16RdCells = true := by
  native_decide

private theorem sumRam16RdConeValid : checkConeCells serviceNetlist sumRam16RdIndices sumRam16RdCells = true := by
  native_decide

theorem ram16Bank_q_dual (isSum : Bool) (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rst rx : Bool) (ram : RamState) (written : Addr → Bool) (mkAddr : Nat → Addr)
    (latVal : BitVec (4 * if isSum then 10 else 12)) (latK : Bool)
    (hw : Ram16BankHw st (if isSum then 12 else 0) (if isSum then 10 else 12)
      (if isSum then sumQDffs else maxQDffs) ram written mkAddr latVal latK) :
    wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      (if isSum then sumRdWires else maxRdWires) latVal latK := by
  have hp := coreDffBankPatterns_valid
  unfold checkCoreDffBankPatterns at hp; simp only [Bool.and_eq_true] at hp
  cases isSum
  · exact dffBank_q_dual maxQDffs maxQDffs_valid 5274
      (Array.ofFn (n := 48) fun i => 5443 + i.val) maxRdWires hp.1.1.2 st hsh rst rx latVal latK (by decide) hw.2
  · exact dffBank_q_dual sumQDffs sumQDffs_valid 5278
      (Array.ofFn (n := 40) fun i => 5491 + i.val) sumRdWires hp.1.2 st hsh rst rx latVal latK (by decide) hw.2

theorem ram16Bank_step (isSum : Bool) (roms : Array (Array Nat))
    (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (ram ram' : RamState) (written written' : Addr → Bool) (mkAddr : Nat → Addr)
    (latVal : BitVec (4 * if isSum then 10 else 12)) (latK : Bool)
    (we re : Bool) (wa ra : BitVec 3) (resBv : BitVec 64)
    (h1241 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 1241 .x = .zero)
    (hwe : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD (if isSum then 2121 else 5175) .x = Bit4.ofBool we)
    (hre : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD (if isSum then 5278 else 5274) .x = Bit4.ofBool re)
    (hwa : we = true → wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) (if isSum then sumWaWires else maxWaWires) wa)
    (hra : re = true → wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) (if isSum then sumRaWires else maxRaWires) ra)
    (hres : we = true → wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) resultWires resBv)
    (hramSame : ∀ e < 8, (we = true → e ≠ wa.toNat) → ram' (mkAddr e) = ram (mkAddr e) ∧ written' (mkAddr e) = written (mkAddr e))
    (hramWr : we = true → BitVec.ofInt (4 * if isSum then 10 else 12) (ram' (mkAddr wa.toNat)) = resBv.truncate (4 * if isSum then 10 else 12) ∧ written' (mkAddr wa.toNat) = true)
    (hw : Ram16BankHw st (if isSum then 12 else 0) (if isSum then 10 else 12)
      (if isSum then sumQDffs else maxQDffs) ram written mkAddr latVal latK) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))
    Ram16BankHw (stepSeqEdge serviceNetlist roms st preW false)
      (if isSum then 12 else 0) (if isSum then 10 else 12)
      (if isSum then sumQDffs else maxQDffs) ram' written' mkAddr
      (if re then BitVec.ofInt (4 * if isSum then 10 else 12) (ram (mkAddr ra.toNat)) else latVal)
      (if re then written (mkAddr ra.toNat) else latK) := by
  intro preW
  have hp := coreDffBankPatterns_valid
  unfold checkCoreDffBankPatterns at hp; simp only [Bool.and_eq_true] at hp
  have hMaxCells := checkConeCells_sound serviceNetlist maxRam16RdIndices maxRam16RdCells
    serviceNetlist_ssa maxRam16RdConeValid st (seedAll serviceNetlist st (svcInputs rst rx))
    (seedAll_size _ _ _)
  have hSumCells := checkConeCells_sound serviceNetlist sumRam16RdIndices sumRam16RdCells
    serviceNetlist_ssa sumRam16RdConeValid st (seedAll serviceNetlist st (svcInputs rst rx))
    (seedAll_size _ _ _)
  constructor
  · intro e he k hk b hb
    rcases ram16_spec_extract isSum k hk with ⟨hriLt, hwre, hwad, hdi, _, _⟩
    have hgetR : serviceNetlist.ram16s.getD ((if isSum then 12 else 0) + k) default =
        serviceNetlist.ram16s[(if isSum then 12 else 0) + k] := by simp [Array.getD, hriLt]
    rw [hgetR] at hwre hwad hdi
    rw [stepSeqEdge_ram16_getD serviceNetlist roms st preW _ hriLt]
    dsimp only
    rw [hwre, hwad, hdi, hwe]
    cases hweB : we
    · rcases hramSame e he (by intro h; rw [hweB] at h; cases h) with ⟨hrEq, hwEq⟩
      rw [hrEq, hwEq]
      simpa [Bit4.ofBool, ram16Write_zero] using hw.1 e he k hk b hb
    · have hwaArr : (if isSum then #[2116, 2119, 2120, 1241] else #[5178, 5177, 5176, 1241]) =
          Array.replicate 0 1241 ++ (if isSum then sumWaWires else maxWaWires) ++ Array.replicate 1 1241 := by
        cases isSum <;> rfl
      have hwadOpt : Bit4.bitsToOptionNat (getWires preW (if isSum then #[2116, 2119, 2120, 1241] else #[5178, 5177, 5176, 1241])) =
          some wa.toNat := by
        rw [hwaArr]
        have h := bitsToOptionNat_padZeros preW (if isSum then sumWaWires else maxWaWires) wa 0 1
          (by cases isSum <;> rfl) h1241 (hwa hweB)
        simpa using h
      have hmemSz : (st.ram16s.getD ((if isSum then 12 else 0) + k) (Bit4.allX 64)).size = 64 := by
        have hriS : (if isSum then 12 else 0) + k < st.ram16s.size := hsh.2.1 ▸ hriLt
        have h64 := hsh.2.2.1 ((if isSum then 12 else 0) + k) hriS
        simpa [Array.getD, hriS] using h64
      rw [Bit4.ofBool, ram16Write_one_getD _ hmemSz _ _ wa.toNat hwadOpt e (by omega) b hb]
      have hmod16 : wa.toNat % 16 = wa.toNat := Nat.mod_eq_of_lt (by have := wa.isLt; omega)
      rw [hmod16]
      by_cases hEq : e = wa.toNat
      · subst hEq
        simp only [↓reduceIte]
        rcases hramWr hweB with ⟨hvEq, hwrT⟩
        rw [hvEq, hwrT, BitVec.truncate, BitVec.getLsbD_setWidth]
        have hlt48 : 4 * k + b < 4 * (if isSum then 10 else 12) := by cases isSum <;> omega
        have hlt64 : 4 * k + b < 64 := by cases isSum <;> simp at hk <;> omega
        have hresSz : (resultWires.extract (4 * k) (4 * k + 4)).size = 4 := by
          have : resultWires.size = 64 := rfl; simp [this]; cases isSum <;> omega
        rw [getWires_getD preW _ b (by omega)]
        have hget : (resultWires.extract (4 * k) (4 * k + 4)).getD b 0 = resultWires.getD (4 * k + b) 0 := by
          have : resultWires.size = 64 := rfl
          simp [Array.getD, Array.getElem_extract, show 4 * k + b < resultWires.size by omega,
                show b < min (4 * k + 4) resultWires.size - 4 * k by omega]
        rw [hget, hres hweB (4 * k + b) hlt64]
        simp [hlt48, ofDual, Bit4.le_refl]
      · simp only [hEq, ↓reduceIte]
        rcases hramSame e he (fun _ => hEq) with ⟨hrEq, hwEq⟩
        rw [hrEq, hwEq]
        exact hw.1 e he k hk b hb
  · -- Output DFF bank (`maxQDffs` / `sumQDffs`)
    have hdDual : re = true →
        wireBitsDual preW (Array.ofFn (n := 4 * if isSum then 10 else 12) fun i => (if isSum then 5491 else 5443) + i.val)
          (BitVec.ofInt (4 * if isSum then 10 else 12) (ram (mkAddr ra.toNat))) (written (mkAddr ra.toNat)) := by
      intro hreT idx hidx
      have hk : idx / 4 < if isSum then 10 else 12 := by cases isSum <;> omega
      have hb : idx % 4 < 4 := by omega
      have hcell : CombCellEq st preW
          (.ram16Rd ((if isSum then 12 else 0) + idx / 4)
            (Array.ofFn (n := 4) fun b => (if isSum then 5491 else 5443) + 4 * (idx / 4) + b.val)
            (if isSum then #[2023, 2022, 2020, 1241] else #[2122, 2124, 2125, 1241])) := by
        cases isSum
        · simp only [Bool.false_eq_true, ↓reduceIte] at hk
          have hc := hMaxCells (idx / 4) (by simp [maxRam16RdCells]; omega)
          simpa [maxRam16RdCells] using hc
        · simp only [↓reduceIte] at hk
          have hc := hSumCells (idx / 4) (by simp [sumRam16RdCells]; omega)
          simpa [sumRam16RdCells] using hc
      dsimp only [CombCellEq] at hcell
      have hradArr : (if isSum then #[2023, 2022, 2020, 1241] else #[2122, 2124, 2125, 1241]) =
          Array.replicate 0 1241 ++ (if isSum then sumRaWires else maxRaWires) ++ Array.replicate 1 1241 := by
        cases isSum <;> rfl
      have hradOpt : Bit4.bitsToOptionNat (getWires preW (if isSum then #[2023, 2022, 2020, 1241] else #[2122, 2124, 2125, 1241])) =
          some ra.toNat := by
        rw [hradArr]
        have h := bitsToOptionNat_padZeros preW (if isSum then sumRaWires else maxRaWires) ra 0 1
          (by cases isSum <;> rfl) h1241 (hra hreT)
        simpa using h
      have hrdSz : (ram16Read (st.ram16s.getD ((if isSum then 12 else 0) + idx / 4) (Bit4.allX 64))
          (getWires preW (if isSum then #[2023, 2022, 2020, 1241] else #[2122, 2124, 2125, 1241]))).size = 4 := by
        unfold ram16Read; rw [hradOpt]; rfl
      have hcB := hcell (idx % 4) (by simp only [hrdSz, Array.size_ofFn, Nat.min_self]; exact hb)
      rw [ram16Read_getD _ _ ra.toNat hradOpt (idx % 4) hb] at hcB
      have hmod16 : ra.toNat % 16 = ra.toNat := Nat.mod_eq_of_lt (by have := ra.isLt; omega)
      rw [hmod16] at hcB
      have hwidEq : (Array.ofFn (n := 4 * if isSum then 10 else 12) fun i => (if isSum then 5491 else 5443) + i.val).getD idx 0 =
          (Array.ofFn (n := 4) fun b => (if isSum then 5491 else 5443) + 4 * (idx / 4) + b.val).getD (idx % 4) 0 := by
        rw [getD_ofFn _ idx 0 hidx, getD_ofFn _ (idx % 4) 0 hb]
        dsimp only; omega
      rw [hwidEq, hcB]
      have hidxEq : 4 * (idx / 4) + idx % 4 = idx := by omega
      simpa [hidxEq] using hw.1 ra.toNat ra.isLt (idx / 4) hk (idx % 4) hb
    cases isSum
    · exact dffBank_step_dual maxQDffs maxQDffs_valid 5274
        (Array.ofFn (n := 48) fun i => 5443 + i.val) maxRdWires hp.1.1.2 roms st preW
        latVal (BitVec.ofInt 48 (ram (mkAddr ra.toNat))) latK (written (mkAddr ra.toNat)) re
        (by decide) hre h1241 hw.2 hdDual
    · exact dffBank_step_dual sumQDffs sumQDffs_valid 5278
        (Array.ofFn (n := 40) fun i => 5491 + i.val) sumRdWires hp.1.2 roms st preW
        latVal (BitVec.ofInt 40 (ram (mkAddr ra.toNat))) latK (written (mkAddr ra.toNat)) re
        (by decide) hre h1241 hw.2 hdDual

/-! ### 5C. Scratch SDPB Slices (`serviceSdpbs[64..86]`) -/

def ScratchSdpbSliceHw (st : CircuitState) (sdpbIdx bw off bits nEntries : Nat)
    (ram : RamState) (written : Addr → Bool) (mkAddr : Nat → Addr)
    (latVal : BitVec bits) (latK : Bool) : Prop :=
  let sb := st.sdpbs.getD sdpbIdx (sdpbAllX bw)
  (∀ e < nEntries, ∀ b < min bw (bits - off),
    ofDual ((BitVec.ofInt bits (ram (mkAddr e))).getLsbD (off + b)) (written (mkAddr e)) ≤
      sb.mem.getD (e * bw + b) .x) ∧
  (∀ b < min bw (bits - off),
    ofDual (latVal.getLsbD (off + b)) latK ≤ sb.bpReg.getD b .x)

private theorem scratchSdpbTable_idx_lt :
    scratchSdpbTable.all (fun row => decide (row.1 < 87)) = true := by native_decide

private theorem scratch_sdpb_spec_extract (tIdx : Nat) (ht : tIdx < scratchSdpbTable.size) :
    let (idx, bw, cea, ceb, wa, ra, rdW, off) := scratchSdpbTable[tIdx]
    let adaPfx := if bw = 16 then #[5637, 5637, 1241, 1241] else #[5637, 5637, 5637, 5637, 1241]
    let adbPfx := if bw = 16 then #[1241, 1241, 1241, 1241] else #[1241, 1241, 1241, 1241, 1241]
    let activeBits := min bw (rdW.size - off)
    let expDi := padSlice (resultWires.extract 0 rdW.size) off bw
    idx < serviceNetlist.sdpbs.size ∧
    let s := serviceNetlist.sdpbs.getD idx default
    s.bitWidth = bw ∧ s.cea = cea ∧ s.ceb = ceb ∧ s.rst = 1241 ∧
    s.ada = padTo14 adaPfx wa ∧ s.adb = padTo14 adbPfx ra ∧ s.di = expDi ∧
    s.dout.extract 0 activeBits = rdW.extract off (off + activeBits) := by
  have hv := coreSdpbSpecs_valid
  unfold checkCoreSdpbSpecs at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hv
  rcases hv with ⟨hsz, _, hscr⟩
  have h1 := Array.all_eq_true.mp hscr tIdx ht
  have hidxLt : (scratchSdpbTable[tIdx]).1 < 87 :=
    decide_eq_true_eq.mp (Array.all_eq_true.mp scratchSdpbTable_idx_lt tIdx ht)
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h1
  rcases h1 with ⟨hbw, hcea, hceb, hrst, hada, hadb, hdi, hdout⟩
  have hlt : (scratchSdpbTable[tIdx]).1 < serviceNetlist.sdpbs.size := by omega
  exact ⟨hlt, hbw, hcea, hceb, hrst, hada, hadb, hdi, hdout⟩

theorem scratchSdpbSlice_q_dual (tIdx : Nat) (ht : tIdx < scratchSdpbTable.size)
    (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    {bits nEntries : Nat} (ram : RamState) (written : Addr → Bool) (mkAddr : Nat → Addr)
    (latVal : BitVec bits) (latK : Bool)
    (hbits : (scratchSdpbTable[tIdx]).2.2.2.2.2.2.1.size = bits)
    (hw : ScratchSdpbSliceHw st (scratchSdpbTable[tIdx]).1 (scratchSdpbTable[tIdx]).2.1
      (scratchSdpbTable[tIdx]).2.2.2.2.2.2.2 bits nEntries ram written mkAddr latVal latK) :
    let (_, bw, _, _, _, _, rdW, off) := scratchSdpbTable[tIdx]
    let W := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))
    ∀ b < min bw (bits - off),
      ofDual (latVal.getLsbD (off + b)) latK ≤ W.getD (rdW.getD (off + b) 0) .x := by
  rcases scratch_sdpb_spec_extract tIdx ht with ⟨hidxLt, hbw, _, _, _, _, _, _, hdout⟩
  simp only [List.get_eq_getElem, Array.getElem_toList] at hidxLt hbw hdout
  rcases hrow : scratchSdpbTable[tIdx] with ⟨idx, bw, cea, ceb, waW, raW, rdW, off⟩
  simp only [hrow] at hbits hw hidxLt hbw hdout ⊢
  intro b hb
  rw [array_getD_of_lt serviceNetlist.sdpbs _ default hidxLt] at hbw hdout
  have hdoutSz : (serviceNetlist.sdpbs[idx]).dout.size ≥ min bw (bits - off) := by
    have h := congrArg Array.size hdout
    simp only [Array.size_extract, hbits] at h
    omega
  have hbDout : b < (serviceNetlist.sdpbs[idx]).dout.size := by omega
  have hseed := (service_seed_wires st hsh rst rx).2.2.2.2.2.1 idx hidxLt b hbDout (by omega)
  have hElem : (serviceNetlist.sdpbs[idx]).dout[b] = rdW.getD (off + b) 0 := by
    have h1 := congrArg (fun a => a.getD b 0) hdout
    have hlt1 : b < ((serviceNetlist.sdpbs[idx]).dout.extract 0 (min bw (rdW.size - off))).size := by
      simp [Array.size_extract, hbits]; omega
    have hlt2 : b < (rdW.extract off (off + min bw (rdW.size - off))).size := by
      simp [Array.size_extract, hbits]; omega
    rw [array_getD_of_lt _ b 0 hlt1, array_getD_of_lt _ b 0 hlt2,
        Array.getElem_extract, Array.getElem_extract] at h1
    simp only [Nat.zero_add] at h1
    have hlt3 : off + b < rdW.size := by omega
    rw [array_getD_of_lt rdW (off + b) 0 hlt3]
    exact h1
  rw [← hElem, hseed]
  simpa [hbw] using hw.2 b hb

theorem scratchSdpbSlice_step (tIdx : Nat) (ht : tIdx < scratchSdpbTable.size)
    (roms : Array (Array Nat)) (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    {bits nEntries addrW : Nat} (ram ram' : RamState) (written written' : Addr → Bool)
    (mkAddr : Nat → Addr) (latVal : BitVec bits) (latK : Bool)
    (we re : Bool) (wa ra : BitVec addrW) (resBv : BitVec 64)
    (hbits : (scratchSdpbTable[tIdx]).2.2.2.2.2.2.1.size = bits)
    (hbits64 : bits ≤ 64)
    (hwaSz : (scratchSdpbTable[tIdx]).2.2.2.2.1.size = addrW)
    (hraSz : (scratchSdpbTable[tIdx]).2.2.2.2.2.1.size = addrW)
    (hbwValid : (scratchSdpbTable[tIdx]).2.1 = 16 ∧ addrW ≤ 10 ∧ nEntries ≤ 1024 ∨
                (scratchSdpbTable[tIdx]).2.1 = 32 ∧ addrW ≤ 9 ∧ nEntries ≤ 512)
    (h1241 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 1241 .x = .zero)
    (h5637 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 5637 .x = .one)
    (hwe : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD (scratchSdpbTable[tIdx]).2.2.1 .x = Bit4.ofBool we)
    (hre : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD (scratchSdpbTable[tIdx]).2.2.2.1 .x = Bit4.ofBool re)
    (hwa : we = true → wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) (scratchSdpbTable[tIdx]).2.2.2.2.1 wa)
    (hra : re = true → wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) (scratchSdpbTable[tIdx]).2.2.2.2.2.1 ra)
    (hres : we = true → wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) resultWires resBv)
    (hwaLt : we = true → wa.toNat < nEntries)
    (hraLt : re = true → ra.toNat < nEntries)
    (hramSame : ∀ e < nEntries, (we = true → e ≠ wa.toNat) → ram' (mkAddr e) = ram (mkAddr e) ∧ written' (mkAddr e) = written (mkAddr e))
    (hramWr : we = true → BitVec.ofInt bits (ram' (mkAddr wa.toNat)) = resBv.truncate bits ∧ written' (mkAddr wa.toNat) = true)
    (hw : ScratchSdpbSliceHw st (scratchSdpbTable[tIdx]).1 (scratchSdpbTable[tIdx]).2.1
      (scratchSdpbTable[tIdx]).2.2.2.2.2.2.2 bits nEntries ram written mkAddr latVal latK) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))
    ScratchSdpbSliceHw (stepSeqEdge serviceNetlist roms st preW false)
      (scratchSdpbTable[tIdx]).1 (scratchSdpbTable[tIdx]).2.1
      (scratchSdpbTable[tIdx]).2.2.2.2.2.2.2 bits nEntries ram' written' mkAddr
      (if re then BitVec.ofInt bits (ram (mkAddr ra.toNat)) else latVal)
      (if re then written (mkAddr ra.toNat) else latK) := by
  intro preW
  rcases scratch_sdpb_spec_extract tIdx ht with ⟨hidxLt, hbw, hcea, hceb, hrst, hada, hadb, hdi, _⟩
  simp only [List.get_eq_getElem, Array.getElem_toList] at hidxLt hbw hcea hceb hrst hada hadb hdi
  rcases hrow : scratchSdpbTable[tIdx] with ⟨idx, bw, cea, ceb, waW, raW, rdW, off⟩
  simp only [hrow] at hbits hwaSz hraSz hbwValid hwe hre hwa hra hw hidxLt hbw hcea hceb hrst hada hadb hdi ⊢
  rw [array_getD_of_lt serviceNetlist.sdpbs _ default hidxLt] at hbw hcea hceb hrst hada hadb hdi
  have hmemSz : (st.sdpbs.getD idx (sdpbAllX bw)).mem.size = 16384 := by
    have hS : idx < st.sdpbs.size := hsh.2.2.2.2.2.1 ▸ hidxLt
    have hshS := (hsh.2.2.2.2.2.2.1 idx hS hidxLt).1
    simpa [Array.getD, hS] using hshS
  have hnext := stepSeqEdge_sdpb_getD serviceNetlist roms st preW idx hidxLt
  dsimp only at hnext
  rw [hbw, hcea, hceb, hrst, hada, hadb, hdi, hwe, hre, h1241] at hnext
  have hdiBit : ∀ (hweT : we = true) (b : Nat) (hb : b < min bw (bits - off)),
      (getWires preW (padSlice (resultWires.extract 0 rdW.size) off bw)).getD b .x =
        Bit4.ofBool (resBv.getLsbD (off + b)) := by
    intro hweT b hb
    have h64 : resultWires.size = 64 := rfl
    have hsliceSz : ((resultWires.extract 0 rdW.size).extract off
        (min (resultWires.extract 0 rdW.size).size (off + bw))).size =
        min bw (bits - off) := by
      simp [Array.size_extract, h64, hbits]; omega
    have hpadSz : (padSlice (resultWires.extract 0 rdW.size) off bw).size = bw := by
      unfold padSlice; simp only [Array.size_append, Array.size_replicate, hsliceSz]; omega
    rw [getWires_getD preW _ b (by omega)]
    have hgetPad : (padSlice (resultWires.extract 0 rdW.size) off bw).getD b 0 =
        resultWires.getD (off + b) 0 := by
      unfold padSlice
      rw [array_getD_of_lt _ b 0 (by simp only [Array.size_append, Array.size_replicate, hsliceSz]; omega),
          Array.getElem_append_left (by omega),
          Array.getElem_extract, Array.getElem_extract,
          array_getD_of_lt resultWires (off + b) 0 (by omega)]
      simp only [Nat.zero_add]
    rw [hgetPad]
    exact hres hweT (off + b) (by omega)
  rcases hbwValid with ⟨hbw16, haddr10, hn1024⟩ | ⟨hbw32, haddr9, hn512⟩
  · -- `bw = 16`
    have hada16 : we = true →
        (getWires preW (padTo14 (if bw = 16 then #[5637, 5637, 1241, 1241] else #[5637, 5637, 5637, 5637, 1241]) waW)).getD 0 .x = .one ∧
        (getWires preW (padTo14 (if bw = 16 then #[5637, 5637, 1241, 1241] else #[5637, 5637, 5637, 5637, 1241]) waW)).getD 1 .x = .one ∧
        Bit4.bitsToOptionNat ((getWires preW (padTo14 (if bw = 16 then #[5637, 5637, 1241, 1241] else #[5637, 5637, 5637, 5637, 1241]) waW)).extract 4 14) = some wa.toNat ∧
        wa.toNat < 1024 := by
      intro hweT
      have hpadEq : padTo14 (if bw = 16 then #[5637, 5637, 1241, 1241] else #[5637, 5637, 5637, 5637, 1241]) waW =
          #[5637, 5637, 1241, 1241] ++ (waW ++ Array.replicate (10 - addrW) 1241) := by
        unfold padTo14; rw [hbw16]
        simp only [↓reduceIte, Array.size_append, hwaSz, Array.append_assoc]
        have h4 : (#[5637, 5637, 1241, 1241] : Array WireId).size = 4 := rfl
        rw [h4, show 14 - (4 + addrW) = 10 - addrW by omega]
      rw [hpadEq]
      refine ⟨?_, ?_, ?_, by have := hwaLt hweT; omega⟩
      · rw [getWires_getD preW _ 0 (by simp; omega),
            array_getD_of_lt _ 0 0 (by simp; omega),
            Array.getElem_append_left (by decide)]
        exact h5637
      · rw [getWires_getD preW _ 1 (by simp; omega),
            array_getD_of_lt _ 1 0 (by simp; omega),
            Array.getElem_append_left (by decide)]
        exact h5637
      · have hext : (getWires preW (#[5637, 5637, 1241, 1241] ++ (waW ++ Array.replicate (10 - addrW) 1241))).extract 4 14 =
            getWires preW (Array.replicate 0 1241 ++ waW ++ Array.replicate (10 - addrW) 1241) := by
          apply Array.ext
          · simp [getWires, hwaSz]; omega
          · intro k hk1 hk2
            simp only [getWires, Array.getElem_extract, Array.getElem_map]
            apply congrArg (fun w => preW.getD w .x)
            rw [Array.getElem_append_right (by change 4 ≤ 4 + k; omega)]
            simp [show 4 + k - 4 = k by omega]
        rw [hext]
        simpa using bitsToOptionNat_padZeros preW waW wa 0 (10 - addrW) hwaSz h1241 (hwa hweT)
    have hadb16 : re = true →
        Bit4.bitsToOptionNat (getWires preW (padTo14 (if bw = 16 then #[1241, 1241, 1241, 1241] else #[1241, 1241, 1241, 1241, 1241]) raW)) =
          some (ra.toNat * 16) ∧ ra.toNat < 1024 := by
      intro hreT
      have hpadEq : padTo14 (if bw = 16 then #[1241, 1241, 1241, 1241] else #[1241, 1241, 1241, 1241, 1241]) raW =
          Array.replicate 4 1241 ++ raW ++ Array.replicate (10 - addrW) 1241 := by
        unfold padTo14; rw [hbw16]
        simp only [↓reduceIte, Array.size_append, hraSz]
        have h4 : (#[1241, 1241, 1241, 1241] : Array WireId).size = 4 := rfl
        rw [h4, show 14 - (4 + addrW) = 10 - addrW by omega]; rfl
      rw [hpadEq]
      refine ⟨?_, by have := hraLt hreT; omega⟩
      simpa using bitsToOptionNat_padZeros preW raW ra 4 (10 - addrW) hraSz h1241 (hra hreT)
    have hstep := sdpbNext_bw16_step (st.sdpbs.getD idx (sdpbAllX bw)) hmemSz we re _ _
      (getWires preW (padSlice (resultWires.extract 0 rdW.size) off bw)) wa.toNat ra.toNat hada16 hadb16
    rw [hbw16] at hnext hw hstep hdiBit ⊢
    dsimp only [ScratchSdpbSliceHw] at hw ⊢
    rw [hnext]
    refine ⟨?_, ?_⟩
    · intro e he b hb
      rw [hstep.2.1 (e * 16 + b) (by omega)]
      cases hweB : we
      · rcases hramSame e he (by intro h; rw [hweB] at h; cases h) with ⟨hrEq, hwEq⟩
        simp only [Bool.false_eq_true, false_and, ↓reduceIte, hrEq, hwEq]
        exact hw.1 e he b hb
      · by_cases hEq : e = wa.toNat
        · subst hEq
          have hcond : true = true ∧ wa.toNat * 16 ≤ wa.toNat * 16 + b ∧ wa.toNat * 16 + b < wa.toNat * 16 + 16 := ⟨rfl, by omega, by omega⟩
          rw [ite_T hcond]
          have hsub : wa.toNat * 16 + b - wa.toNat * 16 = b := by omega
          rw [hsub, hdiBit hweB b (by omega)]
          rcases hramWr hweB with ⟨hvEq, hwrT⟩
          rw [hvEq, hwrT, BitVec.truncate, BitVec.getLsbD_setWidth]
          simp [show off + b < bits by omega, ofDual, Bit4.le_refl]
        · have hno : ¬ (true = true ∧ wa.toNat * 16 ≤ e * 16 + b ∧ e * 16 + b < wa.toNat * 16 + 16) := by omega
          rw [ite_F hno]
          rcases hramSame e he (fun _ => hEq) with ⟨hrEq, hwEq⟩
          rw [hrEq, hwEq]
          exact hw.1 e he b hb
    · intro b hb
      rw [hstep.2.2 b (by omega)]
      cases hreB : re
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hw.2 b hb
      · simp only [↓reduceIte]; exact hw.1 ra.toNat (hraLt hreB) b hb
  · -- `bw = 32`
    have hada32 : we = true →
        (getWires preW (padTo14 (if bw = 16 then #[5637, 5637, 1241, 1241] else #[5637, 5637, 5637, 5637, 1241]) waW)).getD 0 .x = .one ∧
        (getWires preW (padTo14 (if bw = 16 then #[5637, 5637, 1241, 1241] else #[5637, 5637, 5637, 5637, 1241]) waW)).getD 1 .x = .one ∧
        (getWires preW (padTo14 (if bw = 16 then #[5637, 5637, 1241, 1241] else #[5637, 5637, 5637, 5637, 1241]) waW)).getD 2 .x = .one ∧
        (getWires preW (padTo14 (if bw = 16 then #[5637, 5637, 1241, 1241] else #[5637, 5637, 5637, 5637, 1241]) waW)).getD 3 .x = .one ∧
        Bit4.bitsToOptionNat ((getWires preW (padTo14 (if bw = 16 then #[5637, 5637, 1241, 1241] else #[5637, 5637, 5637, 5637, 1241]) waW)).extract 5 14) = some wa.toNat ∧
        wa.toNat < 512 := by
      intro hweT
      have hpadEq : padTo14 (if bw = 16 then #[5637, 5637, 1241, 1241] else #[5637, 5637, 5637, 5637, 1241]) waW =
          #[5637, 5637, 5637, 5637, 1241] ++ (waW ++ Array.replicate (9 - addrW) 1241) := by
        unfold padTo14; rw [hbw32]
        simp only [show ¬ (32 = 16) by decide, ↓reduceIte, Array.size_append, hwaSz, Array.append_assoc]
        have h5 : (#[5637, 5637, 5637, 5637, 1241] : Array WireId).size = 5 := rfl
        rw [h5, show 14 - (5 + addrW) = 9 - addrW by omega]
      rw [hpadEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, by have := hwaLt hweT; omega⟩
      · rw [getWires_getD preW _ 0 (by simp; omega), array_getD_of_lt _ 0 0 (by simp; omega), Array.getElem_append_left (by decide)]; exact h5637
      · rw [getWires_getD preW _ 1 (by simp; omega), array_getD_of_lt _ 1 0 (by simp; omega), Array.getElem_append_left (by decide)]; exact h5637
      · rw [getWires_getD preW _ 2 (by simp; omega), array_getD_of_lt _ 2 0 (by simp; omega), Array.getElem_append_left (by decide)]; exact h5637
      · rw [getWires_getD preW _ 3 (by simp; omega), array_getD_of_lt _ 3 0 (by simp; omega), Array.getElem_append_left (by decide)]; exact h5637
      · have hext : (getWires preW (#[5637, 5637, 5637, 5637, 1241] ++ (waW ++ Array.replicate (9 - addrW) 1241))).extract 5 14 =
            getWires preW (Array.replicate 0 1241 ++ waW ++ Array.replicate (9 - addrW) 1241) := by
          apply Array.ext
          · simp [getWires, hwaSz]; omega
          · intro k hk1 hk2
            simp only [getWires, Array.getElem_extract, Array.getElem_map]
            apply congrArg (fun w => preW.getD w .x)
            rw [Array.getElem_append_right (by change 5 ≤ 5 + k; omega)]
            simp [show 5 + k - 5 = k by omega]
        rw [hext]
        simpa using bitsToOptionNat_padZeros preW waW wa 0 (9 - addrW) hwaSz h1241 (hwa hweT)
    have hadb32 : re = true →
        Bit4.bitsToOptionNat (getWires preW (padTo14 (if bw = 16 then #[1241, 1241, 1241, 1241] else #[1241, 1241, 1241, 1241, 1241]) raW)) =
          some (ra.toNat * 32) ∧ ra.toNat < 512 := by
      intro hreT
      have hpadEq : padTo14 (if bw = 16 then #[1241, 1241, 1241, 1241] else #[1241, 1241, 1241, 1241, 1241]) raW =
          Array.replicate 5 1241 ++ raW ++ Array.replicate (9 - addrW) 1241 := by
        unfold padTo14; rw [hbw32]
        simp only [show ¬ (32 = 16) by decide, ↓reduceIte, Array.size_append, hraSz]
        have h5 : (#[1241, 1241, 1241, 1241, 1241] : Array WireId).size = 5 := rfl
        rw [h5, show 14 - (5 + addrW) = 9 - addrW by omega]; rfl
      rw [hpadEq]
      refine ⟨?_, by have := hraLt hreT; omega⟩
      simpa using bitsToOptionNat_padZeros preW raW ra 5 (9 - addrW) hraSz h1241 (hra hreT)
    have hstep := sdpbNext_bw32_step (st.sdpbs.getD idx (sdpbAllX bw)) hmemSz we re _ _
      (getWires preW (padSlice (resultWires.extract 0 rdW.size) off bw)) wa.toNat ra.toNat hada32 hadb32
    rw [hbw32] at hnext hw hstep hdiBit ⊢
    dsimp only [ScratchSdpbSliceHw] at hw ⊢
    rw [hnext]
    refine ⟨?_, ?_⟩
    · intro e he b hb
      rw [hstep.2.1 (e * 32 + b) (by omega)]
      cases hweB : we
      · rcases hramSame e he (by intro h; rw [hweB] at h; cases h) with ⟨hrEq, hwEq⟩
        simp only [Bool.false_eq_true, false_and, ↓reduceIte, hrEq, hwEq]
        exact hw.1 e he b hb
      · by_cases hEq : e = wa.toNat
        · subst hEq
          have hcond : true = true ∧ wa.toNat * 32 ≤ wa.toNat * 32 + b ∧ wa.toNat * 32 + b < wa.toNat * 32 + 32 := ⟨rfl, by omega, by omega⟩
          rw [ite_T hcond]
          have hsub : wa.toNat * 32 + b - wa.toNat * 32 = b := by omega
          rw [hsub, hdiBit hweB b (by omega)]
          rcases hramWr hweB with ⟨hvEq, hwrT⟩
          rw [hvEq, hwrT, BitVec.truncate, BitVec.getLsbD_setWidth]
          simp [show off + b < bits by omega, ofDual, Bit4.le_refl]
        · have hno : ¬ (true = true ∧ wa.toNat * 32 ≤ e * 32 + b ∧ e * 32 + b < wa.toNat * 32 + 32) := by omega
          rw [ite_F hno]
          rcases hramSame e he (fun _ => hEq) with ⟨hrEq, hwEq⟩
          rw [hrEq, hwEq]
          exact hw.1 e he b hb
    · intro b hb
      rw [hstep.2.2 b (by omega)]
      cases hreB : re
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hw.2 b hb
      · simp only [↓reduceIte]; exact hw.1 ra.toNat (hraLt hreB) b hb

theorem wireBitsDual_of_2slices {W : Array Bit4} {wids : Array WireId} {n bw : Nat}
    {bv : BitVec n} {known : Bool} (hn : n ≤ bw + bw)
    (h0 : ∀ b < min bw (n - 0), ofDual (bv.getLsbD (0 + b)) known ≤ W.getD (wids.getD (0 + b) 0) .x)
    (h1 : ∀ b < min bw (n - bw), ofDual (bv.getLsbD (bw + b)) known ≤ W.getD (wids.getD (bw + b) 0) .x) :
    wireBitsDual W wids bv known := by
  intro k hk
  by_cases hc : k < bw
  · simpa using h0 k (by omega)
  · have h := h1 (k - bw) (by omega)
    have hkEq : bw + (k - bw) = k := by omega
    simpa [hkEq] using h

theorem wireBitsDual_of_3slices {W : Array Bit4} {wids : Array WireId} {n bw : Nat}
    {bv : BitVec n} {known : Bool} (hn : n ≤ bw + bw + bw)
    (h0 : ∀ b < min bw (n - 0), ofDual (bv.getLsbD (0 + b)) known ≤ W.getD (wids.getD (0 + b) 0) .x)
    (h1 : ∀ b < min bw (n - bw), ofDual (bv.getLsbD (bw + b)) known ≤ W.getD (wids.getD (bw + b) 0) .x)
    (h2 : ∀ b < min bw (n - (bw + bw)), ofDual (bv.getLsbD ((bw + bw) + b)) known ≤ W.getD (wids.getD ((bw + bw) + b) 0) .x) :
    wireBitsDual W wids bv known := by
  intro k hk
  by_cases c0 : k < bw
  · simpa using h0 k (by omega)
  · by_cases c1 : k < bw + bw
    · have h := h1 (k - bw) (by omega)
      have hkEq : bw + (k - bw) = k := by omega
      simpa [hkEq] using h
    · have h := h2 (k - (bw + bw)) (by omega)
      have hkEq : (bw + bw) + (k - (bw + bw)) = k := by omega
      simpa [hkEq] using h

/-! ### 5D. KV-Cache SDPBs (`serviceSdpbs[0..63]`) & `kcSel`/`vcSel` -/

def KvSdpbBankHw (st : CircuitState) (baseIdx : Nat) (isHi : Bool) (bank : Bank)
    (ram : RamState) (written : Addr → Bool) (latVal : BitVec 16) (latK : Bool) : Prop :=
  ∀ p < 16,
    let sb := st.sdpbs.getD (baseIdx + p) (sdpbAllX 1)
    (∀ e < (if isHi then 1 else 4), ∀ pos < 128, ∀ m < 32,
      let ell := if isHi then 4 else e
      let addr := e * 4096 + pos * 32 + m
      ofDual ((BitVec.ofInt 16 (ram (.idx3 bank ell pos m))).getLsbD p) (written (.idx3 bank ell pos m)) ≤
        sb.mem.getD addr .x) ∧
    ofDual (latVal.getLsbD p) latK ≤ sb.bpReg.getD 0 .x

private theorem kv_sdpb_spec_extract (which : Fin 4) (p : Nat) (hp : p < 16) :
    let base := which.val * 16
    let cea := match which.val with | 0 => 5294 | 1 => 5293 | 2 => 5261 | _ => 5259
    let ceb := match which.val with | 0 => 543  | 1 => 546  | 2 => 547  | _ => 549
    let wa  := if which.val < 2 then kcWaWires else vcWaWires
    let ra  := if which.val < 2 then kcRaWires else vcRaWires
    let rd  := match which.val with | 0 => kc0RdWires | 1 => kc1RdWires | 2 => vc0RdWires | _ => vc1RdWires
    base + p < serviceNetlist.sdpbs.size ∧
    let s := serviceNetlist.sdpbs.getD (base + p) default
    s.bitWidth = 1 ∧ s.cea = cea ∧ s.ceb = ceb ∧ s.rst = 1241 ∧
    s.ada = wa ∧ s.adb = ra ∧ s.di = #[resultWires.getD p 0] ∧ s.dout = #[rd.getD p 0] := by
  have hv := coreSdpbSpecs_valid
  unfold checkCoreSdpbSpecs at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hv
  rcases hv with ⟨hsz, hkv, _⟩
  have h1 := Array.all_eq_true.mp hkv p (by simpa using hp)
  simp only [Array.getElem_ofFn, id_eq, Bool.and_eq_true, beq_iff_eq, and_assoc] at h1
  rcases h1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8,
                  b1, b2, b3, b4, b5, b6, b7, b8,
                  c1, c2, c3, c4, c5, c6, c7, c8,
                  d1, d2, d3, d4, d5, d6, d7, d8⟩
  rcases which with ⟨w, hw⟩
  match w with
  | 0 =>
    simp only [Nat.zero_mul, Nat.zero_add, show (0 : Nat) < 2 by decide, ↓reduceIte]
    exact ⟨by omega, a1, a2, a3, a4, a5, a6, a7, a8⟩
  | 1 =>
    simp only [Nat.one_mul, show (1 : Nat) < 2 by decide, ↓reduceIte]
    exact ⟨by omega, b1, b2, b3, b4, b5, b6, b7, b8⟩
  | 2 =>
    simp only [show ¬ ((2 : Nat) < 2) by decide, ↓reduceIte]
    exact ⟨by omega, c1, c2, c3, c4, c5, c6, c7, c8⟩
  | 3 =>
    simp only [show ¬ ((3 : Nat) < 2) by decide, ↓reduceIte]
    exact ⟨by omega, d1, d2, d3, d4, d5, d6, d7, d8⟩
  | _ + 4 => omega

theorem kvSdpbBank_q_dual (which : Fin 4) (baseIdx : Nat) (isHi : Bool) (bank : Bank) (rd : Array WireId)
    (hbase : baseIdx = which.val * 16) (hhi : isHi = (which.val == 1 || which.val == 3))
    (hbank : bank = if which.val < 2 then .kc else .vc)
    (hrd : rd = match which.val with | 0 => kc0RdWires | 1 => kc1RdWires | 2 => vc0RdWires | _ => vc1RdWires)
    (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rst rx : Bool) (ram : RamState) (written : Addr → Bool) (latVal : BitVec 16) (latK : Bool)
    (hw : KvSdpbBankHw st baseIdx isHi bank ram written latVal latK) :
    wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) rd latVal latK := by
  subst hbase hhi hbank hrd
  intro p hp
  rcases kv_sdpb_spec_extract which p hp with ⟨hidxLt, hbw, _, _, _, _, _, _, hdout⟩
  have hgetS : serviceNetlist.sdpbs.getD (which.val * 16 + p) default = serviceNetlist.sdpbs[which.val * 16 + p]'hidxLt :=
    array_getD_of_lt serviceNetlist.sdpbs _ default hidxLt
  rw [hgetS] at hbw hdout
  have hseed := (service_seed_wires st hsh rst rx).2.2.2.2.2.1 (which.val * 16 + p) hidxLt 0 (by rw [hdout]; simp) (by omega)
  have hElem : (serviceNetlist.sdpbs[which.val * 16 + p]).dout[0]'(by rw [hdout]; simp) =
      (match which.val with | 0 => kc0RdWires | 1 => kc1RdWires | 2 => vc0RdWires | _ => vc1RdWires).getD p 0 := by
    simp [hdout]
  rw [hElem] at hseed
  rw [hseed]
  simpa [hbw] using (hw p hp).2

theorem kvSdpbBank_step (which : Fin 4) (baseIdx : Nat) (isHi : Bool) (bank : Bank)
    (ceaW cebW : WireId) (waW raW : Array WireId)
    (hbase : baseIdx = which.val * 16) (hhi : isHi = (which.val == 1 || which.val == 3))
    (hbank : bank = if which.val < 2 then .kc else .vc)
    (hceaW : ceaW = match which.val with | 0 => 5294 | 1 => 5293 | 2 => 5261 | _ => 5259)
    (hcebW : cebW = match which.val with | 0 => 543  | 1 => 546  | 2 => 547  | _ => 549)
    (hwaW : waW = if which.val < 2 then kcWaWires else vcWaWires)
    (hraW : raW = if which.val < 2 then kcRaWires else vcRaWires)
    (roms : Array (Array Nat))
    (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (ram ram' : RamState) (written written' : Addr → Bool) (latVal : BitVec 16) (latK : Bool)
    (we re : Bool) (wa ra : BitVec 14) (resBv : BitVec 64)
    (h1241 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 1241 .x = .zero)
    (hwe : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD ceaW .x = Bit4.ofBool we)
    (hre : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD cebW .x = Bit4.ofBool re)
    (hwa : we = true → wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) waW wa)
    (hra : re = true → wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) raW ra)
    (hres : we = true → wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) resultWires resBv)
    (hwaHi : we = true → isHi = true → wa.toNat < 4096)
    (hraHi : re = true → isHi = true → ra.toNat < 4096)
    (hramSame : ∀ e < (if isHi then 1 else 4), ∀ pos < 128, ∀ m < 32,
      (we = true → e * 4096 + pos * 32 + m ≠ wa.toNat) →
      let ell := if isHi then 4 else e
      ram' (.idx3 bank ell pos m) = ram (.idx3 bank ell pos m) ∧
      written' (.idx3 bank ell pos m) = written (.idx3 bank ell pos m))
    (hramWr : we = true →
      let ell := if isHi then 4 else wa.toNat / 4096
      let pos := (wa.toNat % 4096) / 32
      let m := wa.toNat % 32
      BitVec.ofInt 16 (ram' (.idx3 bank ell pos m)) = resBv.truncate 16 ∧
      written' (.idx3 bank ell pos m) = true)
    (hw : KvSdpbBankHw st baseIdx isHi bank ram written latVal latK) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))
    let rEll := if isHi then 4 else ra.toNat / 4096
    let rPos := (ra.toNat % 4096) / 32
    let rM := ra.toNat % 32
    KvSdpbBankHw (stepSeqEdge serviceNetlist roms st preW false)
      baseIdx isHi bank ram' written'
      (if re then BitVec.ofInt 16 (ram (.idx3 bank rEll rPos rM)) else latVal)
      (if re then written (.idx3 bank rEll rPos rM) else latK) := by
  subst hbase hhi hbank hceaW hcebW hwaW hraW
  intro preW rEll rPos rM p hp
  rcases kv_sdpb_spec_extract which p hp with ⟨hidxLt, hbw, hcea, hceb, hrst, hada, hadb, hdi, _⟩
  have hgetS : serviceNetlist.sdpbs.getD (which.val * 16 + p) default = serviceNetlist.sdpbs[which.val * 16 + p]'hidxLt :=
    array_getD_of_lt serviceNetlist.sdpbs _ default hidxLt
  rw [hgetS] at hbw hcea hceb hrst hada hadb hdi
  have hmemSz : (st.sdpbs.getD (which.val * 16 + p) (sdpbAllX 1)).mem.size = 16384 := by
    have hS : which.val * 16 + p < st.sdpbs.size := hsh.2.2.2.2.2.1 ▸ hidxLt
    have hshS := (hsh.2.2.2.2.2.2.1 (which.val * 16 + p) hS hidxLt).1
    simpa [Array.getD, hS] using hshS
  have hnext := stepSeqEdge_sdpb_getD serviceNetlist roms st preW (which.val * 16 + p) hidxLt
  dsimp only at hnext
  rw [hbw, hcea, hceb, hrst, hada, hadb, hdi, hwe, hre, h1241] at hnext
  have hadaOpt : we = true → Bit4.bitsToOptionNat (getWires preW (if which.val < 2 then kcWaWires else vcWaWires)) = some wa.toNat ∧ wa.toNat < 16384 :=
    fun hweT => ⟨bitsToOptionNat_getWires_bv preW _ wa (by split <;> rfl) (hwa hweT), wa.isLt⟩
  have hadbOpt : re = true → Bit4.bitsToOptionNat (getWires preW (if which.val < 2 then kcRaWires else vcRaWires)) = some ra.toNat ∧ ra.toNat < 16384 :=
    fun hreT => ⟨bitsToOptionNat_getWires_bv preW _ ra (by split <;> rfl) (hra hreT), ra.isLt⟩
  have hstep := sdpbNext_bw1_step (st.sdpbs.getD (which.val * 16 + p) (sdpbAllX 1)) hmemSz we re
    (getWires preW (if which.val < 2 then kcWaWires else vcWaWires))
    (getWires preW (if which.val < 2 then kcRaWires else vcRaWires))
    (getWires preW #[resultWires.getD p 0]) wa.toNat ra.toNat hadaOpt hadbOpt
  dsimp only
  rw [hnext]
  constructor
  · intro e he pos hpos m hm
    have haddrLt : e * 4096 + pos * 32 + m < 16384 := by
      cases hhiB : (which.val == 1 || which.val == 3) <;> simp [hhiB] at he <;> omega
    rw [hstep.2.1 (e * 4096 + pos * 32 + m) haddrLt]
    cases hweB : we
    · rcases hramSame e he pos hpos m hm (by intro h; rw [hweB] at h; cases h) with ⟨hrEq, hwEq⟩
      simp only [Bool.false_eq_true, false_and, ↓reduceIte, hrEq, hwEq]
      exact (hw p hp).1 e he pos hpos m hm
    · by_cases hEq : e * 4096 + pos * 32 + m = wa.toNat
      · simp only [hEq, and_self, ↓reduceIte]
        have hposEq : (wa.toNat % 4096) / 32 = pos := by omega
        have hmEq : wa.toNat % 32 = m := by omega
        have hellEq : (if (which.val == 1 || which.val == 3) = true then 4 else e) =
            (if (which.val == 1 || which.val == 3) = true then 4 else wa.toNat / 4096) := by
          cases hhiB : (which.val == 1 || which.val == 3)
          · simp [show wa.toNat / 4096 = e by omega]
          · rfl
        rcases hramWr hweB with ⟨hvEq, hwrT⟩
        rw [← hellEq, hposEq, hmEq] at hvEq hwrT
        rw [hvEq, hwrT, BitVec.truncate, BitVec.getLsbD_setWidth]
        have hdi0 : (getWires preW #[resultWires.getD p 0]).getD 0 .x = Bit4.ofBool (resBv.getLsbD p) := by
          simpa [getWires, Array.getD] using hres hweB p (by omega)
        rw [hdi0]
        simp [hp, ofDual, Bit4.le_refl]
      · simp only [hEq, and_false, ↓reduceIte]
        rcases hramSame e he pos hpos m hm (fun _ => hEq) with ⟨hrEq, hwEq⟩
        rw [hrEq, hwEq]
        exact (hw p hp).1 e he pos hpos m hm
  · rw [hstep.2.2]
    cases hreB : re
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hw p hp).2
    · simp only [↓reduceIte]
      have hraLt := ra.isLt
      have heLt : ra.toNat / 4096 < if (which.val == 1 || which.val == 3) = true then 1 else 4 := by
        cases hhiB : (which.val == 1 || which.val == 3)
        · simp; omega
        · have := hraHi hreB hhiB; simp; omega
      have haddrEq : (ra.toNat / 4096) * 4096 + rPos * 32 + rM = ra.toNat := by omega
      have h1 := (hw p hp).1 (ra.toNat / 4096) heLt rPos (by omega) rM (by omega)
      simpa [haddrEq, rEll, rPos, rM] using h1

theorem kvSel_q_dual (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (kcSel kcSelK vcSel vcSelK : Bool)
    (hkc : ofDual kcSel kcSelK ≤ st.dffs.getD kc_selected_dff .x)
    (hvc : ofDual vcSel vcSelK ≤ st.dffs.getD vc_selected_dff .x) :
    let W := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))
    ofDual kcSel kcSelK ≤ W.getD 3675 .x ∧ ofDual vcSel vcSelK ≤ W.getD 3672 .x := by
  have h1 := dffSpec_q_wire coreBankSelDffs coreBankSelDffs_valid 4 (by decide) st hsh rst rx
  have h2 := dffSpec_q_wire coreBankSelDffs coreBankSelDffs_valid 5 (by decide) st hsh rst rx
  have hsp4 : coreBankSelDffs[4]'(by decide) = { idx := 1285, kind := .dffre, q := 3675, d := 544, ce := 545, ctrl := 1241 } := rfl
  have hsp5 : coreBankSelDffs[5]'(by decide) = { idx := 1286, kind := .dffre, q := 3672, d := 544, ce := 548, ctrl := 1241 } := rfl
  rw [hsp4] at h1; rw [hsp5] at h2
  exact ⟨h1.symm ▸ hkc, h2.symm ▸ hvc⟩

theorem kvSel_step (isVc : Bool) (roms : Array (Array Nat)) (st : CircuitState) (preW : Array Bit4)
    (oldV oldK newV ce : Bool)
    (h1241 : preW.getD 1241 .x = .zero)
    (hce : preW.getD (if isVc then 548 else 545) .x = Bit4.ofBool ce)
    (hold : ofDual oldV oldK ≤ st.dffs.getD (if isVc then vc_selected_dff else kc_selected_dff) .x)
    (hcap : ce = true → (stepSeqEdge serviceNetlist roms st preW false).dffs.getD (if isVc then vc_selected_dff else kc_selected_dff) .x = Bit4.ofBool newV) :
    ofDual (if ce then newV else oldV) (if ce then true else oldK) ≤
      (stepSeqEdge serviceNetlist roms st preW false).dffs.getD (if isVc then vc_selected_dff else kc_selected_dff) .x := by
  cases ce
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases isVc
    · have hn := dffSpec_next coreBankSelDffs coreBankSelDffs_valid 4 (by decide) roms st preW
      have hsp4 : coreBankSelDffs[4]'(by decide) = { idx := 1285, kind := .dffre, q := 3675, d := 544, ce := 545, ctrl := 1241 } := rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at hce
      dsimp only at hn; rw [hsp4] at hn; dsimp only at hn
      rw [hce, h1241] at hn
      simpa [kc_selected_dff, hn, Bit4.ofBool, dffSyncNext, dffRstOverride, dffCeStep] using hold
    · have hn := dffSpec_next coreBankSelDffs coreBankSelDffs_valid 5 (by decide) roms st preW
      have hsp5 : coreBankSelDffs[5]'(by decide) = { idx := 1286, kind := .dffre, q := 3672, d := 544, ce := 548, ctrl := 1241 } := rfl
      simp only [↓reduceIte] at hce
      dsimp only at hn; rw [hsp5] at hn; dsimp only at hn
      rw [hce, h1241] at hn
      simpa [vc_selected_dff, hn, Bit4.ofBool, dffSyncNext, dffRstOverride, dffCeStep] using hold
  · simp only [↓reduceIte, ofDual]
    rw [hcap rfl]; exact Bit4.le_refl _

/-! ### 5E. Rotary pROM (`serviceProms[0]`) & Weight pROM (`serviceProms[1..160]` + `wrom_adareg_dffs`) -/

def RotaryPromHw (st : CircuitState) (latVal : BitVec 16) (latK : Bool) : Prop :=
  ∀ b < 16, ofDual (latVal.getLsbD b) latK ≤ (st.promBps.getD 0 (Bit4.allX 16)).getD b .x

def WeightPromHw (st : CircuitState) (wromBank : BitVec 4) (latVal : BitVec 10) (latK : Bool) : Prop :=
  latK = true →
    dffBitsEq st wrom_adareg_dffs wromBank ∧
    ∀ b < 10, (st.promBps.getD (1 + wromBank.toNat * 10 + b) (Bit4.allX 1)).getD 0 .x =
      Bit4.ofBool (latVal.getLsbD b)

private theorem rotary_prom_spec_extract :
    0 < serviceNetlist.proms.size ∧
    let p0 := serviceNetlist.proms.getD 0 default
    p0.bitWidth = 16 ∧ p0.romIdx = 0 ∧ p0.ce = 5235 ∧ p0.rst = 1241 ∧
    p0.ad = #[1241, 1241, 1241, 1241] ++ rotaryRaWires ∧ p0.dout = rotaryRdWires := by
  have hv := corePromSpecs_valid
  unfold checkCorePromSpecs at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hv
  rcases hv with ⟨hsz, hbw, hri, hce, hrst, had, hdout, _⟩
  exact ⟨by omega, hbw, hri, hce, hrst, had, hdout⟩

private theorem weight_prom_spec_extract (bank : Nat) (hbank : bank < 16) (b : Nat) (hb : b < 10) :
    let idx := 1 + bank * 10 + b
    idx < serviceNetlist.proms.size ∧
    let pr := serviceNetlist.proms.getD idx default
    pr.bitWidth = 1 ∧ pr.romIdx = idx ∧ pr.ce = wromBankEnWires.getD bank 0 ∧
    pr.rst = 1241 ∧ pr.ad = wromRaWires ∧ pr.dout = #[(weightBankRdWires bank).getD b 0] := by
  have hv := corePromSpecs_valid
  unfold checkCorePromSpecs at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hv
  rcases hv with ⟨hsz, _, _, _, _, _, _, hall⟩
  have h1 := Array.all_eq_true.mp hall bank (by simpa using hbank)
  simp only [Array.getElem_ofFn, id_eq] at h1
  have h2 := Array.all_eq_true.mp h1 b (by simpa using hb)
  simp only [Array.getElem_ofFn, Bool.and_eq_true, beq_iff_eq, and_assoc] at h2
  rcases h2 with ⟨hbw, hri, hce, hrst, had, hdout⟩
  have hRdEq : weightBankRdWiresArr.getD bank #[] = weightBankRdWires bank := by
    match bank with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
    | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
    | _ + 16 => omega
  rw [hRdEq] at hdout
  exact ⟨by omega, hbw, hri, hce, hrst, had, hdout⟩

theorem rotaryProm_q_dual (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (latVal : BitVec 16) (latK : Bool) (hw : RotaryPromHw st latVal latK) :
    wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      rotaryRdWires latVal latK := by
  rcases rotary_prom_spec_extract with ⟨h0Lt, hbw, _, _, _, _, hdout⟩
  have hgetP : serviceNetlist.proms.getD 0 default = serviceNetlist.proms[0] := by simp [Array.getD, h0Lt]
  rw [hgetP] at hbw hdout
  intro b hb
  have hseed := (service_seed_wires st hsh rst rx).2.2.2.2.1 0 h0Lt b (by rw [hdout]; exact hb) (by omega)
  have hElem : (serviceNetlist.proms[0]).dout[b]'(by rw [hdout]; exact hb) = rotaryRdWires.getD b 0 := by
    simp [hdout, Array.getD, show b < rotaryRdWires.size from hb]
  rw [hElem] at hseed
  rw [hseed]
  simpa [hbw] using hw b hb

theorem rotaryProm_step (st : CircuitState) (preW : Array Bit4)
    (latVal : BitVec 16) (latK re : Bool) (ra : BitVec 10)
    (h1241 : preW.getD 1241 .x = .zero)
    (hre : preW.getD 5235 .x = Bit4.ofBool re)
    (hra : re = true → wireBitsEq preW rotaryRaWires ra)
    (hw : RotaryPromHw st latVal latK) :
    RotaryPromHw (stepSeqEdge serviceNetlist serviceRoms st preW false)
      (if re then BitVec.ofInt 16 (decodeRotaryWord ra.toNat) else latVal)
      (if re then true else latK) := by
  rcases rotary_prom_spec_extract with ⟨h0Lt, hbw, hri, hce, hrst, had, _⟩
  have hgetP : serviceNetlist.proms.getD 0 default = serviceNetlist.proms[0] := by simp [Array.getD, h0Lt]
  rw [hgetP] at hbw hri hce hrst had
  have hnext := stepSeqEdge_prom_getD serviceNetlist serviceRoms st preW 0 h0Lt
  dsimp only at hnext
  rw [hbw, hri, hce, hrst, had, hre, h1241] at hnext
  intro b hb
  rw [hnext]
  cases hreB : re
  · simp only [Bool.false_eq_true, ↓reduceIte, Bit4.ofBool, promNext]
    exact hw b hb
  · simp only [↓reduceIte, Bit4.ofBool, ofDual]
    have hadEq : #[1241, 1241, 1241, 1241] ++ rotaryRaWires =
        Array.replicate 4 1241 ++ rotaryRaWires ++ Array.replicate 0 1241 := by rfl
    rw [hadEq]
    have hadOpt : Bit4.bitsToOptionNat (getWires preW (Array.replicate 4 1241 ++ rotaryRaWires ++ Array.replicate 0 1241)) =
        some (ra.toNat * 16) := by
      simpa using bitsToOptionNat_padZeros preW rotaryRaWires ra 4 0 (by rfl) h1241 (hra hreB)
    rw [promNext_rotary_step _ _ ra.toNat hadOpt b hb]
    exact Bit4.le_refl _

theorem weightProm_q_dual (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (wromBank : BitVec 4) (latVal : BitVec 10) (latK : Bool)
    (hw : WeightPromHw st wromBank latVal latK) :
    wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      weightQWires latVal latK := by
  cases hK : latK
  · exact wireBitsDual_false _ _ _
  · rcases hw hK with ⟨hadReg, hbits⟩
    have hadW : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
        wromAdaregWires wromBank := by
      intro k hk
      match k with
      | 0 =>
        have h := dffSpec_q_wire coreBankSelDffs coreBankSelDffs_valid 0 (by decide) st hsh rst rx
        exact h.trans (hadReg 0 (by omega))
      | 1 =>
        have h := dffSpec_q_wire coreBankSelDffs coreBankSelDffs_valid 1 (by decide) st hsh rst rx
        exact h.trans (hadReg 1 (by omega))
      | 2 =>
        have h := dffSpec_q_wire coreBankSelDffs coreBankSelDffs_valid 2 (by decide) st hsh rst rx
        exact h.trans (hadReg 2 (by omega))
      | 3 =>
        have h := dffSpec_q_wire coreBankSelDffs coreBankSelDffs_valid 3 (by decide) st hsh rst rx
        exact h.trans (hadReg 3 (by omega))
      | _ + 4 => omega
    have hbankW : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
        (weightBankRdWires wromBank.toNat) latVal := by
      intro b hb
      rcases weight_prom_spec_extract wromBank.toNat wromBank.isLt b hb with ⟨hidxLt, hbw, _, _, _, _, hdout⟩
      have hgetP : serviceNetlist.proms.getD (1 + wromBank.toNat * 10 + b) default =
          serviceNetlist.proms[1 + wromBank.toNat * 10 + b] := by simp [Array.getD, hidxLt]
      rw [hgetP] at hbw hdout
      have hseed := (service_seed_wires st hsh rst rx).2.2.2.2.1 (1 + wromBank.toNat * 10 + b) hidxLt 0
        (by rw [hdout]; simp) (by omega)
      have hElem : (serviceNetlist.proms[1 + wromBank.toNat * 10 + b]).dout[0]'(by rw [hdout]; simp) =
          (weightBankRdWires wromBank.toNat).getD b 0 := by simp [hdout]
      rw [hElem] at hseed
      rw [hseed]
      simpa [hbw] using hbits b hb
    exact wireBitsDual_of_eq (core_weight_mux_equiv st rst rx wromBank latVal hadW hbankW)

theorem weightProm_bankRd_eq (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (wromBank : BitVec 4) (latVal : BitVec 10)
    (hw : WeightPromHw st wromBank latVal true) :
    wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      (weightBankRdWires wromBank.toNat) latVal := by
  rcases hw rfl with ⟨_, hbits⟩
  intro b hb
  rcases weight_prom_spec_extract wromBank.toNat wromBank.isLt b hb with ⟨hidxLt, hbw, _, _, _, _, hdout⟩
  have hgetP : serviceNetlist.proms.getD (1 + wromBank.toNat * 10 + b) default =
      serviceNetlist.proms[1 + wromBank.toNat * 10 + b] := by simp [Array.getD, hidxLt]
  rw [hgetP] at hbw hdout
  have hseed := (service_seed_wires st hsh rst rx).2.2.2.2.1 (1 + wromBank.toNat * 10 + b) hidxLt 0
    (by rw [hdout]; simp) (by omega)
  have hElem : (serviceNetlist.proms[1 + wromBank.toNat * 10 + b]).dout[0]'(by rw [hdout]; simp) =
      (weightBankRdWires wromBank.toNat).getD b 0 := by simp [hdout]
  rw [hElem] at hseed
  rw [hseed]
  simpa [hbw] using hbits b hb

theorem weightProm_step (st : CircuitState) (preW : Array Bit4)
    (wromBank : BitVec 4) (latVal : BitVec 10) (latK wread : Bool) (waddr : BitVec 18)
    (h1241 : preW.getD 1241 .x = .zero)
    (h2040 : preW.getD 2040 .x = Bit4.ofBool wread)
    (hbankEn : ∀ b < 16, preW.getD (wromBankEnWires.getD b 0) .x =
      Bit4.ofBool (wread && (waddr.extractLsb' 14 4 == BitVec.ofNat 4 b)))
    (hra : wread = true → wireBitsEq preW wromRaWires (waddr.truncate 14))
    (hadCap : wread = true →
      dffBitsEq (stepSeqEdge serviceNetlist serviceRoms st preW false) wrom_adareg_dffs (waddr.extractLsb' 14 4))
    (hw : WeightPromHw st wromBank latVal latK) :
    WeightPromHw (stepSeqEdge serviceNetlist serviceRoms st preW false)
      (if wread then waddr.extractLsb' 14 4 else wromBank)
      (if wread then BitVec.ofInt 10 (decodeWeightWord waddr.toNat) else latVal)
      (if wread then true else latK) := by
  cases hwr : wread
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hwr] at h2040
    intro hK
    rcases hw hK with ⟨hadReg, hbits⟩
    refine ⟨?_, ?_⟩
    · intro k hk
      have hstep := fun i (hi : i < coreBankSelDffs.size) =>
        dffSpec_next coreBankSelDffs coreBankSelDffs_valid i hi serviceRoms st preW
      match k with
      | 0 =>
        have hs := hstep 0 (by decide)
        have hsp : coreBankSelDffs[0]'(by decide) = { idx := 1281, kind := .dffre, q := 6215, d := 2044, ce := 2040, ctrl := 1241 } := rfl
        dsimp only at hs; rw [hsp] at hs; dsimp only at hs
        rw [show wrom_adareg_dffs.getD 0 0 = 1281 by rfl, hs, h2040, h1241]
        simpa [Bit4.ofBool, dffSyncNext, dffRstOverride, dffCeStep] using hadReg 0 (by omega)
      | 1 =>
        have hs := hstep 1 (by decide)
        have hsp : coreBankSelDffs[1]'(by decide) = { idx := 1282, kind := .dffre, q := 6195, d := 2043, ce := 2040, ctrl := 1241 } := rfl
        dsimp only at hs; rw [hsp] at hs; dsimp only at hs
        rw [show wrom_adareg_dffs.getD 1 0 = 1282 by rfl, hs, h2040, h1241]
        simpa [Bit4.ofBool, dffSyncNext, dffRstOverride, dffCeStep] using hadReg 1 (by omega)
      | 2 =>
        have hs := hstep 2 (by decide)
        have hsp : coreBankSelDffs[2]'(by decide) = { idx := 1283, kind := .dffre, q := 6154, d := 3638, ce := 2040, ctrl := 1241 } := rfl
        dsimp only at hs; rw [hsp] at hs; dsimp only at hs
        rw [show wrom_adareg_dffs.getD 2 0 = 1283 by rfl, hs, h2040, h1241]
        simpa [Bit4.ofBool, dffSyncNext, dffRstOverride, dffCeStep] using hadReg 2 (by omega)
      | 3 =>
        have hs := hstep 3 (by decide)
        have hsp : coreBankSelDffs[3]'(by decide) = { idx := 1284, kind := .dffre, q := 305, d := 3639, ce := 2040, ctrl := 1241 } := rfl
        dsimp only at hs; rw [hsp] at hs; dsimp only at hs
        rw [show wrom_adareg_dffs.getD 3 0 = 1284 by rfl, hs, h2040, h1241]
        simpa [Bit4.ofBool, dffSyncNext, dffRstOverride, dffCeStep] using hadReg 3 (by omega)
      | _ + 4 => omega
    · intro b hb
      rcases weight_prom_spec_extract wromBank.toNat wromBank.isLt b hb with ⟨hidxLt, hbw, hri, hce, hrst, _, _⟩
      have hgetP : serviceNetlist.proms.getD (1 + wromBank.toNat * 10 + b) default =
          serviceNetlist.proms[1 + wromBank.toNat * 10 + b] := by simp [Array.getD, hidxLt]
      rw [hgetP] at hbw hri hce hrst
      have hnext := stepSeqEdge_prom_getD serviceNetlist serviceRoms st preW (1 + wromBank.toNat * 10 + b) hidxLt
      dsimp only at hnext
      have hbe := hbankEn wromBank.toNat wromBank.isLt
      rw [hwr, Bool.false_and] at hbe
      rw [hbw, hri, hce, hrst, hbe, h1241] at hnext
      simpa [hnext, Bit4.ofBool, promNext] using hbits b hb
  · simp only [↓reduceIte]
    intro _
    refine ⟨hadCap hwr, fun b hb => ?_⟩
    let bank := waddr.extractLsb' 14 4
    rcases weight_prom_spec_extract bank.toNat bank.isLt b hb with ⟨hidxLt, hbw, hri, hce, hrst, had, _⟩
    have hgetP : serviceNetlist.proms.getD (1 + bank.toNat * 10 + b) default =
        serviceNetlist.proms[1 + bank.toNat * 10 + b] := by simp [Array.getD, hidxLt]
    rw [hgetP] at hbw hri hce hrst had
    have hnext := stepSeqEdge_prom_getD serviceNetlist serviceRoms st preW (1 + bank.toNat * 10 + b) hidxLt
    dsimp only at hnext
    have hEqBank : (bank == BitVec.ofNat 4 bank.toNat) = true := by simp [BitVec.ofNat_toNat]
    have hbe := hbankEn bank.toNat bank.isLt
    rw [hwr, Bool.true_and] at hbe
    rw [hbw, hri, hce, hrst, had, hbe, hEqBank, h1241] at hnext
    rw [hnext]
    have hadOpt : Bit4.bitsToOptionNat (getWires preW wromRaWires) = some (waddr.truncate 14).toNat :=
      bitsToOptionNat_getWires_bv preW wromRaWires (waddr.truncate 14) (by rfl) (hra hwr)
    have hsplit : bank.toNat * 16384 + (waddr.truncate 14).toNat = waddr.toNat := by
      have h1 : bank.toNat = waddr.toNat / 16384 := by
        simp [bank, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
        have := waddr.isLt; omega
      have h2 : (waddr.truncate 14).toNat = waddr.toNat % 16384 := by
        simp [BitVec.truncate, BitVec.toNat_setWidth]
      omega
    rw [← hsplit]
    exact promNext_weight_step _ _ bank.toNat (waddr.truncate 14).toNat b (waddr.truncate 14).isLt hb hadOpt

/-! ### 5F. Unified `CoreMemHwState`, Reset Establishment, & Read-Latch Wire Projection -/

/-- Complete hardware sequential memory invariant for ALL 25 core memory banks
    (9 scalar DFF pairs + `dff 279`, `simple_value_q`, 22 RAM16s + `max`/`sum` Q DFFs,
    23 scratch SDPBs, 64 KV-cache SDPBs + `kcSel`/`vcSel`, 161 pROMs + `wrom_adareg`). -/
structure CoreMemHwState (st : CircuitState) (ram : RamState) (written : Addr → Bool)
    (lat : CoreReadLatches) (simpleVal : BitVec 64) (simpleK : Bool) (wromBank : BitVec 4) : Prop where
  hToken  : DffScalarPairHw st tokenQDffs  tokenOpDffs  10 (ram (.scalar .token))  (written (.scalar .token))  lat.token  lat.tokenK
  hSs     : DffScalarPairHw st ssQDffs     ssOpDffs     48 (ram (.scalar .ss))     (written (.scalar .ss))     lat.ss     lat.ssK
  hDen    : DffScalarPairHw st denQDffs    denOpDffs    48 (ram (.scalar .den))    (written (.scalar .den))    lat.den    lat.denK
  hA      : DffScalarPairHw st aQDffs      aOpDffs      64 (ram (.scalar .a))      (written (.scalar .a))      lat.a      lat.aK
  hB      : DffScalarPairHw st bQDffs      bOpDffs      64 (ram (.scalar .b))      (written (.scalar .b))      lat.b      lat.bK
  hB279   : st.dffs.getD 279 .x = Bit4.ofBool (lat.b.getLsbD 1)
  hC      : DffScalarPairHw st cQDffs      cOpDffs      64 (ram (.scalar .c))      (written (.scalar .c))      lat.c      lat.cK
  hE      : DffScalarPairHw st eQDffs      eOpDffs      32 (ram (.scalar .e))      (written (.scalar .e))      lat.e      lat.eK
  hBest   : DffScalarPairHw st bestQDffs   bestOpDffs   48 (ram (.scalar .best))   (written (.scalar .best))   lat.best   lat.bestK
  hWinner : DffScalarPairHw st winnerQDffs winnerOpDffs 10 (ram (.scalar .winner)) (written (.scalar .winner)) lat.winner lat.winnerK
  hSimple : SimpleValHw st simpleVal simpleK
  hMax    : Ram16BankHw st 0  12 maxQDffs ram written (fun e => .idx1 .max e) lat.max_ lat.maxK
  hSum    : Ram16BankHw st 12 10 sumQDffs ram written (fun e => .idx1 .sum e) lat.sum_ lat.sumK
  hScore0 : ScratchSdpbSliceHw st 64 16 0  40 1024 ram written (fun e => .idx2 .score (e / 128) (e % 128)) lat.score lat.scoreK
  hScore1 : ScratchSdpbSliceHw st 65 16 16 40 1024 ram written (fun e => .idx2 .score (e / 128) (e % 128)) lat.score lat.scoreK
  hScore2 : ScratchSdpbSliceHw st 66 16 32 40 1024 ram written (fun e => .idx2 .score (e / 128) (e % 128)) lat.score lat.scoreK
  hProb0  : ScratchSdpbSliceHw st 67 16 0  32 1024 ram written (fun e => .idx2 .prob  (e / 128) (e % 128)) lat.prob  lat.probK
  hProb1  : ScratchSdpbSliceHw st 68 16 16 32 1024 ram written (fun e => .idx2 .prob  (e / 128) (e % 128)) lat.prob  lat.probK
  hLogit0 : ScratchSdpbSliceHw st 69 32 0  40 512  ram written (fun e => .idx1 .logit e) lat.logit lat.logitK
  hLogit1 : ScratchSdpbSliceHw st 70 32 32 40 512  ram written (fun e => .idx1 .logit e) lat.logit lat.logitK
  hGate0  : ScratchSdpbSliceHw st 71 32 0  40 256  ram written (fun e => .idx1 .gate  e) lat.gate  lat.gateK
  hGate1  : ScratchSdpbSliceHw st 72 32 32 40 256  ram written (fun e => .idx1 .gate  e) lat.gate  lat.gateK
  hUp0    : ScratchSdpbSliceHw st 73 32 0  40 256  ram written (fun e => .idx1 .up    e) lat.up    lat.upK
  hUp1    : ScratchSdpbSliceHw st 74 32 32 40 256  ram written (fun e => .idx1 .up    e) lat.up    lat.upK
  hAtt0   : ScratchSdpbSliceHw st 75 32 0  56 64   ram written (fun e => .idx1 .att   e) lat.att   lat.attK
  hAtt1   : ScratchSdpbSliceHw st 76 32 32 56 64   ram written (fun e => .idx1 .att   e) lat.att   lat.attK
  hQ0     : ScratchSdpbSliceHw st 77 32 0  40 64   ram written (fun e => .idx1 .q     e) lat.q     lat.qK
  hQ1     : ScratchSdpbSliceHw st 78 32 32 40 64   ram written (fun e => .idx1 .q     e) lat.q     lat.qK
  hOut0   : ScratchSdpbSliceHw st 79 32 0  40 64   ram written (fun e => .idx1 .out   e) lat.out   lat.outK
  hOut1   : ScratchSdpbSliceHw st 80 32 32 40 64   ram written (fun e => .idx1 .out   e) lat.out   lat.outK
  hK0     : ScratchSdpbSliceHw st 81 32 0  40 32   ram written (fun e => .idx1 .k     e) lat.k     lat.kK
  hK1     : ScratchSdpbSliceHw st 82 32 32 40 32   ram written (fun e => .idx1 .k     e) lat.k     lat.kK
  hV0     : ScratchSdpbSliceHw st 83 32 0  40 32   ram written (fun e => .idx1 .v     e) lat.v     lat.vK
  hV1     : ScratchSdpbSliceHw st 84 32 32 40 32   ram written (fun e => .idx1 .v     e) lat.v     lat.vK
  hX0     : ScratchSdpbSliceHw st 85 16 0  16 64   ram written (fun e => .idx1 .x     e) lat.x     lat.xK
  hN0     : ScratchSdpbSliceHw st 86 16 0  16 64   ram written (fun e => .idx1 .n     e) lat.n     lat.nK
  hKc0    : KvSdpbBankHw st 0  false .kc ram written lat.kc0 lat.kc0K
  hKc1    : KvSdpbBankHw st 16 true  .kc ram written lat.kc1 lat.kc1K
  hVc0    : KvSdpbBankHw st 32 false .vc ram written lat.vc0 lat.vc0K
  hVc1    : KvSdpbBankHw st 48 true  .vc ram written lat.vc1 lat.vc1K
  hKcSel  : ofDual lat.kcSel lat.kcSelK ≤ st.dffs.getD kc_selected_dff .x
  hVcSel  : ofDual lat.vcSel lat.vcSelK ≤ st.dffs.getD vc_selected_dff .x
  hRotary : RotaryPromHw st lat.rotary lat.rotaryK
  hWeight : WeightPromHw st wromBank lat.weightQ lat.weightK

/-- Initial cold `CoreReadLatches` carrying ONLY the single 2-state cold bit `b1` at `b[1]`. -/
def coldReadLatches (b1 : Bool) : CoreReadLatches :=
  { b := if b1 then 2#64 else 0#64 }

/-- ANY state `st` with `st.dffs.getD 279 .x = Bit4.ofBool b1` trivially satisfies `CoreMemHwState`
    for `RamState.empty`, `written := fun _ => false`, and `coldReadLatches b1`! -/
theorem core_mem_reset_establishes (st : CircuitState) (b1 : Bool)
    (h279 : st.dffs.getD 279 .x = Bit4.ofBool b1) :
    CoreMemHwState st RamState.empty (fun _ => false) (coldReadLatches b1) 0#64 false 0#4 := by
  have hB1 : ((coldReadLatches b1).b).getLsbD 1 = b1 := by cases b1 <;> decide
  exact {
    hToken  := ⟨fun _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hSs     := ⟨fun _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hDen    := ⟨fun _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hA      := ⟨fun _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hB      := ⟨fun _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hB279   := by rw [hB1]; exact h279
    hC      := ⟨fun _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hE      := ⟨fun _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hBest   := ⟨fun _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hWinner := ⟨fun _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hSimple := fun _ _ => ofDual_x _ _
    hMax    := ⟨fun _ _ _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hSum    := ⟨fun _ _ _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hScore0 := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hScore1 := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hScore2 := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hProb0  := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hProb1  := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hLogit0 := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hLogit1 := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hGate0  := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hGate1  := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hUp0    := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hUp1    := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hAtt0   := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hAtt1   := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hQ0     := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hQ1     := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hOut0   := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hOut1   := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hK0     := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hK1     := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hV0     := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hV1     := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hX0     := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hN0     := ⟨fun _ _ _ _ => ofDual_x _ _, fun _ _ => ofDual_x _ _⟩
    hKc0    := fun _ _ => ⟨fun _ _ _ _ _ _ => ofDual_x _ _, ofDual_x _ _⟩
    hKc1    := fun _ _ => ⟨fun _ _ _ _ _ _ => ofDual_x _ _, ofDual_x _ _⟩
    hVc0    := fun _ _ => ⟨fun _ _ _ _ _ _ => ofDual_x _ _, ofDual_x _ _⟩
    hVc1    := fun _ _ => ⟨fun _ _ _ _ _ _ => ofDual_x _ _, ofDual_x _ _⟩
    hKcSel  := ofDual_x _ _
    hVcSel  := ofDual_x _ _
    hRotary := fun _ _ => ofDual_x _ _
    hWeight := fun h => by cases h
  }

/-- Project `CoreMemHwState` directly into `CoreReadLatchesHw`, `simpleQWires`, and `dpWinnerOutWires`! -/
theorem core_mem_read_latches_hw (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (ram : RamState) (written : Addr → Bool) (lat : CoreReadLatches)
    (simpleVal : BitVec 64) (simpleK : Bool) (wromBank : BitVec 4)
    (hm : CoreMemHwState st ram written lat simpleVal simpleK wromBank)
    (htape : wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx)))
      tapeRdWires lat.tape lat.tapeK) :
    let W := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))
    CoreReadLatchesHw W lat ∧
    wireBitsDual W simpleQWires simpleVal simpleK ∧
    wireBitsDual W dpWinnerOutWires ((BitVec.ofInt 10 (ram (.scalar .winner))).truncate 9) (written (.scalar .winner)) := by
  have hp := coreDffBankPatterns_valid
  unfold checkCoreDffBankPatterns at hp
  simp only [Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, pTokOp⟩, _⟩, pSsOp⟩, _⟩, pDenOp⟩, _⟩, pAOp⟩, _⟩, pBOp⟩, _⟩, pCOp⟩, _⟩, pEOp⟩, _⟩, pBestOp⟩, _⟩, pWinOp⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hkvSel := kvSel_q_dual st hsh rst rx lat.kcSel lat.kcSelK lat.vcSel lat.vcSelK hm.hKcSel hm.hVcSel
  refine ⟨⟨htape,
    dffScalarPair_q_dual tokenQDffs tokenOpDffs tokenOpDffs_valid 5262 tokenRdWires pTokOp st hsh rst rx (by decide) hm.hToken,
    dffScalarPair_q_dual ssQDffs ssOpDffs ssOpDffs_valid 5357 ssRdWires pSsOp st hsh rst rx (by decide) hm.hSs,
    dffScalarPair_q_dual denQDffs denOpDffs denOpDffs_valid 2229 denRdWires pDenOp st hsh rst rx (by decide) hm.hDen,
    dffScalarPair_q_dual aQDffs aOpDffs aOpDffs_valid 2225 aRdWires pAOp st hsh rst rx (by decide) hm.hA,
    dffScalarPair_q_dual bQDffs bOpDffs bOpDffs_valid 5271 bRdWires pBOp st hsh rst rx (by decide) hm.hB,
    dffScalarPair_q_dual cQDffs cOpDffs cOpDffs_valid 5272 cRdWires pCOp st hsh rst rx (by decide) hm.hC,
    dffScalarPair_q_dual eQDffs eOpDffs eOpDffs_valid 5273 eRdWires pEOp st hsh rst rx (by decide) hm.hE,
    dffScalarPair_q_dual bestQDffs bestOpDffs bestOpDffs_valid 2224 bestRdWires pBestOp st hsh rst rx (by decide) hm.hBest,
    dffScalarPair_q_dual winnerQDffs winnerOpDffs winnerOpDffs_valid 2223 winnerRdWires pWinOp st hsh rst rx (by decide) hm.hWinner,
    by intro k hk; simpa using scratchSdpbSlice_q_dual 21 (by decide) st hsh rst rx ram written _ lat.x lat.xK (by decide) hm.hX0 k (by omega),
    by intro k hk; simpa using scratchSdpbSlice_q_dual 22 (by decide) st hsh rst rx ram written _ lat.n lat.nK (by decide) hm.hN0 k (by omega),
    wireBitsDual_of_2slices (bw := 32) (by omega)
      (scratchSdpbSlice_q_dual 13 (by decide) st hsh rst rx ram written _ lat.q lat.qK (by decide) hm.hQ0)
      (scratchSdpbSlice_q_dual 14 (by decide) st hsh rst rx ram written _ lat.q lat.qK (by decide) hm.hQ1),
    wireBitsDual_of_2slices (bw := 32) (by omega)
      (scratchSdpbSlice_q_dual 17 (by decide) st hsh rst rx ram written _ lat.k lat.kK (by decide) hm.hK0)
      (scratchSdpbSlice_q_dual 18 (by decide) st hsh rst rx ram written _ lat.k lat.kK (by decide) hm.hK1),
    wireBitsDual_of_2slices (bw := 32) (by omega)
      (scratchSdpbSlice_q_dual 19 (by decide) st hsh rst rx ram written _ lat.v lat.vK (by decide) hm.hV0)
      (scratchSdpbSlice_q_dual 20 (by decide) st hsh rst rx ram written _ lat.v lat.vK (by decide) hm.hV1),
    wireBitsDual_of_2slices (bw := 32) (by omega)
      (scratchSdpbSlice_q_dual 15 (by decide) st hsh rst rx ram written _ lat.out lat.outK (by decide) hm.hOut0)
      (scratchSdpbSlice_q_dual 16 (by decide) st hsh rst rx ram written _ lat.out lat.outK (by decide) hm.hOut1),
    wireBitsDual_of_3slices (bw := 16) (by omega)
      (scratchSdpbSlice_q_dual 0 (by decide) st hsh rst rx ram written _ lat.score lat.scoreK (by decide) hm.hScore0)
      (scratchSdpbSlice_q_dual 1 (by decide) st hsh rst rx ram written _ lat.score lat.scoreK (by decide) hm.hScore1)
      (scratchSdpbSlice_q_dual 2 (by decide) st hsh rst rx ram written _ lat.score lat.scoreK (by decide) hm.hScore2),
    wireBitsDual_of_2slices (bw := 16) (by omega)
      (scratchSdpbSlice_q_dual 3 (by decide) st hsh rst rx ram written _ lat.prob lat.probK (by decide) hm.hProb0)
      (scratchSdpbSlice_q_dual 4 (by decide) st hsh rst rx ram written _ lat.prob lat.probK (by decide) hm.hProb1),
    ram16Bank_q_dual false st hsh rst rx ram written (fun e => .idx1 .max e) lat.max_ lat.maxK hm.hMax,
    ram16Bank_q_dual true  st hsh rst rx ram written (fun e => .idx1 .sum e) lat.sum_ lat.sumK hm.hSum,
    wireBitsDual_of_2slices (bw := 32) (by omega)
      (scratchSdpbSlice_q_dual 11 (by decide) st hsh rst rx ram written _ lat.att lat.attK (by decide) hm.hAtt0)
      (scratchSdpbSlice_q_dual 12 (by decide) st hsh rst rx ram written _ lat.att lat.attK (by decide) hm.hAtt1),
    wireBitsDual_of_2slices (bw := 32) (by omega)
      (scratchSdpbSlice_q_dual 7 (by decide) st hsh rst rx ram written _ lat.gate lat.gateK (by decide) hm.hGate0)
      (scratchSdpbSlice_q_dual 8 (by decide) st hsh rst rx ram written _ lat.gate lat.gateK (by decide) hm.hGate1),
    wireBitsDual_of_2slices (bw := 32) (by omega)
      (scratchSdpbSlice_q_dual 9 (by decide) st hsh rst rx ram written _ lat.up lat.upK (by decide) hm.hUp0)
      (scratchSdpbSlice_q_dual 10 (by decide) st hsh rst rx ram written _ lat.up lat.upK (by decide) hm.hUp1),
    wireBitsDual_of_2slices (bw := 32) (by omega)
      (scratchSdpbSlice_q_dual 5 (by decide) st hsh rst rx ram written _ lat.logit lat.logitK (by decide) hm.hLogit0)
      (scratchSdpbSlice_q_dual 6 (by decide) st hsh rst rx ram written _ lat.logit lat.logitK (by decide) hm.hLogit1),
    rotaryProm_q_dual st hsh rst rx lat.rotary lat.rotaryK hm.hRotary,
    kvSdpbBank_q_dual ⟨0, by decide⟩ 0 false .kc kc0RdWires rfl rfl rfl rfl st hsh rst rx ram written lat.kc0 lat.kc0K hm.hKc0,
    kvSdpbBank_q_dual ⟨1, by decide⟩ 16 true .kc kc1RdWires rfl rfl rfl rfl st hsh rst rx ram written lat.kc1 lat.kc1K hm.hKc1,
    kvSdpbBank_q_dual ⟨2, by decide⟩ 32 false .vc vc0RdWires rfl rfl rfl rfl st hsh rst rx ram written lat.vc0 lat.vc0K hm.hVc0,
    kvSdpbBank_q_dual ⟨3, by decide⟩ 48 true .vc vc1RdWires rfl rfl rfl rfl st hsh rst rx ram written lat.vc1 lat.vc1K hm.hVc1,
    hkvSel.1, hkvSel.2,
    weightProm_q_dual st hsh rst rx wromBank lat.weightQ lat.weightK hm.hWeight,
    bOpBit1_q_wire st hsh rst rx lat.b hm.hB279⟩,
    simpleVal_q_dual st hsh rst rx simpleVal simpleK hm.hSimple,
    winnerOut_q_dual st hsh rst rx (ram (.scalar .winner)) (written (.scalar .winner)) lat.winner lat.winnerK hm.hWinner⟩

/-- Exact logical destination address for all 104 PCs of `stories260k_core`! -/
def corePcDst (c : CoreCtrlRegs) : Addr :=
  if c.pc == 0#8 then .scalar .token
  else if c.pc == 2#8 || c.pc == 3#8 || c.pc == 59#8 || c.pc == 60#8 || c.pc == 90#8 || c.pc == 91#8 then .scalar .ss
  else if c.pc == 4#8 || c.pc == 5#8 || c.pc == 61#8 || c.pc == 62#8 || c.pc == 92#8 || c.pc == 93#8 then .scalar .den
  else if c.pc == 6#8 || c.pc == 7#8 || c.pc == 8#8 || c.pc == 12#8 || c.pc == 16#8 || c.pc == 20#8 ||
      c.pc == 22#8 || c.pc == 24#8 || c.pc == 30#8 || c.pc == 32#8 || c.pc == 44#8 || c.pc == 47#8 || c.pc == 55#8 || c.pc == 57#8 ||
      c.pc == 63#8 || c.pc == 64#8 || c.pc == 65#8 || c.pc == 69#8 || c.pc == 73#8 || c.pc == 75#8 || c.pc == 77#8 || c.pc == 80#8 ||
      c.pc == 81#8 || c.pc == 86#8 || c.pc == 88#8 || c.pc == 94#8 || c.pc == 95#8 || c.pc == 96#8 then .scalar .a
  else if c.pc == 23#8 || c.pc == 26#8 || c.pc == 31#8 || c.pc == 34#8 || c.pc == 78#8 || c.pc == 79#8 || c.pc == 82#8 then .scalar .b
  else if c.pc == 25#8 || c.pc == 27#8 || c.pc == 33#8 || c.pc == 35#8 then .scalar .c
  else if c.pc == 76#8 then .scalar .e
  else if c.pc == 100#8 || c.pc == 103#8 then .scalar .best
  else if c.pc == 101#8 || c.pc == 102#8 then .scalar .winner
  else if c.pc == 1#8 || c.pc == 58#8 || c.pc == 89#8 then .idx1 .x (xWaSpec c).toNat
  else if c.pc == 9#8 || c.pc == 66#8 || c.pc == 97#8 then .idx1 .n (nWaSpec c).toNat
  else if c.pc == 10#8 || c.pc == 11#8 || c.pc == 13#8 || c.pc == 28#8 || c.pc == 29#8 then .idx1 .q (qWaSpec c).toNat
  else if c.pc == 14#8 || c.pc == 15#8 || c.pc == 17#8 || c.pc == 36#8 || c.pc == 37#8 then .idx1 .k (kWaSpec c).toNat
  else if c.pc == 18#8 || c.pc == 19#8 || c.pc == 21#8 then .idx1 .v (vWaSpec c).toNat
  else if c.pc == 53#8 || c.pc == 54#8 || c.pc == 56#8 || c.pc == 84#8 || c.pc == 85#8 || c.pc == 87#8 then .idx1 .out (outWaSpec c).toNat
  else if c.pc == 42#8 || c.pc == 43#8 || c.pc == 45#8 then .idx2 .score (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat
  else if c.pc == 48#8 then .idx2 .prob (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat
  else if c.pc == 40#8 || c.pc == 46#8 then .idx1 .max (maxWaSpec c).toNat
  else if c.pc == 41#8 || c.pc == 49#8 then .idx1 .sum (sumWaSpec c).toNat
  else if c.pc == 50#8 || c.pc == 51#8 || c.pc == 52#8 then .idx1 .att (attWaSpec c).toNat
  else if c.pc == 67#8 || c.pc == 68#8 || c.pc == 70#8 || c.pc == 83#8 then .idx1 .gate (gateWaSpec c).toNat
  else if c.pc == 71#8 || c.pc == 72#8 || c.pc == 74#8 then .idx1 .up (upWaSpec c).toNat
  else if c.pc == 98#8 || c.pc == 99#8 then .idx1 .logit (logitWaSpec c).toNat
  else if c.pc == 38#8 then .idx3 .kc c.ell.toNat c.pos.toNat (c.ii.truncate 5).toNat
  else .idx3 .vc c.ell.toNat c.pos.toNat (c.ii.truncate 5).toNat

/-- Exact signed hardware bitwidth of every destination address `a`. -/
def addrBits : Addr → Nat
  | .scalar .token  => 10
  | .scalar .ss     => 48
  | .scalar .den    => 48
  | .scalar .a      => 64
  | .scalar .b      => 64
  | .scalar .c      => 64
  | .scalar .e      => 32
  | .scalar .best   => 48
  | .scalar .winner => 10
  | .idx1 .x _      => 16
  | .idx1 .n _      => 16
  | .idx1 .q _      => 40
  | .idx1 .k _      => 40
  | .idx1 .v _      => 40
  | .idx1 .out _    => 40
  | .idx1 .gate _   => 40
  | .idx1 .up _     => 40
  | .idx1 .att _    => 56
  | .idx1 .max _    => 48
  | .idx1 .sum _    => 40
  | .idx1 .logit _  => 40
  | .idx2 .score _ _ => 40
  | .idx2 .prob _ _ => 32
  | .idx3 .kc _ _ _ => 16
  | .idx3 .vc _ _ _ => 16
  | _ => 64

/-- Exact 1-cycle update of `CoreReadLatches` given `(c, permit, ram, written, lat, tapeNext, tapeKNext)`. -/
def nextCoreReadLatches (c : CoreCtrlRegs) (permit : Bool) (ram : RamState)
    (written : Addr → Bool) (lat : CoreReadLatches)
    (tapeNext : BitVec 9) (tapeKNext : Bool) : CoreReadLatches :=
  let live  := c.busy && permit && !c.fault
  let fetch := live && (c.age == 0#7)
  let pc    := c.pc
  let ellHi := c.ell.getLsbD 2
  let wread := live && ((pc == 1#8 && c.age == 1#7) || (pc != 1#8 && isWeightPc pc && c.age == 0#7))
  let waddr := weightAddrSpec c lat.token
  let scoreIdx := (scoreRaSpec c).toNat
  let probIdx  := (probRaSpec c).toNat
  let kvRa := kvRa14Spec c
  let kvPos := (kvRa.toNat % 4096) / 32
  let kvM := kvRa.toNat % 32
  let kvEllLo := kvRa.toNat / 4096
  { tape    := tapeNext
    tapeK   := tapeKNext
    token   := if fetch && (pc == 1#8) then BitVec.ofInt 10 (ram (.scalar .token)) else lat.token
    tokenK  := if fetch && (pc == 1#8) then written (.scalar .token) else lat.tokenK
    ss      := if fetch && (pc == 3#8 || pc == 4#8 || pc == 60#8 || pc == 61#8 || pc == 91#8 || pc == 92#8) then BitVec.ofInt 48 (ram (.scalar .ss)) else lat.ss
    ssK     := if fetch && (pc == 3#8 || pc == 4#8 || pc == 60#8 || pc == 61#8 || pc == 91#8 || pc == 92#8) then written (.scalar .ss) else lat.ssK
    den     := if fetch && (pc == 5#8 || pc == 8#8 || pc == 62#8 || pc == 65#8 || pc == 93#8 || pc == 96#8) then BitVec.ofInt 48 (ram (.scalar .den)) else lat.den
    denK    := if fetch && (pc == 5#8 || pc == 8#8 || pc == 62#8 || pc == 65#8 || pc == 93#8 || pc == 96#8) then written (.scalar .den) else lat.denK
    a       := if fetch && (pc == 7#8 || pc == 8#8 || pc == 9#8 || pc == 13#8 || pc == 17#8 || pc == 21#8 ||
        pc == 23#8 || pc == 25#8 || pc == 31#8 || pc == 33#8 || pc == 45#8 || pc == 48#8 || pc == 56#8 || pc == 58#8 ||
        pc == 64#8 || pc == 65#8 || pc == 66#8 || pc == 70#8 || pc == 74#8 || pc == 76#8 || pc == 79#8 || pc == 81#8 ||
        pc == 82#8 || pc == 87#8 || pc == 89#8 || pc == 95#8 || pc == 96#8 || pc == 97#8) then BitVec.ofInt 64 (ram (.scalar .a)) else lat.a
    aK      := if fetch && (pc == 7#8 || pc == 8#8 || pc == 9#8 || pc == 13#8 || pc == 17#8 || pc == 21#8 ||
        pc == 23#8 || pc == 25#8 || pc == 31#8 || pc == 33#8 || pc == 45#8 || pc == 48#8 || pc == 56#8 || pc == 58#8 ||
        pc == 64#8 || pc == 65#8 || pc == 66#8 || pc == 70#8 || pc == 74#8 || pc == 76#8 || pc == 79#8 || pc == 81#8 ||
        pc == 82#8 || pc == 87#8 || pc == 89#8 || pc == 95#8 || pc == 96#8 || pc == 97#8) then written (.scalar .a) else lat.aK
    b       := if fetch && (pc == 26#8 || pc == 28#8 || pc == 34#8 || pc == 36#8 || pc == 79#8 || pc == 82#8 || pc == 83#8) then BitVec.ofInt 64 (ram (.scalar .b)) else lat.b
    bK      := if fetch && (pc == 26#8 || pc == 28#8 || pc == 34#8 || pc == 36#8 || pc == 79#8 || pc == 82#8 || pc == 83#8) then written (.scalar .b) else lat.bK
    c       := if fetch && (pc == 27#8 || pc == 29#8 || pc == 35#8 || pc == 37#8) then BitVec.ofInt 64 (ram (.scalar .c)) else lat.c
    cK      := if fetch && (pc == 27#8 || pc == 29#8 || pc == 35#8 || pc == 37#8) then written (.scalar .c) else lat.cK
    e       := if fetch && (pc == 77#8 || pc == 80#8) then BitVec.ofInt 32 (ram (.scalar .e)) else lat.e
    eK      := if fetch && (pc == 77#8 || pc == 80#8) then written (.scalar .e) else lat.eK
    best    := if fetch && (pc == 102#8 || pc == 103#8) then BitVec.ofInt 48 (ram (.scalar .best)) else lat.best
    bestK   := if fetch && (pc == 102#8 || pc == 103#8) then written (.scalar .best) else lat.bestK
    winner  := if fetch && (pc == 102#8) then BitVec.ofInt 10 (ram (.scalar .winner)) else lat.winner
    winnerK := if fetch && (pc == 102#8) then written (.scalar .winner) else lat.winnerK
    x       := if fetch && (pc == 3#8 || pc == 6#8 || pc == 57#8 || pc == 60#8 || pc == 63#8 || pc == 88#8 || pc == 91#8 || pc == 94#8) then BitVec.ofInt 16 (ram (.idx1 .x (xRaSpec c).toNat)) else lat.x
    xK      := if fetch && (pc == 3#8 || pc == 6#8 || pc == 57#8 || pc == 60#8 || pc == 63#8 || pc == 88#8 || pc == 91#8 || pc == 94#8) then written (.idx1 .x (xRaSpec c).toNat) else lat.xK
    n       := if fetch && (pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 68#8 || pc == 72#8 || pc == 99#8) then BitVec.ofInt 16 (ram (.idx1 .n (nRaSpec c).toNat)) else lat.n
    nK      := if fetch && (pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 68#8 || pc == 72#8 || pc == 99#8) then written (.idx1 .n (nRaSpec c).toNat) else lat.nK
    q       := if fetch && (pc == 11#8 || pc == 12#8 || pc == 22#8 || pc == 23#8 || pc == 24#8 || pc == 25#8 || pc == 43#8) then BitVec.ofInt 40 (ram (.idx1 .q (qRaSpec c).toNat)) else lat.q
    qK      := if fetch && (pc == 11#8 || pc == 12#8 || pc == 22#8 || pc == 23#8 || pc == 24#8 || pc == 25#8 || pc == 43#8) then written (.idx1 .q (qRaSpec c).toNat) else lat.qK
    k       := if fetch && (pc == 15#8 || pc == 16#8 || pc == 30#8 || pc == 31#8 || pc == 32#8 || pc == 33#8 || pc == 38#8) then BitVec.ofInt 40 (ram (.idx1 .k (kRaSpec c).toNat)) else lat.k
    kK      := if fetch && (pc == 15#8 || pc == 16#8 || pc == 30#8 || pc == 31#8 || pc == 32#8 || pc == 33#8 || pc == 38#8) then written (.idx1 .k (kRaSpec c).toNat) else lat.kK
    v       := if fetch && (pc == 19#8 || pc == 20#8 || pc == 39#8) then BitVec.ofInt 40 (ram (.idx1 .v (vRaSpec c).toNat)) else lat.v
    vK      := if fetch && (pc == 19#8 || pc == 20#8 || pc == 39#8) then written (.idx1 .v (vRaSpec c).toNat) else lat.vK
    out     := if fetch && (pc == 54#8 || pc == 55#8 || pc == 57#8 || pc == 85#8 || pc == 86#8 || pc == 88#8) then BitVec.ofInt 40 (ram (.idx1 .out (outRaSpec c).toNat)) else lat.out
    outK    := if fetch && (pc == 54#8 || pc == 55#8 || pc == 57#8 || pc == 85#8 || pc == 86#8 || pc == 88#8) then written (.idx1 .out (outRaSpec c).toNat) else lat.outK
    score   := if fetch && (pc == 43#8 || pc == 44#8 || pc == 46#8 || pc == 47#8) then BitVec.ofInt 40 (ram (.idx2 .score (scoreIdx / 128) (scoreIdx % 128))) else lat.score
    scoreK  := if fetch && (pc == 43#8 || pc == 44#8 || pc == 46#8 || pc == 47#8) then written (.idx2 .score (scoreIdx / 128) (scoreIdx % 128)) else lat.scoreK
    prob    := if fetch && (pc == 49#8 || pc == 51#8) then BitVec.ofInt 32 (ram (.idx2 .prob (probIdx / 128) (probIdx % 128))) else lat.prob
    probK   := if fetch && (pc == 49#8 || pc == 51#8) then written (.idx2 .prob (probIdx / 128) (probIdx % 128)) else lat.probK
    max_    := if fetch && (pc == 46#8 || pc == 47#8) then BitVec.ofInt 48 (ram (.idx1 .max (maxRaSpec c).toNat)) else lat.max_
    maxK    := if fetch && (pc == 46#8 || pc == 47#8) then written (.idx1 .max (maxRaSpec c).toNat) else lat.maxK
    sum_    := if fetch && (pc == 49#8 || pc == 52#8) then BitVec.ofInt 40 (ram (.idx1 .sum (sumRaSpec c).toNat)) else lat.sum_
    sumK    := if fetch && (pc == 49#8 || pc == 52#8) then written (.idx1 .sum (sumRaSpec c).toNat) else lat.sumK
    att     := if fetch && (pc == 51#8 || pc == 52#8 || pc == 54#8) then BitVec.ofInt 56 (ram (.idx1 .att (attRaSpec c).toNat)) else lat.att
    attK    := if fetch && (pc == 51#8 || pc == 52#8 || pc == 54#8) then written (.idx1 .att (attRaSpec c).toNat) else lat.attK
    gate    := if fetch && (pc == 68#8 || pc == 69#8 || pc == 75#8 || pc == 77#8 || pc == 78#8 || pc == 85#8) then BitVec.ofInt 40 (ram (.idx1 .gate (gateRaSpec c).toNat)) else lat.gate
    gateK   := if fetch && (pc == 68#8 || pc == 69#8 || pc == 75#8 || pc == 77#8 || pc == 78#8 || pc == 85#8) then written (.idx1 .gate (gateRaSpec c).toNat) else lat.gateK
    up      := if fetch && (pc == 72#8 || pc == 73#8 || pc == 78#8) then BitVec.ofInt 40 (ram (.idx1 .up (upRaSpec c).toNat)) else lat.up
    upK     := if fetch && (pc == 72#8 || pc == 73#8 || pc == 78#8) then written (.idx1 .up (upRaSpec c).toNat) else lat.upK
    logit   := if fetch && (pc == 99#8 || pc == 100#8 || pc == 102#8 || pc == 103#8) then BitVec.ofInt 40 (ram (.idx1 .logit (logitRaSpec c).toNat)) else lat.logit
    logitK  := if fetch && (pc == 99#8 || pc == 100#8 || pc == 102#8 || pc == 103#8) then written (.idx1 .logit (logitRaSpec c).toNat) else lat.logitK
    rotary  := if fetch && (pc == 22#8 || pc == 23#8 || pc == 24#8 || pc == 25#8 || pc == 30#8 || pc == 31#8 || pc == 32#8 || pc == 33#8) then BitVec.ofInt 16 (decodeRotaryWord (rotaryRaSpec c).toNat) else lat.rotary
    rotaryK := if fetch && (pc == 22#8 || pc == 23#8 || pc == 24#8 || pc == 25#8 || pc == 30#8 || pc == 31#8 || pc == 32#8 || pc == 33#8) then true else lat.rotaryK
    kc0     := if fetch && (pc == 43#8) && !ellHi then BitVec.ofInt 16 (ram (.idx3 .kc kvEllLo kvPos kvM)) else lat.kc0
    kc0K    := if fetch && (pc == 43#8) && !ellHi then written (.idx3 .kc kvEllLo kvPos kvM) else lat.kc0K
    kc1     := if fetch && (pc == 43#8) && ellHi  then BitVec.ofInt 16 (ram (.idx3 .kc 4 kvPos kvM)) else lat.kc1
    kc1K    := if fetch && (pc == 43#8) && ellHi  then written (.idx3 .kc 4 kvPos kvM) else lat.kc1K
    vc0     := if fetch && (pc == 51#8) && !ellHi then BitVec.ofInt 16 (ram (.idx3 .vc kvEllLo kvPos kvM)) else lat.vc0
    vc0K    := if fetch && (pc == 51#8) && !ellHi then written (.idx3 .vc kvEllLo kvPos kvM) else lat.vc0K
    vc1     := if fetch && (pc == 51#8) && ellHi  then BitVec.ofInt 16 (ram (.idx3 .vc 4 kvPos kvM)) else lat.vc1
    vc1K    := if fetch && (pc == 51#8) && ellHi  then written (.idx3 .vc 4 kvPos kvM) else lat.vc1K
    kcSel   := if fetch && (pc == 43#8) then ellHi else lat.kcSel
    kcSelK  := if fetch && (pc == 43#8) then true  else lat.kcSelK
    vcSel   := if fetch && (pc == 51#8) then ellHi else lat.vcSel
    vcSelK  := if fetch && (pc == 51#8) then true  else lat.vcSelK
    weightQ := if wread then BitVec.ofInt 10 (decodeWeightWord waddr.toNat) else lat.weightQ
    weightK := if wread then true else lat.weightK }

def addrBank : Addr → Bank
  | .scalar bnk => bnk
  | .idx1 bnk _ => bnk
  | .idx2 bnk _ _ => bnk
  | .idx3 bnk _ _ _ => bnk
  | .rom _ _ _ _ => .tape

def corePcDstBank (pc : BitVec 8) : Bank :=
  if pc == 0#8 then .token
  else if pc == 2#8 || pc == 3#8 || pc == 59#8 || pc == 60#8 || pc == 90#8 || pc == 91#8 then .ss
  else if pc == 4#8 || pc == 5#8 || pc == 61#8 || pc == 62#8 || pc == 92#8 || pc == 93#8 then .den
  else if pc == 6#8 || pc == 7#8 || pc == 8#8 || pc == 12#8 || pc == 16#8 || pc == 20#8 ||
      pc == 22#8 || pc == 24#8 || pc == 30#8 || pc == 32#8 || pc == 44#8 || pc == 47#8 || pc == 55#8 || pc == 57#8 ||
      pc == 63#8 || pc == 64#8 || pc == 65#8 || pc == 69#8 || pc == 73#8 || pc == 75#8 || pc == 77#8 || pc == 80#8 ||
      pc == 81#8 || pc == 86#8 || pc == 88#8 || pc == 94#8 || pc == 95#8 || pc == 96#8 then .a
  else if pc == 23#8 || pc == 26#8 || pc == 31#8 || pc == 34#8 || pc == 78#8 || pc == 79#8 || pc == 82#8 then .b
  else if pc == 25#8 || pc == 27#8 || pc == 33#8 || pc == 35#8 then .c
  else if pc == 76#8 then .e
  else if pc == 100#8 || pc == 103#8 then .best
  else if pc == 101#8 || pc == 102#8 then .winner
  else if pc == 1#8 || pc == 58#8 || pc == 89#8 then .x
  else if pc == 9#8 || pc == 66#8 || pc == 97#8 then .n
  else if pc == 10#8 || pc == 11#8 || pc == 13#8 || pc == 28#8 || pc == 29#8 then .q
  else if pc == 14#8 || pc == 15#8 || pc == 17#8 || pc == 36#8 || pc == 37#8 then .k
  else if pc == 18#8 || pc == 19#8 || pc == 21#8 then .v
  else if pc == 53#8 || pc == 54#8 || pc == 56#8 || pc == 84#8 || pc == 85#8 || pc == 87#8 then .out
  else if pc == 42#8 || pc == 43#8 || pc == 45#8 then .score
  else if pc == 48#8 then .prob
  else if pc == 40#8 || pc == 46#8 then .max
  else if pc == 41#8 || pc == 49#8 then .sum
  else if pc == 50#8 || pc == 51#8 || pc == 52#8 then .att
  else if pc == 67#8 || pc == 68#8 || pc == 70#8 || pc == 83#8 then .gate
  else if pc == 71#8 || pc == 72#8 || pc == 74#8 then .up
  else if pc == 98#8 || pc == 99#8 then .logit
  else if pc == 38#8 then .kc
  else .vc

private theorem addrBank_ite {P : Prop} [Decidable P] (a b : Addr) :
    addrBank (if P then a else b) = if P then addrBank a else addrBank b := by
  split <;> rfl

theorem addrBank_corePcDst (c : CoreCtrlRegs) : addrBank (corePcDst c) = corePcDstBank c.pc := by
  unfold corePcDst corePcDstBank
  simp only [addrBank_ite]
  simp only [addrBank]

private theorem nat_shiftLeft_or_eq_add (a b n : Nat) (hb : b < 2 ^ n) :
    (a <<< n ||| b) = a * 2 ^ n + b := by
  induction n generalizing b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | succ n ih =>
    have hb2 : b / 2 < 2 ^ n := by rw [Nat.pow_succ] at hb; omega
    have hih := ih (b / 2) hb2
    have hmul : a * 2 ^ (n + 1) = 2 * (a * 2 ^ n) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
    apply Nat.eq_of_testBit_eq; intro j
    cases j with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_zero, Nat.testBit_zero]
      have hmod : (a * 2 ^ (n + 1) + b) % 2 = b % 2 := by rw [hmul]; omega
      simp [hmod]
    | succ j =>
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (a * 2 ^ (n + 1) + b) / 2 = a * 2 ^ n + b / 2 := by rw [hmul]; omega
      rw [hdiv, ← hih, Nat.testBit_or, Nat.testBit_shiftLeft]
      simp [show (n + 1 ≤ j + 1) ↔ (n ≤ j) by omega, show j + 1 - (n + 1) = j - n by omega]

private theorem bv_append_toNat_eq {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = a.toNat * 2 ^ n + b.toNat := by
  rw [BitVec.toNat_append, nat_shiftLeft_or_eq_add _ _ _ b.isLt]

private theorem kv_append_toNat_lo (ell : BitVec 3) (pos : BitVec 7) (m : BitVec 5)
    (hlo : ell.getLsbD 2 = false) :
    ((ell.truncate 2 ++ pos ++ m : BitVec 14).toNat / 4096 = ell.toNat) ∧
    (((ell.truncate 2 ++ pos ++ m : BitVec 14).toNat % 4096) / 32 = pos.toNat) ∧
    ((ell.truncate 2 ++ pos ++ m : BitVec 14).toNat % 32 = m.toNat) := by
  have h1 : (ell.truncate 2).toNat = ell.toNat := by
    have hlt : ell.toNat < 4 := by
      have h3 := ell.isLt
      have htb : ell.toNat.testBit 2 = false := hlo
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at htb
      by_cases h : ell.toNat < 4
      · exact h
      · have hdiv : ell.toNat / 4 = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hdiv] at htb; cases htb
    rw [BitVec.truncate, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hlt
  have hval : (ell.truncate 2 ++ pos ++ m : BitVec 14).toNat = ell.toNat * 4096 + pos.toNat * 32 + m.toNat := by
    rw [bv_append_toNat_eq, bv_append_toNat_eq, h1]
    omega
  have hp := pos.isLt; have hm := m.isLt
  omega

private theorem kv_append_toNat_hi (ell : BitVec 3) (pos : BitVec 7) (m : BitVec 5)
    (hellLt : ell < 5#3) (hhi : ell.getLsbD 2 = true) :
    ell.toNat = 4 ∧
    (ell.truncate 2 ++ pos ++ m : BitVec 14).toNat < 4096 ∧
    (((ell.truncate 2 ++ pos ++ m : BitVec 14).toNat % 4096) / 32 = pos.toNat) ∧
    ((ell.truncate 2 ++ pos ++ m : BitVec 14).toNat % 32 = m.toNat) := by
  have h4 : ell.toNat = 4 := by
    have hlt : ell.toNat < 5 := hellLt
    have htb : ell.toNat.testBit 2 = true := hhi
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at htb
    by_cases h : ell.toNat = 4
    · exact h
    · have hdiv : ell.toNat / 4 = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv] at htb; cases htb
  have htr : (ell.truncate 2).toNat = 0 := by rw [BitVec.truncate, BitVec.toNat_setWidth, h4]
  have hval : (ell.truncate 2 ++ pos ++ m : BitVec 14).toNat = pos.toNat * 32 + m.toNat := by
    rw [bv_append_toNat_eq, bv_append_toNat_eq, htr]
    omega
  have hp := pos.isLt; have hm := m.isLt
  omega

private theorem kv_ra_hi_lt (c : CoreCtrlRegs) (hellLt : c.ell < 5#3) (hhi : c.ell.getLsbD 2 = true) :
    (kvRa14Spec c).toNat < 4096 := by
  have h4 : c.ell.toNat = 4 := by
    have hlt : c.ell.toNat < 5 := hellLt
    have htb : c.ell.toNat.testBit 2 = true := hhi
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at htb
    by_cases h : c.ell.toNat = 4
    · exact h
    · have hdiv : c.ell.toNat / 4 = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv] at htb; cases htb
  have htr : (c.ell.truncate 2).toNat = 0 := by rw [BitVec.truncate, BitVec.toNat_setWidth, h4]
  unfold kvRa14Spec
  rw [bv_append_toNat_eq, bv_append_toNat_eq, bv_append_toNat_eq, htr]
  have h1 := (c.jj.truncate 7).isLt
  have h2 := (c.ii.extractLsb' 1 2).isLt
  have h3 := c.kk.isLt
  omega

private theorem score_prob_div_mod (a : BitVec 3) (b : BitVec 7) :
    (a ++ b).toNat / 128 = a.toNat ∧ (a ++ b).toNat % 128 = b.toNat := by
  have hval := bv_append_toNat_eq a b
  have hb := b.isLt
  omega

set_option maxHeartbeats 1200000 in
/-- **Master 1-Cycle Sequential Core Memory Refinement Theorem**:
    Given `CoreMemHwState` + `CoreCtrlHwState` + `resultWires` (when storing) + `simpleDWires`
    (when issuing a fast op), advances ALL 25 core memory banks, `dff 279`, `simple_value_q`,
    `kcSel`/`vcSel`, `rotary_rom`, and `weight_rom` in one rising edge with `rst = true`! -/
theorem core_mem_step_equiv (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rx permit : Bool) (c : CoreCtrlRegs)
    (ram : RamState) (written : Addr → Bool) (lat : CoreReadLatches)
    (simpleVal : BitVec 64) (simpleK : Bool) (wromBank : BitVec 4)
    (resVal : Int) (resBv simpleD : BitVec 64) (simpleDK : Bool)
    (tapeNext : BitVec 9) (tapeKNext : Bool)
    (hctrl : CoreCtrlHwState st c)
    (hmem : CoreMemHwState st ram written lat simpleVal simpleK wromBank)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x = Bit4.ofBool permit)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hkkLt : c.kk.zeroExtend 10 < pcNk c.pc)
    (hbWr : (c.busy && permit && !c.fault && (c.age == 0#7) &&
      (c.pc == 26#8 || c.pc == 28#8 || c.pc == 34#8 || c.pc == 36#8 || c.pc == 79#8 || c.pc == 82#8 || c.pc == 83#8)) = true →
      written (.scalar .b) = true)
    (hneedTok : (c.busy && permit && !c.fault && (c.age == 1#7) && (c.pc == 1#8)) = true → lat.tokenK = true)
    (htokLt : (c.pc == 1#8) = true → lat.token.toNat < 512)
    (hres : (c.busy && permit && !c.fault && pcIsFinalAge c.pc c.age) = true →
      wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) resultWires resBv ∧
      BitVec.ofInt (addrBits (corePcDst c)) resVal = resBv.truncate (addrBits (corePcDst c)))
    (hsimpD : (c.busy && permit && !c.fault && (c.age == 2#7) && isFastPc c.pc) = true →
      wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) simpleDWires simpleD simpleDK) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let live := c.busy && permit && !c.fault
    let store := live && pcIsFinalAge c.pc c.age
    let issueFast := live && (c.age == 2#7) && isFastPc c.pc
    let wread := live && ((c.pc == 1#8 && c.age == 1#7) || (c.pc != 1#8 && isWeightPc c.pc && c.age == 0#7))
    let ram' := if store then RamState.write ram (corePcDst c) resVal else ram
    let written' := if store then (fun a => if a == corePcDst c then true else written a) else written
    let lat' := nextCoreReadLatches c permit ram written lat tapeNext tapeKNext
    let simpleVal' := if issueFast then simpleD else simpleVal
    let simpleK' := if issueFast then simpleDK else simpleK
    let wromBank' := if wread then (weightAddrSpec c lat.token).extractLsb' 14 4 else wromBank
    CoreMemHwState (stepSeqEdge serviceNetlist serviceRoms st preW false)
      ram' written' lat' simpleVal' simpleK' wromBank' := by
  intro preW live store issueFast wread ram' written' lat' simpleVal' simpleK' wromBank'
  have hp := coreDffBankPatterns_valid
  unfold checkCoreDffBankPatterns at hp; simp only [Bool.and_eq_true, and_assoc] at hp
  rcases hp with ⟨pTokQ, pTokOp, pSsQ, pSsOp, pDenQ, pDenOp, pAQ, pAOp, pBQ, pBOp, pCQ, pCOp,
    pEQ, pEOp, pBestQ, pBestOp, pWinQ, pWinOp, _, _, _, _, _⟩
  have hEn := core_lane_en_equiv serviceRoms st hsh rx permit c hctrl hpermit hpcLt hellLt hiiLt hjjLt hkkLt
  rcases hEn with ⟨w5439, _, _, h1241,
    eTokR, eSsR, eDenR, eAR, eBR, eCR, eER, eBestR, eWinR,
    eTokW, eSsW, eDenW, eAW, eBW, eCW, eEW, eBestW, eWinW,
    eXR, eNR, eQR, eKR, eVR, eOutR, eScoreR, eProbR, eMaxR, eSumR, eAttR, eGateR, eUpR, eLogitR,
    eXW, eNW, eQW, eKW, eVW, eOutW, eScoreW, eProbW, eMaxW, eSumW, eAttW, eGateW, eUpW, eLogitW,
    eKcSel, eVcSel, eKc0R, eKc1R, eKc0W, eKc1W, eVc0R, eVc1R, eVc0W, eVc1W, eRotR, _, hKcCap, hVcCap⟩
  have hAddr := core_lane_addr_equiv st hsh rx c hctrl hpcLt hellLt hiiLt hjjLt hkkLt
  rcases hAddr with ⟨aXR, aXW, aNR, aNW, aQR, aQW, aKR, aKW, aVR, aVW, aOutR, aOutW,
    aScoreR, aScoreW, aProbR, aProbW, aMaxR, aMaxW, aSumR, aSumW, aAttR, aAttW,
    aGateR, aGateW, aUpR, aUpW, aLogitR, aLogitW, aKcR, aKcW, aVcR, aVcW, aRotR⟩
  have htokW : wireBitsDual preW tokenOperandWires lat.token lat.tokenK :=
    dffScalarPair_q_dual tokenQDffs tokenOpDffs tokenOpDffs_valid 5262 tokenRdWires pTokOp st hsh true rx (by decide) hmem.hToken
  have hWrom := core_weight_addr_equiv serviceRoms st hsh rx permit c lat.token lat.tokenK hctrl hpermit htokW hneedTok hpcLt hellLt hiiLt hjjLt htokLt
  have h5637 : preW.getD 5637 .x = .one := wire_5637_one st true rx
  have hSame : ∀ a : Addr, (store = true → a ≠ corePcDst c) → ram' a = ram a ∧ written' a = written a := by
    intro a hne
    cases hs : store
    · simp [ram', written', hs]
    · have ha := hne hs
      simp [ram', written', hs, RamState.write, ha]
  have hWr : ∀ a : Addr, store = true → corePcDst c = a →
      BitVec.ofInt (addrBits a) (ram' a) = resBv.truncate (addrBits a) ∧ written' a = true := by
    intro a hs hdst
    have h1 := (hres hs).2
    rw [hdst] at h1
    simp [ram', written', hs, hdst, RamState.write, h1]
  have eqOfDual : ∀ {n : Nat} {wids : Array Nat} {v : BitVec n} {b : Bool},
      wireBitsDual preW wids v b → b = true → wireBitsEq preW wids v := by
    intro n wids v b hd hb k hk; have h := hd k hk; rw [hb] at h; exact eq_of_ofDual_le h
  have mkScalar : ∀ {bits : Nat} (qSp opSp : Array DffPinSpec)
      (hQV : checkDffSpecs serviceNetlist qSp = true) (hOpV : checkDffSpecs serviceNetlist opSp = true)
      (wce rce : WireId) (rdW : Array WireId) (bnk : Bank) (predW predR : Bool)
      (hQP : checkDffBankUniform qSp wce (resultWires.extract 0 bits) (dffQWires qSp) = true)
      (hOpP : checkDffBankUniform opSp rce (dffQWires qSp) rdW = true)
      (hQSz : qSp.size = bits) (hOpSz : opSp.size = bits) (h64 : bits ≤ 64) (hB : addrBits (.scalar bnk) = bits)
      (latV : BitVec bits) (latK : Bool),
      preW.getD wce .x = Bit4.ofBool (store && predW) →
      preW.getD rce .x = Bit4.ofBool (live && (c.age == 0#7) && predR) →
      (predW = true ↔ corePcDst c = .scalar bnk) →
      DffScalarPairHw st qSp opSp bits (ram (.scalar bnk)) (written (.scalar bnk)) latV latK →
      DffScalarPairHw (stepSeqEdge serviceNetlist serviceRoms st preW false) qSp opSp bits
        (ram' (.scalar bnk)) (written' (.scalar bnk))
        (if live && (c.age == 0#7) && predR then BitVec.ofInt bits (ram (.scalar bnk)) else latV)
        (if live && (c.age == 0#7) && predR then written (.scalar bnk) else latK) := by
    intro bits qSp opSp hQV hOpV wce rce rdW bnk predW predR hQP hOpP hQSz hOpSz h64 hB latV latK hwe hre hiff hw
    exact dffScalarPair_step qSp opSp hQV hOpV wce rce rdW hQP hOpP hQSz hOpSz h64
      serviceRoms st hsh true rx (ram (.scalar bnk)) (ram' (.scalar bnk)) (written (.scalar bnk)) (written' (.scalar bnk))
      latV latK (store && predW) (live && (c.age == 0#7) && predR) resBv h1241 hwe hre
      (fun h => (hres ((Bool.and_eq_true _ _).mp h).1).1)
      (fun hF => hSame (.scalar bnk) fun hsT => by
        intro hEq; have hpT := hiff.mpr hEq.symm; rw [hsT, hpT] at hF; cases hF)
      (fun hT => by
        rcases (Bool.and_eq_true _ _).mp hT with ⟨hsT, hpT⟩
        have hw1 := hWr (.scalar bnk) hsT (hiff.mp hpT)
        rw [hB] at hw1; exact hw1)
      hw
  have mkScratch : ∀ (tIdx : Nat) (ht : tIdx < scratchSdpbTable.size)
      {bits nEntries addrW : Nat} (mkAddr : Nat → Addr)
      (wa ra : BitVec addrW) (predW predR : Bool) (latV : BitVec bits) (latK : Bool),
      (scratchSdpbTable[tIdx]).2.2.2.2.2.2.1.size = bits →
      bits ≤ 64 →
      (scratchSdpbTable[tIdx]).2.2.2.2.1.size = addrW →
      (scratchSdpbTable[tIdx]).2.2.2.2.2.1.size = addrW →
      ((scratchSdpbTable[tIdx]).2.1 = 16 ∧ addrW ≤ 10 ∧ nEntries ≤ 1024 ∨
       (scratchSdpbTable[tIdx]).2.1 = 32 ∧ addrW ≤ 9 ∧ nEntries ≤ 512) →
      preW.getD (scratchSdpbTable[tIdx]).2.2.1 .x = Bit4.ofBool (store && predW) →
      preW.getD (scratchSdpbTable[tIdx]).2.2.2.1 .x = Bit4.ofBool (live && (c.age == 0#7) && predR) →
      wireBitsDual preW (scratchSdpbTable[tIdx]).2.2.2.2.1 wa predW →
      wireBitsDual preW (scratchSdpbTable[tIdx]).2.2.2.2.2.1 ra predR →
      (predW = true → wa.toNat < nEntries) →
      (predR = true → ra.toNat < nEntries) →
      (∀ e < nEntries, addrBits (mkAddr e) = bits) →
      (∀ e < nEntries, corePcDst c = mkAddr e → predW = true ∧ e = wa.toNat) →
      (predW = true → corePcDst c = mkAddr wa.toNat) →
      ScratchSdpbSliceHw st (scratchSdpbTable[tIdx]).1 (scratchSdpbTable[tIdx]).2.1
        (scratchSdpbTable[tIdx]).2.2.2.2.2.2.2 bits nEntries ram written mkAddr latV latK →
      ScratchSdpbSliceHw (stepSeqEdge serviceNetlist serviceRoms st preW false)
        (scratchSdpbTable[tIdx]).1 (scratchSdpbTable[tIdx]).2.1
        (scratchSdpbTable[tIdx]).2.2.2.2.2.2.2 bits nEntries ram' written' mkAddr
        (if live && (c.age == 0#7) && predR then BitVec.ofInt bits (ram (mkAddr ra.toNat)) else latV)
        (if live && (c.age == 0#7) && predR then written (mkAddr ra.toNat) else latK) := by
    intro tIdx ht bits nEntries addrW mkAddr wa ra predW predR latV latK hB h64 hwaS hraS hbwV hwe hre hwaD hraD hwaL hraL hAB hRev hFwd hw
    exact scratchSdpbSlice_step tIdx ht serviceRoms st hsh true rx ram ram' written written' mkAddr latV latK
      (store && predW) (live && (c.age == 0#7) && predR) wa ra resBv hB h64 hwaS hraS hbwV h1241 h5637 hwe hre
      (fun h => eqOfDual hwaD ((Bool.and_eq_true _ _).mp h).2)
      (fun h => eqOfDual hraD ((Bool.and_eq_true _ _).mp h).2)
      (fun h => (hres ((Bool.and_eq_true _ _).mp h).1).1)
      (fun h => hwaL ((Bool.and_eq_true _ _).mp h).2)
      (fun h => hraL ((Bool.and_eq_true _ _).mp h).2)
      (fun e he hne => hSame (mkAddr e) fun hsT heq => by
        rcases hRev e he heq.symm with ⟨hpW, rfl⟩
        exact hne (by simp [hsT, hpW]) rfl)
      (fun hT => by
        rcases (Bool.and_eq_true _ _).mp hT with ⟨hsT, hpT⟩
        have hlt := hwaL hpT
        have hw1 := hWr (mkAddr wa.toNat) hsT (hFwd hpT)
        rw [hAB wa.toNat hlt] at hw1; exact hw1)
      hw
  -- Pure `BitVec 8` helper: `corePcDstBank c.pc = bnk → pred c.pc = true` (zero free variables!)
  have hBankPred : ∀ (bnk : Bank) (pred : BitVec 8 → Bool),
      (∀ p : BitVec 8, p < 104#8 → corePcDstBank p = bnk → pred p = true) →
      ∀ {a : Addr}, corePcDst c = a → addrBank a = bnk → pred c.pc = true := by
    intro bnk pred hall a hEq hB
    exact hall c.pc hpcLt ((addrBank_corePcDst c).symm.trans ((congrArg addrBank hEq).trans hB))
  have hDstToken : (c.pc == 0#8) = true ↔ corePcDst c = .scalar .token :=
    ⟨fun h => by unfold corePcDst; rw [beq_iff_eq.mp h]; rfl,
     fun h => hBankPred .token (· == 0#8) (by decide) h rfl⟩
  have hDstSs : (c.pc == 2#8 || c.pc == 3#8 || c.pc == 59#8 || c.pc == 60#8 || c.pc == 90#8 || c.pc == 91#8) = true ↔ corePcDst c = .scalar .ss :=
    ⟨fun h => by unfold corePcDst; rcases (by revert h; generalize c.pc = p; revert p; decide : c.pc = 2#8 ∨ c.pc = 3#8 ∨ c.pc = 59#8 ∨ c.pc = 60#8 ∨ c.pc = 90#8 ∨ c.pc = 91#8) with h | h | h | h | h | h <;> rw [h] <;> rfl,
     fun h => hBankPred .ss (fun p => p == 2#8 || p == 3#8 || p == 59#8 || p == 60#8 || p == 90#8 || p == 91#8) (by decide) h rfl⟩
  have hDstDen : (c.pc == 4#8 || c.pc == 5#8 || c.pc == 61#8 || c.pc == 62#8 || c.pc == 92#8 || c.pc == 93#8) = true ↔ corePcDst c = .scalar .den :=
    ⟨fun h => by unfold corePcDst; rcases (by revert h; generalize c.pc = p; revert p; decide : c.pc = 4#8 ∨ c.pc = 5#8 ∨ c.pc = 61#8 ∨ c.pc = 62#8 ∨ c.pc = 92#8 ∨ c.pc = 93#8) with h | h | h | h | h | h <;> rw [h] <;> rfl,
     fun h => hBankPred .den (fun p => p == 4#8 || p == 5#8 || p == 61#8 || p == 62#8 || p == 92#8 || p == 93#8) (by decide) h rfl⟩
  have hDstA : (c.pc == 6#8 || c.pc == 7#8 || c.pc == 8#8 || c.pc == 12#8 || c.pc == 16#8 || c.pc == 20#8 ||
      c.pc == 22#8 || c.pc == 24#8 || c.pc == 30#8 || c.pc == 32#8 || c.pc == 44#8 || c.pc == 47#8 || c.pc == 55#8 || c.pc == 57#8 ||
      c.pc == 63#8 || c.pc == 64#8 || c.pc == 65#8 || c.pc == 69#8 || c.pc == 73#8 || c.pc == 75#8 || c.pc == 77#8 || c.pc == 80#8 ||
      c.pc == 81#8 || c.pc == 86#8 || c.pc == 88#8 || c.pc == 94#8 || c.pc == 95#8 || c.pc == 96#8) = true ↔ corePcDst c = .scalar .a :=
    ⟨fun h => by
        unfold corePcDst
        have h0 : (c.pc == 0#8) = false := by revert h; generalize c.pc = p; revert p; decide
        have h1 : (c.pc == 2#8 || c.pc == 3#8 || c.pc == 59#8 || c.pc == 60#8 || c.pc == 90#8 || c.pc == 91#8) = false := by revert h; generalize c.pc = p; revert p; decide
        have h2 : (c.pc == 4#8 || c.pc == 5#8 || c.pc == 61#8 || c.pc == 62#8 || c.pc == 92#8 || c.pc == 93#8) = false := by revert h; generalize c.pc = p; revert p; decide
        simp only [h0, h1, h2, h, Bool.false_eq_true, ↓reduceIte],
     fun h => hBankPred .a (fun p => p == 6#8 || p == 7#8 || p == 8#8 || p == 12#8 || p == 16#8 || p == 20#8 ||
      p == 22#8 || p == 24#8 || p == 30#8 || p == 32#8 || p == 44#8 || p == 47#8 || p == 55#8 || p == 57#8 ||
      p == 63#8 || p == 64#8 || p == 65#8 || p == 69#8 || p == 73#8 || p == 75#8 || p == 77#8 || p == 80#8 ||
      p == 81#8 || p == 86#8 || p == 88#8 || p == 94#8 || p == 95#8 || p == 96#8) (by decide) h rfl⟩
  have hDstB : (c.pc == 23#8 || c.pc == 26#8 || c.pc == 31#8 || c.pc == 34#8 || c.pc == 78#8 || c.pc == 79#8 || c.pc == 82#8) = true ↔ corePcDst c = .scalar .b :=
    ⟨fun h => by unfold corePcDst; rcases (by revert h; generalize c.pc = p; revert p; decide : c.pc = 23#8 ∨ c.pc = 26#8 ∨ c.pc = 31#8 ∨ c.pc = 34#8 ∨ c.pc = 78#8 ∨ c.pc = 79#8 ∨ c.pc = 82#8) with h | h | h | h | h | h | h <;> rw [h] <;> rfl,
     fun h => hBankPred .b (fun p => p == 23#8 || p == 26#8 || p == 31#8 || p == 34#8 || p == 78#8 || p == 79#8 || p == 82#8) (by decide) h rfl⟩
  have hDstC : (c.pc == 25#8 || c.pc == 27#8 || c.pc == 33#8 || c.pc == 35#8) = true ↔ corePcDst c = .scalar .c :=
    ⟨fun h => by unfold corePcDst; rcases (by revert h; generalize c.pc = p; revert p; decide : c.pc = 25#8 ∨ c.pc = 27#8 ∨ c.pc = 33#8 ∨ c.pc = 35#8) with h | h | h | h <;> rw [h] <;> rfl,
     fun h => hBankPred .c (fun p => p == 25#8 || p == 27#8 || p == 33#8 || p == 35#8) (by decide) h rfl⟩
  have hDstE : (c.pc == 76#8) = true ↔ corePcDst c = .scalar .e :=
    ⟨fun h => by unfold corePcDst; rw [beq_iff_eq.mp h]; rfl,
     fun h => hBankPred .e (· == 76#8) (by decide) h rfl⟩
  have hDstBest : (c.pc == 100#8 || c.pc == 103#8) = true ↔ corePcDst c = .scalar .best :=
    ⟨fun h => by unfold corePcDst; rcases (by revert h; generalize c.pc = p; revert p; decide : c.pc = 100#8 ∨ c.pc = 103#8) with h | h <;> rw [h] <;> rfl,
     fun h => hBankPred .best (fun p => p == 100#8 || p == 103#8) (by decide) h rfl⟩
  have hDstWin : (c.pc == 101#8 || c.pc == 102#8) = true ↔ corePcDst c = .scalar .winner :=
    ⟨fun h => by unfold corePcDst; rcases (by revert h; generalize c.pc = p; revert p; decide : c.pc = 101#8 ∨ c.pc = 102#8) with h | h <;> rw [h] <;> rfl,
     fun h => hBankPred .winner (fun p => p == 101#8 || p == 102#8) (by decide) h rfl⟩
  refine {
    hToken  := mkScalar tokenQDffs tokenOpDffs tokenQDffs_valid tokenOpDffs_valid 5327 5262 tokenRdWires .token _ _ pTokQ pTokOp (by decide) (by decide) (by omega) rfl lat.token lat.tokenK eTokW eTokR hDstToken hmem.hToken
    hSs     := mkScalar ssQDffs ssOpDffs ssQDffs_valid ssOpDffs_valid 1167 5357 ssRdWires .ss _ _ pSsQ pSsOp (by decide) (by decide) (by omega) rfl lat.ss lat.ssK eSsW eSsR hDstSs hmem.hSs
    hDen    := mkScalar denQDffs denOpDffs denQDffs_valid denOpDffs_valid 5335 2229 denRdWires .den _ _ pDenQ pDenOp (by decide) (by decide) (by omega) rfl lat.den lat.denK eDenW eDenR hDstDen hmem.hDen
    hA      := mkScalar aQDffs aOpDffs aQDffs_valid aOpDffs_valid 1172 2225 aRdWires .a _ _ pAQ pAOp (by decide) (by decide) (by omega) rfl lat.a lat.aK eAW eAR hDstA hmem.hA
    hB      := mkScalar bQDffs bOpDffs bQDffs_valid bOpDffs_valid 1176 5271 bRdWires .b _ _ pBQ pBOp (by decide) (by decide) (by omega) rfl lat.b lat.bK eBW eBR hDstB hmem.hB
    hB279   := bOpBit1_step serviceRoms st hsh true rx (ram (.scalar .b)) (written (.scalar .b)) lat.b _ h1241 eBR (hmem.hB.1 1 (by omega)) hmem.hB279 hbWr
    hC      := mkScalar cQDffs cOpDffs cQDffs_valid cOpDffs_valid 1180 5272 cRdWires .c _ _ pCQ pCOp (by decide) (by decide) (by omega) rfl lat.c lat.cK eCW eCR hDstC hmem.hC
    hE      := mkScalar eQDffs eOpDffs eQDffs_valid eOpDffs_valid 5336 5273 eRdWires .e _ _ pEQ pEOp (by decide) (by decide) (by omega) rfl lat.e lat.eK eEW eER hDstE hmem.hE
    hBest   := mkScalar bestQDffs bestOpDffs bestQDffs_valid bestOpDffs_valid 1184 2224 bestRdWires .best _ _ pBestQ pBestOp (by decide) (by decide) (by omega) rfl lat.best lat.bestK eBestW eBestR hDstBest hmem.hBest
    hWinner := mkScalar winnerQDffs winnerOpDffs winnerQDffs_valid winnerOpDffs_valid 5334 2223 winnerRdWires .winner _ _ pWinQ pWinOp (by decide) (by decide) (by omega) rfl lat.winner lat.winnerK eWinW eWinR hDstWin hmem.hWinner
    hSimple := simpleVal_step serviceRoms st preW simpleVal simpleD simpleK simpleDK issueFast w5439 h1241 hmem.hSimple hsimpD
    hMax    := ram16Bank_step false serviceRoms st hsh true rx ram ram' written written' (fun e => .idx1 .max e) lat.max_ lat.maxK
      (store && (c.pc == 40#8 || c.pc == 46#8)) (live && (c.age == 0#7) && (c.pc == 46#8 || c.pc == 47#8)) (maxWaSpec c) (maxRaSpec c) resBv
      h1241 eMaxW eMaxR (fun h => eqOfDual aMaxW ((Bool.and_eq_true _ _).mp h).2) (fun h => eqOfDual aMaxR ((Bool.and_eq_true _ _).mp h).2)
      (fun h => (hres ((Bool.and_eq_true _ _).mp h).1).1)
      (fun e he hne => hSame (.idx1 .max e) fun hsT hEq => by
        have hP : (c.pc == 40#8 || c.pc == 46#8) = true := hBankPred .max (fun p => p == 40#8 || p == 46#8) (by decide) hEq.symm rfl
        have hDst : corePcDst c = .idx1 .max (maxWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 40#8 ∨ c.pc = 46#8) with h | h <;> rw [h] <;> rfl
        rw [hDst] at hEq; injection hEq with _ hI
        exact hne (by simp [hsT, hP]) hI)
      (fun hT => by
        rcases (Bool.and_eq_true _ _).mp hT with ⟨hsT, hP⟩
        have hDst : corePcDst c = .idx1 .max (maxWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 40#8 ∨ c.pc = 46#8) with h | h <;> rw [h] <;> rfl
        exact hWr _ hsT hDst)
      hmem.hMax
    hSum    := ram16Bank_step true serviceRoms st hsh true rx ram ram' written written' (fun e => .idx1 .sum e) lat.sum_ lat.sumK
      (store && (c.pc == 41#8 || c.pc == 49#8)) (live && (c.age == 0#7) && (c.pc == 49#8 || c.pc == 52#8)) (sumWaSpec c) (sumRaSpec c) resBv
      h1241 eSumW eSumR (fun h => eqOfDual aSumW ((Bool.and_eq_true _ _).mp h).2) (fun h => eqOfDual aSumR ((Bool.and_eq_true _ _).mp h).2)
      (fun h => (hres ((Bool.and_eq_true _ _).mp h).1).1)
      (fun e he hne => hSame (.idx1 .sum e) fun hsT hEq => by
        have hP : (c.pc == 41#8 || c.pc == 49#8) = true := hBankPred .sum (fun p => p == 41#8 || p == 49#8) (by decide) hEq.symm rfl
        have hDst : corePcDst c = .idx1 .sum (sumWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 41#8 ∨ c.pc = 49#8) with h | h <;> rw [h] <;> rfl
        rw [hDst] at hEq; injection hEq with _ hI
        exact hne (by simp [hsT, hP]) hI)
      (fun hT => by
        rcases (Bool.and_eq_true _ _).mp hT with ⟨hsT, hP⟩
        have hDst : corePcDst c = .idx1 .sum (sumWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 41#8 ∨ c.pc = 49#8) with h | h <;> rw [h] <;> rfl
        exact hWr _ hsT hDst)
      hmem.hSum
    hScore0 := mkScratch 0 (by decide) (fun e => .idx2 .score (e / 128) (e % 128)) (scoreWaSpec c) (scoreRaSpec c) _ _ lat.score lat.scoreK
      (by decide) (by omega) (by decide) (by decide) (Or.inl ⟨rfl, by omega, by omega⟩) eScoreW eScoreR aScoreW aScoreR
      (fun _ => (scoreWaSpec c).isLt) (fun _ => (scoreRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 42#8 || c.pc == 43#8 || c.pc == 45#8) = true := hBankPred .score (fun p => p == 42#8 || p == 43#8 || p == 45#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx2 .score (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 42#8 ∨ c.pc = 43#8 ∨ c.pc = 45#8) with h | h | h <;> rw [h] <;> rfl
        rcases idx2_inj (hDst.symm.trans hEq) with ⟨h1, h2⟩
        rcases score_prob_div_mod (c.ii.truncate 3) (c.jj.truncate 7) with ⟨hd, hm⟩
        exact ⟨hP, by unfold scoreWaSpec; omega⟩)
      (fun hP => by
        rcases score_prob_div_mod (c.ii.truncate 3) (c.jj.truncate 7) with ⟨hd, hm⟩
        unfold scoreWaSpec; rw [hd, hm]
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 42#8 ∨ c.pc = 43#8 ∨ c.pc = 45#8) with h | h | h <;> rw [h] <;> rfl)
      hmem.hScore0
    hScore1 := mkScratch 1 (by decide) (fun e => .idx2 .score (e / 128) (e % 128)) (scoreWaSpec c) (scoreRaSpec c) _ _ lat.score lat.scoreK
      (by decide) (by omega) (by decide) (by decide) (Or.inl ⟨rfl, by omega, by omega⟩) eScoreW eScoreR aScoreW aScoreR
      (fun _ => (scoreWaSpec c).isLt) (fun _ => (scoreRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 42#8 || c.pc == 43#8 || c.pc == 45#8) = true := hBankPred .score (fun p => p == 42#8 || p == 43#8 || p == 45#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx2 .score (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 42#8 ∨ c.pc = 43#8 ∨ c.pc = 45#8) with h | h | h <;> rw [h] <;> rfl
        rcases idx2_inj (hDst.symm.trans hEq) with ⟨h1, h2⟩
        rcases score_prob_div_mod (c.ii.truncate 3) (c.jj.truncate 7) with ⟨hd, hm⟩
        exact ⟨hP, by unfold scoreWaSpec; omega⟩)
      (fun hP => by
        rcases score_prob_div_mod (c.ii.truncate 3) (c.jj.truncate 7) with ⟨hd, hm⟩
        unfold scoreWaSpec; rw [hd, hm]
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 42#8 ∨ c.pc = 43#8 ∨ c.pc = 45#8) with h | h | h <;> rw [h] <;> rfl)
      hmem.hScore1
    hScore2 := mkScratch 2 (by decide) (fun e => .idx2 .score (e / 128) (e % 128)) (scoreWaSpec c) (scoreRaSpec c) _ _ lat.score lat.scoreK
      (by decide) (by omega) (by decide) (by decide) (Or.inl ⟨rfl, by omega, by omega⟩) eScoreW eScoreR aScoreW aScoreR
      (fun _ => (scoreWaSpec c).isLt) (fun _ => (scoreRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 42#8 || c.pc == 43#8 || c.pc == 45#8) = true := hBankPred .score (fun p => p == 42#8 || p == 43#8 || p == 45#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx2 .score (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 42#8 ∨ c.pc = 43#8 ∨ c.pc = 45#8) with h | h | h <;> rw [h] <;> rfl
        rcases idx2_inj (hDst.symm.trans hEq) with ⟨h1, h2⟩
        rcases score_prob_div_mod (c.ii.truncate 3) (c.jj.truncate 7) with ⟨hd, hm⟩
        exact ⟨hP, by unfold scoreWaSpec; omega⟩)
      (fun hP => by
        rcases score_prob_div_mod (c.ii.truncate 3) (c.jj.truncate 7) with ⟨hd, hm⟩
        unfold scoreWaSpec; rw [hd, hm]
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 42#8 ∨ c.pc = 43#8 ∨ c.pc = 45#8) with h | h | h <;> rw [h] <;> rfl)
      hmem.hScore2
    hProb0  := mkScratch 3 (by decide) (fun e => .idx2 .prob (e / 128) (e % 128)) (probWaSpec c) (probRaSpec c) _ _ lat.prob lat.probK
      (by decide) (by omega) (by decide) (by decide) (Or.inl ⟨rfl, by omega, by omega⟩) eProbW eProbR aProbW aProbR
      (fun _ => (probWaSpec c).isLt) (fun _ => (probRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 48#8) = true := hBankPred .prob (· == 48#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx2 .prob (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat := by
          unfold corePcDst; rw [beq_iff_eq.mp hP]; rfl
        rcases idx2_inj (hDst.symm.trans hEq) with ⟨h1, h2⟩
        rcases score_prob_div_mod (c.ii.truncate 3) (c.jj.truncate 7) with ⟨hd, hm⟩
        exact ⟨hP, by unfold probWaSpec; omega⟩)
      (fun hP => by
        rcases score_prob_div_mod (c.ii.truncate 3) (c.jj.truncate 7) with ⟨hd, hm⟩
        unfold probWaSpec; rw [hd, hm]; unfold corePcDst; rw [beq_iff_eq.mp hP]; rfl)
      hmem.hProb0
    hProb1  := mkScratch 4 (by decide) (fun e => .idx2 .prob (e / 128) (e % 128)) (probWaSpec c) (probRaSpec c) _ _ lat.prob lat.probK
      (by decide) (by omega) (by decide) (by decide) (Or.inl ⟨rfl, by omega, by omega⟩) eProbW eProbR aProbW aProbR
      (fun _ => (probWaSpec c).isLt) (fun _ => (probRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 48#8) = true := hBankPred .prob (· == 48#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx2 .prob (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat := by
          unfold corePcDst; rw [beq_iff_eq.mp hP]; rfl
        rcases idx2_inj (hDst.symm.trans hEq) with ⟨h1, h2⟩
        rcases score_prob_div_mod (c.ii.truncate 3) (c.jj.truncate 7) with ⟨hd, hm⟩
        exact ⟨hP, by unfold probWaSpec; omega⟩)
      (fun hP => by
        rcases score_prob_div_mod (c.ii.truncate 3) (c.jj.truncate 7) with ⟨hd, hm⟩
        unfold probWaSpec; rw [hd, hm]; unfold corePcDst; rw [beq_iff_eq.mp hP]; rfl)
      hmem.hProb1
    hLogit0 := mkScratch 5 (by decide) (fun e => .idx1 .logit e) (logitWaSpec c) (logitRaSpec c) _ _ lat.logit lat.logitK
      (by decide) (by omega) (by decide) (by decide) (Or.inr ⟨rfl, by omega, by omega⟩) eLogitW eLogitR aLogitW aLogitR
      (fun _ => (logitWaSpec c).isLt) (fun _ => (logitRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 98#8 || c.pc == 99#8) = true := hBankPred .logit (fun p => p == 98#8 || p == 99#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx1 .logit (logitWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 98#8 ∨ c.pc = 99#8) with h | h <;> rw [h] <;> rfl
        exact ⟨hP, (idx1_inj (hDst.symm.trans hEq)).symm⟩)
      (fun hP => by unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 98#8 ∨ c.pc = 99#8) with h | h <;> rw [h] <;> rfl)
      hmem.hLogit0
    hLogit1 := mkScratch 6 (by decide) (fun e => .idx1 .logit e) (logitWaSpec c) (logitRaSpec c) _ _ lat.logit lat.logitK
      (by decide) (by omega) (by decide) (by decide) (Or.inr ⟨rfl, by omega, by omega⟩) eLogitW eLogitR aLogitW aLogitR
      (fun _ => (logitWaSpec c).isLt) (fun _ => (logitRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 98#8 || c.pc == 99#8) = true := hBankPred .logit (fun p => p == 98#8 || p == 99#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx1 .logit (logitWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 98#8 ∨ c.pc = 99#8) with h | h <;> rw [h] <;> rfl
        exact ⟨hP, (idx1_inj (hDst.symm.trans hEq)).symm⟩)
      (fun hP => by unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 98#8 ∨ c.pc = 99#8) with h | h <;> rw [h] <;> rfl)
      hmem.hLogit1
    hGate0  := mkScratch 7 (by decide) (fun e => .idx1 .gate e) (gateWaSpec c) (gateRaSpec c) _ _ lat.gate lat.gateK
      (by decide) (by omega) (by decide) (by decide) (Or.inr ⟨rfl, by omega, by omega⟩) eGateW eGateR aGateW aGateR
      (fun _ => (gateWaSpec c).isLt) (fun _ => (gateRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 67#8 || c.pc == 68#8 || c.pc == 70#8 || c.pc == 83#8) = true := hBankPred .gate (fun p => p == 67#8 || p == 68#8 || p == 70#8 || p == 83#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx1 .gate (gateWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 67#8 ∨ c.pc = 68#8 ∨ c.pc = 70#8 ∨ c.pc = 83#8) with h | h | h | h <;> rw [h] <;> rfl
        exact ⟨hP, (idx1_inj (hDst.symm.trans hEq)).symm⟩)
      (fun hP => by unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 67#8 ∨ c.pc = 68#8 ∨ c.pc = 70#8 ∨ c.pc = 83#8) with h | h | h | h <;> rw [h] <;> rfl)
      hmem.hGate0
    hGate1  := mkScratch 8 (by decide) (fun e => .idx1 .gate e) (gateWaSpec c) (gateRaSpec c) _ _ lat.gate lat.gateK
      (by decide) (by omega) (by decide) (by decide) (Or.inr ⟨rfl, by omega, by omega⟩) eGateW eGateR aGateW aGateR
      (fun _ => (gateWaSpec c).isLt) (fun _ => (gateRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 67#8 || c.pc == 68#8 || c.pc == 70#8 || c.pc == 83#8) = true := hBankPred .gate (fun p => p == 67#8 || p == 68#8 || p == 70#8 || p == 83#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx1 .gate (gateWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 67#8 ∨ c.pc = 68#8 ∨ c.pc = 70#8 ∨ c.pc = 83#8) with h | h | h | h <;> rw [h] <;> rfl
        exact ⟨hP, (idx1_inj (hDst.symm.trans hEq)).symm⟩)
      (fun hP => by unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 67#8 ∨ c.pc = 68#8 ∨ c.pc = 70#8 ∨ c.pc = 83#8) with h | h | h | h <;> rw [h] <;> rfl)
      hmem.hGate1
    hUp0    := mkScratch 9 (by decide) (fun e => .idx1 .up e) (upWaSpec c) (upRaSpec c) _ _ lat.up lat.upK
      (by decide) (by omega) (by decide) (by decide) (Or.inr ⟨rfl, by omega, by omega⟩) eUpW eUpR aUpW aUpR
      (fun _ => (upWaSpec c).isLt) (fun _ => (upRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 71#8 || c.pc == 72#8 || c.pc == 74#8) = true := hBankPred .up (fun p => p == 71#8 || p == 72#8 || p == 74#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx1 .up (upWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 71#8 ∨ c.pc = 72#8 ∨ c.pc = 74#8) with h | h | h <;> rw [h] <;> rfl
        exact ⟨hP, (idx1_inj (hDst.symm.trans hEq)).symm⟩)
      (fun hP => by unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 71#8 ∨ c.pc = 72#8 ∨ c.pc = 74#8) with h | h | h <;> rw [h] <;> rfl)
      hmem.hUp0
    hUp1    := mkScratch 10 (by decide) (fun e => .idx1 .up e) (upWaSpec c) (upRaSpec c) _ _ lat.up lat.upK
      (by decide) (by omega) (by decide) (by decide) (Or.inr ⟨rfl, by omega, by omega⟩) eUpW eUpR aUpW aUpR
      (fun _ => (upWaSpec c).isLt) (fun _ => (upRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 71#8 || c.pc == 72#8 || c.pc == 74#8) = true := hBankPred .up (fun p => p == 71#8 || p == 72#8 || p == 74#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx1 .up (upWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 71#8 ∨ c.pc = 72#8 ∨ c.pc = 74#8) with h | h | h <;> rw [h] <;> rfl
        exact ⟨hP, (idx1_inj (hDst.symm.trans hEq)).symm⟩)
      (fun hP => by unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 71#8 ∨ c.pc = 72#8 ∨ c.pc = 74#8) with h | h | h <;> rw [h] <;> rfl)
      hmem.hUp1
    hAtt0   := mkScratch 11 (by decide) (fun e => .idx1 .att e) (attWaSpec c) (attRaSpec c) _ _ lat.att lat.attK
      (by decide) (by omega) (by decide) (by decide) (Or.inr ⟨rfl, by omega, by omega⟩) eAttW eAttR aAttW aAttR
      (fun _ => (attWaSpec c).isLt) (fun _ => (attRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 50#8 || c.pc == 51#8 || c.pc == 52#8) = true := hBankPred .att (fun p => p == 50#8 || p == 51#8 || p == 52#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx1 .att (attWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 50#8 ∨ c.pc = 51#8 ∨ c.pc = 52#8) with h | h | h <;> rw [h] <;> rfl
        exact ⟨hP, (idx1_inj (hDst.symm.trans hEq)).symm⟩)
      (fun hP => by unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 50#8 ∨ c.pc = 51#8 ∨ c.pc = 52#8) with h | h | h <;> rw [h] <;> rfl)
      hmem.hAtt0
    hAtt1   := mkScratch 12 (by decide) (fun e => .idx1 .att e) (attWaSpec c) (attRaSpec c) _ _ lat.att lat.attK
      (by decide) (by omega) (by decide) (by decide) (Or.inr ⟨rfl, by omega, by omega⟩) eAttW eAttR aAttW aAttR
      (fun _ => (attWaSpec c).isLt) (fun _ => (attRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 50#8 || c.pc == 51#8 || c.pc == 52#8) = true := hBankPred .att (fun p => p == 50#8 || p == 51#8 || p == 52#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx1 .att (attWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 50#8 ∨ c.pc = 51#8 ∨ c.pc = 52#8) with h | h | h <;> rw [h] <;> rfl
        exact ⟨hP, (idx1_inj (hDst.symm.trans hEq)).symm⟩)
      (fun hP => by unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 50#8 ∨ c.pc = 51#8 ∨ c.pc = 52#8) with h | h | h <;> rw [h] <;> rfl)
      hmem.hAtt1
    hQ0     := mkScratch 13 (by decide) (fun e => .idx1 .q e) (qWaSpec c) (qRaSpec c) _ _ lat.q lat.qK
      (by decide) (by omega) (by decide) (by decide) (Or.inr ⟨rfl, by omega, by omega⟩) eQW eQR aQW aQR
      (fun _ => (qWaSpec c).isLt) (fun _ => (qRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 10#8 || c.pc == 11#8 || c.pc == 13#8 || c.pc == 28#8 || c.pc == 29#8) = true := hBankPred .q (fun p => p == 10#8 || p == 11#8 || p == 13#8 || p == 28#8 || p == 29#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx1 .q (qWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 10#8 ∨ c.pc = 11#8 ∨ c.pc = 13#8 ∨ c.pc = 28#8 ∨ c.pc = 29#8) with h | h | h | h | h <;> rw [h] <;> rfl
        exact ⟨hP, (idx1_inj (hDst.symm.trans hEq)).symm⟩)
      (fun hP => by unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 10#8 ∨ c.pc = 11#8 ∨ c.pc = 13#8 ∨ c.pc = 28#8 ∨ c.pc = 29#8) with h | h | h | h | h <;> rw [h] <;> rfl)
      hmem.hQ0
    hQ1     := mkScratch 14 (by decide) (fun e => .idx1 .q e) (qWaSpec c) (qRaSpec c) _ _ lat.q lat.qK
      (by decide) (by omega) (by decide) (by decide) (Or.inr ⟨rfl, by omega, by omega⟩) eQW eQR aQW aQR
      (fun _ => (qWaSpec c).isLt) (fun _ => (qRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 10#8 || c.pc == 11#8 || c.pc == 13#8 || c.pc == 28#8 || c.pc == 29#8) = true := hBankPred .q (fun p => p == 10#8 || p == 11#8 || p == 13#8 || p == 28#8 || p == 29#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx1 .q (qWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 10#8 ∨ c.pc = 11#8 ∨ c.pc = 13#8 ∨ c.pc = 28#8 ∨ c.pc = 29#8) with h | h | h | h | h <;> rw [h] <;> rfl
        exact ⟨hP, (idx1_inj (hDst.symm.trans hEq)).symm⟩)
      (fun hP => by unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 10#8 ∨ c.pc = 11#8 ∨ c.pc = 13#8 ∨ c.pc = 28#8 ∨ c.pc = 29#8) with h | h | h | h | h <;> rw [h] <;> rfl)
      hmem.hQ1
    hOut0   := mkScratch 15 (by decide) (fun e => .idx1 .out e) (outWaSpec c) (outRaSpec c) _ _ lat.out lat.outK
      (by decide) (by omega) (by decide) (by decide) (Or.inr ⟨rfl, by omega, by omega⟩) eOutW eOutR aOutW aOutR
      (fun _ => (outWaSpec c).isLt) (fun _ => (outRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 53#8 || c.pc == 54#8 || c.pc == 56#8 || c.pc == 84#8 || c.pc == 85#8 || c.pc == 87#8) = true := hBankPred .out (fun p => p == 53#8 || p == 54#8 || p == 56#8 || p == 84#8 || p == 85#8 || p == 87#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx1 .out (outWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 53#8 ∨ c.pc = 54#8 ∨ c.pc = 56#8 ∨ c.pc = 84#8 ∨ c.pc = 85#8 ∨ c.pc = 87#8) with h | h | h | h | h | h <;> rw [h] <;> rfl
        exact ⟨hP, (idx1_inj (hDst.symm.trans hEq)).symm⟩)
      (fun hP => by unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 53#8 ∨ c.pc = 54#8 ∨ c.pc = 56#8 ∨ c.pc = 84#8 ∨ c.pc = 85#8 ∨ c.pc = 87#8) with h | h | h | h | h | h <;> rw [h] <;> rfl)
      hmem.hOut0
    hOut1   := mkScratch 16 (by decide) (fun e => .idx1 .out e) (outWaSpec c) (outRaSpec c) _ _ lat.out lat.outK
      (by decide) (by omega) (by decide) (by decide) (Or.inr ⟨rfl, by omega, by omega⟩) eOutW eOutR aOutW aOutR
      (fun _ => (outWaSpec c).isLt) (fun _ => (outRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 53#8 || c.pc == 54#8 || c.pc == 56#8 || c.pc == 84#8 || c.pc == 85#8 || c.pc == 87#8) = true := hBankPred .out (fun p => p == 53#8 || p == 54#8 || p == 56#8 || p == 84#8 || p == 85#8 || p == 87#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx1 .out (outWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 53#8 ∨ c.pc = 54#8 ∨ c.pc = 56#8 ∨ c.pc = 84#8 ∨ c.pc = 85#8 ∨ c.pc = 87#8) with h | h | h | h | h | h <;> rw [h] <;> rfl
        exact ⟨hP, (idx1_inj (hDst.symm.trans hEq)).symm⟩)
      (fun hP => by unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 53#8 ∨ c.pc = 54#8 ∨ c.pc = 56#8 ∨ c.pc = 84#8 ∨ c.pc = 85#8 ∨ c.pc = 87#8) with h | h | h | h | h | h <;> rw [h] <;> rfl)
      hmem.hOut1
    hK0     := mkScratch 17 (by decide) (fun e => .idx1 .k e) (kWaSpec c) (kRaSpec c) _ _ lat.k lat.kK
      (by decide) (by omega) (by decide) (by decide) (Or.inr ⟨rfl, by omega, by omega⟩) eKW eKR aKW aKR
      (fun _ => (kWaSpec c).isLt) (fun _ => (kRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 14#8 || c.pc == 15#8 || c.pc == 17#8 || c.pc == 36#8 || c.pc == 37#8) = true := hBankPred .k (fun p => p == 14#8 || p == 15#8 || p == 17#8 || p == 36#8 || p == 37#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx1 .k (kWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 14#8 ∨ c.pc = 15#8 ∨ c.pc = 17#8 ∨ c.pc = 36#8 ∨ c.pc = 37#8) with h | h | h | h | h <;> rw [h] <;> rfl
        exact ⟨hP, (idx1_inj (hDst.symm.trans hEq)).symm⟩)
      (fun hP => by unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 14#8 ∨ c.pc = 15#8 ∨ c.pc = 17#8 ∨ c.pc = 36#8 ∨ c.pc = 37#8) with h | h | h | h | h <;> rw [h] <;> rfl)
      hmem.hK0
    hK1     := mkScratch 18 (by decide) (fun e => .idx1 .k e) (kWaSpec c) (kRaSpec c) _ _ lat.k lat.kK
      (by decide) (by omega) (by decide) (by decide) (Or.inr ⟨rfl, by omega, by omega⟩) eKW eKR aKW aKR
      (fun _ => (kWaSpec c).isLt) (fun _ => (kRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 14#8 || c.pc == 15#8 || c.pc == 17#8 || c.pc == 36#8 || c.pc == 37#8) = true := hBankPred .k (fun p => p == 14#8 || p == 15#8 || p == 17#8 || p == 36#8 || p == 37#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx1 .k (kWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 14#8 ∨ c.pc = 15#8 ∨ c.pc = 17#8 ∨ c.pc = 36#8 ∨ c.pc = 37#8) with h | h | h | h | h <;> rw [h] <;> rfl
        exact ⟨hP, (idx1_inj (hDst.symm.trans hEq)).symm⟩)
      (fun hP => by unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 14#8 ∨ c.pc = 15#8 ∨ c.pc = 17#8 ∨ c.pc = 36#8 ∨ c.pc = 37#8) with h | h | h | h | h <;> rw [h] <;> rfl)
      hmem.hK1
    hV0     := mkScratch 19 (by decide) (fun e => .idx1 .v e) (vWaSpec c) (vRaSpec c) _ _ lat.v lat.vK
      (by decide) (by omega) (by decide) (by decide) (Or.inr ⟨rfl, by omega, by omega⟩) eVW eVR aVW aVR
      (fun _ => (vWaSpec c).isLt) (fun _ => (vRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 18#8 || c.pc == 19#8 || c.pc == 21#8) = true := hBankPred .v (fun p => p == 18#8 || p == 19#8 || p == 21#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx1 .v (vWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 18#8 ∨ c.pc = 19#8 ∨ c.pc = 21#8) with h | h | h <;> rw [h] <;> rfl
        exact ⟨hP, (idx1_inj (hDst.symm.trans hEq)).symm⟩)
      (fun hP => by unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 18#8 ∨ c.pc = 19#8 ∨ c.pc = 21#8) with h | h | h <;> rw [h] <;> rfl)
      hmem.hV0
    hV1     := mkScratch 20 (by decide) (fun e => .idx1 .v e) (vWaSpec c) (vRaSpec c) _ _ lat.v lat.vK
      (by decide) (by omega) (by decide) (by decide) (Or.inr ⟨rfl, by omega, by omega⟩) eVW eVR aVW aVR
      (fun _ => (vWaSpec c).isLt) (fun _ => (vRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 18#8 || c.pc == 19#8 || c.pc == 21#8) = true := hBankPred .v (fun p => p == 18#8 || p == 19#8 || p == 21#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx1 .v (vWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 18#8 ∨ c.pc = 19#8 ∨ c.pc = 21#8) with h | h | h <;> rw [h] <;> rfl
        exact ⟨hP, (idx1_inj (hDst.symm.trans hEq)).symm⟩)
      (fun hP => by unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 18#8 ∨ c.pc = 19#8 ∨ c.pc = 21#8) with h | h | h <;> rw [h] <;> rfl)
      hmem.hV1
    hX0     := mkScratch 21 (by decide) (fun e => .idx1 .x e) (xWaSpec c) (xRaSpec c) _ _ lat.x lat.xK
      (by decide) (by omega) (by decide) (by decide) (Or.inl ⟨rfl, by omega, by omega⟩) eXW eXR aXW aXR
      (fun _ => (xWaSpec c).isLt) (fun _ => (xRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 1#8 || c.pc == 58#8 || c.pc == 89#8) = true := hBankPred .x (fun p => p == 1#8 || p == 58#8 || p == 89#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx1 .x (xWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 1#8 ∨ c.pc = 58#8 ∨ c.pc = 89#8) with h | h | h <;> rw [h] <;> rfl
        exact ⟨hP, (idx1_inj (hDst.symm.trans hEq)).symm⟩)
      (fun hP => by unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 1#8 ∨ c.pc = 58#8 ∨ c.pc = 89#8) with h | h | h <;> rw [h] <;> rfl)
      hmem.hX0
    hN0     := mkScratch 22 (by decide) (fun e => .idx1 .n e) (nWaSpec c) (nRaSpec c) _ _ lat.n lat.nK
      (by decide) (by omega) (by decide) (by decide) (Or.inl ⟨rfl, by omega, by omega⟩) eNW eNR aNW aNR
      (fun _ => (nWaSpec c).isLt) (fun _ => (nRaSpec c).isLt) (fun _ _ => rfl)
      (fun e he hEq => by
        have hP : (c.pc == 9#8 || c.pc == 66#8 || c.pc == 97#8) = true := hBankPred .n (fun p => p == 9#8 || p == 66#8 || p == 97#8) (by decide) hEq rfl
        have hDst : corePcDst c = .idx1 .n (nWaSpec c).toNat := by
          unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 9#8 ∨ c.pc = 66#8 ∨ c.pc = 97#8) with h | h | h <;> rw [h] <;> rfl
        exact ⟨hP, (idx1_inj (hDst.symm.trans hEq)).symm⟩)
      (fun hP => by unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 9#8 ∨ c.pc = 66#8 ∨ c.pc = 97#8) with h | h | h <;> rw [h] <;> rfl)
      hmem.hN0
    hKc0    := kvSdpbBank_step ⟨0, by decide⟩ 0 false .kc 5294 543 kcWaWires kcRaWires rfl rfl rfl rfl rfl rfl rfl
      serviceRoms st hsh true rx ram ram' written written' lat.kc0 lat.kc0K
      (store && (c.pc == 38#8) && !c.ell.getLsbD 2) (live && (c.age == 0#7) && (c.pc == 43#8) && !c.ell.getLsbD 2)
      (kvWa14Spec c) (kvRa14Spec c) resBv h1241 eKc0W eKc0R
      (fun h => eqOfDual aKcW ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2)
      (fun h => eqOfDual aKcR ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2)
      (fun h => (hres ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1).1)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun e he pos hpos m hm hne => hSame (.idx3 .kc e pos m) fun hsT hEq => by
        simp only [Bool.false_eq_true, ↓reduceIte] at he
        have hP : (c.pc == 38#8) = true := hBankPred .kc (· == 38#8) (by decide) hEq.symm rfl
        have hDst : corePcDst c = .idx3 .kc c.ell.toNat c.pos.toNat (c.ii.truncate 5).toNat := by
          unfold corePcDst; rw [beq_iff_eq.mp hP]; rfl
        rw [hDst] at hEq; injection hEq with _ h1 h2 h3
        have hlo : c.ell.getLsbD 2 = false := by
          rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl
        rcases kv_append_toNat_lo c.ell c.pos (c.ii.truncate 5) hlo with ⟨hd, hp', hm'⟩
        exact hne (by rw [hsT, hP, hlo]; rfl) (by unfold kvWa14Spec; omega))
      (fun hT => by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hT
        rcases hT with ⟨⟨hsT, hP⟩, hlo⟩
        rcases kv_append_toNat_lo c.ell c.pos (c.ii.truncate 5) hlo with ⟨hd, hp', hm'⟩
        have hDst : corePcDst c = .idx3 .kc c.ell.toNat c.pos.toNat (c.ii.truncate 5).toNat := by
          unfold corePcDst; rw [beq_iff_eq.mp hP]; rfl
        have h1 := hWr _ hsT hDst
        dsimp only [addrBits] at h1
        dsimp only [kvWa14Spec]
        rw [hd, hp', hm']; exact h1)
      hmem.hKc0
    hKc1    := kvSdpbBank_step ⟨1, by decide⟩ 16 true .kc 5293 546 kcWaWires kcRaWires rfl rfl rfl rfl rfl rfl rfl
      serviceRoms st hsh true rx ram ram' written written' lat.kc1 lat.kc1K
      (store && (c.pc == 38#8) && c.ell.getLsbD 2) (live && (c.age == 0#7) && (c.pc == 43#8) && c.ell.getLsbD 2)
      (kvWa14Spec c) (kvRa14Spec c) resBv h1241 eKc1W eKc1R
      (fun h => eqOfDual aKcW ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2)
      (fun h => eqOfDual aKcR ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2)
      (fun h => (hres ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1).1)
      (fun h _ => (kv_append_toNat_hi c.ell c.pos (c.ii.truncate 5) hellLt ((Bool.and_eq_true _ _).mp h).2).2.1)
      (fun h _ => kv_ra_hi_lt c hellLt ((Bool.and_eq_true _ _).mp h).2)
      (fun e he pos hpos m hm hne => hSame (.idx3 .kc 4 pos m) fun hsT hEq => by
        simp only [↓reduceIte] at he
        have hP : (c.pc == 38#8) = true := hBankPred .kc (· == 38#8) (by decide) hEq.symm rfl
        have hDst : corePcDst c = .idx3 .kc c.ell.toNat c.pos.toNat (c.ii.truncate 5).toNat := by
          unfold corePcDst; rw [beq_iff_eq.mp hP]; rfl
        rw [hDst] at hEq; injection hEq with _ h1 h2 h3
        have hhi : c.ell.getLsbD 2 = true := by
          rw [BitVec.getLsbD, ← h1]; decide
        rcases kv_append_toNat_hi c.ell c.pos (c.ii.truncate 5) hellLt hhi with ⟨_, hlt4k, hp', hm'⟩
        have he0 : e = 0 := by omega
        exact hne (by rw [hsT, hP, hhi]; rfl) (by unfold kvWa14Spec; omega))
      (fun hT => by
        simp only [Bool.and_eq_true] at hT
        rcases hT with ⟨⟨hsT, hP⟩, hhi⟩
        rcases kv_append_toNat_hi c.ell c.pos (c.ii.truncate 5) hellLt hhi with ⟨h4, _, hp', hm'⟩
        have hDst : corePcDst c = .idx3 .kc 4 c.pos.toNat (c.ii.truncate 5).toNat := by
          unfold corePcDst; rw [beq_iff_eq.mp hP, h4]; rfl
        have h1 := hWr _ hsT hDst
        dsimp only [addrBits] at h1
        dsimp only [kvWa14Spec]
        rw [hp', hm']; exact h1)
      hmem.hKc1
    hVc0    := kvSdpbBank_step ⟨2, by decide⟩ 32 false .vc 5261 547 vcWaWires vcRaWires rfl rfl rfl rfl rfl rfl rfl
      serviceRoms st hsh true rx ram ram' written written' lat.vc0 lat.vc0K
      (store && (c.pc == 39#8) && !c.ell.getLsbD 2) (live && (c.age == 0#7) && (c.pc == 51#8) && !c.ell.getLsbD 2)
      (kvWa14Spec c) (kvRa14Spec c) resBv h1241 eVc0W eVc0R
      (fun h => eqOfDual aVcW ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2)
      (fun h => eqOfDual aVcR ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2)
      (fun h => (hres ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1).1)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun e he pos hpos m hm hne => hSame (.idx3 .vc e pos m) fun hsT hEq => by
        simp only [Bool.false_eq_true, ↓reduceIte] at he
        have hP : (c.pc == 39#8) = true := hBankPred .vc (· == 39#8) (by decide) hEq.symm rfl
        have hDst : corePcDst c = .idx3 .vc c.ell.toNat c.pos.toNat (c.ii.truncate 5).toNat := by
          unfold corePcDst; rw [beq_iff_eq.mp hP]; rfl
        rw [hDst] at hEq; injection hEq with _ h1 h2 h3
        have hlo : c.ell.getLsbD 2 = false := by
          rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl
        rcases kv_append_toNat_lo c.ell c.pos (c.ii.truncate 5) hlo with ⟨hd, hp', hm'⟩
        exact hne (by rw [hsT, hP, hlo]; rfl) (by unfold kvWa14Spec; omega))
      (fun hT => by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hT
        rcases hT with ⟨⟨hsT, hP⟩, hlo⟩
        rcases kv_append_toNat_lo c.ell c.pos (c.ii.truncate 5) hlo with ⟨hd, hp', hm'⟩
        have hDst : corePcDst c = .idx3 .vc c.ell.toNat c.pos.toNat (c.ii.truncate 5).toNat := by
          unfold corePcDst; rw [beq_iff_eq.mp hP]; rfl
        have h1 := hWr _ hsT hDst
        dsimp only [addrBits] at h1
        dsimp only [kvWa14Spec]
        rw [hd, hp', hm']; exact h1)
      hmem.hVc0
    hVc1    := kvSdpbBank_step ⟨3, by decide⟩ 48 true .vc 5259 549 vcWaWires vcRaWires rfl rfl rfl rfl rfl rfl rfl
      serviceRoms st hsh true rx ram ram' written written' lat.vc1 lat.vc1K
      (store && (c.pc == 39#8) && c.ell.getLsbD 2) (live && (c.age == 0#7) && (c.pc == 51#8) && c.ell.getLsbD 2)
      (kvWa14Spec c) (kvRa14Spec c) resBv h1241 eVc1W eVc1R
      (fun h => eqOfDual aVcW ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2)
      (fun h => eqOfDual aVcR ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2)
      (fun h => (hres ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1).1)
      (fun h _ => (kv_append_toNat_hi c.ell c.pos (c.ii.truncate 5) hellLt ((Bool.and_eq_true _ _).mp h).2).2.1)
      (fun h _ => kv_ra_hi_lt c hellLt ((Bool.and_eq_true _ _).mp h).2)
      (fun e he pos hpos m hm hne => hSame (.idx3 .vc 4 pos m) fun hsT hEq => by
        simp only [↓reduceIte] at he
        have hP : (c.pc == 39#8) = true := hBankPred .vc (· == 39#8) (by decide) hEq.symm rfl
        have hDst : corePcDst c = .idx3 .vc c.ell.toNat c.pos.toNat (c.ii.truncate 5).toNat := by
          unfold corePcDst; rw [beq_iff_eq.mp hP]; rfl
        rw [hDst] at hEq; injection hEq with _ h1 h2 h3
        have hhi : c.ell.getLsbD 2 = true := by
          rw [BitVec.getLsbD, ← h1]; decide
        rcases kv_append_toNat_hi c.ell c.pos (c.ii.truncate 5) hellLt hhi with ⟨_, hlt4k, hp', hm'⟩
        have he0 : e = 0 := by omega
        exact hne (by rw [hsT, hP, hhi]; rfl) (by unfold kvWa14Spec; omega))
      (fun hT => by
        simp only [Bool.and_eq_true] at hT
        rcases hT with ⟨⟨hsT, hP⟩, hhi⟩
        rcases kv_append_toNat_hi c.ell c.pos (c.ii.truncate 5) hellLt hhi with ⟨h4, _, hp', hm'⟩
        have hDst : corePcDst c = .idx3 .vc 4 c.pos.toNat (c.ii.truncate 5).toNat := by
          unfold corePcDst; rw [beq_iff_eq.mp hP, h4]; rfl
        have h1 := hWr _ hsT hDst
        dsimp only [addrBits] at h1
        dsimp only [kvWa14Spec]
        rw [hp', hm']; exact h1)
      hmem.hVc1
    hKcSel  := kvSel_step false serviceRoms st preW lat.kcSel lat.kcSelK (c.ell.getLsbD 2)
      (live && (c.age == 0#7) && (c.pc == 43#8)) h1241 eKcSel hmem.hKcSel hKcCap
    hVcSel  := kvSel_step true  serviceRoms st preW lat.vcSel lat.vcSelK (c.ell.getLsbD 2)
      (live && (c.age == 0#7) && (c.pc == 51#8)) h1241 eVcSel hmem.hVcSel hVcCap
    hRotary := rotaryProm_step st preW lat.rotary lat.rotaryK
      (live && (c.age == 0#7) && (c.pc == 22#8 || c.pc == 23#8 || c.pc == 24#8 || c.pc == 25#8 || c.pc == 30#8 || c.pc == 31#8 || c.pc == 32#8 || c.pc == 33#8))
      (rotaryRaSpec c) h1241 eRotR (fun h => eqOfDual aRotR ((Bool.and_eq_true _ _).mp h).2) hmem.hRotary
    hWeight := weightProm_step st preW wromBank lat.weightQ lat.weightK wread (weightAddrSpec c lat.token)
      h1241 hWrom.1 hWrom.2.1 (fun h => eqOfDual hWrom.2.2.1 h) hWrom.2.2.2 hmem.hWeight
  }

end Stories260k.Proof.CoreDatapathMem
