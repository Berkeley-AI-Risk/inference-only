/-
  Exact Lean 4 semantics of ACL2 SV/SVEX (`centaur/sv/svex/4vec.lisp` & `eval.lisp`),
  the published `*s14-native-service-machine*` runner (`native-machine.lisp` lines 85-101,
  `native-history.lisp` lines 5-18), the string-keyed physical observer
  (`observer-lanes.lisp`, `ordered-observer.lisp`, `payload-observer.lisp`), and the
  published `*fit14-powerup-netlist*` boundary (`powerup-netlist.lisp`, `powerup-boundary.lisp`).

  All monotonicity theorems and power-up boundary equivalences are proved completely in
  the pure Lean kernel (`[propext, Classical.choice, Quot.sound]`, zero `native_decide`,
  zero `sorry`).
-/

import Stories260k.Bit4
import Stories260k.Observer
import Stories260k.Generated.SvexContacts
import Stories260k.Proof.PowerupBoundary

namespace Stories260k.SvexSem

open Stories260k
open Stories260k.Spec
open Stories260k.Observer
open Stories260k.Generated.ObserverContacts
open Stories260k.Generated.SvexContacts
open Stories260k.Proof.PowerupBoundary

/-! ## 1. Exact Two's-Complement Bitwise Operations on `Int` -/

/-- Bit `k : Nat` of two's-complement integer `x : Int`. -/
@[inline] def intBit (x : Int) (k : Nat) : Bool :=
  match x with
  | .ofNat n   => n.testBit k
  | .negSucc n => !(n.testBit k)

/-- Bitwise NOT (`lognot x = -x - 1`). -/
@[inline] def intNot : Int → Int
  | .ofNat n   => .negSucc n
  | .negSucc n => .ofNat n

/-- Bitwise AND (`logand`) using fast native `Nat` bitwise ops. -/
@[inline] def intAnd : Int → Int → Int
  | .ofNat a,   .ofNat b   => .ofNat (a &&& b)
  | .ofNat a,   .negSucc b => .ofNat (a ^^^ (a &&& b))
  | .negSucc a, .ofNat b   => .ofNat (b ^^^ (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

/-- Bitwise OR (`logior`) using fast native `Nat` bitwise ops. -/
@[inline] def intOr : Int → Int → Int
  | .ofNat a,   .ofNat b   => .ofNat (a ||| b)
  | .ofNat a,   .negSucc b => .negSucc (b ^^^ (a &&& b))
  | .negSucc a, .ofNat b   => .negSucc (a ^^^ (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a &&& b)

/-- Bitwise XOR (`logxor`) using fast native `Nat` bitwise ops. -/
@[inline] def intXor : Int → Int → Int
  | .ofNat a,   .ofNat b   => .ofNat (a ^^^ b)
  | .ofNat a,   .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b   => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

/-- Arithmetic right shift by `s : Nat` (`ash x (-s)`). -/
@[inline] def intRsh (x : Int) (s : Nat) : Int :=
  match x with
  | .ofNat a   => .ofNat (a >>> s)
  | .negSucc a => .negSucc (a >>> s)

/-- Left shift by `s : Nat` (`ash x s`). -/
@[inline] def intLsh (x : Int) (s : Nat) : Int :=
  match x with
  | .ofNat a   => .ofNat (a <<< s)
  | .negSucc a => .negSucc ((a <<< s) ||| ((1 <<< s) - 1))

/-- Unsigned low `w` bits (`loghead w x`). -/
@[inline] def intLoghead (w : Nat) (x : Int) : Nat :=
  let mask := (1 <<< w) - 1
  match x with
  | .ofNat a   => a &&& mask
  | .negSucc a => mask ^^^ (a &&& mask)

/-- Concatenate low `w` bits of `lo` with `hi` shifted left by `w` (`logapp w lo hi`). -/
@[inline] def intLogapp (w : Nat) (lo hi : Int) : Int :=
  intOr (.ofNat (intLoghead w lo)) (intLsh hi w)

/-- Sign-extend low `w` bits (`w > 0`) of `x` (`logext w x`). -/
@[inline] def intLogext (w : Nat) (x : Int) : Int :=
  if w == 0 then 0
  else
    let hi : Int := if intBit x (w - 1) then -1 else 0
    intLogapp w x hi

/-! ### Bit-Level Lemmas for `Int` -/

theorem intBit_zero (k : Nat) : intBit 0 k = false := by
  change (0 : Nat).testBit k = false
  exact Nat.zero_testBit k

theorem intBit_neg_one (k : Nat) : intBit (-1) k = true := by
  change !((0 : Nat).testBit k) = true
  rw [Nat.zero_testBit]; rfl

theorem intBit_intNot (x : Int) (k : Nat) : intBit (intNot x) k = !(intBit x k) := by
  cases x <;> simp [intNot, intBit]

theorem intBit_intAnd (x y : Int) (k : Nat) : intBit (intAnd x y) k = (intBit x k && intBit y k) := by
  cases x <;> cases y <;> simp [intAnd, intBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    cases Nat.testBit _ k <;> cases Nat.testBit _ k <;> rfl

theorem intBit_intOr (x y : Int) (k : Nat) : intBit (intOr x y) k = (intBit x k || intBit y k) := by
  cases x <;> cases y <;> simp [intOr, intBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    cases Nat.testBit _ k <;> cases Nat.testBit _ k <;> rfl

theorem intBit_intXor (x y : Int) (k : Nat) : intBit (intXor x y) k = (intBit x k != intBit y k) := by
  cases x <;> cases y <;> simp [intXor, intBit, Nat.testBit_xor] <;>
    cases Nat.testBit _ k <;> cases Nat.testBit _ k <;> rfl

theorem intBit_intRsh (x : Int) (s k : Nat) : intBit (intRsh x s) k = intBit x (s + k) := by
  cases x with
  | ofNat a =>
    change (a >>> s).testBit k = a.testBit (s + k)
    rw [Nat.testBit_shiftRight]
  | negSucc a =>
    change (!((a >>> s).testBit k)) = !(a.testBit (s + k))
    rw [Nat.testBit_shiftRight]

theorem intBit_intLsh (x : Int) (s k : Nat) :
    intBit (intLsh x s) k = if k < s then false else intBit x (k - s) := by
  cases x with
  | ofNat a =>
    change (a <<< s).testBit k = if k < s then false else a.testBit (k - s)
    rw [Nat.testBit_shiftLeft]
    by_cases h : k < s
    · have hge : ¬ (s ≤ k) := by omega
      simp [h, hge]
    · have hge : s ≤ k := by omega
      simp [h, hge]
  | negSucc a =>
    change (!(((a <<< s) ||| ((1 <<< s) - 1)).testBit k)) = if k < s then false else !(a.testBit (k - s))
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    have hmask : ((1 <<< s) - 1).testBit k = decide (k < s) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    rw [hmask]
    by_cases h : k < s
    · simp [h]
    · have hge : s ≤ k := by omega
      simp [h, hge]

theorem nat_testBit_intLoghead (w : Nat) (x : Int) (k : Nat) :
    (intLoghead w x).testBit k = if k < w then intBit x k else false := by
  cases x with
  | ofNat a =>
    simp only [intLoghead, intBit, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow_sub_one]
    by_cases h : k < w <;> simp [h]
  | negSucc a =>
    simp only [intLoghead, intBit, Nat.testBit_xor, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow_sub_one]
    by_cases h : k < w <;> simp [h]

theorem intBit_intLogapp (w : Nat) (lo hi : Int) (k : Nat) :
    intBit (intLogapp w lo hi) k = if k < w then intBit lo k else intBit hi (k - w) := by
  unfold intLogapp
  rw [intBit_intOr, intBit_intLsh]
  simp only [intBit, nat_testBit_intLoghead]
  by_cases h : k < w <;> simp [h]

theorem intBit_intLogext (w : Nat) (hw : 0 < w) (x : Int) (k : Nat) :
    intBit (intLogext w x) k = if k < w then intBit x k else intBit x (w - 1) := by
  have hwn0 : (w == 0) = false := by simp [Nat.ne_of_gt hw]
  unfold intLogext
  simp only [hwn0, Bool.false_eq_true, ↓reduceIte]
  rw [intBit_intLogapp]
  by_cases h : k < w
  · simp [h]
  · simp only [h, ↓reduceIte]
    cases hb : intBit x (w - 1)
    · simp [intBit_zero]
    · simp [intBit_neg_one]

private theorem nat_lt_two_pow_succ (n : Nat) : n < 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

theorem int_eq_of_intBit_eq {x y : Int} (h : ∀ k : Nat, intBit x k = intBit y k) : x = y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      congr 1
      exact Nat.eq_of_testBit_eq fun k => h k
    | negSucc b =>
      let k := max a b + 1
      have hk := h k
      simp only [intBit] at hk
      have ha : a < 2 ^ k := Nat.lt_of_le_of_lt (Nat.le_max_left a b) (nat_lt_two_pow_succ (max a b))
      have hb : b < 2 ^ k := Nat.lt_of_le_of_lt (Nat.le_max_right a b) (nat_lt_two_pow_succ (max a b))
      rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb] at hk
      cases hk
  | negSucc a =>
    cases y with
    | ofNat b =>
      let k := max a b + 1
      have hk := h k
      simp only [intBit] at hk
      have ha : a < 2 ^ k := Nat.lt_of_le_of_lt (Nat.le_max_left a b) (nat_lt_two_pow_succ (max a b))
      have hb : b < 2 ^ k := Nat.lt_of_le_of_lt (Nat.le_max_right a b) (nat_lt_two_pow_succ (max a b))
      rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb] at hk
      cases hk
    | negSucc b =>
      congr 1
      apply Nat.eq_of_testBit_eq; intro k
      have hk := h k
      simp only [intBit] at hk
      cases h1 : a.testBit k <;> cases h2 : b.testBit k <;> simp [h1, h2] at hk ⊢

theorem int_eq_zero_iff_all_false (x : Int) : x = 0 ↔ ∀ k, intBit x k = false := by
  constructor
  · intro hx k; subst hx; exact intBit_zero k
  · intro h; exact int_eq_of_intBit_eq fun k => by rw [h k, intBit_zero]

theorem int_eq_neg_one_iff_all_true (x : Int) : x = -1 ↔ ∀ k, intBit x k = true := by
  constructor
  · intro hx k; subst hx; exact intBit_neg_one k
  · intro h; exact int_eq_of_intBit_eq fun k => by rw [h k, intBit_neg_one]

/-! ## 2. Exact ACL2 `FourVec` & Bitwise Information Order (`4vec-<<=`) -/

/-- Exact ACL2 `sv::4vec`: pair `(upper, lower)` of arbitrary-precision signed integers.
    Bit `k` encoding: `(0,0) = 0`, `(1,1) = 1`, `(1,0) = X`, `(0,1) = Z`. -/
structure FourVec where
  upper : Int
  lower : Int
  deriving DecidableEq, Repr, BEq, Inhabited

namespace FourVec

@[inline] def ofInt (n : Int) : FourVec := ⟨n, n⟩
@[inline] def ofNat (n : Nat) : FourVec := ⟨Int.ofNat n, Int.ofNat n⟩
@[inline] def ofBool (b : Bool) : FourVec := if b then ⟨1, 1⟩ else ⟨0, 0⟩
@[inline] def zero : FourVec := ⟨0, 0⟩
@[inline] def one : FourVec := ⟨1, 1⟩
@[inline] def allTrue : FourVec := ⟨-1, -1⟩
@[inline] def x : FourVec := ⟨-1, 0⟩
@[inline] def oneX : FourVec := ⟨1, 0⟩

@[inline] def is2Vec (v : FourVec) : Bool := v.upper == v.lower

/-- Extract bit `k : Nat` of a `FourVec` as a `Bit4`. -/
@[inline] def bit (v : FourVec) (k : Nat) : Bit4 :=
  match intBit v.upper k, intBit v.lower k with
  | false, false => .zero
  | true,  true  => .one
  | true,  false => .x
  | false, true  => .z

/-- Helper: reconstruct `(upperBit, lowerBit)` of a `Bit4`. -/
@[inline] def bit4Upper : Bit4 → Bool
  | .zero => false | .one => true | .x => true | .z => false

@[inline] def bit4Lower : Bit4 → Bool
  | .zero => false | .one => true | .x => false | .z => true

theorem bit_eq_iff (v : FourVec) (k : Nat) (b : Bit4) :
    v.bit k = b ↔ intBit v.upper k = bit4Upper b ∧ intBit v.lower k = bit4Lower b := by
  unfold bit
  cases intBit v.upper k <;> cases intBit v.lower k <;> cases b <;> decide

theorem bit_ofBool_zero (b : Bool) : (ofBool b).bit 0 = Bit4.ofBool b := by
  cases b <;> decide

theorem bit_x (k : Nat) : FourVec.x.bit k = .x := by
  simp [bit, FourVec.x, intBit_neg_one, intBit_zero]

theorem bit_zero (k : Nat) : FourVec.zero.bit k = .zero := by
  simp [bit, FourVec.zero, intBit_zero]

theorem bit_allTrue (k : Nat) : FourVec.allTrue.bit k = .one := by
  simp [bit, FourVec.allTrue, intBit_neg_one]

theorem bit_oneX (k : Nat) : FourVec.oneX.bit k = if k == 0 then .x else .zero := by
  unfold bit FourVec.oneX
  rw [intBit_zero]
  cases k with
  | zero => decide
  | succ m =>
    have h1 : intBit 1 (m + 1) = false := by
      change (1 : Nat).testBit (m + 1) = false
      exact Nat.testBit_lt_two_pow (by
        have : 2 ≤ 2 ^ (m + 1) := by
          have := Nat.pow_le_pow_right (by omega : 2 > 0) (by omega : 1 ≤ m + 1)
          simpa using this
        omega)
    simp [h1]

theorem bit_ofInt (n : Int) (k : Nat) : (ofInt n).bit k = Bit4.ofBool (intBit n k) := by
  unfold bit ofInt
  cases intBit n k <;> rfl

theorem bit_ofNat (n : Nat) (k : Nat) : (ofNat n).bit k = Bit4.ofBool (n.testBit k) :=
  bit_ofInt (Int.ofNat n) k

theorem ext_bit {a b : FourVec} (h : ∀ k, a.bit k = b.bit k) : a = b := by
  cases a with | mk au al =>
  cases b with | mk bu bl =>
  have hu : au = bu := int_eq_of_intBit_eq fun k => by
    have hk := h k
    unfold bit at hk
    cases ha1 : intBit au k <;> cases ha2 : intBit al k <;>
    cases hb1 : intBit bu k <;> cases hb2 : intBit bl k <;>
      simp [ha1, ha2, hb1, hb2] at hk ⊢
  have hl : al = bl := int_eq_of_intBit_eq fun k => by
    have hk := h k
    unfold bit at hk
    cases ha1 : intBit au k <;> cases ha2 : intBit al k <;>
    cases hb1 : intBit bu k <;> cases hb2 : intBit bl k <;>
      simp [ha1, ha2, hb1, hb2] at hk ⊢
  subst hu; subst hl; rfl

/-- Exact ACL2 `4vec-<<=` information order: bitwise `Bit4.le`. -/
def le (a b : FourVec) : Prop := ∀ k : Nat, a.bit k ≤ b.bit k

instance : LE FourVec := ⟨FourVec.le⟩

theorem le_refl (a : FourVec) : a ≤ a := fun _ => Bit4.le_refl _

theorem le_trans {a b c : FourVec} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  fun k => Bit4.le_trans (h1 k) (h2 k)

theorem x_le (b : FourVec) : FourVec.x ≤ b := fun k => by
  rw [bit_x]; exact Bit4.x_le _

/-- Key soundness lemma: any `FourVec` above a 2-state `FourVec` is EQUAL to it! -/
theorem eq_of_is2Vec_le {a b : FourVec} (h2 : a.is2Vec = true) (hle : a ≤ b) : b = a := by
  have heq : a.upper = a.lower := beq_iff_eq.mp h2
  apply ext_bit; intro k
  have hk := hle k
  have hbit : a.bit k = Bit4.ofBool (intBit a.upper k) := by
    unfold bit; rw [heq]; cases intBit a.lower k <;> rfl
  rw [hbit] at hk ⊢
  exact Bit4.ofBool_le_eq hk

/-- Exact decidable `4vec-<<=` check for runtime Edge-0 verification:
    `a ≤ b` iff at every bit, either `a` is X `(1,0)` or `a = b`, equivalently
    `((a.upper & ~a.lower) | ~(a.upper ^ b.upper) & ~(a.lower ^ b.lower)) == -1`. -/
@[inline] def leBool (a b : FourVec) : Bool :=
  let aIsX := intAnd a.upper (intNot a.lower)
  let eqU  := intNot (intXor a.upper b.upper)
  let eqL  := intNot (intXor a.lower b.lower)
  intOr aIsX (intAnd eqU eqL) == -1

theorem leBool_eq_true_iff (a b : FourVec) : a.leBool b = true ↔ a ≤ b := by
  change (let aIsX := intAnd a.upper (intNot a.lower)
          let eqU  := intNot (intXor a.upper b.upper)
          let eqL  := intNot (intXor a.lower b.lower)
          intOr aIsX (intAnd eqU eqL) == -1) = true ↔ ∀ k, a.bit k ≤ b.bit k
  dsimp only
  rw [beq_iff_eq, int_eq_neg_one_iff_all_true]
  constructor
  · intro h k
    have hk := h k
    rw [intBit_intOr, intBit_intAnd, intBit_intAnd, intBit_intNot, intBit_intNot,
        intBit_intNot, intBit_intXor, intBit_intXor] at hk
    unfold bit
    cases h1 : intBit a.upper k <;> cases h2 : intBit a.lower k <;>
    cases h3 : intBit b.upper k <;> cases h4 : intBit b.lower k <;>
      simp [h1, h2, h3, h4] at hk ⊢ <;> decide
  · intro h k
    have hk := h k
    rw [intBit_intOr, intBit_intAnd, intBit_intAnd, intBit_intNot, intBit_intNot,
        intBit_intNot, intBit_intXor, intBit_intXor]
    unfold bit at hk
    cases h1 : intBit a.upper k <;> cases h2 : intBit a.lower k <;>
    cases h3 : intBit b.upper k <;> cases h4 : intBit b.lower k <;>
      simp [h1, h2, h3, h4] at hk ⊢ <;> cases hk <;> try contradiction

/-! ### Exact 18 ACL2 SVEX Operators (`centaur/sv/svex/4vec.lisp`) -/

@[inline] def unfloat (v : FourVec) : FourVec :=
  ⟨intOr v.upper v.lower, intAnd v.upper v.lower⟩

@[inline] def bitnot (v : FourVec) : FourVec :=
  let u := unfloat v
  ⟨intNot u.lower, intNot u.upper⟩

@[inline] def bitand (a b : FourVec) : FourVec :=
  let x := unfloat a
  let y := unfloat b
  ⟨intAnd x.upper y.upper, intAnd x.lower y.lower⟩

@[inline] def bitor (a b : FourVec) : FourVec :=
  let x := unfloat a
  let y := unfloat b
  ⟨intOr x.upper y.upper, intOr x.lower y.lower⟩

@[inline] def bitxor (a b : FourVec) : FourVec :=
  if a.is2Vec && b.is2Vec then
    let r := intXor a.upper b.upper
    ⟨r, r⟩
  else
    let xmask := intOr (intXor a.upper a.lower) (intXor b.upper b.lower)
    ⟨intOr xmask (intXor a.upper b.upper),
     intAnd (intNot xmask) (intXor a.lower b.lower)⟩

@[inline] def uor (v : FourVec) : FourVec :=
  let u := unfloat v
  ⟨if u.upper != 0 then -1 else 0, if u.lower != 0 then -1 else 0⟩

@[inline] def uand (v : FourVec) : FourVec :=
  let u := unfloat v
  ⟨if u.upper == -1 then -1 else 0, if u.lower == -1 then -1 else 0⟩

@[inline] def eq4 (a b : FourVec) : FourVec :=
  uand (bitnot (bitxor (unfloat a) (unfloat b)))

@[inline] def signx (w v : FourVec) : FourVec :=
  if w.is2Vec && w.upper > 0 then
    let n := w.upper.toNat
    ⟨intLogext n v.upper, intLogext n v.lower⟩
  else FourVec.x

@[inline] def concat (w lo hi : FourVec) : FourVec :=
  if w.is2Vec && w.upper >= 0 then
    let n := w.upper.toNat
    if n == 0 then hi
    else ⟨intLogapp n lo.upper hi.upper, intLogapp n lo.lower hi.lower⟩
  else FourVec.x

@[inline] def rsh (amt src : FourVec) : FourVec :=
  if amt.is2Vec then
    if amt.upper >= 0 then
      let s := amt.upper.toNat
      ⟨intRsh src.upper s, intRsh src.lower s⟩
    else
      let s := (-amt.upper).toNat
      ⟨intLsh src.upper s, intLsh src.lower s⟩
  else FourVec.x

@[inline] def plus (a b : FourVec) : FourVec :=
  if a.is2Vec && b.is2Vec then ofInt (a.upper + b.upper)
  else FourVec.x

@[inline] def times (a b : FourVec) : FourVec :=
  if a.is2Vec && b.is2Vec then ofInt (a.upper * b.upper)
  else FourVec.x

@[inline] def xdet (v : FourVec) : FourVec :=
  if v.is2Vec then v else FourVec.x

@[inline] def qmark (t a b : FourVec) : FourVec :=
  let tu := unfloat t
  if tu.upper == 0 then b
  else if tu.lower != 0 then a
  else
    ⟨intOr (intOr a.upper b.upper) (intOr a.lower b.lower),
     intAnd (intAnd a.upper b.upper) (intAnd a.lower b.lower)⟩

@[inline] def qstar (t a b : FourVec) : FourVec :=
  let tu := unfloat t
  if tu.upper == 0 then b
  else if tu.lower != 0 then a
  else
    ⟨intOr (intOr a.upper b.upper) (intXor a.lower b.lower),
     intAnd (intNot (intXor a.upper b.upper)) (intAnd a.lower b.lower)⟩

@[inline] def bitsel (idx v : FourVec) : FourVec :=
  if idx.is2Vec && idx.upper >= 0 then
    let k := idx.upper.toNat
    ⟨if intBit v.upper k then 1 else 0, if intBit v.lower k then 1 else 0⟩
  else FourVec.oneX

@[inline] def zerox (w v : FourVec) : FourVec :=
  if w.is2Vec && w.upper >= 0 then
    let n := w.upper.toNat
    ⟨Int.ofNat (intLoghead n v.upper), Int.ofNat (intLoghead n v.lower)⟩
  else FourVec.x

@[inline] def partsel (lsb w v : FourVec) : FourVec :=
  if lsb.is2Vec && w.is2Vec && w.upper >= 0 then
    if lsb.upper >= 0 then
      zerox w (rsh lsb v)
    else
      zerox w (concat (ofInt (-lsb.upper)) FourVec.x v)
  else FourVec.x

@[inline] def partinst (lsb w inp val : FourVec) : FourVec :=
  if lsb.is2Vec && w.is2Vec && w.upper >= 0 then
    let lv := lsb.upper
    let wv := w.upper
    if lv >= 0 then
      concat lsb inp (concat w val (rsh (ofInt (lv + wv)) inp))
    else if wv <= -lv then
      inp
    else
      concat (ofInt (wv + lv)) (rsh (ofInt (-lv)) val) (rsh (ofInt (wv + lv)) inp)
  else FourVec.x

/-! ### Bit-Level Characterization & Pure-Kernel Monotonicity of All 18 Operators -/

@[inline] def b4Unfloat : Bit4 → Bit4
  | .z => .x | b => b

@[inline] def b4Mux (c t e : Bit4) : Bit4 :=
  match c with
  | .zero => e
  | .one  => t
  | _     =>
    let tu := b4Unfloat t
    let eu := b4Unfloat e
    if tu == eu then tu else .x

@[inline] def b4MuxStar (c t e : Bit4) : Bit4 :=
  match c with
  | .zero => e
  | .one  => t
  | _     => if t == e then t else .x

theorem b4Unfloat_mono {a b : Bit4} (h : a ≤ b) : b4Unfloat a ≤ b4Unfloat b := by
  cases a <;> cases b <;> first | exact Bit4.x_le _ | exact Bit4.le_refl _ | (cases h <;> contradiction)

theorem b4Mux_mono {c1 c2 t1 t2 e1 e2 : Bit4} (hc : c1 ≤ c2) (ht : t1 ≤ t2) (he : e1 ≤ e2) :
    b4Mux c1 t1 e1 ≤ b4Mux c2 t2 e2 := by
  rcases hc with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases he with rfl | rfl
  · exact Bit4.x_le _
  · cases e1 <;> exact Bit4.x_le _
  · cases t1 <;> exact Bit4.x_le _
  · cases t1 <;> cases e1 <;> cases c2 <;> decide
  · cases c1 <;> exact Bit4.x_le _
  · cases c1 <;> cases e1 <;> cases t2 <;> decide
  · cases c1 <;> cases t1 <;> cases e2 <;> decide
  · exact Bit4.le_refl _

theorem b4MuxStar_mono {c1 c2 t1 t2 e1 e2 : Bit4} (hc : c1 ≤ c2) (ht : t1 ≤ t2) (he : e1 ≤ e2) :
    b4MuxStar c1 t1 e1 ≤ b4MuxStar c2 t2 e2 := by
  rcases hc with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases he with rfl | rfl
  · exact Bit4.x_le _
  · cases e1 <;> exact Bit4.x_le _
  · cases t1 <;> exact Bit4.x_le _
  · cases t1 <;> cases e1 <;> cases c2 <;> decide
  · cases c1 <;> exact Bit4.x_le _
  · cases c1 <;> cases e1 <;> cases t2 <;> decide
  · cases c1 <;> cases t1 <;> cases e2 <;> decide
  · exact Bit4.le_refl _

theorem bit_unfloat (v : FourVec) (k : Nat) : (unfloat v).bit k = b4Unfloat (v.bit k) := by
  unfold bit unfloat b4Unfloat
  rw [intBit_intOr, intBit_intAnd]
  cases intBit v.upper k <;> cases intBit v.lower k <;> rfl

theorem bit_bitnot (v : FourVec) (k : Nat) : (bitnot v).bit k = (v.bit k).not := by
  unfold bit bitnot unfloat Bit4.not
  rw [intBit_intNot, intBit_intNot, intBit_intAnd, intBit_intOr]
  cases intBit v.upper k <;> cases intBit v.lower k <;> rfl

theorem bit_bitand (a b : FourVec) (k : Nat) : (bitand a b).bit k = Bit4.and (a.bit k) (b.bit k) := by
  unfold bit bitand unfloat Bit4.and
  rw [intBit_intAnd, intBit_intAnd, intBit_intOr, intBit_intOr, intBit_intAnd, intBit_intAnd]
  cases intBit a.upper k <;> cases intBit a.lower k <;>
  cases intBit b.upper k <;> cases intBit b.lower k <;> rfl

theorem bit_bitor (a b : FourVec) (k : Nat) : (bitor a b).bit k = Bit4.or (a.bit k) (b.bit k) := by
  unfold bit bitor unfloat Bit4.or
  rw [intBit_intOr, intBit_intOr, intBit_intOr, intBit_intOr, intBit_intAnd, intBit_intAnd]
  cases intBit a.upper k <;> cases intBit a.lower k <;>
  cases intBit b.upper k <;> cases intBit b.lower k <;> rfl

theorem bit_bitxor (a b : FourVec) (k : Nat) : (bitxor a b).bit k = Bit4.xor (a.bit k) (b.bit k) := by
  unfold bitxor
  split
  · rename_i h2
    simp only [Bool.and_eq_true, is2Vec, beq_iff_eq] at h2
    unfold bit Bit4.xor
    rw [intBit_intXor, h2.1, h2.2]
    cases intBit a.lower k <;> cases intBit b.lower k <;> rfl
  · unfold bit Bit4.xor
    rw [intBit_intOr, intBit_intAnd, intBit_intNot, intBit_intOr, intBit_intXor,
        intBit_intXor, intBit_intXor, intBit_intXor]
    cases intBit a.upper k <;> cases intBit a.lower k <;>
    cases intBit b.upper k <;> cases intBit b.lower k <;> rfl

theorem unfloat_mono {a b : FourVec} (h : a ≤ b) : unfloat a ≤ unfloat b :=
  fun k => by rw [bit_unfloat, bit_unfloat]; exact b4Unfloat_mono (h k)

theorem bitnot_mono {a b : FourVec} (h : a ≤ b) : bitnot a ≤ bitnot b :=
  fun k => by rw [bit_bitnot, bit_bitnot]; exact Bit4.not_mono (h k)

theorem bitand_mono {a1 a2 b1 b2 : FourVec} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    bitand a1 b1 ≤ bitand a2 b2 :=
  fun k => by rw [bit_bitand, bit_bitand]; exact Bit4.and_mono (ha k) (hb k)

theorem bitor_mono {a1 a2 b1 b2 : FourVec} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    bitor a1 b1 ≤ bitor a2 b2 :=
  fun k => by rw [bit_bitor, bit_bitor]; exact Bit4.or_mono (ha k) (hb k)

theorem bitxor_mono {a1 a2 b1 b2 : FourVec} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    bitxor a1 b1 ≤ bitxor a2 b2 :=
  fun k => by rw [bit_bitxor, bit_bitxor]; exact Bit4.xor_mono (ha k) (hb k)

private theorem unfloat_upper_zero_iff (v : FourVec) :
    (unfloat v).upper = 0 ↔ ∀ k, v.bit k = .zero := by
  rw [int_eq_zero_iff_all_false]
  constructor
  · intro h k
    have hk := h k
    simp only [unfloat, intBit_intOr, Bool.or_eq_false_iff] at hk
    unfold bit; rw [hk.1, hk.2]
  · intro h k
    have hk := h k
    simp only [unfloat, intBit_intOr, Bool.or_eq_false_iff]
    exact (bit_eq_iff v k .zero).mp hk

private theorem unfloat_lower_ne_zero_iff (v : FourVec) :
    (unfloat v).lower ≠ 0 ↔ ∃ k, v.bit k = .one := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hnone
    have hall : ∀ k, intBit (unfloat v).lower k = false := by
      intro k
      simp only [unfloat, intBit_intAnd]
      cases h1 : intBit v.upper k <;> cases h2 : intBit v.lower k
      · rfl
      · rfl
      · rfl
      · exfalso; apply hnone; exact ⟨k, by unfold bit; rw [h1, h2]⟩
    exact h ((int_eq_zero_iff_all_false _).mpr hall)
  · rintro ⟨k, hk⟩ hz
    have h0 := (int_eq_zero_iff_all_false _).mp hz k
    have h1 := (bit_eq_iff v k .one).mp hk
    simp [unfloat, intBit_intAnd, bit4Upper, bit4Lower, h1.1, h1.2] at h0

private theorem unfloat_lower_eq_neg_one_iff (v : FourVec) :
    (unfloat v).lower = -1 ↔ ∀ k, v.bit k = .one := by
  rw [int_eq_neg_one_iff_all_true]
  constructor
  · intro h k
    have hk := h k
    simp only [unfloat, intBit_intAnd, Bool.and_eq_true] at hk
    unfold bit; rw [hk.1, hk.2]
  · intro h k
    have hk := (bit_eq_iff v k .one).mp (h k)
    simp [unfloat, intBit_intAnd, bit4Upper, bit4Lower, hk.1, hk.2]

private theorem unfloat_upper_ne_neg_one_iff (v : FourVec) :
    (unfloat v).upper ≠ -1 ↔ ∃ k, v.bit k = .zero := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hnone
    have hall : ∀ k, intBit (unfloat v).upper k = true := by
      intro k
      simp only [unfloat, intBit_intOr]
      cases h1 : intBit v.upper k <;> cases h2 : intBit v.lower k
      · exfalso; apply hnone; exact ⟨k, by unfold bit; rw [h1, h2]⟩
      · rfl
      · rfl
      · rfl
    exact h ((int_eq_neg_one_iff_all_true _).mpr hall)
  · rintro ⟨k, hk⟩ hm1
    have h1 := (int_eq_neg_one_iff_all_true _).mp hm1 k
    have h0 := (bit_eq_iff v k .zero).mp hk
    simp [unfloat, intBit_intOr, bit4Upper, bit4Lower, h0.1, h0.2] at h1

theorem uor_mono {a b : FourVec} (h : a ≤ b) : uor a ≤ uor b := by
  unfold uor
  by_cases hu : (unfloat a).upper = 0
  · have ha0 : ∀ k, a.bit k = .zero := (unfloat_upper_zero_iff a).mp hu
    have hb0 : ∀ k, b.bit k = .zero := fun k => Bit4.eq_of_zero_le (ha0 k ▸ h k)
    have hbu : (unfloat b).upper = 0 := (unfloat_upper_zero_iff b).mpr hb0
    have hal : (unfloat a).lower = 0 := (int_eq_zero_iff_all_false _).mpr fun k => by
      have hk := (bit_eq_iff a k .zero).mp (ha0 k)
      simp [unfloat, intBit_intAnd, bit4Upper, hk.1]
    have hbl : (unfloat b).lower = 0 := (int_eq_zero_iff_all_false _).mpr fun k => by
      have hk := (bit_eq_iff b k .zero).mp (hb0 k)
      simp [unfloat, intBit_intAnd, bit4Upper, hk.1]
    simp [hu, hbu, hal, hbl, le_refl]
  · by_cases hl : (unfloat a).lower = 0
    · simp only [bne_iff_ne, ne_eq, hu, not_false_eq_true, ↓reduceIte, hl, not_true_eq_false]
      exact x_le _
    · rcases (unfloat_lower_ne_zero_iff a).mp hl with ⟨k, hk⟩
      have hbk : b.bit k = .one := Bit4.eq_of_one_le (hk ▸ h k)
      have hbl : (unfloat b).lower ≠ 0 := (unfloat_lower_ne_zero_iff b).mpr ⟨k, hbk⟩
      have hbu : (unfloat b).upper ≠ 0 := fun hz => by
        have h0 := (unfloat_upper_zero_iff b).mp hz k
        rw [hbk] at h0; cases h0
      simp [hu, hl, hbu, hbl, le_refl]

theorem uand_mono {a b : FourVec} (h : a ≤ b) : uand a ≤ uand b := by
  unfold uand
  by_cases hl : (unfloat a).lower = -1
  · have ha1 : ∀ k, a.bit k = .one := (unfloat_lower_eq_neg_one_iff a).mp hl
    have hb1 : ∀ k, b.bit k = .one := fun k => Bit4.eq_of_one_le (ha1 k ▸ h k)
    have hbl : (unfloat b).lower = -1 := (unfloat_lower_eq_neg_one_iff b).mpr hb1
    have hau : (unfloat a).upper = -1 := (int_eq_neg_one_iff_all_true _).mpr fun k => by
      have hk := (bit_eq_iff a k .one).mp (ha1 k)
      simp [unfloat, intBit_intOr, bit4Upper, hk.1]
    have hbu : (unfloat b).upper = -1 := (int_eq_neg_one_iff_all_true _).mpr fun k => by
      have hk := (bit_eq_iff b k .one).mp (hb1 k)
      simp [unfloat, intBit_intOr, bit4Upper, hk.1]
    simp [hl, hbl, hau, hbu, le_refl]
  · by_cases hu : (unfloat a).upper = -1
    · simp only [hu, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hl]
      exact x_le _
    · rcases (unfloat_upper_ne_neg_one_iff a).mp hu with ⟨k, hk⟩
      have hbk : b.bit k = .zero := Bit4.eq_of_zero_le (hk ▸ h k)
      have hbu : (unfloat b).upper ≠ -1 := (unfloat_upper_ne_neg_one_iff b).mpr ⟨k, hbk⟩
      have hbl : (unfloat b).lower ≠ -1 := fun hm1 => by
        have h1 := (unfloat_lower_eq_neg_one_iff b).mp hm1 k
        rw [hbk] at h1; cases h1
      simp [hu, hl, hbu, hbl, le_refl]

theorem eq4_mono {a1 a2 b1 b2 : FourVec} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    eq4 a1 b1 ≤ eq4 a2 b2 :=
  uand_mono (bitnot_mono (bitxor_mono (unfloat_mono ha) (unfloat_mono hb)))

theorem signx_mono {w1 w2 v1 v2 : FourVec} (hw : w1 ≤ w2) (hv : v1 ≤ v2) :
    signx w1 v1 ≤ signx w2 v2 := by
  unfold signx
  by_cases hc : w1.is2Vec && decide (w1.upper > 0)
  · simp only [hc, ↓reduceIte]
    have h2 : w1.is2Vec = true := (Bool.and_eq_true _ _).mp hc |>.1
    have hpos : w1.upper > 0 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc |>.2)
    have hweq : w2 = w1 := eq_of_is2Vec_le h2 hw
    rw [hweq]
    simp only [hc, ↓reduceIte]
    have hnpos : 0 < w1.upper.toNat := by omega
    intro k
    unfold bit
    rw [intBit_intLogext _ hnpos, intBit_intLogext _ hnpos,
        intBit_intLogext _ hnpos, intBit_intLogext _ hnpos]
    by_cases hk : k < w1.upper.toNat
    · simp only [hk, ↓reduceIte]; exact hv k
    · simp only [hk, ↓reduceIte]; exact hv (w1.upper.toNat - 1)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact x_le _

theorem concat_mono {w1 w2 a1 a2 b1 b2 : FourVec}
    (hw : w1 ≤ w2) (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    concat w1 a1 b1 ≤ concat w2 a2 b2 := by
  unfold concat
  by_cases hc : w1.is2Vec && decide (w1.upper ≥ 0)
  · have h2 : w1.is2Vec = true := (Bool.and_eq_true _ _).mp hc |>.1
    have hweq : w2 = w1 := eq_of_is2Vec_le h2 hw
    rw [hweq]
    simp only [hc, ↓reduceIte]
    split
    · exact hb
    · intro k
      unfold bit
      rw [intBit_intLogapp, intBit_intLogapp, intBit_intLogapp, intBit_intLogapp]
      by_cases hk : k < w1.upper.toNat
      · simp only [hk, ↓reduceIte]; exact ha k
      · simp only [hk, ↓reduceIte]; exact hb (k - w1.upper.toNat)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact x_le _

theorem rsh_mono {s1 s2 v1 v2 : FourVec} (hs : s1 ≤ s2) (hv : v1 ≤ v2) :
    rsh s1 v1 ≤ rsh s2 v2 := by
  unfold rsh
  by_cases h2 : s1.is2Vec = true
  · have hseq : s2 = s1 := eq_of_is2Vec_le h2 hs
    rw [hseq]
    simp only [h2, ↓reduceIte]
    split
    · intro k
      unfold bit
      rw [intBit_intRsh, intBit_intRsh, intBit_intRsh, intBit_intRsh]
      exact hv (s1.upper.toNat + k)
    · intro k
      unfold bit
      rw [intBit_intLsh, intBit_intLsh, intBit_intLsh, intBit_intLsh]
      by_cases hk : k < (-s1.upper).toNat
      · simp only [hk, ↓reduceIte]; exact Bit4.le_refl .zero
      · simp only [hk, ↓reduceIte]; exact hv (k - (-s1.upper).toNat)
  · simp only [h2]; exact x_le _

theorem plus_mono {a1 a2 b1 b2 : FourVec} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    plus a1 b1 ≤ plus a2 b2 := by
  unfold plus
  by_cases h2 : a1.is2Vec && b1.is2Vec
  · have ha2 : a1.is2Vec = true := (Bool.and_eq_true _ _).mp h2 |>.1
    have hb2 : b1.is2Vec = true := (Bool.and_eq_true _ _).mp h2 |>.2
    rw [eq_of_is2Vec_le ha2 ha, eq_of_is2Vec_le hb2 hb]
    exact le_refl _
  · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact x_le _

theorem times_mono {a1 a2 b1 b2 : FourVec} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    times a1 b1 ≤ times a2 b2 := by
  unfold times
  by_cases h2 : a1.is2Vec && b1.is2Vec
  · have ha2 : a1.is2Vec = true := (Bool.and_eq_true _ _).mp h2 |>.1
    have hb2 : b1.is2Vec = true := (Bool.and_eq_true _ _).mp h2 |>.2
    rw [eq_of_is2Vec_le ha2 ha, eq_of_is2Vec_le hb2 hb]
    exact le_refl _
  · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact x_le _

theorem xdet_mono {a b : FourVec} (h : a ≤ b) : xdet a ≤ xdet b := by
  unfold xdet
  by_cases h2 : a.is2Vec = true
  · rw [eq_of_is2Vec_le h2 h]; exact le_refl _
  · simp only [h2]; exact x_le _

private theorem qmark_x_bit (a b : FourVec) (k : Nat) :
    (FourVec.mk (intOr (intOr a.upper b.upper) (intOr a.lower b.lower))
                (intAnd (intAnd a.upper b.upper) (intAnd a.lower b.lower))).bit k =
    b4Mux .x (a.bit k) (b.bit k) := by
  unfold bit b4Mux b4Unfloat
  rw [intBit_intOr, intBit_intOr, intBit_intOr, intBit_intAnd, intBit_intAnd, intBit_intAnd]
  cases intBit a.upper k <;> cases intBit a.lower k <;>
  cases intBit b.upper k <;> cases intBit b.lower k <;> rfl

private theorem qstar_x_bit (a b : FourVec) (k : Nat) :
    (FourVec.mk (intOr (intOr a.upper b.upper) (intXor a.lower b.lower))
                (intAnd (intNot (intXor a.upper b.upper)) (intAnd a.lower b.lower))).bit k =
    b4MuxStar .x (a.bit k) (b.bit k) := by
  unfold bit b4MuxStar
  rw [intBit_intOr, intBit_intOr, intBit_intXor, intBit_intAnd, intBit_intNot, intBit_intXor, intBit_intAnd]
  cases intBit a.upper k <;> cases intBit a.lower k <;>
  cases intBit b.upper k <;> cases intBit b.lower k <;> rfl

theorem qmark_mono {t1 t2 a1 a2 b1 b2 : FourVec}
    (ht : t1 ≤ t2) (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    qmark t1 a1 b1 ≤ qmark t2 a2 b2 := by
  unfold qmark
  by_cases hu : (unfloat t1).upper = 0
  · have ht0 : ∀ k, t1.bit k = .zero := (unfloat_upper_zero_iff t1).mp hu
    have ht20 : ∀ k, t2.bit k = .zero := fun k => Bit4.eq_of_zero_le (ht0 k ▸ ht k)
    have hbu : (unfloat t2).upper = 0 := (unfloat_upper_zero_iff t2).mpr ht20
    simp [hu, hbu, hb]
  · by_cases hl : (unfloat t1).lower = 0
    · simp only [beq_iff_eq, hu, ↓reduceIte, bne_iff_ne, ne_eq, hl, not_true_eq_false]
      intro k
      rw [qmark_x_bit]
      by_cases hu2 : (unfloat t2).upper = 0
      · simp only [hu2, ↓reduceIte]
        exact b4Mux_mono (Bit4.x_le .zero) (ha k) (hb k)
      · by_cases hl2 : (unfloat t2).lower = 0
        · simp only [hu2, ↓reduceIte, hl2, not_true_eq_false, qmark_x_bit]
          exact b4Mux_mono (Bit4.le_refl .x) (ha k) (hb k)
        · simp only [hu2, ↓reduceIte, hl2, not_false_eq_true]
          exact b4Mux_mono (Bit4.x_le .one) (ha k) (hb k)
    · rcases (unfloat_lower_ne_zero_iff t1).mp hl with ⟨k, hk⟩
      have ht2k : t2.bit k = .one := Bit4.eq_of_one_le (hk ▸ ht k)
      have hl2 : (unfloat t2).lower ≠ 0 := (unfloat_lower_ne_zero_iff t2).mpr ⟨k, ht2k⟩
      have hu2 : (unfloat t2).upper ≠ 0 := fun hz => by
        have h0 := (unfloat_upper_zero_iff t2).mp hz k; rw [ht2k] at h0; cases h0
      simp [hu, hl, hu2, hl2, ha]

theorem qstar_mono {t1 t2 a1 a2 b1 b2 : FourVec}
    (ht : t1 ≤ t2) (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    qstar t1 a1 b1 ≤ qstar t2 a2 b2 := by
  unfold qstar
  by_cases hu : (unfloat t1).upper = 0
  · have ht0 : ∀ k, t1.bit k = .zero := (unfloat_upper_zero_iff t1).mp hu
    have ht20 : ∀ k, t2.bit k = .zero := fun k => Bit4.eq_of_zero_le (ht0 k ▸ ht k)
    have hbu : (unfloat t2).upper = 0 := (unfloat_upper_zero_iff t2).mpr ht20
    simp [hu, hbu, hb]
  · by_cases hl : (unfloat t1).lower = 0
    · simp only [beq_iff_eq, hu, ↓reduceIte, bne_iff_ne, ne_eq, hl, not_true_eq_false]
      intro k
      rw [qstar_x_bit]
      by_cases hu2 : (unfloat t2).upper = 0
      · simp only [hu2, ↓reduceIte]
        exact b4MuxStar_mono (Bit4.x_le .zero) (ha k) (hb k)
      · by_cases hl2 : (unfloat t2).lower = 0
        · simp only [hu2, ↓reduceIte, hl2, not_true_eq_false, qstar_x_bit]
          exact b4MuxStar_mono (Bit4.le_refl .x) (ha k) (hb k)
        · simp only [hu2, ↓reduceIte, hl2, not_false_eq_true]
          exact b4MuxStar_mono (Bit4.x_le .one) (ha k) (hb k)
    · rcases (unfloat_lower_ne_zero_iff t1).mp hl with ⟨k, hk⟩
      have ht2k : t2.bit k = .one := Bit4.eq_of_one_le (hk ▸ ht k)
      have hl2 : (unfloat t2).lower ≠ 0 := (unfloat_lower_ne_zero_iff t2).mpr ⟨k, ht2k⟩
      have hu2 : (unfloat t2).upper ≠ 0 := fun hz => by
        have h0 := (unfloat_upper_zero_iff t2).mp hz k; rw [ht2k] at h0; cases h0
      simp [hu, hl, hu2, hl2, ha]

theorem bit_bitsel_valid (idx v : FourVec) (h2 : idx.is2Vec = true) (hnn : idx.upper ≥ 0) (k : Nat) :
    (bitsel idx v).bit k = if k == 0 then v.bit idx.upper.toNat else .zero := by
  have hc : (idx.is2Vec && decide (idx.upper ≥ 0)) = true := by simp [h2, hnn]
  unfold bitsel
  simp only [hc, ↓reduceIte]
  cases k with
  | zero =>
    unfold bit
    cases intBit v.upper idx.upper.toNat <;> cases intBit v.lower idx.upper.toNat <;> decide
  | succ m =>
    have h1 : intBit 1 (m + 1) = false := by
      change (1 : Nat).testBit (m + 1) = false
      exact Nat.testBit_lt_two_pow (by
        have : 2 ≤ 2 ^ (m + 1) := by
          have := Nat.pow_le_pow_right (by omega : 2 > 0) (by omega : 1 ≤ m + 1)
          simpa using this
        omega)
    unfold bit
    cases intBit v.upper idx.upper.toNat <;> cases intBit v.lower idx.upper.toNat <;>
      simp [intBit_zero, h1]

theorem bitsel_mono {i1 i2 v1 v2 : FourVec} (hi : i1 ≤ i2) (hv : v1 ≤ v2) :
    bitsel i1 v1 ≤ bitsel i2 v2 := by
  by_cases hc : i1.is2Vec && decide (i1.upper ≥ 0)
  · have h2 : i1.is2Vec = true := (Bool.and_eq_true _ _).mp hc |>.1
    have hnn : i1.upper ≥ 0 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc |>.2)
    have hieq : i2 = i1 := eq_of_is2Vec_le h2 hi
    rw [hieq]
    intro k
    rw [bit_bitsel_valid i1 v1 h2 hnn k, bit_bitsel_valid i1 v2 h2 hnn k]
    cases k with
    | zero => exact hv _
    | succ _ => exact Bit4.le_refl .zero
  · intro k
    have h1 : bitsel i1 v1 = FourVec.oneX := by unfold bitsel; simp [hc]
    rw [h1, bit_oneX]
    cases k with
    | zero => exact Bit4.x_le _
    | succ m =>
      by_cases hc2 : i2.is2Vec && decide (i2.upper ≥ 0)
      · have h2 : i2.is2Vec = true := (Bool.and_eq_true _ _).mp hc2 |>.1
        have hnn : i2.upper ≥ 0 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc2 |>.2)
        rw [bit_bitsel_valid i2 v2 h2 hnn (m + 1)]
        exact Bit4.le_refl .zero
      · have h2 : bitsel i2 v2 = FourVec.oneX := by unfold bitsel; simp [hc2]
        rw [h2, bit_oneX]; exact Bit4.le_refl .zero

theorem zerox_mono {w1 w2 v1 v2 : FourVec} (hw : w1 ≤ w2) (hv : v1 ≤ v2) :
    zerox w1 v1 ≤ zerox w2 v2 := by
  unfold zerox
  by_cases hc : w1.is2Vec && decide (w1.upper ≥ 0)
  · have h2 : w1.is2Vec = true := (Bool.and_eq_true _ _).mp hc |>.1
    have hweq : w2 = w1 := eq_of_is2Vec_le h2 hw
    rw [hweq]
    simp only [hc, ↓reduceIte]
    intro k
    unfold bit
    change (match (intLoghead w1.upper.toNat v1.upper).testBit k, (intLoghead w1.upper.toNat v1.lower).testBit k with
            | false, false => Bit4.zero | true, true => Bit4.one | true, false => Bit4.x | false, true => Bit4.z) ≤
           (match (intLoghead w1.upper.toNat v2.upper).testBit k, (intLoghead w1.upper.toNat v2.lower).testBit k with
            | false, false => Bit4.zero | true, true => Bit4.one | true, false => Bit4.x | false, true => Bit4.z)
    rw [nat_testBit_intLoghead, nat_testBit_intLoghead, nat_testBit_intLoghead, nat_testBit_intLoghead]
    by_cases hk : k < w1.upper.toNat
    · simp only [hk, ↓reduceIte]; exact hv k
    · simp only [hk, ↓reduceIte]; exact Bit4.le_refl .zero
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact x_le _

theorem partsel_mono {l1 l2 w1 w2 v1 v2 : FourVec}
    (hl : l1 ≤ l2) (hw : w1 ≤ w2) (hv : v1 ≤ v2) :
    partsel l1 w1 v1 ≤ partsel l2 w2 v2 := by
  unfold partsel
  by_cases hc : l1.is2Vec && w1.is2Vec && decide (w1.upper ≥ 0)
  · have h12 : l1.is2Vec = true := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc).1 |>.1
    have hw2 : w1.is2Vec = true := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc).1 |>.2
    rw [eq_of_is2Vec_le h12 hl, eq_of_is2Vec_le hw2 hw]
    simp only [hc, ↓reduceIte]
    split
    · exact zerox_mono (le_refl _) (rsh_mono (le_refl _) hv)
    · exact zerox_mono (le_refl _) (concat_mono (le_refl _) (le_refl _) hv)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact x_le _

theorem partinst_mono {l1 l2 w1 w2 i1 i2 v1 v2 : FourVec}
    (hl : l1 ≤ l2) (hw : w1 ≤ w2) (hi : i1 ≤ i2) (hv : v1 ≤ v2) :
    partinst l1 w1 i1 v1 ≤ partinst l2 w2 i2 v2 := by
  unfold partinst
  by_cases hc : l1.is2Vec && w1.is2Vec && decide (w1.upper ≥ 0)
  · have h12 : l1.is2Vec = true := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc).1 |>.1
    have hw2 : w1.is2Vec = true := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc).1 |>.2
    rw [eq_of_is2Vec_le h12 hl, eq_of_is2Vec_le hw2 hw]
    simp only [hc, ↓reduceIte]
    split
    · exact concat_mono (le_refl _) hi (concat_mono (le_refl _) hv (rsh_mono (le_refl _) hi))
    · split
      · exact hi
      · exact concat_mono (le_refl _) (rsh_mono (le_refl _) hv) (rsh_mono (le_refl _) hi)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact x_le _

end FourVec

/-! ## 3. Exact SVEX DAG Representation & Monotonicity (`native-machine.lisp`) -/

inductive SvexOp where
  | unfloat | bitnot | bitand | bitor | bitxor | uor | eq4
  | signx | concat | rsh | plus | times | xdet
  | qmark | qstar | bitsel | partsel | partinst
  deriving DecidableEq, Repr, BEq, Inhabited

inductive SvexNode where
  | quote (v : FourVec)
  | var   (name : String)
  | call  (op : SvexOp) (args : Array Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Exact representation of ACL2 `*s14-native-service-machine*` (`(seq pre post params)`),
    hash-consed as a topological DAG of `SvexNode`s. -/
structure SvexMachine where
  nodes  : Array SvexNode
  seq    : Array (String × Nat)
  pre    : Array (String × Nat)
  post   : Array (String × Nat)
  params : Array (String × FourVec)
  deriving Repr, Inhabited

abbrev SvexEnv := String → FourVec

def SvexEnvLe (e1 e2 : SvexEnv) : Prop := ∀ k, e1 k ≤ e2 k

theorem SvexEnvLe_refl (e : SvexEnv) : SvexEnvLe e e := fun _ => FourVec.le_refl _

theorem SvexEnvLe_trans {a b c : SvexEnv} (h1 : SvexEnvLe a b) (h2 : SvexEnvLe b c) :
    SvexEnvLe a c := fun k => FourVec.le_trans (h1 k) (h2 k)

/-- Evaluate one SVEX operator on its argument list (matching ACL2 `svex-apply` + `4veclist-nth-safe`). -/
@[inline] def evalSvexOp (op : SvexOp) (a0 a1 a2 a3 : FourVec) : FourVec :=
  match op with
  | .unfloat  => FourVec.unfloat a0
  | .bitnot   => FourVec.bitnot a0
  | .bitand   => FourVec.bitand a0 a1
  | .bitor    => FourVec.bitor a0 a1
  | .bitxor   => FourVec.bitxor a0 a1
  | .uor      => FourVec.uor a0
  | .eq4      => FourVec.eq4 a0 a1
  | .signx    => FourVec.signx a0 a1
  | .concat   => FourVec.concat a0 a1 a2
  | .rsh      => FourVec.rsh a0 a1
  | .plus     => FourVec.plus a0 a1
  | .times    => FourVec.times a0 a1
  | .xdet     => FourVec.xdet a0
  | .qmark    => FourVec.qmark a0 a1 a2
  | .qstar    => FourVec.qstar a0 a1 a2
  | .bitsel   => FourVec.bitsel a0 a1
  | .partsel  => FourVec.partsel a0 a1 a2
  | .partinst => FourVec.partinst a0 a1 a2 a3

theorem evalSvexOp_mono (op : SvexOp)
    {a0 b0 a1 b1 a2 b2 a3 b3 : FourVec}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) :
    evalSvexOp op a0 a1 a2 a3 ≤ evalSvexOp op b0 b1 b2 b3 := by
  cases op with
  | unfloat  => exact FourVec.unfloat_mono h0
  | bitnot   => exact FourVec.bitnot_mono h0
  | bitand   => exact FourVec.bitand_mono h0 h1
  | bitor    => exact FourVec.bitor_mono h0 h1
  | bitxor   => exact FourVec.bitxor_mono h0 h1
  | uor      => exact FourVec.uor_mono h0
  | eq4      => exact FourVec.eq4_mono h0 h1
  | signx    => exact FourVec.signx_mono h0 h1
  | concat   => exact FourVec.concat_mono h0 h1 h2
  | rsh      => exact FourVec.rsh_mono h0 h1
  | plus     => exact FourVec.plus_mono h0 h1
  | times    => exact FourVec.times_mono h0 h1
  | xdet     => exact FourVec.xdet_mono h0
  | qmark    => exact FourVec.qmark_mono h0 h1 h2
  | qstar    => exact FourVec.qstar_mono h0 h1 h2
  | bitsel   => exact FourVec.bitsel_mono h0 h1
  | partsel  => exact FourVec.partsel_mono h0 h1 h2
  | partinst => exact FourVec.partinst_mono h0 h1 h2 h3

/-- Evaluate a single `SvexNode` given already-computed child values `vals` and variable `env`. -/
@[inline] def evalSvexNode (env : SvexEnv) (vals : Array FourVec) (node : SvexNode) : FourVec :=
  match node with
  | .quote v => v
  | .var name => env name
  | .call op args =>
    let arg (j : Nat) : FourVec :=
      match args[j]? with
      | some nid => vals.getD nid FourVec.x
      | none     => FourVec.x
    evalSvexOp op (arg 0) (arg 1) (arg 2) (arg 3)

/-- Evaluate an entire topological SVEX DAG in a single forward pass. -/
def evalDagAux (nodes : Array SvexNode) (env : SvexEnv) (i : Nat) (acc : Array FourVec) :
    Array FourVec :=
  if h : i < nodes.size then
    let v := evalSvexNode env acc nodes[i]
    evalDagAux nodes env (i + 1) (acc.push v)
  else acc
termination_by nodes.size - i

def evalDag (nodes : Array SvexNode) (env : SvexEnv) : Array FourVec :=
  evalDagAux nodes env 0 (Array.mkEmpty nodes.size)

def arrayFourVecLe (a b : Array FourVec) : Prop :=
  a.size = b.size ∧ ∀ (i : Nat) (ha : i < a.size) (hb : i < b.size), a[i] ≤ b[i]

theorem arrayFourVecLe_getD {a b : Array FourVec} (h : arrayFourVecLe a b) (i : Nat) :
    a.getD i FourVec.x ≤ b.getD i FourVec.x := by
  rcases h with ⟨hsz, hget⟩
  simp only [Array.getD]
  split
  · rename_i hi
    have hi2 : i < b.size := by omega
    simp only [hi2, ↓reduceDIte]
    exact hget i hi hi2
  · exact FourVec.x_le _

theorem arrayFourVecLe_push {a b : Array FourVec} (h : arrayFourVecLe a b)
    {x y : FourVec} (hxy : x ≤ y) :
    arrayFourVecLe (a.push x) (b.push y) := by
  rcases h with ⟨hsz, hget⟩
  refine ⟨by simp [hsz], fun i hi1 hi2 => ?_⟩
  simp only [Array.size_push] at hi1 hi2
  by_cases hlt : i < a.size
  · have hlt2 : i < b.size := by omega
    rw [Array.getElem_push_lt hlt, Array.getElem_push_lt hlt2]
    exact hget i hlt hlt2
  · have heq1 : i = a.size := by omega
    have heq2 : i = b.size := by omega
    simp only [heq1, Array.getElem_push_eq]
    have hget2 : (b.push y)[a.size]'(by omega) = y := by
      simp [hsz]
    rw [hget2]
    exact hxy

theorem evalSvexNode_mono {e1 e2 : SvexEnv} (he : SvexEnvLe e1 e2)
    {v1 v2 : Array FourVec} (hv : arrayFourVecLe v1 v2) (node : SvexNode) :
    evalSvexNode e1 v1 node ≤ evalSvexNode e2 v2 node := by
  cases node with
  | quote v => exact FourVec.le_refl v
  | var name => exact he name
  | call op args =>
    unfold evalSvexNode
    have harg : ∀ (j : Nat),
        (match args[j]? with | some nid => v1.getD nid FourVec.x | none => FourVec.x) ≤
        (match args[j]? with | some nid => v2.getD nid FourVec.x | none => FourVec.x) := by
      intro j; cases args[j]? with
      | none => exact FourVec.le_refl _
      | some nid => exact arrayFourVecLe_getD hv nid
    exact evalSvexOp_mono op (harg 0) (harg 1) (harg 2) (harg 3)

private theorem evalDagAux_mono (nodes : Array SvexNode) {e1 e2 : SvexEnv} (he : SvexEnvLe e1 e2) :
    ∀ (rem i : Nat) (a1 a2 : Array FourVec),
      i + rem = nodes.size → arrayFourVecLe a1 a2 →
      arrayFourVecLe (evalDagAux nodes e1 i a1) (evalDagAux nodes e2 i a2) := by
  intro rem
  induction rem with
  | zero =>
    intro i a1 a2 hsum ha
    unfold evalDagAux
    have hge : ¬ (i < nodes.size) := by omega
    simp [hge, ha]
  | succ rem ih =>
    intro i a1 a2 hsum ha
    unfold evalDagAux
    have hilt : i < nodes.size := by omega
    simp only [hilt, ↓reduceDIte]
    exact ih (i + 1) _ _ (by omega)
      (arrayFourVecLe_push ha (evalSvexNode_mono he ha nodes[i]))

theorem evalDag_mono (nodes : Array SvexNode) {e1 e2 : SvexEnv} (he : SvexEnvLe e1 e2) :
    arrayFourVecLe (evalDag nodes e1) (evalDag nodes e2) :=
  evalDagAux_mono nodes he nodes.size 0 _ _ (Nat.zero_add _) ⟨rfl, fun _ ha _ => by cases ha⟩

/-! ### Exact `s14-native-cold`, `s14-native-half-clock`, and `s14-native-observed-rise` -/

def svexCoreClkKey : String := "\"core_clk\""
def svexRstKey     : String := "\"service_rst_n\""
def svexRxKey      : String := "\"uart_rx_d\""

/-- Lookup first matching key in an association array (matching ACL2 `assoc-equal`/`hons-get`). -/
def lookupAlistAux {α : Type} (arr : Array (String × α)) (k : String) (i : Nat) : Option α :=
  if h : i < arr.size then
    if arr[i].1 == k then some arr[i].2
    else lookupAlistAux arr k (i + 1)
  else none
termination_by arr.size - i

def lookupAlist {α : Type} (arr : Array (String × α)) (k : String) : Option α :=
  lookupAlistAux arr k 0

/-- Evaluate an alist `(String × Nat)` of DAG node indices against `vals`, returning a `SvexEnv`. -/
def evalAlistToEnv (entries : Array (String × Nat)) (vals : Array FourVec) : SvexEnv :=
  fun k =>
    match lookupAlist entries k with
    | some nid => vals.getD nid FourVec.x
    | none     => FourVec.x

theorem evalAlistToEnv_mono (entries : Array (String × Nat)) {v1 v2 : Array FourVec}
    (hv : arrayFourVecLe v1 v2) :
    SvexEnvLe (evalAlistToEnv entries v1) (evalAlistToEnv entries v2) := by
  intro k
  unfold evalAlistToEnv
  cases lookupAlist entries k with
  | none => exact FourVec.le_refl _
  | some nid => exact arrayFourVecLe_getD hv nid

/-- Exact Lean 4 counterpart of ACL2 `s14-native-cold` (`native-machine.lisp` lines 85-90):
    assigns `FourVec.ofInt (powerup k)` to every `seq` key `k`, and `FourVec.x` to all other keys. -/
def s14NativeCold (m : SvexMachine) (powerup : String → Int) : SvexEnv :=
  fun k =>
    match lookupAlist m.seq k with
    | some _ => FourVec.ofInt (powerup k)
    | none   => FourVec.x

/-- Exact Lean 4 counterpart of the `env` constructed in `s14-native-half-clock`
    (`native-machine.lisp` lines 91-93):
    `(list* ("core_clk" . clk) ("service_rst_n" . rst) ("uart_rx_d" . rx) (append params prior))`. -/
def halfClockEnv (m : SvexMachine) (prior : SvexEnv) (clk rst rx : Bool) : SvexEnv :=
  fun k =>
    if k == svexCoreClkKey then FourVec.ofBool clk
    else if k == svexRstKey then FourVec.ofBool rst
    else if k == svexRxKey then FourVec.ofBool rx
    else match lookupAlist m.params k with
      | some v => v
      | none   => prior k

theorem halfClockEnv_mono (m : SvexMachine) {p1 p2 : SvexEnv} (hp : SvexEnvLe p1 p2)
    (clk rst rx : Bool) :
    SvexEnvLe (halfClockEnv m p1 clk rst rx) (halfClockEnv m p2 clk rst rx) := by
  intro k
  unfold halfClockEnv
  split
  · exact FourVec.le_refl _
  · split
    · exact FourVec.le_refl _
    · split
      · exact FourVec.le_refl _
      · cases lookupAlist m.params k with
        | some _ => exact FourVec.le_refl _
        | none   => exact hp k

/-- Exact Lean 4 counterpart of ACL2 `s14-native-half-clock` (`native-machine.lisp` lines 91-97). -/
def s14NativeHalfClock (m : SvexMachine) (prior : SvexEnv) (clk rst rx afterp : Bool) :
    SvexEnv × SvexEnv :=
  let vals := evalDag m.nodes (halfClockEnv m prior clk rst rx)
  let nextSeq := evalAlistToEnv m.seq vals
  let contacts := evalAlistToEnv (if afterp then m.post else m.pre) vals
  (nextSeq, contacts)

theorem s14NativeHalfClock_mono (m : SvexMachine) {p1 p2 : SvexEnv} (hp : SvexEnvLe p1 p2)
    (clk rst rx afterp : Bool) :
    let r1 := s14NativeHalfClock m p1 clk rst rx afterp
    let r2 := s14NativeHalfClock m p2 clk rst rx afterp
    SvexEnvLe r1.1 r2.1 ∧ SvexEnvLe r1.2 r2.2 := by
  have hv := evalDag_mono m.nodes (halfClockEnv_mono m hp clk rst rx)
  exact ⟨evalAlistToEnv_mono m.seq hv, evalAlistToEnv_mono _ hv⟩

/-- Exact Lean 4 counterpart of ACL2 `s14-native-observed-rise` (`native-machine.lisp` lines 98-101).
    Returns `(high, pre, post)`. -/
def s14NativeObservedRise (m : SvexMachine) (prior : SvexEnv) (rst rx : Bool) :
    SvexEnv × SvexEnv × SvexEnv :=
  let (low, pre) := s14NativeHalfClock m prior false rst rx false
  let (high, post) := s14NativeHalfClock m low true rst rx true
  (high, pre, post)

theorem s14NativeObservedRise_mono (m : SvexMachine) {p1 p2 : SvexEnv} (hp : SvexEnvLe p1 p2)
    (rst rx : Bool) :
    let r1 := s14NativeObservedRise m p1 rst rx
    let r2 := s14NativeObservedRise m p2 rst rx
    SvexEnvLe r1.1 r2.1 ∧ SvexEnvLe r1.2.1 r2.2.1 ∧ SvexEnvLe r1.2.2 r2.2.2 := by
  have h1 := s14NativeHalfClock_mono m hp false rst rx false
  have h2 := s14NativeHalfClock_mono m h1.1 true rst rx true
  exact ⟨h2.1, h1.2, h2.2⟩

/-! ## 4. Exact ACL2 String-Keyed Physical Board Observer (`observeSvexBoardEdge`, `s14PhysicalHistory`) -/

/-- Exact Lean 4 counterpart of `s14-probe-bit` (`observer-lanes.lisp` lines 5-12) over `SvexEnv`. -/
def evalSvexProbeBit (snap : SvexEnv) : SvexProbeBit → Bit4
  | .const v      => Bit4.ofBool v
  | .contact name => (snap name).bit 0
  | .and a b      => Bit4.and (evalSvexProbeBit snap a) (evalSvexProbeBit snap b)

theorem evalSvexProbeBit_mono {s1 s2 : SvexEnv} (hs : SvexEnvLe s1 s2) (p : SvexProbeBit) :
    evalSvexProbeBit s1 p ≤ evalSvexProbeBit s2 p := by
  induction p with
  | const _ => exact Bit4.le_refl _
  | contact name => exact hs name 0
  | and a b iha ihb => exact Bit4.and_mono iha ihb

def evalSvexProbeWord (snap : SvexEnv) (bits : Array SvexProbeBit) : Option Nat :=
  Bit4.bitsToOptionNat (bits.map (evalSvexProbeBit snap))

def findSvexContact (tbl : Array (String × Array SvexProbeBit)) (name : String) :
    Option (Array SvexProbeBit) :=
  (tbl.find? fun p => p.1 == name).map Prod.snd

def svexControlSample (name : String) (snap : SvexEnv) : Option Nat :=
  match findSvexContact svexControlContacts name with
  | some bits => evalSvexProbeWord snap bits
  | none      => none

def svexIssuedConnectedWord (name : String) (snap : SvexEnv) : Option Nat :=
  match findSvexContact svexPhysicalIssuePins name with
  | some bits => evalSvexProbeWord snap bits
  | none      => none

def svexIssuedPinWord (name : String) (snap : SvexEnv) : Option Nat :=
  svexIssuedConnectedWord ("formal/" ++ name) snap

def svexCombineContact (name : String) (snap : SvexEnv) : Option Nat :=
  match findSvexContact svexMultiplyPolarityContacts name with
  | some bits => evalSvexProbeWord snap bits
  | none      => none

def svexObservedUartTx (post : SvexEnv) : Option Bool :=
  match svexControlSample ":uart" post with
  | some 0 => some false
  | some 1 => some true
  | _      => none

def svexLaneAddress (lane : SvexLaneContact) (writep : Bool) (pre : SvexEnv) : Option Addr :=
  let raw := evalSvexProbeWord pre (if writep then lane.wa else lane.ra)
  probeAddress lane.bank (raw.map (· + lane.offset))

def svexLaneWord (lane : SvexLaneContact) (writep : Bool) (snap : SvexEnv) : Option Int :=
  let bits := if writep then lane.wd else lane.rd
  match evalSvexProbeWord snap bits with
  | none   => none
  | some w => some (if lane.signed then logextInt bits.size w else Int.ofNat w)

def svexActivePhysicalRowsAux (writep : Bool) (pre post : SvexEnv) :
    Nat → List SvexLaneContact → List ActiveRow
  | _, [] => []
  | idx, lane :: rest =>
    let tail := svexActivePhysicalRowsAux writep pre post (idx + 1) rest
    match evalSvexProbeBit pre (if writep then lane.we else lane.re) with
    | .zero => tail
    | .one =>
      { bank := lane.bank
        laneIdx := idx
        addr := svexLaneAddress lane writep pre
        val := svexLaneWord lane writep (if writep then pre else post) } :: tail
    | _ =>
      { bank := lane.bank, laneIdx := idx, addr := none, val := none, unobsEn := true } :: tail

def svexActivePhysicalRows (writep : Bool) (pre post : SvexEnv) : List ActiveRow :=
  svexActivePhysicalRowsAux writep pre post 0 svexObserverLanes.toList

def svexSampledStrobe (cls : IssueClass) (name : String) (pre : SvexEnv) : List IssueClass :=
  match svexControlSample name pre with
  | some 1 => [cls]
  | some 0 => []
  | _      => [.unobserved name]

def svexSlowLaunchStrobe (cls : IssueClass) (name : String) (pre post : SvexEnv) : List IssueClass :=
  match svexControlSample name pre, svexControlSample name post with
  | _, some 0 => []
  | some 1, _ => []
  | some 0, some 1 => [cls]
  | _, _ => [.unobserved name]

def svexObservedIssueClasses (pre post : SvexEnv) : List IssueClass :=
  svexSampledStrobe .fast ":fast" pre ++
  svexSampledStrobe .general ":general" pre ++
  svexSampledStrobe .trained ":trained" pre ++
  svexSlowLaunchStrobe .divider ":divider" pre post ++
  svexSlowLaunchStrobe .root ":root" pre post

def svexCheckTerminalAliases (fields : List (String × Bool)) (pre post : SvexEnv) : Bool :=
  fields.all fun (name, isPost) =>
    let snap := if isPost then post else pre
    match svexIssuedConnectedWord name snap, svexIssuedPinWord name snap with
    | some w, some f => w == f
    | _, _ => false

def svexSlowPinFieldGood (base : String) (width expected : Nat) (pre post : SvexEnv) : Bool :=
  let aliases := svexCheckTerminalAliases
    [ (base ++ "/D", false), (base ++ "/Q", true), (base ++ "/CE", false), (base ++ "/CLEAR", false) ] pre post
  let dOk := svexIssuedPinWord (base ++ "/D") pre == some expected
  let qOk := svexIssuedPinWord (base ++ "/Q") post == some expected
  let ceOk := svexIssuedPinWord (base ++ "/CE") pre == some ((1 <<< width) - 1)
  let clrOk := svexIssuedPinWord (base ++ "/CLEAR") pre == some 0
  aliases && dOk && qOk && ceOk && clrOk

def svexCombineSelectionGood (op : Op) (pre : SvexEnv) : Bool :=
  let isSub := op == .msub
  let s : Nat := if isSub then 0 else 1
  let c : Nat := if isSub then 1 else 0
  let allOnes64 : Nat := (1 <<< 64) - 1
  svexCombineContact "select" pre == some (if s == 1 then allOnes64 else 0) &&
  svexCombineContact "carry" pre == some c &&
  svexCombineContact "select-net" pre == some s &&
  svexCombineContact "carry-net" pre == some c

def svexAuthenticateIssuePayload (cls : IssueClass) (op : Op)
    (args : List (Option Addr × Int)) (pre post : SvexEnv) : Bool :=
  let a := (args.getD 0 (none, 0)).2
  let b := (args.getD 1 (none, 0)).2
  let c := (args.getD 2 (none, 0)).2
  let d := (args.getD 3 (none, 0)).2
  let arg0Pin := svexIssuedPinWord "native-arg0" pre
  let arg1Pin := svexIssuedPinWord "native-arg1" pre
  let abOk :=
    arg0Pin == some (logheadNat 64 a) &&
    (opArity op < 2 || arg1Pin == some (logheadNat 64 b)) &&
    svexCheckTerminalAliases [("native-arg0", false), ("native-arg1", false)] pre post &&
    arg0Pin == svexIssuedPinWord "sub-native-arg0" pre &&
    arg1Pin == svexIssuedPinWord "sub-native-arg1" pre
  if !abOk then false
  else match cls with
  | .fast =>
    let expected := fastExpectedWord op a b c d
    let simpleOk :=
      svexCheckTerminalAliases fastTerminalFields pre post &&
      svexIssuedPinWord "simple-D" pre == some expected &&
      svexIssuedPinWord "simple-Q" post == some expected
    let extraOk := match op with
      | .embed =>
        match svexIssuedPinWord "simple-D" pre with
        | some w => logextInt 64 w == c
        | none => false
      | .lut =>
        svexIssuedPinWord "simple-D" pre == some b.toNat
      | _ => true
    simpleOk && extraOk
  | .general =>
    let isMul := op == .mul
    let start : Nat := if isMul then 0 else logheadNat 64 a
    let genA := if isMul then a else b
    let genB := if isMul then b else c
    svexCombineSelectionGood op pre &&
    svexCheckTerminalAliases (multTerminalFields ++ generalTerminalFields) pre post &&
    svexIssuedPinWord "acc-enable" pre == some 1 &&
    svexIssuedPinWord "acc-reset" pre == some (if isMul then 1 else 0) &&
    (isMul || svexIssuedPinWord "acc-D" pre == some start) &&
    svexIssuedPinWord "acc-Q" post == some start &&
    svexIssuedPinWord "mult_89052_0_s/A" pre == some (logheadNat 26 genA) &&
    svexIssuedPinWord "mult_89053_0_s/A" pre == some (logheadNat 27 (logextInt 21 (logheadNat 21 (logtailInt 26 genA)))) &&
    svexIssuedPinWord "mult_89052_0_s/B" pre == some (logheadNat 36 (logextInt 33 (logheadNat 33 genB))) &&
    svexIssuedPinWord "mult_89053_0_s/B" pre == some (logheadNat 36 (logextInt 33 (logheadNat 33 genB))) &&
    (if isMul then
      logextInt 47 (logheadNat 26 genA + (1 <<< 26) * logheadNat 21 (logtailInt 26 genA)) == genA &&
      logextInt 33 (logheadNat 33 genB) == genB
     else
      logextInt 64 start == a &&
      logextInt 47 (logheadNat 26 genA + (1 <<< 26) * logheadNat 21 (logtailInt 26 genA)) == genA &&
      logextInt 33 (logheadNat 33 genB) == genB)
  | .trained =>
    let start := logheadNat 64 a
    op == .mac &&
    svexCombineSelectionGood op pre &&
    svexCheckTerminalAliases (multTerminalFields ++ trainedTerminalFields) pre post &&
    svexIssuedPinWord "acc-enable" pre == some 1 &&
    svexIssuedPinWord "acc-reset" pre == some 0 &&
    svexIssuedPinWord "acc-D" pre == some start &&
    svexIssuedPinWord "acc-Q" post == some start &&
    svexIssuedPinWord "w10/u_direct_signed/w10_product_0_s/A" pre == some (logheadNat 27 (logextInt 10 (logheadNat 10 b))) &&
    svexIssuedPinWord "w10/u_direct_signed/w10_product_0_s/B" pre == some (logheadNat 18 (logextInt 16 (logheadNat 16 c))) &&
    logextInt 64 start == a &&
    logextInt 27 (logheadNat 27 (logextInt 10 (logheadNat 10 b))) == b &&
    logextInt 18 (logheadNat 18 (logextInt 16 (logheadNat 16 c))) == c
  | .root =>
    svexSlowPinFieldGood "root/radicand_shift_q" 46 (logheadNat 45 a) pre post &&
    Int.ofNat (logheadNat 45 a) == a
  | .divider =>
    let absA := a.natAbs
    let negBit : Nat := if a < 0 then 1 else 0
    let dbzBit : Nat := if logheadNat 64 b == 0 then 1 else 0
    svexSlowPinFieldGood "divider/dividend_shift_q" 64 (logheadNat 64 (Int.ofNat absA)) pre post &&
    svexSlowPinFieldGood "divider/divisor_q" 64 (logheadNat 64 b) pre post &&
    svexSlowPinFieldGood "divider/negative_q" 1 negBit pre post &&
    svexSlowPinFieldGood "divider/divide_by_zero_q" 1 dbzBit pre post &&
    (if negBit == 1 then -Int.ofNat (logheadNat 64 (Int.ofNat absA)) else Int.ofNat (logheadNat 64 (Int.ofNat absA))) == a &&
    Int.ofNat (logheadNat 64 b) == b
  | .unobserved _ => false

def svexRecoverDestOfMask (mask : Nat) (pre : SvexEnv) : Option Addr :=
  match selectedDestLanes mask with
  | [laneIdx] =>
    match svexObserverLanes[laneIdx]? with
    | some lane => svexLaneAddress lane true pre
    | none      => none
  | _ => none

def svexRecoverPhysicalDestination (pc ell i j k pos : Nat) (op : Op) (pre : SvexEnv) : Option Addr :=
  let finalAge := if op == .div || op == .isqrt then 127 else 7
  svexRecoverDestOfMask (hwFittedDestinationMask pc finalAge ell i j k pos) pre

def svexObservedIssueArgs (roles : List ObserverRole) (fetched : List FetchedEntry)
    (iVal : Option Nat) (pre : SvexEnv) : Option (List (Option Addr × Int)) :=
  roles.mapM fun role =>
    match role with
    | .imm v => some (none, v)
    | .idxI  => iVal.map fun i => (none, Int.ofNat i)
    | .bank b =>
      match fetched.find? (fun f => f.bank == b) with
      | none => none
      | some f =>
        match f.addr, svexObserverLanes[f.laneIdx]? with
        | some addr, some lane =>
          (svexLaneWord lane false pre).map fun v => (some addr, v)
        | _, _ => none

def svexIssueClassesToEvents (classes : List IssueClass) (owner : Option Nat)
    (pcOpt ellOpt iOpt jOpt kOpt posOpt : Option Nat) (fetched : List FetchedEntry)
    (pre post : SvexEnv) : List Event :=
  if classes.isEmpty then []
  else
    let decOpt := pcOpt.bind hwDecodePc
    let dstOpt := do
      let pc ← pcOpt
      let ell ← ellOpt
      let i ← iOpt
      let j ← jOpt
      let k ← kOpt
      let pos ← posOpt
      let (op, _) ← decOpt
      svexRecoverPhysicalDestination pc ell i j k pos op pre
    classes.flatMap fun cls =>
      match owner, decOpt, dstOpt with
      | some o, some (op, roles), some dst =>
        if !classRecognizesOp cls op then [.invalid "unexpected-engine"]
        else match svexObservedIssueArgs roles fetched iOpt pre with
        | none => [.invalid "missing-physical-fetch"]
        | some args =>
          if svexAuthenticateIssuePayload cls op args pre post then
            [.issue o op args dst]
          else
            [.invalid "physical-issue-payload-mismatch"]
      | _, _, _ => [.invalid "unobserved-issue"]

/-- **Exact Lean 4 counterpart of ACL2 `s14-observe-verified-board-edge`**
    (`ordered-observer.lisp` + `payload-observer.lisp`), evaluated directly on the
    string-keyed `SvexEnv` pre/post contact snapshots produced by `s14NativeObservedRise`. -/
def observeSvexBoardEdge (pre post : SvexEnv) (edge : Nat) (ghost : ObserverGhost) :
    EdgeRecord × ObserverGhost :=
  let rst := svexControlSample ":rst" pre
  let permit := svexControlSample ":permit" pre
  let done := svexControlSample ":done" pre
  let reply := svexControlSample ":respond" pre
  let busyPre := svexControlSample ":busy" pre
  let busyPost := svexControlSample ":busy" post
  let start := busyPre == some 0 && busyPost == some 1
  let pcOpt := svexControlSample ":pc" pre
  let ageOpt := svexControlSample ":age" pre
  let ellOpt := svexControlSample ":ell" pre
  let iOpt := svexControlSample ":i" pre
  let jOpt := svexControlSample ":j" pre
  let kOpt := svexControlSample ":k" pre
  let posOpt := svexControlSample ":pos" pre
  let roles := match pcOpt.bind hwDecodePc with
    | some (_, rs) => rs
    | none => []
  let reads := orderPhysicalReads roles (svexActivePhysicalRows false pre post)
  let writes := svexActivePhysicalRows true pre post
  let coreWrites := writes.filter (fun r => r.bank != ":tape")
  let tapeWrites := writes.filter (fun r => r.bank == ":tape")
  let classes := svexObservedIssueClasses pre post
  let release := rst == some 0 || permit == some 0 || done == some 1
  let readHist := reads.map fun r => { bank := r.bank, laneIdx := r.laneIdx, addr := r.addr : FetchedEntry }
  let fetched := (if ageOpt == some 0 then [] else ghost.fetched) ++ readHist
  let nextGhost : ObserverGhost :=
    if release then ObserverGhost.empty
    else if start then { owner := some edge, fetched := [] }
    else { owner := ghost.owner, fetched := fetched }
  let rstEvs : List Event :=
    match rst with
    | some 0 => [.reset]
    | some 1 => []
    | _      => [.invalid "unobserved-reset"]
  let clrEvs : List Event :=
    match permit with
    | some 0 => [.invalidate edge]
    | some 1 => []
    | _      => [.invalid "unobserved-clear"]
  let readEvs := laneRowsToEvents false ghost.owner reads
  let issueEvs := svexIssueClassesToEvents classes ghost.owner pcOpt ellOpt iOpt jOpt kOpt posOpt ghost.fetched pre post
  let writeEvs := laneRowsToEvents true ghost.owner coreWrites
  let winEvs : List Event :=
    if done == some 1 && (!tapeWrites.isEmpty || reply == some 1) then
      match ghost.owner, svexControlSample ":winner" pre with
      | some o, some w => [.read o (.scalar .winner) (Int.ofNat w)]
      | _, _ => [.invalid "unobserved-winner"]
    else []
  let tapeOwner := if done == some 1 then ghost.owner else some edge
  let tapeEvs := laneRowsToEvents true tapeOwner tapeWrites
  let strobeEvs : List Event :=
    if svexCheckTerminalAliases physicalStrobeFields pre post then []
    else [.invalid "physical-issue-enable-mismatch"]
  let tx := svexObservedUartTx post
  ({ uartTx := tx, events := rstEvs ++ clrEvs ++ readEvs ++ issueEvs ++ writeEvs ++ winEvs ++ tapeEvs ++ strobeEvs },
   nextGhost)

/-- **Exact Lean 4 counterpart of ACL2 `s14-physical-history`** (`native-history.lisp` lines 9-13). -/
def s14PhysicalHistory (m : SvexMachine) :
    List (Bool × Bool) → SvexEnv → Nat → ObserverGhost → List EdgeRecord
  | [], _, _, _ => []
  | (rst, rx) :: rest, registers, edge, ghost =>
    let (next, pre, post) := s14NativeObservedRise m registers rst rx
    let (record, nextGhost) := observeSvexBoardEdge pre post edge ghost
    record :: s14PhysicalHistory m rest next (edge + 1) nextGhost

/-- **Exact Lean 4 counterpart of ACL2 `stories260k-board-run-from-reset`**
    (`native-history.lisp` lines 17-18), generalized to arbitrary initial `rx0 : Bool`. -/
def stories260kSvexBoardRunFromReset (m : SvexMachine) (powerup : String → Int)
    (rx0 : Bool) (history : List (Bool × Bool)) : List EdgeRecord :=
  s14PhysicalHistory m ((false, rx0) :: history) (s14NativeCold m powerup) 0 ObserverGhost.empty

/-- Reset-record lemma directly on `observeSvexBoardEdge` (exact counterpart of
    `s14-observer-qualified-reset-record` in `ordered-observer.lisp` lines 163-173). -/
theorem observeSvexBoardEdge_reset_record (pre post : SvexEnv) (edge : Nat) (ghost : ObserverGhost)
    (hRst : svexControlSample ":rst" pre = some 0)
    (hPermit : svexControlSample ":permit" pre = some 1)
    (hDone : svexControlSample ":done" pre = some 0)
    (hTx : svexObservedUartTx post = some true)
    (hNoReads : svexActivePhysicalRows false pre post = [])
    (hNoWrites : svexActivePhysicalRows true pre post = [])
    (hNoIssues : svexObservedIssueClasses pre post = [])
    (hStrobes : svexCheckTerminalAliases physicalStrobeFields pre post = true) :
    observeSvexBoardEdge pre post edge ghost =
      ({ uartTx := some true, events := [.reset] }, ObserverGhost.empty) := by
  have hOrderNil : ∀ roles, orderPhysicalReads roles [] = [] := by
    intro roles; induction roles with | nil => rfl | cons _ _ ih => exact ih
  unfold observeSvexBoardEdge
  simp only [hRst, hPermit, hDone, hTx, hNoReads, hNoWrites, hNoIssues, hStrobes, hOrderNil,
             ↓reduceIte, List.filter_nil, List.isEmpty_nil,
             List.map_nil, laneRowsToEvents, svexIssueClassesToEvents, List.append_nil]
  rfl

/-! ## 5. Exact ACL2 `*fit14-powerup-netlist*` Boundary (`powerup-boundary.lisp`) -/

/-- Exact 1-to-1 transcription of `s14-pu-tick` from `powerup-boundary.lisp` lines 78-81
    evaluating the 7 fitted boundary registers (`*fit14-powerup-netlist*` lines 15-27). -/
def s14PuTick (q : BoundaryRegs) (invertedClk : Bool) (row : PowerupRow) : BoundaryRegs :=
  q.step invertedClk row.button row.lock row.cal

/-- Exact Lean 4 counterpart of `s14-pu-before-first-rise` (`powerup-boundary.lisp` lines 85-87). -/
def s14PuBeforeFirstRise (fallFirst : Bool) (preRow : PowerupRow := ⟨false, false, false, false⟩) :
    BoundaryRegs :=
  if fallFirst then s14PuTick BoundaryRegs.initial true preRow else BoundaryRegs.initial

/-- Exact Lean 4 counterpart of `s14-pu-raw-pins` (`powerup-boundary.lisp` lines 100-106). -/
def s14PuRawPins : List PowerupRow → BoundaryRegs → List (Bool × Bool)
  | [], _ => []
  | row :: rest, q =>
    let high := s14PuTick q false row
    let low  := s14PuTick high true row
    (q.rstN, row.rx) :: s14PuRawPins rest low

/-- Exact Lean 4 counterpart of `s14-pu-pad-before-first-rise` (`powerup-boundary.lisp` lines 144-149):
    evaluates the `fixed_uart_rx` `INV` (`n6_6 = ~service_rst_n`), the async clear/preset on
    `fixed_uart_tx` (`busy_q` DFFCE, `shift_q[0]` DFFPE) from arbitrary `priorTx : Bit4 × Bit4`,
    and the `LUT2` (`INIT = 11 = 4'hB`) + `OBUF` driving external `uart_tx`. -/
def s14PuPadBeforeFirstRise (fallFirst : Bool) (priorTx : Bit4 × Bit4)
    (preRow : PowerupRow := ⟨false, false, false, false⟩) : Bit4 :=
  let rst := (s14PuBeforeFirstRise fallFirst preRow).rstN
  let n6_6 := (Bit4.ofBool rst).not
  let settledBusy := Primitives.dffAsyncPhase false priorTx.1 n6_6
  let settledShift0 := Primitives.dffAsyncPhase true priorTx.2 n6_6
  obufEval (Bit4.lut2 11 settledShift0 settledBusy)

/-- Exact counterpart of ACL2 `stories260k-run-from-configured-powerup`
    (`fit14-inference-from-powerup.lisp` lines 56-58). -/
def stories260kRunFromConfiguredPowerup (m : SvexMachine) (powerup : String → Int)
    (fallFirst : Bool) (rows : List PowerupRow)
    (preRow : PowerupRow := ⟨false, false, false, false⟩) : List EdgeRecord :=
  let pins := s14PuRawPins rows (s14PuBeforeFirstRise fallFirst preRow)
  s14PhysicalHistory m pins (s14NativeCold m powerup) 0 ObserverGhost.empty

theorem s14_pu_before_first_rise_eq_initial (fallFirst : Bool) (preRow : PowerupRow) :
    s14PuBeforeFirstRise fallFirst preRow = BoundaryRegs.initial := by
  unfold s14PuBeforeFirstRise s14PuTick BoundaryRegs.step BoundaryRegs.initial
  cases fallFirst <;> cases preRow <;> rfl

theorem s14_pu_first_service_edge_has_reset_acl2 (fallFirst : Bool) (preRow : PowerupRow) :
    (s14PuBeforeFirstRise fallFirst preRow).rstN = false := by
  rw [s14_pu_before_first_rise_eq_initial]; rfl

theorem s14_pu_second_rise_also_samples_reset_acl2
    (fallFirst : Bool) (preRow row1 : PowerupRow) :
    (s14PuTick (s14PuTick (s14PuBeforeFirstRise fallFirst preRow) false row1) true row1).rstN = false := by
  rw [s14_pu_before_first_rise_eq_initial]
  cases row1 with | mk b l c _ => cases b <;> cases l <;> cases c <;> rfl

theorem s14_pu_asynchronous_reset_holds_tx_idle_before_clocking_acl2
    (fallFirst : Bool) (priorTx : Bit4 × Bit4) (preRow : PowerupRow) :
    s14PuPadBeforeFirstRise fallFirst priorTx preRow = .one := by
  unfold s14PuPadBeforeFirstRise
  rw [s14_pu_first_service_edge_has_reset_acl2]
  rcases priorTx with ⟨b, s⟩
  cases b <;> cases s <;> decide

theorem s14_pu_raw_pins_eq_lean_aux (rows : List PowerupRow) (q : BoundaryRegs) :
    s14PuRawPins rows q = rawPinsFromState rows q.toCircuitState := by
  induction rows generalizing q with
  | nil => rfl
  | cons row rest ih =>
    simp only [s14PuRawPins, s14PuTick, rawPinsFromState,
               boundaryResetNet_toCircuitState, boundary_netlist_step_eq_closed_form]
    have hEq : (Bit4.ofBool q.rstN == Bit4.one) = q.rstN := by cases q.rstN <;> rfl
    rw [hEq, ih]

theorem s14_pu_raw_pins_eq_lean (rows : List PowerupRow) (fallFirst : Bool) (preRow : PowerupRow) :
    s14PuRawPins rows (s14PuBeforeFirstRise fallFirst preRow) =
      rawPins rows fallFirst preRow.button preRow.lock preRow.cal := by
  unfold rawPins
  rw [s14_pu_before_first_rise_eq_initial, beforeFirstRise_eq_initial]
  exact s14_pu_raw_pins_eq_lean_aux rows BoundaryRegs.initial

end Stories260k.SvexSem
