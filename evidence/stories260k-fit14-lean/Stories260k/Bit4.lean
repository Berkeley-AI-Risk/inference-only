/-
  Four-state logic (`Bit4`) and information-order lattice (`Bit4.le`) for
  Gowin post-synthesis netlist verification.

  Matches IEEE 1364 / ACL2 SV 4-state semantics:
  - `x` is the bottom (least-defined) element of the lattice: `x ≤ b` for all `b`.
  - `z`, `zero`, `one` are pairwise incomparable above `x`.
  - Every primitive combinational and sequential operator is proven monotone
    with respect to `Bit4.le`, enabling sound bounding of arbitrary unknown
    cold power-up states via concrete evaluation from `allX`.
-/

namespace Stories260k

inductive Bit4 : Type where
  | zero : Bit4
  | one  : Bit4
  | x    : Bit4
  | z    : Bit4
  deriving DecidableEq, Repr, BEq, Inhabited

namespace Bit4

/-- Information ordering (refinement): `a ≤ b` iff `a = x` or `a = b`. -/
def le (a b : Bit4) : Prop :=
  a = .x ∨ a = b

instance : LE Bit4 := ⟨Bit4.le⟩

instance (a b : Bit4) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a = .x ∨ a = b))

theorem le_refl (a : Bit4) : a ≤ a := Or.inr rfl

theorem le_trans {a b c : Bit4} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  cases h1 with
  | inl ha => exact Or.inl ha
  | inr hab => subst hab; exact h2

theorem x_le (b : Bit4) : Bit4.x ≤ b := Or.inl rfl

theorem eq_of_zero_le {b : Bit4} (h : Bit4.zero ≤ b) : b = .zero := by
  cases h with
  | inl hx => cases hx
  | inr heq => exact heq.symm

theorem eq_of_one_le {b : Bit4} (h : Bit4.one ≤ b) : b = .one := by
  cases h with
  | inl hx => cases hx
  | inr heq => exact heq.symm

@[inline] def ofBool : Bool → Bit4
  | false => .zero
  | true  => .one

@[inline] def ofNatBit (n : Nat) : Bit4 :=
  if n % 2 == 1 then .one else .zero

@[inline] def toOptionBool : Bit4 → Option Bool
  | .zero => some false
  | .one  => some true
  | _     => none

@[inline] def toOptionNat : Bit4 → Option Nat
  | .zero => some 0
  | .one  => some 1
  | _     => none

@[inline] def isBinary : Bit4 → Bool
  | .zero | .one => true
  | _ => false

theorem ofBool_le_eq {v : Bool} {b : Bit4} (h : ofBool v ≤ b) : b = ofBool v := by
  cases v
  · exact eq_of_zero_le h
  · exact eq_of_one_le h

/-- Verilog bitwise NOT (`~a` / `!a` / `INV`). -/
@[inline] def not : Bit4 → Bit4
  | .zero => .one
  | .one  => .zero
  | _     => .x

theorem not_mono {a b : Bit4} (h : a ≤ b) : a.not ≤ b.not := by
  rcases h with rfl | rfl
  · exact x_le _
  · exact le_refl _

/-- Verilog bitwise XOR (`^`). -/
@[inline] def xor : Bit4 → Bit4 → Bit4
  | .zero, .zero => .zero
  | .zero, .one  => .one
  | .one,  .zero => .one
  | .one,  .one  => .zero
  | _,     _     => .x

theorem xor_mono {a1 a2 b1 b2 : Bit4} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    xor a1 b1 ≤ xor a2 b2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact x_le _
  · exact x_le _
  · cases a1 <;> exact x_le _
  · exact le_refl _

/-- Verilog bitwise AND (`&`), with controlling `0`. -/
@[inline] def and : Bit4 → Bit4 → Bit4
  | .zero, _     => .zero
  | _,     .zero => .zero
  | .one,  .one  => .one
  | _,     _     => .x

theorem and_mono {a1 a2 b1 b2 : Bit4} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    and a1 b1 ≤ and a2 b2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact x_le _
  · cases b1 <;> cases a2 <;> decide
  · cases a1 <;> cases b2 <;> decide
  · exact le_refl _

/-- Verilog bitwise OR (`|`), with controlling `1`. -/
@[inline] def or : Bit4 → Bit4 → Bit4
  | .one,  _     => .one
  | _,     .one  => .one
  | .zero, .zero => .zero
  | _,     _     => .x

theorem or_mono {a1 a2 b1 b2 : Bit4} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    or a1 b1 ≤ or a2 b2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact x_le _
  · cases b1 <;> cases a2 <;> decide
  · cases a1 <;> cases b2 <;> decide
  · exact le_refl _

/-- Exact Gowin `primitive mux2` UDP semantics:
    if `sel = 0` → `lo`; if `sel = 1` → `hi`;
    if `sel ∈ {x, z}` → `lo` if `lo = hi` and binary, else `x`. -/
@[inline] def mux2 (lo hi sel : Bit4) : Bit4 :=
  match sel with
  | .zero => match lo with | .zero => .zero | .one => .one | _ => .x
  | .one  => match hi with | .zero => .zero | .one => .one | _ => .x
  | _     =>
    match lo, hi with
    | .zero, .zero => .zero
    | .one,  .one  => .one
    | _,     _     => .x

theorem mux2_mono {l1 l2 h1 h2 s1 s2 : Bit4}
    (hl : l1 ≤ l2) (hh : h1 ≤ h2) (hs : s1 ≤ s2) :
    mux2 l1 h1 s1 ≤ mux2 l2 h2 s2 := by
  rcases hl with rfl | rfl <;> rcases hh with rfl | rfl <;> rcases hs with rfl | rfl
  · exact x_le _
  · cases s1 <;> exact x_le _
  · cases h1 <;> exact x_le _
  · cases h1 <;> cases s1 <;> cases l2 <;> decide
  · cases l1 <;> exact x_le _
  · cases l1 <;> cases s1 <;> cases h2 <;> decide
  · cases l1 <;> cases h1 <;> cases s2 <;> decide
  · exact le_refl _

/-- Conditional select preserving `z` only when selected (standard Verilog `s ? h : l`
    for 1-bit signals used in `ALU` COUT and `MUX2_LUT*`). -/
@[inline] def ite4 (cond t f : Bit4) : Bit4 :=
  mux2 f t cond

theorem ite4_mono {c1 c2 t1 t2 f1 f2 : Bit4}
    (hc : c1 ≤ c2) (ht : t1 ≤ t2) (hf : f1 ≤ f2) :
    ite4 c1 t1 f1 ≤ ite4 c2 t2 f2 :=
  mux2_mono hf ht hc

/-- Exact 4-state `LUT2` as a balanced `mux2` tree matching Gowin `prim_sim.v` and
    `prepare-hardware.py` (`vendor_mux=True`). -/
@[inline] def lut2 (init : Nat) (i0 i1 : Bit4) : Bit4 :=
  let b (k : Nat) := ofBool (init.testBit k)
  let m0 := mux2 (b 0) (b 1) i0
  let m1 := mux2 (b 2) (b 3) i0
  mux2 m0 m1 i1

theorem lut2_mono (init : Nat) {a1 a2 b1 b2 : Bit4} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    lut2 init a1 b1 ≤ lut2 init a2 b2 := by
  unfold lut2
  exact mux2_mono (mux2_mono (le_refl _) (le_refl _) ha) (mux2_mono (le_refl _) (le_refl _) ha) hb

/-- Exact 4-state `LUT3` as a `mux2` tree. -/
@[inline] def lut3 (init : Nat) (i0 i1 i2 : Bit4) : Bit4 :=
  let b (k : Nat) := ofBool (init.testBit k)
  let m00 := mux2 (b 0) (b 1) i0
  let m01 := mux2 (b 2) (b 3) i0
  let m10 := mux2 (b 4) (b 5) i0
  let m11 := mux2 (b 6) (b 7) i0
  mux2 (mux2 m00 m01 i1) (mux2 m10 m11 i1) i2

theorem lut3_mono (init : Nat) {a1 a2 b1 b2 c1 c2 : Bit4}
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hc : c1 ≤ c2) :
    lut3 init a1 b1 c1 ≤ lut3 init a2 b2 c2 := by
  unfold lut3
  exact mux2_mono
    (mux2_mono (mux2_mono (le_refl _) (le_refl _) ha) (mux2_mono (le_refl _) (le_refl _) ha) hb)
    (mux2_mono (mux2_mono (le_refl _) (le_refl _) ha) (mux2_mono (le_refl _) (le_refl _) ha) hb)
    hc

/-- Exact 4-state `LUT4` as a `mux2` tree. -/
@[inline] def lut4 (init : Nat) (i0 i1 i2 i3 : Bit4) : Bit4 :=
  let b (k : Nat) := ofBool (init.testBit k)
  let t0 := mux2 (mux2 (mux2 (b 0) (b 1) i0) (mux2 (b 2) (b 3) i0) i1)
                 (mux2 (mux2 (b 4) (b 5) i0) (mux2 (b 6) (b 7) i0) i1) i2
  let t1 := mux2 (mux2 (mux2 (b 8) (b 9) i0) (mux2 (b 10) (b 11) i0) i1)
                 (mux2 (mux2 (b 12) (b 13) i0) (mux2 (b 14) (b 15) i0) i1) i2
  mux2 t0 t1 i3

theorem lut4_mono (init : Nat) {a1 a2 b1 b2 c1 c2 d1 d2 : Bit4}
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hc : c1 ≤ c2) (hd : d1 ≤ d2) :
    lut4 init a1 b1 c1 d1 ≤ lut4 init a2 b2 c2 d2 := by
  unfold lut4
  exact mux2_mono
    (mux2_mono
      (mux2_mono (mux2_mono (le_refl _) (le_refl _) ha) (mux2_mono (le_refl _) (le_refl _) ha) hb)
      (mux2_mono (mux2_mono (le_refl _) (le_refl _) ha) (mux2_mono (le_refl _) (le_refl _) ha) hb) hc)
    (mux2_mono
      (mux2_mono (mux2_mono (le_refl _) (le_refl _) ha) (mux2_mono (le_refl _) (le_refl _) ha) hb)
      (mux2_mono (mux2_mono (le_refl _) (le_refl _) ha) (mux2_mono (le_refl _) (le_refl _) ha) hb) hc)
    hd

/-- Decode a little-endian array of `Bit4` into `Option Nat` (returns `none` if any bit is X/Z).
    Pure kernel-reducible recursion over index. -/
def bitsToOptionNatAux (bits : Array Bit4) (i : Nat) (acc : Nat) : Option Nat :=
  if h : i < bits.size then
    match bits[i] with
    | .zero => bitsToOptionNatAux bits (i + 1) acc
    | .one  => bitsToOptionNatAux bits (i + 1) (acc ||| (1 <<< i))
    | _     => none
  else
    some acc
termination_by bits.size - i

def bitsToOptionNat (bits : Array Bit4) : Option Nat :=
  bitsToOptionNatAux bits 0 0

/-- Decode a little-endian list of `Bit4` into `Option Nat` (clean recursive spec version). -/
def listToOptionNat : List Bit4 → Option Nat
  | [] => some 0
  | b :: bs =>
    match b.toOptionNat, listToOptionNat bs with
    | some lo, some hi => some (lo + 2 * hi)
    | _, _ => none

/-- Pointwise information order on `List Bit4`. -/
inductive ListLe : List Bit4 → List Bit4 → Prop where
  | nil : ListLe [] []
  | cons {a b : Bit4} {xs ys : List Bit4} : a ≤ b → ListLe xs ys → ListLe (a :: xs) (b :: ys)

theorem listToOptionNat_mono {xs ys : List Bit4}
    (h : ListLe xs ys) {v : Nat}
    (hv : listToOptionNat xs = some v) :
    listToOptionNat ys = some v := by
  induction h generalizing v with
  | nil => exact hv
  | cons hab hrest ih =>
    simp only [listToOptionNat] at hv ⊢
    rename_i a b xs' ys'
    cases hx : a.toOptionNat with
    | none => rw [hx] at hv; cases hv
    | some lo =>
      cases hxs : listToOptionNat xs' with
      | none => rw [hx, hxs] at hv; cases hv
      | some hi =>
        rw [hx, hxs] at hv
        injection hv with hv'
        have hy : b.toOptionNat = some lo := by
          rcases hab with rfl | rfl
          · simp [toOptionNat] at hx
          · exact hx
        rw [hy, ih hxs]
        simpa using congrArg some hv'

/-- Encode a `Nat` into `w` little-endian binary `Bit4` values. -/
def natToBits (w : Nat) (v : Nat) : Array Bit4 :=
  Array.ofFn (n := w) fun i => ofBool (v.testBit i.val)

/-- All-X array of width `w`. -/
def allX (w : Nat) : Array Bit4 :=
  Array.replicate w .x

/-- Pointwise information order on `Array Bit4`. -/
def arrayLe (a b : Array Bit4) : Prop :=
  a.size = b.size ∧ ∀ (i : Nat) (ha : i < a.size) (hb : i < b.size), a[i] ≤ b[i]

theorem arrayLe_refl (a : Array Bit4) : arrayLe a a :=
  ⟨rfl, fun _ _ _ => le_refl _⟩

theorem allX_arrayLe {b : Array Bit4} (h : b.size = w) : arrayLe (allX w) b := by
  refine ⟨by simp [allX, h], fun i ha hb => ?_⟩
  simp [allX, x_le]

end Bit4
end Stories260k
