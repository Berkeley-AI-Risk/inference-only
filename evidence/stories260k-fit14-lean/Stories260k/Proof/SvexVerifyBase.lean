/-
  Pure-Kernel Soundness Foundation for `Stories260k.SvexVerify`:
  1. Generic loop, `Std.HashMap`, DAG acyclicity, concrete evaluator, and pROM-parameter lemmas.
  2. `StateNoZ`, `LeanAsyncResetConsistent`, and unified pre/post `evalObservedRise` decomposition
     for both `currRst = false` and `currRst = true`.
  3. `SvexStateRel` and complete Edge-0 cold-start soundness (`checkEdge0Case_sound`) for EVERY
     arbitrary `powerup : String → Int`.
  4. Truth-table reduction (`reduceVarsTT_sound`), `SpaceTableOk`, and `StepTablesOk`
     (`buildStepTables_ok`) over the unified virtual-wire valuation `stepWireVal`.

  Every theorem in this file is proved in the pure Lean kernel (zero `sorry`, zero `native_decide`).
-/

import Stories260k.SvexSem
import Stories260k.SvexVerify
import Stories260k.Proof.ConeEngine
import Stories260k.Proof.CoreRefinement

set_option Elab.async false

namespace Stories260k.Proof.SvexVerifyBase

open Stories260k
open Stories260k.Primitives
open Stories260k.Netlist
open Stories260k.Observer
open Stories260k.SvexSem
open Stories260k.SvexVerify
open Stories260k.Generated.Service
open Stories260k.Generated.RomData
open Stories260k.Generated.SvexContacts
open Stories260k.Proof.Monotonicity
open Stories260k.Proof.AssertedReset
open Stories260k.Proof.ConeEngine
open Stories260k.Proof.CoreRefinement

/-! ## 1. Pure-Functional Checker, `HashMap`, DAG, & Concrete Evaluator Lemmas -/

instance : LawfulBEq Bit4 where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq DffKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq FourVec where
  eq_of_beq {a b} h := by
    cases a with | mk u1 l1 =>
    cases b with | mk u2 l2 =>
    change (u1 == u2 && l1 == l2) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]
  rfl {a} := by
    cases a with | mk u l =>
    change (u == u && l == l) = true; simp

-- `VarsKey` and `ResWire` derive `DecidableEq` (without `BEq`), so `LawfulBEq` is synthesized automatically.
instance : LawfulHashable VarsKey where
  hash_eq _ _ h := by rw [beq_iff_eq.mp h]

theorem array_getD_pos {α : Type} (a : Array α) (i : Nat) (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, h]

theorem array_getD_neg {α : Type} (a : Array α) (i : Nat) (d : α) (h : ¬ i < a.size) :
    a.getD i d = d := by
  simp [Array.getD, h]

theorem except_bind_ok {α β : Type} {a : Except String α} {f : α → Except String β} {v : β}
    (h : (a >>= f) = .ok v) : ∃ x, a = .ok x ∧ f x = .ok v := by
  cases a with
  | error e => simp [Bind.bind, Except.bind] at h
  | ok x => exact ⟨x, rfl, h⟩

theorem except_bind_ok_unit {a b : Except String Unit}
    (h : (a >>= fun _ => b) = .ok ()) : a = .ok () ∧ b = .ok () := by
  rcases except_bind_ok h with ⟨u, hu, hb⟩
  cases u; exact ⟨hu, hb⟩

theorem checkArrayAux_ok {α : Type} (arr : Array α) (f : α → Except String Unit) (i : Nat)
    (h : checkArrayAux arr f i = .ok ()) :
    ∀ j (hj : j < arr.size), i ≤ j → f arr[j] = .ok () := by
  induction hn : arr.size - i generalizing i with
  | zero =>
    intro j hj hij; omega
  | succ d ih =>
    have hi : i < arr.size := by omega
    unfold checkArrayAux at h
    simp only [hi, ↓reduceDIte] at h
    cases hf : f arr[i] with
    | error e => simp [hf] at h
    | ok u =>
      cases u
      simp only [hf] at h
      intro j hj hij
      by_cases hji : j = i
      · subst hji; exact hf
      · exact ih (i + 1) h (by omega) j hj (by omega)

theorem checkArray_ok {α : Type} (arr : Array α) (f : α → Except String Unit)
    (h : checkArray arr f = .ok ()) :
    ∀ j (hj : j < arr.size), f arr[j] = .ok () :=
  fun j hj => checkArrayAux_ok arr f 0 h j hj (Nat.zero_le _)

theorem checkList_ok {α : Type} (xs : List α) (f : α → Except String Unit)
    (h : checkList xs f = .ok ()) :
    ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons a rest ih =>
    unfold checkList at h
    cases hf : f a with
    | error e => simp [hf] at h
    | ok u =>
      cases u; simp only [hf] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hf
      · exact ih h x hmem

theorem checkRangeAux_ok (n : Nat) (f : Nat → Except String Unit) (i : Nat)
    (h : checkRangeAux n f i = .ok ()) :
    ∀ j, i ≤ j → j < n → f j = .ok () := by
  induction hn : n - i generalizing i with
  | zero => intro j hij hjn; omega
  | succ d ih =>
    have hi : i < n := by omega
    unfold checkRangeAux at h
    simp only [hi, ↓reduceIte] at h
    cases hf : f i with
    | error e => simp [hf] at h
    | ok u =>
      cases u; simp only [hf] at h
      intro j hij hjn
      by_cases hji : j = i
      · subst hji; exact hf
      · exact ih (i + 1) h (by omega) j (by omega) hjn

theorem checkRange_ok (n : Nat) (f : Nat → Except String Unit)
    (h : checkRange n f = .ok ()) :
    ∀ j, j < n → f j = .ok () :=
  fun j hj => checkRangeAux_ok n f 0 h j (Nat.zero_le _) hj

theorem foldRangeAux_inv {α : Type} (n : Nat) (f : α → Nat → α) (P : α → Prop) (i : Nat) (acc : α)
    (h0 : P acc) (hstep : ∀ a j, i ≤ j → j < n → P a → P (f a j)) :
    P (foldRangeAux n f i acc) := by
  induction hn : n - i generalizing i acc with
  | zero =>
    have hge : ¬ (i < n) := by omega
    unfold foldRangeAux; simp [hge, h0]
  | succ d ih =>
    have hi : i < n := by omega
    unfold foldRangeAux; simp only [hi, ↓reduceIte]
    exact ih (i + 1) (f acc i) (hstep acc i (Nat.le_refl _) hi h0)
      (fun a j h1 h2 ha => hstep a j (by omega) h2 ha) (by omega)

theorem foldRange_inv {α : Type} (n : Nat) (init : α) (f : α → Nat → α) (P : α → Prop)
    (h0 : P init) (hstep : ∀ a j, j < n → P a → P (f a j)) :
    P (foldRange n init f) :=
  foldRangeAux_inv n f P 0 init h0 (fun a j _ hj ha => hstep a j hj ha)

theorem foldRangeEAux_inv {α : Type} (n : Nat) (f : α → Nat → Except String α) (P : α → Prop)
    (i : Nat) (acc res : α) (h : foldRangeEAux n f i acc = .ok res)
    (h0 : P acc) (hstep : ∀ a a' j, i ≤ j → j < n → P a → f a j = .ok a' → P a') :
    P res := by
  induction hn : n - i generalizing i acc with
  | zero =>
    have hge : ¬ (i < n) := by omega
    unfold foldRangeEAux at h; simp only [hge, ↓reduceIte, Except.ok.injEq] at h
    rw [← h]; exact h0
  | succ d ih =>
    have hi : i < n := by omega
    unfold foldRangeEAux at h; simp only [hi, ↓reduceIte] at h
    cases hf : f acc i with
    | error e => simp [hf] at h
    | ok acc' =>
      simp only [hf] at h
      exact ih (i + 1) acc' h (hstep acc acc' i (Nat.le_refl _) hi h0 hf)
        (fun a a' j h1 h2 ha hf' => hstep a a' j (by omega) h2 ha hf') (by omega)

theorem foldRangeE_inv {α : Type} (n : Nat) (init res : α) (f : α → Nat → Except String α)
    (P : α → Prop) (h : foldRangeE n init f = .ok res)
    (h0 : P init) (hstep : ∀ a a' j, j < n → P a → f a j = .ok a' → P a') :
    P res :=
  foldRangeEAux_inv n f P 0 init res h h0 (fun a a' j _ hj ha hf => hstep a a' j hj ha hf)

theorem list_foldl_inv {α β : Type} (xs : List β) (init : α) (f : α → β → α) (P : α → Prop)
    (h0 : P init) (hstep : ∀ a x, x ∈ xs → P a → P (f a x)) :
    P (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact h0
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact ih (f init x) (hstep init x List.mem_cons_self h0)
      (fun a y hy ha => hstep a y (List.mem_cons_of_mem x hy) ha)

theorem array_foldl_inv {α β : Type} (arr : Array β) (init : α) (f : α → β → α) (P : α → Prop)
    (h0 : P init) (hstep : ∀ a i (hi : i < arr.size), P a → P (f a arr[i])) :
    P (arr.foldl f init) := by
  rw [← Array.foldl_toList]
  exact list_foldl_inv arr.toList init f P h0 fun a x hx ha => by
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have hi' : i < arr.size := by simpa using hi
    simpa [Array.getElem_toList] using hstep a i hi' ha

theorem hashMap_getD_eq {α : Type} (m : Std.HashMap String α) (k : String) (d : α) :
    m.getD k d = (m.get? k).getD d := by
  simp [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.get?_eq_getElem?]

theorem hashMap_contains_eq {α : Type} (m : Std.HashMap String α) (k : String) :
    m.contains k = (m.get? k).isSome := by
  rw [Std.HashMap.get?_eq_getElem?]
  cases hc : m.contains k with
  | true =>
    have hmem : k ∈ m := Std.HashMap.mem_iff_contains.mpr hc
    rw [Std.HashMap.getElem?_eq_some_getElem hmem]; rfl
  | false =>
    have hnotMem : k ∉ m := fun hm => by
      have := Std.HashMap.mem_iff_contains.mp hm; rw [this] at hc; cases hc
    rw [Std.HashMap.getElem?_eq_none hnotMem]; rfl

theorem hashMap_get?_insert {α : Type} (m : Std.HashMap String α) (k0 k : String) (v : α) :
    (m.insert k0 v).get? k = if k0 == k then some v else m.get? k := by
  simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]

theorem hashMap_getD_insert {α : Type} (m : Std.HashMap String α) (k0 k : String) (v d : α) :
    (m.insert k0 v).getD k d = if k0 == k then v else m.getD k d := by
  rw [hashMap_getD_eq, hashMap_get?_insert, hashMap_getD_eq]
  split <;> rfl

theorem hashMap_mem_toList_get? {α β : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    [LawfulBEq α] (m : Std.HashMap α β) (k : α) (v : β) (h : (k, v) ∈ m.toList) :
    m.get? k = some v := by
  rw [Std.HashMap.get?_eq_getElem?]
  exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp h

/-! ### `buildUniqueMap` & `lookupAlist` Correspondence -/

theorem buildUniqueMapAux_ok {α : Type} (arr : Array (String × α)) (i : Nat)
    (acc res : Std.HashMap String α) (h : buildUniqueMapAux arr i acc = .ok res) :
    ∀ k, res.get? k = match acc.get? k with | some v => some v | none => lookupAlistAux arr k i := by
  induction hn : arr.size - i generalizing i acc with
  | zero =>
    have hge : ¬ (i < arr.size) := by omega
    unfold buildUniqueMapAux at h
    simp only [hge, ↓reduceDIte, Except.ok.injEq] at h
    subst h
    intro k
    unfold lookupAlistAux
    simp only [hge, ↓reduceDIte]
    cases acc.get? k <;> rfl
  | succ d ih =>
    have hi : i < arr.size := by omega
    unfold buildUniqueMapAux at h
    simp only [hi, ↓reduceDIte] at h
    split at h
    · cases h
    · rename_i hnotCont
      have haccNone : acc.get? arr[i].1 = none := by
        rw [hashMap_contains_eq] at hnotCont
        cases hq : acc.get? arr[i].1 with
        | none => rfl
        | some v => rw [hq] at hnotCont; exact absurd rfl hnotCont
      have hrec := ih (i + 1) (acc.insert arr[i].1 arr[i].2) h (by omega)
      intro k
      rw [hrec k, hashMap_get?_insert]
      have hlu : lookupAlistAux arr k i =
          if (arr[i].1 == k) = true then some arr[i].2 else lookupAlistAux arr k (i + 1) := by
        rw [lookupAlistAux]; simp only [hi, ↓reduceDIte]
      rw [hlu]
      by_cases hkeq : arr[i].1 == k
      · have hEq : arr[i].1 = k := beq_iff_eq.mp hkeq
        subst hEq
        rw [haccNone]
        simp
      · simp only [hkeq, Bool.false_eq_true, ↓reduceIte]

theorem buildUniqueMap_ok {α : Type} (arr : Array (String × α)) (res : Std.HashMap String α)
    (h : buildUniqueMap arr = .ok res) :
    ∀ k, res.get? k = lookupAlist arr k := by
  intro k
  have h1 := buildUniqueMapAux_ok arr 0 (Std.HashMap.emptyWithCapacity arr.size) res h k
  have hemp : (Std.HashMap.emptyWithCapacity arr.size : Std.HashMap String α).get? k = none := by
    simp [Std.HashMap.get?_eq_getElem?]
  rw [hemp] at h1
  exact h1

theorem buildUniqueMap_get?_elem {α : Type} (arr : Array (String × α)) (res : Std.HashMap String α)
    (h : buildUniqueMap arr = .ok res) :
    ∀ i (hi : i < arr.size), res.get? arr[i].1 = some arr[i].2 := by
  have hAux : ∀ (j : Nat) (acc : Std.HashMap String α),
      buildUniqueMapAux arr j acc = .ok res →
      (∀ k v, acc.get? k = some v → res.get? k = some v) ∧
      (∀ i (hi : i < arr.size), j ≤ i → res.get? arr[i].1 = some arr[i].2) := by
    intro j
    induction hn : arr.size - j generalizing j with
    | zero =>
      intro acc hok
      have hge : ¬ (j < arr.size) := by omega
      unfold buildUniqueMapAux at hok
      simp only [hge, ↓reduceDIte, Except.ok.injEq] at hok; subst hok
      exact ⟨fun _ _ hv => hv, fun i hi hji => by omega⟩
    | succ d ih =>
      intro acc hok
      have hj : j < arr.size := by omega
      unfold buildUniqueMapAux at hok
      simp only [hj, ↓reduceDIte] at hok
      split at hok
      · cases hok
      · rename_i hnotCont
        have haccNone : acc.get? arr[j].1 = none := by
          rw [hashMap_contains_eq] at hnotCont
          cases hq : acc.get? arr[j].1 with
          | none => rfl
          | some _ => rw [hq] at hnotCont; exact absurd rfl hnotCont
        rcases ih (j + 1) (by omega) (acc.insert arr[j].1 arr[j].2) hok with ⟨hpres, htail⟩
        refine ⟨fun k v hk => ?_, fun i hi hji => ?_⟩
        · apply hpres k v
          rw [hashMap_get?_insert]
          by_cases hkeq : arr[j].1 == k
          · have hEq : arr[j].1 = k := beq_iff_eq.mp hkeq
            subst hEq; rw [hk] at haccNone; cases haccNone
          · simp only [hkeq, Bool.false_eq_true, ↓reduceIte]; exact hk
        · by_cases hij : i = j
          · subst hij
            apply hpres arr[i].1 arr[i].2
            rw [hashMap_get?_insert]; simp
          · exact htail i hi (by omega)
  intro i hi
  exact (hAux 0 _ h).2 i hi (Nat.zero_le _)

theorem lookupAlist_elem_of_unique {α : Type} (arr : Array (String × α)) (res : Std.HashMap String α)
    (h : buildUniqueMap arr = .ok res) (i : Nat) (hi : i < arr.size) :
    lookupAlist arr arr[i].1 = some arr[i].2 := by
  rw [← buildUniqueMap_ok arr res h]
  exact buildUniqueMap_get?_elem arr res h i hi

/-! ### DAG Acyclicity & Concrete Evaluator Equivalence (`evalDagFast_eq_evalDag`) -/

theorem checkDagAcyclicAux_sound (nodes : Array SvexNode) (i : Nat)
    (h : checkDagAcyclicAux nodes i = true) :
    ∀ j (hj : j < nodes.size), i ≤ j →
      match nodes[j] with
      | .call _ args => ∀ k (hk : k < args.size), args[k] < j
      | _ => True := by
  induction hn : nodes.size - i generalizing i with
  | zero => intro j hj hij; omega
  | succ d ih =>
    have hi : i < nodes.size := by omega
    unfold checkDagAcyclicAux at h
    simp only [hi, ↓reduceDIte] at h
    cases hnd : nodes[i] with
    | quote _ =>
      rw [hnd] at h; simp only [beq_self_eq_true, ↓reduceIte] at h
      intro j hj hij
      by_cases hji : j = i
      · subst hji; rw [hnd]; trivial
      · exact ih (i + 1) h (by omega) j hj (by omega)
    | var _ =>
      rw [hnd] at h; simp only [beq_self_eq_true, ↓reduceIte] at h
      intro j hj hij
      by_cases hji : j = i
      · subst hji; rw [hnd]; trivial
      · exact ih (i + 1) h (by omega) j hj (by omega)
    | call op args =>
      rw [hnd] at h
      cases hok : args.all (fun a => decide (a < i)) with
      | false => simp [hok] at h
      | true =>
        simp only [hok, beq_self_eq_true, ↓reduceIte] at h
        intro j hj hij
        by_cases hji : j = i
        · subst hji; rw [hnd]
          intro k hk
          exact of_decide_eq_true (Array.all_eq_true.mp hok k hk)
        · exact ih (i + 1) h (by omega) j hj (by omega)

theorem checkDagAcyclic_sound (nodes : Array SvexNode) (h : checkDagAcyclic nodes = true) :
    ∀ j (hj : j < nodes.size) (op : SvexOp) (args : Array Nat),
      nodes[j] = .call op args → ∀ k (hk : k < args.size), args[k] < j := by
  intro j hj op args hnd
  have h1 := checkDagAcyclicAux_sound nodes 0 h j hj (Nat.zero_le _)
  rw [hnd] at h1
  exact h1

theorem evalDagFastAux_eq_evalDagAux (nodes : Array SvexNode) (hm : Std.HashMap String FourVec)
    (env : SvexEnv) (henv : ∀ k, hm.getD k FourVec.x = env k) (i : Nat) (acc : Array FourVec) :
    evalDagFastAux nodes hm i acc = evalDagAux nodes env i acc := by
  induction hn : nodes.size - i generalizing i acc with
  | zero =>
    have hge : ¬ (i < nodes.size) := by omega
    unfold evalDagFastAux evalDagAux
    simp [hge]
  | succ d ih =>
    have hi : i < nodes.size := by omega
    unfold evalDagFastAux evalDagAux
    simp only [hi, ↓reduceDIte]
    have hv : (match nodes[i] with
      | .quote q => q
      | .var name => hm.getD name FourVec.x
      | .call op args =>
        evalSvexOp op
          (match args[0]? with | some nid => acc.getD nid FourVec.x | none => FourVec.x)
          (match args[1]? with | some nid => acc.getD nid FourVec.x | none => FourVec.x)
          (match args[2]? with | some nid => acc.getD nid FourVec.x | none => FourVec.x)
          (match args[3]? with | some nid => acc.getD nid FourVec.x | none => FourVec.x)) =
      evalSvexNode env acc nodes[i] := by
      cases nodes[i] with
      | quote _ => rfl
      | var name => exact henv name
      | call _ _ => rfl
    rw [← ih (i + 1) _ (by omega)]
    exact congrArg (fun v => evalDagFastAux nodes hm (i + 1) (acc.push v)) hv

theorem evalDagFast_eq_evalDag (nodes : Array SvexNode) (hm : Std.HashMap String FourVec)
    (env : SvexEnv) (henv : ∀ k, hm.getD k FourVec.x = env k) :
    evalDagFast nodes hm = evalDag nodes env :=
  evalDagFastAux_eq_evalDagAux nodes hm env henv 0 (Array.mkEmpty nodes.size)

theorem buildHalfClockMapAux_getD (entries : Array (String × FourVec)) (i : Nat)
    (acc : Std.HashMap String FourVec)
    (huniq : ∀ a b (ha : a < entries.size) (hb : b < entries.size), a < b → entries[a].1 ≠ entries[b].1) :
    ∀ k, (buildHalfClockMapAux entries i acc).getD k FourVec.x =
      match lookupAlistAux entries k i with
      | some v => v
      | none => acc.getD k FourVec.x := by
  induction hn : entries.size - i generalizing i acc with
  | zero =>
    have hge : ¬ (i < entries.size) := by omega
    intro k; unfold buildHalfClockMapAux lookupAlistAux; simp [hge]
  | succ d ih =>
    have hi : i < entries.size := by omega
    intro k
    unfold buildHalfClockMapAux lookupAlistAux
    simp only [hi, ↓reduceDIte]
    rw [ih (i + 1) (acc.insert entries[i].1 entries[i].2) (by omega) k]
    by_cases hkeq : entries[i].1 == k
    · have hEq : entries[i].1 = k := beq_iff_eq.mp hkeq
      have hnone : lookupAlistAux entries k (i + 1) = none := by
        have hgo : ∀ m, i < m → lookupAlistAux entries k m = none := by
          intro m hm
          induction hdm : entries.size - m generalizing m with
          | zero =>
            have hge : ¬ (m < entries.size) := by omega
            unfold lookupAlistAux; simp [hge]
          | succ d2 ih2 =>
            have hmlt : m < entries.size := by omega
            unfold lookupAlistAux; simp only [hmlt, ↓reduceDIte]
            have hne : (entries[m].1 == k) = false := by
              cases hmk : (entries[m].1 == k) with
              | false => rfl
              | true =>
                exfalso
                exact huniq i m hi hmlt hm (hEq.trans (beq_iff_eq.mp hmk).symm)
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact ih2 (m + 1) (by omega) (by omega)
        exact hgo (i + 1) (by omega)
      rw [hnone, hashMap_getD_insert]; simp [hkeq]
    · simp only [hkeq, Bool.false_eq_true, ↓reduceIte]
      cases hlook : lookupAlistAux entries k (i + 1) with
      | some v => rfl
      | none => rw [hashMap_getD_insert]; simp [hkeq]

theorem buildSeqMapFromValsAux_getD (seq : Array (String × Nat)) (vals : Array FourVec) (i : Nat)
    (acc : Std.HashMap String FourVec)
    (huniq : ∀ a b (ha : a < seq.size) (hb : b < seq.size), a < b → seq[a].1 ≠ seq[b].1) :
    ∀ k, (buildSeqMapFromValsAux seq vals i acc).getD k FourVec.x =
      match lookupAlistAux seq k i with
      | some nid => vals.getD nid FourVec.x
      | none => acc.getD k FourVec.x := by
  induction hn : seq.size - i generalizing i acc with
  | zero =>
    have hge : ¬ (i < seq.size) := by omega
    intro k; unfold buildSeqMapFromValsAux lookupAlistAux; simp [hge]
  | succ d ih =>
    have hi : i < seq.size := by omega
    intro k
    unfold buildSeqMapFromValsAux lookupAlistAux
    simp only [hi, ↓reduceDIte]
    rw [ih (i + 1) (acc.insert seq[i].1 (vals.getD seq[i].2 FourVec.x)) (by omega) k]
    by_cases hkeq : seq[i].1 == k
    · have hEq : seq[i].1 = k := beq_iff_eq.mp hkeq
      have hnone : lookupAlistAux seq k (i + 1) = none := by
        have hgo : ∀ m, i < m → lookupAlistAux seq k m = none := by
          intro m hm
          induction hdm : seq.size - m generalizing m with
          | zero =>
            have hge : ¬ (m < seq.size) := by omega
            unfold lookupAlistAux; simp [hge]
          | succ d2 ih2 =>
            have hmlt : m < seq.size := by omega
            unfold lookupAlistAux; simp only [hmlt, ↓reduceDIte]
            have hne : (seq[m].1 == k) = false := by
              cases hmk : (seq[m].1 == k) with
              | false => rfl
              | true =>
                exfalso
                exact huniq i m hi hmlt hm (hEq.trans (beq_iff_eq.mp hmk).symm)
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact ih2 (m + 1) (by omega) (by omega)
        exact hgo (i + 1) (by omega)
      rw [hnone, hashMap_getD_insert]; simp [hkeq]
    · simp only [hkeq, Bool.false_eq_true, ↓reduceIte]
      cases hlook : lookupAlistAux seq k (i + 1) with
      | some v => rfl
      | none => rw [hashMap_getD_insert]; simp [hkeq]

theorem unique_keys_of_buildUniqueMap {α : Type} (arr : Array (String × α))
    (hm : Std.HashMap String α) (h : buildUniqueMap arr = .ok hm) :
    ∀ a b (ha : a < arr.size) (hb : b < arr.size), a < b → arr[a].1 ≠ arr[b].1 := by
  have hAux : ∀ (j : Nat) (acc : Std.HashMap String α),
      buildUniqueMapAux arr j acc = .ok hm →
      (∀ k, acc.contains k = true → ∀ i (hi : i < arr.size), j ≤ i → arr[i].1 ≠ k) ∧
      (∀ a b (ha : a < arr.size) (hb : b < arr.size), j ≤ a → a < b → arr[a].1 ≠ arr[b].1) := by
    intro j
    induction hn : arr.size - j generalizing j with
    | zero =>
      intro acc _; exact ⟨fun _ _ i hi hji => by omega, fun a b ha hb hja hab => by omega⟩
    | succ d ih =>
      intro acc hok
      have hj : j < arr.size := by omega
      unfold buildUniqueMapAux at hok; simp only [hj, ↓reduceDIte] at hok
      split at hok
      · cases hok
      · rename_i hnotCont
        rcases ih (j + 1) (by omega) (acc.insert arr[j].1 arr[j].2) hok with ⟨haccNot, htail⟩
        refine ⟨fun k hk i hi hji => ?_, fun a b ha hb hja hab => ?_⟩
        · by_cases hij : i = j
          · subst hij; intro heq; rw [heq, hk] at hnotCont; exact hnotCont rfl
          · apply haccNot k _ i hi (by omega)
            rw [hashMap_contains_eq, hashMap_get?_insert]
            split
            · rfl
            · rw [← hashMap_contains_eq]; exact hk
        · by_cases haj : a = j
          · subst haj
            have hcontJ : (acc.insert arr[a].1 arr[a].2).contains arr[a].1 = true := by
              rw [hashMap_contains_eq, hashMap_get?_insert]; simp
            exact Ne.symm (haccNot arr[a].1 hcontJ b hb (by omega))
          · exact htail a b ha hb (by omega) hab
  intro a b ha hb hab
  exact (hAux 0 _ h).2 a b ha hb (Nat.zero_le _) hab

theorem halfClockFast_eq_s14NativeHalfClock (m : SvexMachine)
    (seqMap : Std.HashMap String Nat) (paramMap : Std.HashMap String FourVec)
    (hSeq : buildUniqueMap m.seq = .ok seqMap)
    (hParam : buildUniqueMap m.params = .ok paramMap)
    (priorMap : Std.HashMap String FourVec) (priorEnv : SvexEnv)
    (hPrior : ∀ k, priorMap.getD k FourVec.x = priorEnv k)
    (clk rst rx afterp : Bool) :
    let rF := halfClockFast m priorMap clk rst rx
    let rS := s14NativeHalfClock m priorEnv clk rst rx afterp
    rF.1 = evalDag m.nodes (halfClockEnv m priorEnv clk rst rx) ∧
    (∀ k, rF.2.getD k FourVec.x = rS.1 k) := by
  have hParamUniq := unique_keys_of_buildUniqueMap m.params paramMap hParam
  have hSeqUniq := unique_keys_of_buildUniqueMap m.seq seqMap hSeq
  have hEnv : ∀ k,
      ((((buildHalfClockMapAux m.params 0 priorMap).insert svexRxKey (FourVec.ofBool rx))
        |>.insert svexRstKey (FourVec.ofBool rst))
        |>.insert svexCoreClkKey (FourVec.ofBool clk)).getD k FourVec.x =
      halfClockEnv m priorEnv clk rst rx k := by
    intro k
    rw [hashMap_getD_insert, hashMap_getD_insert, hashMap_getD_insert]
    unfold halfClockEnv
    by_cases hc : svexCoreClkKey == k
    · have h1 : k == svexCoreClkKey := by rw [beq_iff_eq] at hc ⊢; exact hc.symm
      simp [hc, h1]
    · have h1 : (k == svexCoreClkKey) = false := by
        cases hk : (k == svexCoreClkKey)
        · rfl
        · exfalso; exact hc (beq_iff_eq.mpr (beq_iff_eq.mp hk).symm)
      simp only [hc, h1, Bool.false_eq_true, ↓reduceIte]
      by_cases hr : svexRstKey == k
      · have h2 : k == svexRstKey := by rw [beq_iff_eq] at hr ⊢; exact hr.symm
        simp [hr, h2]
      · have h2 : (k == svexRstKey) = false := by
          cases hk : (k == svexRstKey)
          · rfl
          · exfalso; exact hr (beq_iff_eq.mpr (beq_iff_eq.mp hk).symm)
        simp only [hr, h2, Bool.false_eq_true, ↓reduceIte]
        by_cases hx : svexRxKey == k
        · have h3 : k == svexRxKey := by rw [beq_iff_eq] at hx ⊢; exact hx.symm
          simp [hx, h3]
        · have h3 : (k == svexRxKey) = false := by
            cases hk : (k == svexRxKey)
            · rfl
            · exfalso; exact hx (beq_iff_eq.mpr (beq_iff_eq.mp hk).symm)
          simp only [hx, h3, Bool.false_eq_true, ↓reduceIte]
          rw [buildHalfClockMapAux_getD m.params 0 priorMap hParamUniq k, hPrior k]
          rfl
  have hVals : (halfClockFast m priorMap clk rst rx).1 =
      evalDag m.nodes (halfClockEnv m priorEnv clk rst rx) :=
    evalDagFast_eq_evalDag m.nodes _ _ hEnv
  refine ⟨hVals, fun k => ?_⟩
  change (buildSeqMapFromValsAux m.seq (halfClockFast m priorMap clk rst rx).1 0 _).getD k FourVec.x = _
  rw [buildSeqMapFromValsAux_getD m.seq _ 0 _ hSeqUniq k, hVals]
  unfold s14NativeHalfClock evalAlistToEnv lookupAlist
  dsimp only
  cases lookupAlistAux m.seq k 0 with
  | some nid => rfl
  | none => rw [hashMap_getD_eq, Std.HashMap.get?_eq_getElem?]; simp

theorem evalProbeBitFast_eq (entries : Array (String × Nat)) (cmap : Std.HashMap String Nat)
    (hMap : buildUniqueMap entries = .ok cmap) (vals : Array FourVec) (pb : SvexProbeBit) :
    evalProbeBitFast cmap vals pb = evalSvexProbeBit (evalAlistToEnv entries vals) pb := by
  induction pb with
  | const v => rfl
  | contact name =>
    unfold evalProbeBitFast evalSvexProbeBit evalAlistToEnv
    rw [buildUniqueMap_ok entries cmap hMap name]
    cases lookupAlist entries name with
    | some nid => rfl
    | none => rw [FourVec.bit_x]
  | and a b iha ihb =>
    unfold evalProbeBitFast evalSvexProbeBit
    rw [iha, ihb]

/-! ### `romRowsToNat` & `checkPromParamsAux` Soundness -/

private theorem nat_testBit_or_shift_low (a b s k : Nat) (hk : k < s) :
    (a ||| (b <<< s)).testBit k = a.testBit k := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  have hge : ¬ (s ≤ k) := by omega
  simp [hge]

private theorem nat_testBit_or_shift_high (a b s k : Nat) (hk : s ≤ k) :
    (a ||| (b <<< s)).testBit k = (a.testBit k || b.testBit (k - s)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  simp [hk]

private theorem nat_testBit_mask (w k : Nat) :
    ((1 <<< w) - 1).testBit k = decide (k < w) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

theorem romRowsToNatAux_testBit (rows : Array Nat) (i acc : Nat)
    (haccHi : ∀ k, i * 256 ≤ k → acc.testBit k = false) :
    ∀ k, (romRowsToNatAux rows i acc).testBit k =
      if k < i * 256 then acc.testBit k
      else if k < rows.size * 256 then (rows.getD (k / 256) 0).testBit (k % 256)
      else false := by
  induction hn : rows.size - i generalizing i acc with
  | zero =>
    have hleSz : rows.size ≤ i := Nat.le_of_sub_eq_zero hn
    have hge : ¬ (i < rows.size) := Nat.not_lt.mpr hleSz
    intro k
    unfold romRowsToNatAux; simp only [hge, ↓reduceDIte]
    by_cases h1 : k < i * 256
    · simp [h1]
    · have hik : i * 256 ≤ k := Nat.le_of_not_lt h1
      have h2 : ¬ (k < rows.size * 256) :=
        Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul_right 256 hleSz) hik)
      simp [h1, h2, haccHi k hik]
  | succ d ih =>
    have hi : i < rows.size := by omega
    unfold romRowsToNatAux; simp only [hi, ↓reduceDIte]
    have hrowHi : ∀ j, 256 ≤ j → (rows[i] &&& ((1 <<< 256) - 1)).testBit j = false := by
      intro j hj
      rw [Nat.testBit_and, nat_testBit_mask 256 j]
      have hlt : ¬ (j < 256) := Nat.not_lt.mpr hj
      simp [hlt]
    have hacc'Hi : ∀ k, (i + 1) * 256 ≤ k → (acc ||| ((rows[i] &&& ((1 <<< 256) - 1)) <<< (i * 256))).testBit k = false := by
      intro k hk
      have h1 : i * 256 ≤ k := Nat.le_trans (Nat.mul_le_mul_right 256 (Nat.le_succ i)) hk
      have h2 : 256 ≤ k - i * 256 := by
        have hmul : (i + 1) * 256 = i * 256 + 256 := Nat.succ_mul i 256
        rw [hmul] at hk
        exact Nat.le_sub_of_add_le' hk
      rw [nat_testBit_or_shift_high acc _ (i * 256) k h1, haccHi k h1, hrowHi (k - i * 256) h2]
      rfl
    intro k
    rw [ih (i + 1) (acc ||| ((rows[i] &&& ((1 <<< 256) - 1)) <<< (i * 256))) hacc'Hi (by omega) k]
    by_cases hlt1 : k < i * 256
    · have hlt2 : k < (i + 1) * 256 := Nat.lt_of_lt_of_le hlt1 (Nat.mul_le_mul_right 256 (Nat.le_succ i))
      simp only [hlt1, hlt2, ↓reduceIte]
      exact nat_testBit_or_shift_low acc _ (i * 256) k hlt1
    · by_cases hlt2 : k < (i + 1) * 256
      · have hlt3 : k < rows.size * 256 := Nat.lt_of_lt_of_le hlt2 (Nat.mul_le_mul_right 256 hi)
        have hge1 : i * 256 ≤ k := Nat.le_of_not_lt hlt1
        simp only [hlt1, hlt2, hlt3, ↓reduceIte]
        rw [nat_testBit_or_shift_high acc _ (i * 256) k hge1, haccHi k hge1, Bool.false_or]
        have hmul : (i + 1) * 256 = i * 256 + 256 := Nat.succ_mul i 256
        have hcol : k - i * 256 < 256 := by rw [hmul] at hlt2; omega
        have hdiv : k / 256 = i := by
          have hkEq : k = (k - i * 256) + 256 * i := by rw [Nat.mul_comm 256 i]; exact (Nat.sub_add_cancel hge1).symm
          rw [hkEq, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hcol, Nat.zero_add]
        have hmod : k % 256 = k - i * 256 := by
          have hkEq : k = (k - i * 256) + 256 * i := by rw [Nat.mul_comm 256 i]; exact (Nat.sub_add_cancel hge1).symm
          rw [hkEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcol, Nat.mul_comm 256 i, Nat.add_sub_cancel]
        rw [hdiv, hmod]
        have hrowBit : (rows[i] &&& ((1 <<< 256) - 1)).testBit (k - i * 256) = rows[i].testBit (k - i * 256) := by
          rw [Nat.testBit_and, nat_testBit_mask 256 (k - i * 256)]
          simp [hcol]
        rw [hrowBit]
        have hget : rows.getD i 0 = rows[i] := by simp [Array.getD, hi]
        rw [hget]
      · simp [hlt1, hlt2]

theorem romRowsToNat_testBit (rows : Array Nat) (k : Nat) (hk : k < rows.size * 256) :
    (romRowsToNat rows).testBit k = (rows.getD (k / 256) 0).testBit (k % 256) := by
  have h := romRowsToNatAux_testBit rows 0 0 (fun j _ => Nat.zero_testBit j) k
  simp only [Nat.zero_mul, Nat.not_lt_zero, ↓reduceIte, hk] at h
  exact h

theorem checkPromParamsAuxNet_sound (roms : Array (Array Nat)) (proms : Array PromCell)
    (paramMap : Std.HashMap String FourVec)
    (i : Nat) (h : checkPromParamsAuxNet roms proms paramMap i = .ok ()) :
    ∀ j (hj : j < proms.size), i ≤ j →
      paramMap.get? (hierToSvar (proms[j].name ++ "/ram_MEM") 0) =
        some (FourVec.ofNat (romRowsToNat (roms.getD proms[j].romIdx #[]))) := by
  induction hn : proms.size - i generalizing i with
  | zero => intro j hj hij; omega
  | succ d ih =>
    have hi : i < proms.size := by omega
    unfold checkPromParamsAuxNet at h; simp only [hi, ↓reduceDIte] at h
    cases hget : paramMap.get? (hierToSvar (proms[i].name ++ "/ram_MEM") 0) with
    | none => rw [hget] at h; cases h
    | some v =>
      rw [hget] at h
      dsimp only at h
      split at h
      · rename_i heq
        have hv : v = FourVec.ofNat (romRowsToNat (roms.getD proms[i].romIdx #[])) :=
          beq_iff_eq.mp heq
        intro j hj hij
        by_cases hji : j = i
        · subst hji; rw [hget, hv]
        · exact ih (i + 1) h (by omega) j hj (by omega)
      · cases h

/-! ## 2. Static `Netlist` Well-Formedness (from `checkNetlistSvexWfNet`), `StateNoZ`, & Unified Step Decomposition -/

theorem svexDffBindings_size_eq_net {net : Netlist} {roms : Array (Array Nat)}
    (hwf : checkNetlistSvexWfNet net roms = true) :
    svexDffBindings.size = net.dffs.size := by
  unfold checkNetlistSvexWfNet at hwf
  simp only [Bool.and_eq_true, beq_iff_eq] at hwf
  exact hwf.1.1.1.1.1.1.1.1.1

theorem netlist_dff_in_bounds {net : Netlist} {roms : Array (Array Nat)}
    (hwf : checkNetlistSvexWfNet net roms = true)
    (i : Nat) (hi : i < net.dffs.size) :
    let d := net.dffs.getD i default
    d.q < net.numWires ∧ d.d < net.numWires ∧
    d.ce < net.numWires ∧ d.ctrl < net.numWires := by
  dsimp only
  have hget : net.dffs.getD i default = net.dffs[i] := by simp [Array.getD, hi]
  rw [hget]
  unfold checkNetlistSvexWfNet at hwf
  simp only [Bool.and_eq_true] at hwf
  have h1 := Array.all_eq_true.mp hwf.1.1.1.1.1.1.1.1.2 i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

theorem netlist_ram16_wf {net : Netlist} {roms : Array (Array Nat)}
    (hwf : checkNetlistSvexWfNet net roms = true)
    (i : Nat) (hi : i < net.ram16s.size) :
    let r := net.ram16s.getD i default
    r.wad.size = 4 ∧ r.di.size = 4 ∧ r.wre < net.numWires ∧
    r.wad.all (· < net.numWires) = true ∧ r.di.all (· < net.numWires) = true := by
  dsimp only
  have hget : net.ram16s.getD i default = net.ram16s[i] := by simp [Array.getD, hi]
  rw [hget]
  unfold checkNetlistSvexWfNet at hwf
  simp only [Bool.and_eq_true] at hwf
  have h1 := Array.all_eq_true.mp hwf.1.1.1.1.1.1.1.2 i hi
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  exact ⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩

theorem netlist_prom_wf {net : Netlist} {roms : Array (Array Nat)}
    (hwf : checkNetlistSvexWfNet net roms = true)
    (i : Nat) (hi : i < net.proms.size) :
    let p := net.proms.getD i default
    (p.bitWidth = 1 ∨ p.bitWidth = 4 ∨ p.bitWidth = 16) ∧
    p.ad.size = 14 ∧ p.dout.size = p.bitWidth ∧ p.romIdx < roms.size ∧
    p.ce < net.numWires ∧ p.rst < net.numWires ∧
    p.ad.all (· < net.numWires) = true ∧ p.dout.all (· < net.numWires) = true ∧
    (roms.getD p.romIdx #[]).size = 64 := by
  dsimp only
  have hget : net.proms.getD i default = net.proms[i] := by simp [Array.getD, hi]
  rw [hget]
  unfold checkNetlistSvexWfNet at hwf
  simp only [Bool.and_eq_true] at hwf
  have h1 := Array.all_eq_true.mp hwf.1.1.1.1.1.1.2 i hi
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  exact ⟨by rcases h1.1.1.1.1.1.1.1.1 with (h0 | h0) | h0 <;> simp [h0],
         h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2, h1.1.1.1.1.1.2,
         h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2, h1.1.1.1.1.2⟩

theorem netlist_sdpb_wf {net : Netlist} {roms : Array (Array Nat)}
    (hwf : checkNetlistSvexWfNet net roms = true)
    (i : Nat) (hi : i < net.sdpbs.size) :
    let s := net.sdpbs.getD i default
    (s.bitWidth = 1 ∨ s.bitWidth = 16 ∨ s.bitWidth = 32) ∧
    s.ada.size = 14 ∧ s.adb.size = 14 ∧ s.di.size = s.bitWidth ∧ s.dout.size = s.bitWidth ∧
    s.cea < net.numWires ∧ s.ceb < net.numWires ∧ s.rst < net.numWires ∧
    s.ada.all (· < net.numWires) = true ∧ s.adb.all (· < net.numWires) = true ∧
    s.di.all (· < net.numWires) = true ∧ s.dout.all (· < net.numWires) = true := by
  dsimp only
  have hget : net.sdpbs.getD i default = net.sdpbs[i] := by simp [Array.getD, hi]
  rw [hget]
  unfold checkNetlistSvexWfNet at hwf
  simp only [Bool.and_eq_true] at hwf
  have h1 := Array.all_eq_true.mp hwf.1.1.1.1.1.2 i hi
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  exact ⟨by rcases h1.1.1.1.1.1.1.1.1.1.1.1 with (h0 | h0) | h0 <;> simp [h0],
         h1.1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.2,
         h1.1.1.1.1.1.1.2, h1.1.1.1.1.1.2, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩

theorem netlist_sdpx9b_wf {net : Netlist} {roms : Array (Array Nat)}
    (hwf : checkNetlistSvexWfNet net roms = true) :
    net.sdpx9bs.size = 1 ∧
    ∀ i (_hi : i < net.sdpx9bs.size),
      let s := net.sdpx9bs.getD i default
      s.ada.size = 14 ∧ s.adb.size = 14 ∧ s.di.size = 9 ∧ s.dout.size = 9 ∧
      s.cea < net.numWires ∧ s.ceb < net.numWires ∧ s.rst < net.numWires ∧
      s.ada.all (· < net.numWires) = true ∧ s.adb.all (· < net.numWires) = true ∧
      s.di.all (· < net.numWires) = true ∧ s.dout.all (· < net.numWires) = true := by
  unfold checkNetlistSvexWfNet at hwf
  simp only [Bool.and_eq_true, beq_iff_eq] at hwf
  refine ⟨hwf.1.1.1.1.2, fun i hi => ?_⟩
  dsimp only
  have hget : net.sdpx9bs.getD i default = net.sdpx9bs[i] := by simp [Array.getD, hi]
  rw [hget]
  have h1 := Array.all_eq_true.mp hwf.1.1.1.2 i hi
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  exact ⟨h1.1.1.1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.2,
         h1.1.1.1.1.1.1.2, h1.1.1.1.1.1.2, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩

theorem netlist_dsp_svex_wf {net : Netlist} {roms : Array (Array Nat)}
    (hwf : checkNetlistSvexWfNet net roms = true) :
    net.dsps.size = 3 ∧
    ∀ i (_hi : i < net.dsps.size),
      let d := net.dsps.getD i default
      d.a.size = d.wa ∧ d.b.size = d.wb ∧ 0 < d.wa ∧ 0 < d.wb ∧ d.wa ≤ 40 ∧ d.wb ≤ 40 ∧
      d.ce < net.numWires ∧ d.rst < net.numWires ∧
      d.a.all (· < net.numWires) = true ∧ d.b.all (· < net.numWires) = true := by
  unfold checkNetlistSvexWfNet at hwf
  simp only [Bool.and_eq_true, beq_iff_eq] at hwf
  refine ⟨hwf.1.1.2, fun i hi => ?_⟩
  dsimp only
  have hget : net.dsps.getD i default = net.dsps[i] := by simp [Array.getD, hi]
  rw [hget]
  have h1 := Array.all_eq_true.mp hwf.1.2 i hi
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  exact ⟨h1.1.1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2,
         h1.1.1.1.1.1.2, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩

theorem netlist_cone_wf (net : Netlist) (roms : Array (Array Nat))
    (hwf : checkNetlistSvexWfNet net roms = true) :
    checkCombSSA net.numWires net.combCells = true ∧
    checkSeedsDisjoint net #[0, 1, 2] = true ∧
    checkAsyncCtrlSingleInv net 1 278 33 = true ∧
    NetlistDspWellFormed net ∧
    2 < net.numWires ∧
    net.numWires ≤ DSP_A_OFF := by
  have hdsp := (netlist_dsp_svex_wf hwf).2
  have hwfDsp : NetlistDspWellFormed net := fun i hi => by
    have h1 := hdsp i hi
    have hget : net.dsps.getD i default = net.dsps[i] := by simp [Array.getD, hi]
    rw [hget] at h1
    exact ⟨h1.1, h1.2.1⟩
  unfold checkNetlistSvexWfNet checkNetlistConeWf at hwf
  unfold DSP_A_OFF
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  exact ⟨hwf.2.1.1.1.1, hwf.2.1.1.1.2, hwf.2.1.1.2, hwfDsp, hwf.2.1.2, hwf.2.2⟩

/-! ### `StateNoZ` (no `.z` bit ever produced by `serviceNetlist`) -/

def ArrayNoZ (arr : Array Bit4) : Prop :=
  ∀ i, arr.getD i .x ≠ .z

def StateNoZ (st : CircuitState) : Prop :=
  ArrayNoZ st.dffs ∧
  (∀ i, ArrayNoZ (st.ram16s.getD i (Bit4.allX 64))) ∧
  (∀ i bw, ArrayNoZ (st.promBps.getD i (Bit4.allX bw))) ∧
  (∀ i bw, ArrayNoZ (st.sdpbs.getD i (sdpbAllX bw)).mem ∧ ArrayNoZ (st.sdpbs.getD i (sdpbAllX bw)).bpReg) ∧
  (∀ i, ArrayNoZ (st.sdpx9bs.getD i sdpx9bAllX).mem ∧ ArrayNoZ (st.sdpx9bs.getD i sdpx9bAllX).bpReg) ∧
  (∀ i wa wb, ArrayNoZ (st.dsps.getD i (dspAllX wa wb)).regA ∧ ArrayNoZ (st.dsps.getD i (dspAllX wa wb)).regB)

theorem arrayNoZ_allX (n : Nat) : ArrayNoZ (Bit4.allX n) := by
  intro i; by_cases h : i < n <;> simp [Bit4.allX, Array.getD, h]

theorem arrayNoZ_replicate (n : Nat) (b : Bit4) (hb : b ≠ .z) : ArrayNoZ (Array.replicate n b) := by
  intro i; by_cases h : i < n <;> simp [Array.getD, h, hb]

theorem arrayNoZ_set! {arr : Array Bit4} (h : ArrayNoZ arr) (idx : Nat) (v : Bit4) (hv : v ≠ .z) :
    ArrayNoZ (arr.set! idx v) := by
  intro i
  by_cases h1 : i = idx
  · subst h1
    by_cases hlt : i < arr.size
    · simp [Array.getD, Array.set!, Array.setIfInBounds, hlt, hv]
    · simp [Array.getD, Array.set!, Array.setIfInBounds, hlt]
  · by_cases hidx : idx < arr.size
    · by_cases hlt : i < arr.size
      · have hi := h i; rw [array_getD_pos _ _ _ hlt] at hi
        rw [array_getD_pos _ _ _ (by simp [Array.set!, Array.setIfInBounds, hidx, hlt])]
        simp only [Array.set!, Array.setIfInBounds, hidx, ↓reduceDIte]
        rw [Array.getElem_set_ne hidx hlt (Ne.symm h1)]
        exact hi
      · rw [array_getD_neg _ _ _ (by simp [Array.set!, Array.setIfInBounds, hidx, hlt])]; decide
    · rw [Array.set!_eq_setIfInBounds]; simp only [Array.setIfInBounds, hidx, ↓reduceDIte]; exact h i

theorem arrayNoZ_ofFn {n : Nat} (f : Fin n → Bit4) (hf : ∀ i, f i ≠ .z) :
    ArrayNoZ (Array.ofFn f) := by
  intro i
  by_cases hlt : i < n
  · simp [Array.getD, hlt, hf ⟨i, hlt⟩]
  · simp [Array.getD, hlt]

theorem natToBits_noZ (w v : Nat) : ArrayNoZ (Bit4.natToBits w v) :=
  arrayNoZ_ofFn _ fun i => by cases v.testBit i.val <;> decide

theorem signedMul4_noZ (wa wb wout : Nat) (a b : Array Bit4) :
    ArrayNoZ (signedMul4 wa wb wout a b) := by
  unfold signedMul4
  cases Bit4.bitsToOptionNat a <;> cases Bit4.bitsToOptionNat b
  · exact arrayNoZ_allX _
  · exact arrayNoZ_allX _
  · exact arrayNoZ_allX _
  · exact natToBits_noZ _ _

theorem setWiresAux_noZ (wires : Array Bit4) (ids : Array WireId) (vals : Array Bit4)
    (i rem : Nat) (hw : ArrayNoZ wires) (hv : ArrayNoZ vals) :
    ArrayNoZ (setWiresAux wires ids vals i rem) := by
  induction rem generalizing wires i with
  | zero => exact hw
  | succ rem ih =>
    unfold setWiresAux
    apply ih _ (i + 1)
    split
    · exact arrayNoZ_set! hw _ _ (hv i)
    · exact hw

theorem setWires_noZ {wires vals : Array Bit4} (ids : Array WireId)
    (hw : ArrayNoZ wires) (hv : ArrayNoZ vals) : ArrayNoZ (setWires wires ids vals) :=
  setWiresAux_noZ wires ids vals 0 _ hw hv

theorem bit4_not_noZ (b : Bit4) : b.not ≠ .z := by cases b <;> decide
theorem bit4_and_noZ (a b : Bit4) : Bit4.and a b ≠ .z := by cases a <;> cases b <;> decide
theorem bit4_or_noZ (a b : Bit4) : Bit4.or a b ≠ .z := by cases a <;> cases b <;> decide
theorem bit4_xor_noZ (a b : Bit4) : Bit4.xor a b ≠ .z := by cases a <;> cases b <;> decide
theorem bit4_mux2_noZ (i0 i1 s : Bit4) : Bit4.mux2 i0 i1 s ≠ .z := by
  unfold Bit4.mux2; cases i0 <;> cases i1 <;> cases s <;> decide
theorem bit4_ite4_noZ (c t e : Bit4) : Bit4.ite4 c t e ≠ .z := bit4_mux2_noZ e t c
theorem bit4_lut2_noZ (m : Nat) (a b : Bit4) : Bit4.lut2 m a b ≠ .z := by
  unfold Bit4.lut2; exact bit4_mux2_noZ _ _ _
theorem bit4_lut3_noZ (m : Nat) (a b c : Bit4) : Bit4.lut3 m a b c ≠ .z := by
  unfold Bit4.lut3; exact bit4_mux2_noZ _ _ _
theorem bit4_lut4_noZ (m : Nat) (a b c d : Bit4) : Bit4.lut4 m a b c d ≠ .z := by
  unfold Bit4.lut4; exact bit4_mux2_noZ _ _ _
theorem evalAlu_noZ (mode : Nat) (i0 i1 i3 cin : Bit4) :
    (evalAlu mode i0 i1 i3 cin).1 ≠ .z ∧ (evalAlu mode i0 i1 i3 cin).2 ≠ .z := by
  unfold evalAlu
  match mode with
  | 0 => dsimp only; exact ⟨bit4_xor_noZ _ _, bit4_ite4_noZ _ _ _⟩
  | 1 => dsimp only; exact ⟨bit4_xor_noZ _ _, bit4_ite4_noZ _ _ _⟩
  | 2 => dsimp only; exact ⟨bit4_xor_noZ _ _, bit4_ite4_noZ _ _ _⟩
  | 3 => dsimp only; exact ⟨bit4_xor_noZ _ _, bit4_ite4_noZ _ _ _⟩
  | _ + 4 => dsimp only; exact ⟨bit4_xor_noZ _ _, bit4_ite4_noZ _ _ _⟩

theorem dffCeStep_noZ {q : Bit4} (hq : q ≠ .z) (d ce : Bit4) : dffCeStep q d ce ≠ .z := by
  unfold dffCeStep; cases ce <;> cases d <;> cases q <;> first | decide | exact hq

theorem dffRstOverride_noZ (rv : Bool) {v : Bit4} (hv : v ≠ .z) (rst : Bit4) :
    dffRstOverride rv v rst ≠ .z := by
  unfold dffRstOverride
  cases rst <;> cases rv <;> cases v <;> first | decide | exact hv

theorem bit4_ofBool_ne_z (b : Bool) : Bit4.ofBool b ≠ .z := by cases b <;> decide

theorem evalCombCell_noZ (st : CircuitState) (hst : StateNoZ st) (wires : Array Bit4)
    (hw : ArrayNoZ wires) (c : CombCell) : ArrayNoZ (evalCombCell st wires c) := by
  cases c with
  | vcc out =>
    unfold evalCombCell; dsimp only; split
    · exact arrayNoZ_set! hw _ _ (by decide)
    · exact hw
  | gnd out =>
    unfold evalCombCell; dsimp only; split
    · exact arrayNoZ_set! hw _ _ (by decide)
    · exact hw
  | buf out inp =>
    unfold evalCombCell; dsimp only; split
    · exact arrayNoZ_set! hw _ _ (hw inp)
    · exact hw
  | inv out inp =>
    unfold evalCombCell; dsimp only; split
    · exact arrayNoZ_set! hw _ _ (bit4_not_noZ _)
    · exact hw
  | lut2 m out i0 i1 =>
    unfold evalCombCell; dsimp only; split
    · exact arrayNoZ_set! hw _ _ (bit4_lut2_noZ _ _ _)
    · exact hw
  | lut3 m out i0 i1 i2 =>
    unfold evalCombCell; dsimp only; split
    · exact arrayNoZ_set! hw _ _ (bit4_lut3_noZ _ _ _ _)
    · exact hw
  | lut4 m out i0 i1 i2 i3 =>
    unfold evalCombCell; dsimp only; split
    · exact arrayNoZ_set! hw _ _ (bit4_lut4_noZ _ _ _ _ _)
    · exact hw
  | mux2 out i0 i1 s =>
    unfold evalCombCell; dsimp only; split
    · exact arrayNoZ_set! hw _ _ (bit4_mux2_noZ _ _ _)
    · exact hw
  | alu mode s co i0 i1 i3 cin =>
    unfold evalCombCell; dsimp only
    have halu := evalAlu_noZ mode (wires.getD i0 .x) (wires.getD i1 .x) (wires.getD i3 .x) (wires.getD cin .x)
    let w1 := if s < wires.size then wires.set! s (evalAlu mode (wires.getD i0 .x) (wires.getD i1 .x) (wires.getD i3 .x) (wires.getD cin .x)).1 else wires
    have hw1 : ArrayNoZ w1 := by
      dsimp only [w1]; split
      · exact arrayNoZ_set! hw _ _ halu.1
      · exact hw
    change ArrayNoZ (if co < w1.size then w1.set! co (evalAlu mode (wires.getD i0 .x) (wires.getD i1 .x) (wires.getD i3 .x) (wires.getD cin .x)).2 else w1)
    split
    · exact arrayNoZ_set! hw1 _ _ halu.2
    · exact hw1
  | mult12 dout a b => exact setWires_noZ dout hw (signedMul4_noZ _ _ _ _ _)
  | ram16Rd ridx dout rad =>
    apply setWires_noZ dout hw
    unfold ram16Read
    cases Bit4.bitsToOptionNat (getWires wires rad) with
    | none => exact arrayNoZ_allX 4
    | some addr =>
      intro i
      have hm := hst.2.1 ridx
      match i with
      | 0 => exact hm ((addr % 16) * 4)
      | 1 => exact hm ((addr % 16) * 4 + 1)
      | 2 => exact hm ((addr % 16) * 4 + 2)
      | 3 => exact hm ((addr % 16) * 4 + 3)
      | k + 4 =>
        have hge : ¬ (k + 4 < 4) := by omega
        simp [Array.getD, hge]
  | mult27Rd didx dout => exact setWires_noZ dout hw (signedMul4_noZ _ _ _ _ _)
  | multAluRd didx dout => exact setWires_noZ dout hw (signedMul4_noZ _ _ _ _ _)

theorem evalCombAll_noZ (net : Netlist) (st : CircuitState) (hst : StateNoZ st)
    (wires : Array Bit4) (hw : ArrayNoZ wires) : ArrayNoZ (evalCombAll net st wires) :=
  array_foldl_inv net.combCells wires (evalCombCell st) ArrayNoZ hw fun a _ _ ha =>
    evalCombCell_noZ st hst a ha _

theorem seedInputs_noZ (wires : Array Bit4) (inputs : Array (WireId × Bit4))
    (hw : ArrayNoZ wires) (hin : ∀ p ∈ inputs.toList, p.2 ≠ .z) :
    ArrayNoZ (seedInputs wires inputs) := by
  unfold seedInputs; rw [← Array.foldl_toList]
  exact list_foldl_inv inputs.toList wires _ ArrayNoZ hw fun a p hp ha => by
    rcases p with ⟨wid, val⟩
    dsimp only
    split
    · exact arrayNoZ_set! ha wid val (hin (wid, val) hp)
    · exact ha

theorem seedDffsAux_noZ (net : Netlist) (st : CircuitState) (hst : StateNoZ st)
    (wires : Array Bit4) (i rem : Nat) (hw : ArrayNoZ wires) :
    ArrayNoZ (seedDffsAux net st wires i rem) := by
  induction rem generalizing wires i with
  | zero => exact hw
  | succ rem ih =>
    unfold seedDffsAux; apply ih _ (i + 1)
    split
    · exact arrayNoZ_set! hw _ _ (hst.1 i)
    · exact hw

theorem seedPromsAux_noZ (net : Netlist) (st : CircuitState) (hst : StateNoZ st)
    (wires : Array Bit4) (i rem : Nat) (hw : ArrayNoZ wires) :
    ArrayNoZ (seedPromsAux net st wires i rem) := by
  induction rem generalizing wires i with
  | zero => exact hw
  | succ rem ih =>
    unfold seedPromsAux
    exact ih _ (i + 1) (setWires_noZ _ hw (hst.2.2.1 i _))

theorem seedSdpbsAux_noZ (net : Netlist) (st : CircuitState) (hst : StateNoZ st)
    (wires : Array Bit4) (i rem : Nat) (hw : ArrayNoZ wires) :
    ArrayNoZ (seedSdpbsAux net st wires i rem) := by
  induction rem generalizing wires i with
  | zero => exact hw
  | succ rem ih =>
    unfold seedSdpbsAux
    exact ih _ (i + 1) (setWires_noZ _ hw (hst.2.2.2.1 i _).2)

theorem seedSdpx9bsAux_noZ (net : Netlist) (st : CircuitState) (hst : StateNoZ st)
    (wires : Array Bit4) (i rem : Nat) (hw : ArrayNoZ wires) :
    ArrayNoZ (seedSdpx9bsAux net st wires i rem) := by
  induction rem generalizing wires i with
  | zero => exact hw
  | succ rem ih =>
    unfold seedSdpx9bsAux
    exact ih _ (i + 1) (setWires_noZ _ hw (hst.2.2.2.2.1 i).2)

theorem applyAsyncPass_noZ (net : Netlist) (st : CircuitState) (hst : StateNoZ st) (wires : Array Bit4) :
    StateNoZ (applyAsyncPass net st wires) := by
  refine ⟨arrayNoZ_ofFn _ fun i => ?_, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
  dsimp only
  cases (net.dffs[i]!).kind with
  | dffce => exact dffRstOverride_noZ false (hst.1 i.val) _
  | dffpe => exact dffRstOverride_noZ true (hst.1 i.val) _
  | dffre | dffse => exact hst.1 i.val

theorem sdpbWriteRangeAux_noZ (mem di : Array Bit4) (base diOff k rem : Nat)
    (hm : ArrayNoZ mem) (hdi : ArrayNoZ di) :
    ArrayNoZ (sdpbWriteRangeAux mem base di diOff k rem) := by
  induction rem generalizing mem k with
  | zero => exact hm
  | succ rem ih =>
    unfold sdpbWriteRangeAux; apply ih _ (k + 1)
    split
    · exact arrayNoZ_set! hm _ _ (hdi _)
    · exact hm

theorem sdpbInvalidateRangeAux_noZ (mem : Array Bit4) (base k rem : Nat) (hm : ArrayNoZ mem) :
    ArrayNoZ (sdpbInvalidateRangeAux mem base k rem) := by
  induction rem generalizing mem k with
  | zero => exact hm
  | succ rem ih =>
    unfold sdpbInvalidateRangeAux; apply ih _ (k + 1)
    split
    · exact arrayNoZ_set! hm _ _ (by decide)
    · exact hm

theorem sdpbByteStep_noZ (mem di : Array Bit4) (base : Nat) (en : Bit4) (bi : Nat)
    (hm : ArrayNoZ mem) (hdi : ArrayNoZ di) :
    ArrayNoZ (sdpbByteStep mem base di en bi) := by
  unfold sdpbByteStep
  cases en with
  | zero => exact hm
  | one => exact sdpbWriteRangeAux_noZ mem di _ _ 0 8 hm hdi
  | x | z => exact sdpbInvalidateRangeAux_noZ mem _ 0 8 hm

theorem getWires_noZ (wires : Array Bit4) (ids : Array WireId) (hw : ArrayNoZ wires) :
    ArrayNoZ (getWires wires ids) := by
  intro i
  by_cases hlt : i < ids.size
  · rw [array_getD_pos _ _ _ (by simp [getWires, hlt])]
    simp only [getWires, Array.getElem_map]
    exact hw ids[i]
  · rw [array_getD_neg _ _ _ (by simp [getWires, hlt])]; decide

private theorem sdpbNext_noZ (cell : SdpbCell) (s : SdpbState) (preW : Array Bit4)
    (hm : ArrayNoZ s.mem) (hbp : ArrayNoZ s.bpReg) (hw : ArrayNoZ preW) :
    let s' := sdpbNext cell.bitWidth s (preW.getD cell.cea .x) (preW.getD cell.ceb .x)
      (preW.getD cell.rst .x) (getWires preW cell.ada) (getWires preW cell.adb) (getWires preW cell.di)
    ArrayNoZ s'.mem ∧ ArrayNoZ s'.bpReg := by
  dsimp only
  unfold sdpbNext
  have hdi := getWires_noZ preW cell.di hw
  constructor
  · dsimp only
    cases preW.getD cell.cea .x with
    | zero => exact hm
    | one =>
      dsimp only
      split
      · cases Bit4.bitsToOptionNat (getWires preW cell.ada) with
        | none => exact arrayNoZ_allX 16384
        | some adVal =>
          dsimp only
          by_cases hlt : (adVal &&& 0x3FFF) < s.mem.size
          · simp only [hlt, ↓reduceIte]
            exact arrayNoZ_set! hm _ _ (hdi 0)
          · simp only [hlt, ↓reduceIte]
            exact hm
      · cases Bit4.bitsToOptionNat ((getWires preW cell.ada).extract 4 14) with
        | none => exact arrayNoZ_allX 16384
        | some hi =>
          exact sdpbByteStep_noZ _ _ _ _ _ (sdpbByteStep_noZ _ _ _ _ _ hm hdi) hdi
      · cases Bit4.bitsToOptionNat ((getWires preW cell.ada).extract 5 14) with
        | none => exact arrayNoZ_allX 16384
        | some hi =>
          exact sdpbByteStep_noZ _ _ _ _ _
            (sdpbByteStep_noZ _ _ _ _ _
              (sdpbByteStep_noZ _ _ _ _ _
                (sdpbByteStep_noZ _ _ _ _ _ hm hdi) hdi) hdi) hdi
      · exact arrayNoZ_allX 16384
    | x | z => exact arrayNoZ_allX 16384
  · dsimp only
    cases preW.getD cell.rst .x with
    | one => exact arrayNoZ_replicate _ .zero (by decide)
    | zero =>
      cases preW.getD cell.ceb .x with
      | zero => exact hbp
      | one =>
        unfold sdpbReadBits
        cases Bit4.bitsToOptionNat (getWires preW cell.adb) with
        | none => exact arrayNoZ_allX _
        | some _ => exact arrayNoZ_ofFn _ fun _ => hm _
      | x | z => exact arrayNoZ_allX _
    | x | z => exact arrayNoZ_allX _

private theorem sdpx9bNext_noZ (cell : Sdpx9bCell) (s : Sdpx9bState) (preW : Array Bit4)
    (hm : ArrayNoZ s.mem) (hbp : ArrayNoZ s.bpReg) (hw : ArrayNoZ preW) :
    let s' := sdpx9bNext s (preW.getD cell.cea .x) (preW.getD cell.ceb .x)
      (preW.getD cell.rst .x) (getWires preW cell.ada) (getWires preW cell.adb) (getWires preW cell.di)
    ArrayNoZ s'.mem ∧ ArrayNoZ s'.bpReg := by
  dsimp only
  unfold sdpx9bNext
  have hdi := getWires_noZ preW cell.di hw
  constructor
  · dsimp only
    cases preW.getD cell.cea .x with
    | zero => exact hm
    | one =>
      cases Bit4.bitsToOptionNat ((getWires preW cell.ada).extract 3 14) with
      | none => exact arrayNoZ_allX 18432
      | some _ => exact sdpbWriteRangeAux_noZ s.mem (getWires preW cell.di) _ 0 0 9 hm hdi
    | x | z => exact arrayNoZ_allX 18432
  · dsimp only
    cases preW.getD cell.rst .x with
    | one => exact arrayNoZ_replicate _ .zero (by decide)
    | zero =>
      cases preW.getD cell.ceb .x with
      | zero => exact hbp
      | one =>
        cases Bit4.bitsToOptionNat ((getWires preW cell.adb).extract 3 14) with
        | none => exact arrayNoZ_allX 9
        | some _ => exact arrayNoZ_ofFn _ fun _ => hm _
      | x | z => exact arrayNoZ_allX 9
    | x | z => exact arrayNoZ_allX 9

theorem stepSeqEdge_noZ (net : Netlist) (roms : Array (Array Nat))
    (st : CircuitState) (hst : StateNoZ st) (preW : Array Bit4) (hw : ArrayNoZ preW) :
    StateNoZ (stepSeqEdge net roms st preW false) := by
  unfold stepSeqEdge; simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨arrayNoZ_ofFn _ fun i => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · split
    · cases (net.dffs[i]!).kind with
      | dffre => exact dffRstOverride_noZ false (dffCeStep_noZ (hst.1 i.val) _ _) _
      | dffse => exact dffRstOverride_noZ true (dffCeStep_noZ (hst.1 i.val) _ _) _
      | dffce => exact dffRstOverride_noZ false (dffCeStep_noZ (hst.1 i.val) _ _) _
      | dffpe => exact dffRstOverride_noZ true (dffCeStep_noZ (hst.1 i.val) _ _) _
    · cases (net.dffs[i]!).kind with
      | dffce => exact dffRstOverride_noZ false (hst.1 i.val) _
      | dffpe => exact dffRstOverride_noZ true (hst.1 i.val) _
      | dffre | dffse => exact hst.1 i.val
  · intro i
    by_cases hi : i < net.ram16s.size
    · rw [array_getD_pos _ _ _ (by simp [hi]), Array.getElem_ofFn]
      unfold ram16Write
      cases preW.getD _ .x with
      | zero => exact hst.2.1 i
      | one =>
        cases Bit4.bitsToOptionNat _ with
        | none => exact arrayNoZ_allX 64
        | some addr =>
          have hdi := getWires_noZ preW (net.ram16s[i]!).di hw
          exact arrayNoZ_set! (arrayNoZ_set! (arrayNoZ_set! (arrayNoZ_set! (hst.2.1 i) _ _ (hdi 0)) _ _ (hdi 1)) _ _ (hdi 2)) _ _ (hdi 3)
      | x | z => exact arrayNoZ_allX 64
    · rw [array_getD_neg _ _ _ (by simp [hi])]
      exact arrayNoZ_allX 64
  · intro i bw
    by_cases hi : i < net.proms.size
    · rw [array_getD_pos _ _ _ (by simp [hi]), Array.getElem_ofFn]
      unfold promNext
      cases preW.getD _ .x with
      | one => exact arrayNoZ_replicate _ .zero (by decide)
      | zero =>
        cases preW.getD _ .x with
        | zero => exact hst.2.2.1 i _
        | one =>
          unfold promLookup
          cases Bit4.bitsToOptionNat _ with
          | none => exact arrayNoZ_allX _
          | some _ => exact arrayNoZ_ofFn _ fun _ => bit4_ofBool_ne_z _
        | x | z => exact arrayNoZ_allX _
      | x | z => exact arrayNoZ_allX _
    · rw [array_getD_neg _ _ _ (by simp [hi])]
      exact arrayNoZ_allX bw
  · intro i bw
    by_cases hi : i < net.sdpbs.size
    · rw [array_getD_pos _ _ _ (by simp [hi]), Array.getElem_ofFn]
      have h1 := hst.2.2.2.1 i (net.sdpbs[i]!).bitWidth
      exact sdpbNext_noZ (net.sdpbs[i]!) _ preW h1.1 h1.2 hw
    · rw [array_getD_neg _ _ _ (by simp [hi])]
      exact ⟨arrayNoZ_allX 16384, arrayNoZ_allX bw⟩
  · intro i
    by_cases hi : i < net.sdpx9bs.size
    · rw [array_getD_pos _ _ _ (by simp [hi]), Array.getElem_ofFn]
      have h1 := hst.2.2.2.2.1 i
      exact sdpx9bNext_noZ (net.sdpx9bs[i]!) _ preW h1.1 h1.2 hw
    · rw [array_getD_neg _ _ _ (by simp [hi])]
      exact ⟨arrayNoZ_allX 18432, arrayNoZ_allX 9⟩
  · intro i wa wb
    by_cases hi : i < net.dsps.size
    · rw [array_getD_pos _ _ _ (by simp [hi]), Array.getElem_ofFn]
      unfold dspNext
      have hd := hst.2.2.2.2.2 i (net.dsps[i]!).wa (net.dsps[i]!).wb
      cases preW.getD _ .x with
      | one => exact ⟨arrayNoZ_replicate _ .zero (by decide), arrayNoZ_replicate _ .zero (by decide)⟩
      | zero =>
        cases preW.getD _ .x with
        | zero => exact hd
        | one => exact ⟨getWires_noZ preW _ hw, getWires_noZ preW _ hw⟩
        | x | z => exact ⟨arrayNoZ_allX _, arrayNoZ_allX _⟩
      | x | z => exact ⟨arrayNoZ_allX _, arrayNoZ_allX _⟩
    · rw [array_getD_neg _ _ _ (by simp [hi])]
      exact ⟨arrayNoZ_allX wa, arrayNoZ_allX wb⟩

theorem serviceInputs_noZ (rst rx : Bool) :
    ∀ p ∈ (AssertedReset.serviceInputs rst rx).toList, p.2 ≠ .z := by
  intro p hp
  unfold AssertedReset.serviceInputs at hp
  change p ∈ [(wire_service_rst_n, Bit4.ofBool rst), (wire_uart_rx_d, Bit4.ofBool rx), (wire_core_clk, Bit4.zero)] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · cases rst <;> decide
  · cases rx <;> decide
  · decide

theorem svcInputs_noZ (rst rx : Bool) :
    ∀ p ∈ (svcInputs rst rx).toList, p.2 ≠ .z := by
  intro p hp
  unfold svcInputs at hp
  change p ∈ [(0, Bit4.zero), (1, Bit4.ofBool rst), (2, Bit4.ofBool rx)] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · decide
  · cases rst <;> decide
  · cases rx <;> decide

theorem evalCombWithInputs_noZ (net : Netlist) (st : CircuitState) (hst : StateNoZ st)
    (inputs : Array (WireId × Bit4)) (hin : ∀ p ∈ inputs.toList, p.2 ≠ .z) :
    let r := evalCombWithInputs net st inputs
    StateNoZ r.1 ∧ ArrayNoZ r.2 := by
  unfold evalCombWithInputs
  have hAsync : StateNoZ (applyAsyncPass net st
      (evalCombAll net st (seedDffs net st (seedInputs (Bit4.allX net.numWires) inputs)))) :=
    applyAsyncPass_noZ net st hst _
  refine ⟨hAsync, evalCombAll_noZ net _ hAsync _ ?_⟩
  exact seedSdpx9bsAux_noZ net _ hAsync _ 0 _
    (seedSdpbsAux_noZ net _ hAsync _ 0 _
      (seedPromsAux_noZ net _ hAsync _ 0 _
        (seedDffsAux_noZ net _ hAsync _ 0 _
          (seedInputs_noZ _ inputs (arrayNoZ_allX _) hin))))

theorem evalObservedRise_noZ (net : Netlist) (roms : Array (Array Nat))
    (st : CircuitState) (hst : StateNoZ st) (rst rx : Bool) :
    let r := evalObservedRise net roms st (AssertedReset.serviceInputs rst rx)
    StateNoZ r.1 ∧ ArrayNoZ r.2.1 ∧ ArrayNoZ r.2.2 := by
  unfold evalObservedRise
  have h1 := evalCombWithInputs_noZ net st hst (AssertedReset.serviceInputs rst rx) (serviceInputs_noZ rst rx)
  have h2 := stepSeqEdge_noZ net roms _ h1.1 _ h1.2
  have h3 := evalCombWithInputs_noZ net _ h2 (AssertedReset.serviceInputs rst rx) (serviceInputs_noZ rst rx)
  exact ⟨h3.1, h1.2, h3.2⟩

private theorem allXState_shape (net : Netlist) : StateShape net (allXState net) := by
  unfold StateShape allXState
  refine ⟨by simp [Bit4.allX], by simp, fun i hi => by simp [Bit4.allX],
    by simp, fun i h1 h2 => by simp [Bit4.allX],
    by simp, fun i h1 h2 => by simp [sdpbAllX, Bit4.allX],
    by simp, fun i hi => by simp [sdpx9bAllX, Bit4.allX],
    by simp, fun i h1 h2 => by simp [dspAllX, Bit4.allX]⟩

private theorem coldLeanState_shape_aux (net : Netlist) (st : CircuitState)
    (h : StateShape net st) (b1 : Bool) :
    StateShape net { st with dffs := st.dffs.set! 279 (Bit4.ofBool b1) } :=
  ⟨by simpa using h.1, h.2⟩

theorem coldLeanStateNet_shape (net : Netlist) (b1 : Bool) : StateShape net (coldLeanStateNet net b1) :=
  coldLeanState_shape_aux net (allXState net) (allXState_shape net) b1

theorem allXState_noZ (net : Netlist) : StateNoZ (allXState net) := by
  unfold allXState
  refine ⟨arrayNoZ_allX _,
    fun i => by
      by_cases h : i < net.ram16s.size
      · rw [array_getD_pos _ _ _ (by simp [h])]; simp [arrayNoZ_allX]
      · rw [array_getD_neg _ _ _ (by simp [h])]; exact arrayNoZ_allX 64,
    fun i bw => by
      by_cases h : i < net.proms.size
      · rw [array_getD_pos _ _ _ (by simp [h])]; simp [arrayNoZ_allX]
      · rw [array_getD_neg _ _ _ (by simp [h])]; exact arrayNoZ_allX bw,
    fun i bw => by
      by_cases h : i < net.sdpbs.size
      · rw [array_getD_pos _ _ _ (by simp [h])]; simp [sdpbAllX, arrayNoZ_allX]
      · rw [array_getD_neg _ _ _ (by simp [h])]; exact ⟨arrayNoZ_allX 16384, arrayNoZ_allX bw⟩,
    fun i => by
      by_cases h : i < net.sdpx9bs.size
      · rw [array_getD_pos _ _ _ (by simp [h])]; simp [sdpx9bAllX, arrayNoZ_allX]
      · rw [array_getD_neg _ _ _ (by simp [h])]; exact ⟨arrayNoZ_allX 18432, arrayNoZ_allX 9⟩,
    fun i wa wb => by
      by_cases h : i < net.dsps.size
      · rw [array_getD_pos _ _ _ (by simp [h])]; simp [dspAllX, arrayNoZ_allX]
      · rw [array_getD_neg _ _ _ (by simp [h])]; exact ⟨arrayNoZ_allX wa, arrayNoZ_allX wb⟩⟩

private theorem coldLeanState_noZ_aux (st : CircuitState) (h : StateNoZ st) (b1 : Bool) :
    StateNoZ { st with dffs := st.dffs.set! 279 (Bit4.ofBool b1) } :=
  ⟨arrayNoZ_set! h.1 279 (Bit4.ofBool b1) (bit4_ofBool_ne_z b1), h.2⟩

theorem coldLeanStateNet_noZ (net : Netlist) (b1 : Bool) : StateNoZ (coldLeanStateNet net b1) :=
  coldLeanState_noZ_aux (allXState net) (allXState_noZ net) b1

/-! ### `LeanAsyncResetConsistent` & Unified `evalObservedRise` Step Decomposition -/

def AsyncResetConsistent (net : Netlist) (st : CircuitState) : Prop :=
  ∀ i (_hi : i < net.dffs.size),
    match (net.dffs.getD i default).kind with
    | .dffce => st.dffs.getD i .x = .zero
    | .dffpe => st.dffs.getD i .x = .one
    | _      => True

abbrev LeanAsyncResetConsistent (st : CircuitState) : Prop :=
  AsyncResetConsistent serviceNetlist st

private theorem foldlM_mark_in_bounds_local (ws : List WireId) (m m' : Array Bool)
    (h : ws.foldlM (fun seen w => if w < seen.size && !seen.getD w false then some (seen.set! w true) else none) m = some m') :
    ws.Nodup ∧ (∀ w ∈ ws, w < m.size ∧ m.getD w false = false) := by
  induction ws generalizing m with
  | nil => exact ⟨List.nodup_nil, fun _ hw => nomatch hw⟩
  | cons x xs ih =>
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨m1, hm1, hrest⟩
    split at hm1
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      simp only [Option.some.injEq] at hm1; subst hm1
      rcases ih (m.set! x true) hrest with ⟨hnd, hall⟩
      have hnotMem : x ∉ xs := fun hx => by
        have h1 := (hall x hx).2
        simp [Array.getD, Array.set!, Array.setIfInBounds, hcond.1] at h1
      refine ⟨List.nodup_cons.mpr ⟨hnotMem, hnd⟩, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact hcond
      · have h1 := hall w hmem
        have hne : w ≠ x := fun heq => hnotMem (heq ▸ hmem)
        have hwLt : w < m.size := by simpa using h1.1
        refine ⟨hwLt, ?_⟩
        have h2 := h1.2
        rw [array_getD_pos _ _ _ (by simp [Array.set!, Array.setIfInBounds, hcond.1, hwLt])] at h2
        simp only [Array.set!, Array.setIfInBounds, hcond.1, ↓reduceDIte] at h2
        rw [Array.getElem_set_ne hcond.1 hwLt hne.symm] at h2
        rw [array_getD_pos _ _ _ hwLt]; exact h2
    · cases hm1

def dffAsyncResetVal (k : DffKind) (q : Bit4) : Bit4 :=
  match k with
  | .dffce => .zero
  | .dffpe => .one
  | _      => q

/-- Generic `rst = false` async reset theorem (proved for ANY `net : Netlist` so `serviceNetlist` is NEVER unfolded!). -/
theorem evalCombWithInputs_rstFalse_generic (net : Netlist)
    (hssa : checkCombSSA net.numWires net.combCells = true)
    (hdisj : checkSeedsDisjoint net #[0, 1, 2] = true)
    (hasync : checkAsyncCtrlSingleInv net 1 278 33 = true)
    (hnw : 2 < net.numWires)
    (st : CircuitState) (rx : Bool) :
    let r := evalCombWithInputs net st (svcInputs false rx)
    r.1.ram16s = st.ram16s ∧
    r.1.promBps = st.promBps ∧
    r.1.sdpbs = st.sdpbs ∧
    r.1.sdpx9bs = st.sdpx9bs ∧
    r.1.dsps = st.dsps ∧
    (∀ i (_hi : i < net.dffs.size),
      r.1.dffs.getD i .x = dffAsyncResetVal (net.dffs.getD i default).kind (st.dffs.getD i .x)) ∧
    AsyncResetConsistent net r.1 ∧
    r.2 = evalCombAll net r.1 (seedAll net r.1 (svcInputs false rx)) := by
  have hDisjFact : (combDrivenMask net.numWires net.combCells).getD 1 false = false ∧
      ∀ k (hk : k < net.dffs.size), net.dffs[k].q ≠ 1 := by
    unfold checkSeedsDisjoint at hdisj
    rcases Option.isSome_iff_exists.mp hdisj with ⟨mEnd, hmEnd⟩
    have hL : (allSeededWires net #[0, 1, 2]).toList.foldlM
        (fun seen w => if w < seen.size && !seen.getD w false then some (seen.set! w true) else none)
        (combDrivenMask net.numWires net.combCells) = some mEnd := by
      simpa [Array.foldlM_toList] using hmEnd
    rcases foldlM_mark_in_bounds_local _ _ _ hL with ⟨hnd, hall⟩
    have hfa_app : ∀ {α : Type} (xs : List α) (f : α → Array WireId) (init : Array WireId),
        (xs.foldl (fun acc a => acc ++ f a) init).toList =
        init.toList ++ (xs.foldl (fun acc a => acc ++ f a) #[]).toList := by
      intro α xs f; induction xs with
      | nil => intro init; simp
      | cons x rest ih => intro init; simp only [List.foldl_cons]; rw [ih (init ++ f x), ih (#[] ++ f x)]; simp [List.append_assoc]
    have hndAll : #[0, 1, 2].toList ++ (net.dffs.map (·.q)).toList ++
        (net.proms.foldl (fun acc p => acc ++ p.dout) #[]).toList ++
        (net.sdpbs.foldl (fun acc s => acc ++ s.dout) #[]).toList ++
        (net.sdpx9bs.foldl (fun acc s => acc ++ s.dout) #[]).toList =
        (allSeededWires net #[0, 1, 2]).toList := by
      unfold allSeededWires
      rw [← Array.foldl_toList, hfa_app, ← Array.foldl_toList, hfa_app, ← Array.foldl_toList, hfa_app]
      simp [List.append_assoc]
    refine ⟨(hall 1 (by rw [← hndAll]; simp)).2, fun k hk heq => ?_⟩
    rw [← hndAll] at hnd
    have hnd' : (#[0, 1, 2].toList ++ (net.dffs.map DffCell.q).toList).Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd).1).1).1
    have h2 : 1 ∈ (net.dffs.map DffCell.q).toList := by
      rw [← heq]; exact Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨net.dffs[k], Array.getElem_mem hk, rfl⟩)
    exact (List.nodup_append.mp hnd').2.2 1 (by simp) 1 h2 rfl
  have hP1Sz : (seedDffs net st (seedInputs (Bit4.allX net.numWires) (svcInputs false rx))).size = net.numWires := by
    unfold seedDffs
    have h1 : ∀ (s : CircuitState) (w : Array Bit4) (i rem : Nat), (seedDffsAux net s w i rem).size = w.size := by
      intro s w i rem; induction rem generalizing w i with
      | zero => rfl | succ r ih => unfold seedDffsAux; rw [ih]; split <;> simp
    have h2 : ∀ (w : Array Bit4) (ins : Array (WireId × Bit4)), (seedInputs w ins).size = w.size := by
      intro w ins; unfold seedInputs; rw [← Array.foldl_toList]; generalize ins.toList = ls
      induction ls generalizing w with | nil => rfl | cons p ps ih => simp only [List.foldl_cons]; rw [ih]; split <;> simp
    rw [h1, h2]; simp [Bit4.allX]
  have hw0_1 : (evalCombAll net st (seedDffs net st (seedInputs (Bit4.allX net.numWires) (svcInputs false rx)))).getD 1 .x = .zero := by
    have hSsa := evalCombAll_ssa net hssa st _ hP1Sz
    dsimp only at hSsa
    rw [hSsa.2.1 1 hDisjFact.1]
    have hDffOther : ∀ (w : Array Bit4) (i rem : Nat), i + rem ≤ net.dffs.size →
        (seedDffsAux net st w i rem).getD 1 .x = w.getD 1 .x := by
      intro w i rem hrem
      induction rem generalizing w i with
      | zero => rfl
      | succ r ih =>
        unfold seedDffsAux; rw [ih _ (i + 1) (by omega)]
        have hi : i < net.dffs.size := by omega
        have hq : (net.dffs.getD i default).q = net.dffs[i].q := by simp [Array.getD, hi]
        have hne : net.dffs[i].q ≠ 1 := hDisjFact.2 i hi
        rw [hq]
        by_cases hlt : net.dffs[i].q < w.size
        · simp only [hlt, ↓reduceIte]
          by_cases h1 : 1 < w.size
          · rw [array_getD_pos _ _ _ (by simp [Array.set!, Array.setIfInBounds, hlt, h1]),
                array_getD_pos _ _ _ h1]
            simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]
            exact Array.getElem_set_ne hlt h1 hne
          · rw [array_getD_neg _ _ _ (by simp [Array.set!, Array.setIfInBounds, hlt, h1]),
                array_getD_neg _ _ _ h1]
        · simp [hlt]
    unfold seedDffs; rw [hDffOther _ 0 net.dffs.size (by omega)]
    have hnw0 : 0 < net.numWires := by omega
    have hnw1 : 1 < net.numWires := by omega
    have hnw2 : 2 < net.numWires := hnw
    unfold svcInputs seedInputs; rw [← Array.foldl_toList]
    have hfold : ([(0, Bit4.zero), (1, Bit4.ofBool false), (2, Bit4.ofBool rx)].foldl
        (fun acc p => if p.1 < acc.size then acc.set! p.1 p.2 else acc)
        (Bit4.allX net.numWires)).getD 1 .x = .zero := by
      simp only [List.foldl_cons, List.foldl_nil, Bit4.allX, Array.size_replicate,
                 hnw0, hnw1, hnw2, ↓reduceIte, Array.size_set!, Bit4.ofBool]
      rw [array_getD_pos _ _ _ (by simp [hnw1])]
      simp only [Array.set!, Array.setIfInBounds, Array.size_set, Array.size_replicate, hnw0, hnw1, hnw2, ↓reduceDIte]
      rw [Array.getElem_set_ne (by simp [hnw2]) (by simp [hnw1]) (by omega), Array.getElem_set_self]
    exact hfold
  have hw0_278 : (evalCombAll net st (seedDffs net st (seedInputs (Bit4.allX net.numWires) (svcInputs false rx)))).getD 278 .x = .one := by
    have hSsa := evalCombAll_ssa net hssa st _ hP1Sz
    dsimp only at hSsa
    unfold checkAsyncCtrlSingleInv at hasync
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hasync
    have h33Lt := hasync.1.1
    have hCell33 : net.combCells[33] = .inv 278 1 := by
      have hget : net.combCells.getD 33 (.gnd 0) = net.combCells[33] := by simp [Array.getD, h33Lt]
      rw [hget] at hasync; exact combCellBeq_eq hasync.1.2
    have hEq33 := hSsa.2.2 33 h33Lt
    rw [hCell33] at hEq33
    simp only [CombCellEq, hw0_1] at hEq33
    exact hEq33
  unfold checkAsyncCtrlSingleInv at hasync
  simp only [Bool.and_eq_true] at hasync
  have hDffCtrl := hasync.2
  have hDffEq : ∀ i (_hi : i < net.dffs.size),
      (applyAsyncPass net st
        (evalCombAll net st (seedDffs net st (seedInputs (Bit4.allX net.numWires) (svcInputs false rx))))).dffs.getD i .x =
      dffAsyncResetVal (net.dffs.getD i default).kind (st.dffs.getD i .x) := by
    intro i hi
    have hget : net.dffs.getD i default = net.dffs[i] := by simp [Array.getD, hi]
    rw [hget]
    unfold applyAsyncPass
    rw [array_getD_pos _ _ _ (by simp [hi]), Array.getElem_ofFn]
    have hdi : net.dffs[(⟨i, hi⟩ : Fin net.dffs.size)]! = net.dffs[i] := getElem!_pos net.dffs i hi
    rw [hdi]
    dsimp only
    have hd := Array.all_eq_true.mp hDffCtrl i hi
    simp only [Bool.and_eq_true] at hd
    cases hk : net.dffs[i].kind with
    | dffre | dffse => rfl
    | dffce =>
      have hctrl : net.dffs[i].ctrl = 278 := by
        have h2 := hd.2; rw [hk] at h2
        simp only [show (DffKind.dffce == DffKind.dffce) = true from rfl, Bool.true_or, ↓reduceIte, beq_iff_eq] at h2
        exact h2
      rw [hctrl, hw0_278]; rfl
    | dffpe =>
      have hctrl : net.dffs[i].ctrl = 278 := by
        have h2 := hd.2; rw [hk] at h2
        simp only [show (DffKind.dffpe == DffKind.dffpe) = true from rfl, Bool.or_true, ↓reduceIte, beq_iff_eq] at h2
        exact h2
      rw [hctrl, hw0_278]; rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, hDffEq, ?_, rfl⟩
  unfold AsyncResetConsistent
  intro i hi
  have h1 := hDffEq i hi
  cases hk : (net.dffs.getD i default).kind <;> rw [hk] at h1 <;> dsimp only [dffAsyncResetVal] at h1 <;> first | trivial | exact h1

theorem applyAsyncPass_rstFalse_id_generic (net : Netlist)
    (hssa : checkCombSSA net.numWires net.combCells = true)
    (hdisj : checkSeedsDisjoint net #[0, 1, 2] = true)
    (hasync : checkAsyncCtrlSingleInv net 1 278 33 = true)
    (hnw : 2 < net.numWires)
    (st : CircuitState) (hsh : StateShape net st) (hc : AsyncResetConsistent net st) (rx : Bool) :
    (evalCombWithInputs net st (svcInputs false rx)).1 = st := by
  have hr := evalCombWithInputs_rstFalse_generic net hssa hdisj hasync hnw st rx
  dsimp only at hr
  cases st with
  | mk dffs ram16s promBps sdpbs sdpx9bs dsps =>
    cases hr1 : (evalCombWithInputs net ⟨dffs, ram16s, promBps, sdpbs, sdpx9bs, dsps⟩ (svcInputs false rx)).1 with
    | mk d1 r1 p1 s1 x1 ds1 =>
      rw [hr1] at hr
      rcases hr with ⟨rfl, rfl, rfl, rfl, rfl, hdeq, _, _⟩
      congr 1
      have hsz1 : d1.size = net.dffs.size := by
        have hsh1 : StateShape net ⟨d1, r1, p1, s1, x1, ds1⟩ := by
          rw [← hr1]; unfold evalCombWithInputs; exact applyAsyncPass_shape net hsh _
        exact hsh1.1
      apply Array.ext
      · rw [hsz1, hsh.1]
      · intro i h1 h2
        have hi : i < net.dffs.size := hsz1 ▸ h1
        have h3 := hdeq i hi
        have h4 := hc i hi
        rw [array_getD_pos _ _ _ h1] at h3
        rw [array_getD_pos _ _ _ h2] at h3 h4
        cases hk : (net.dffs.getD i default).kind <;> rw [hk] at h3 h4 <;> dsimp only [dffAsyncResetVal] at h3
        · exact h3
        · exact h3
        · rw [h3, h4]
        · rw [h3, h4]

/-- Generic unified `evalObservedRise` step decomposition (proved for ANY `net : Netlist`, zero `serviceNetlist` unfolding!). -/
theorem evalObservedRise_step_decomp_generic (net : Netlist) (roms : Array (Array Nat))
    (hssa : checkCombSSA net.numWires net.combCells = true)
    (hdisj : checkSeedsDisjoint net #[0, 1, 2] = true)
    (hasync : checkAsyncCtrlSingleInv net 1 278 33 = true)
    (hdspWf : NetlistDspWellFormed net)
    (hnw : 2 < net.numWires)
    (st : CircuitState) (hsh : StateShape net st) (hnoz : StateNoZ st)
    (prevN6 currRst rx : Bool) (hAsyncPrev : prevN6 = true → AsyncResetConsistent net st) :
    ∃ lowSt : CircuitState,
      StateShape net lowSt ∧ StateNoZ lowSt ∧
      lowSt.ram16s = st.ram16s ∧ lowSt.promBps = st.promBps ∧ lowSt.sdpbs = st.sdpbs ∧
      lowSt.sdpx9bs = st.sdpx9bs ∧ lowSt.dsps = st.dsps ∧
      (∀ i (_hi : i < net.dffs.size),
        lowSt.dffs.getD i .x =
          if currRst then st.dffs.getD i .x
          else dffAsyncResetVal (net.dffs.getD i default).kind (st.dffs.getD i .x)) ∧
      ((!currRst || prevN6) = true → AsyncResetConsistent net lowSt) ∧
      (evalObservedRise net roms st (AssertedReset.serviceInputs currRst rx)).2.1 =
        evalCombAll net lowSt (seedAll net lowSt (svcInputs currRst rx)) ∧
      (evalObservedRise net roms st (AssertedReset.serviceInputs currRst rx)).1 =
        stepSeqEdge net roms lowSt (evalObservedRise net roms st (AssertedReset.serviceInputs currRst rx)).2.1 false ∧
      (evalObservedRise net roms st (AssertedReset.serviceInputs currRst rx)).2.2 =
        evalCombAll net (evalObservedRise net roms st (AssertedReset.serviceInputs currRst rx)).1
          (seedAll net (evalObservedRise net roms st (AssertedReset.serviceInputs currRst rx)).1 (svcInputs currRst rx)) ∧
      (currRst = false → AsyncResetConsistent net (evalObservedRise net roms st (AssertedReset.serviceInputs currRst rx)).1) := by
  have hInpEq : evalObservedRise net roms st (AssertedReset.serviceInputs currRst rx) =
      evalObservedRise net roms st (svcInputs currRst rx) :=
    evalObservedRise_serviceInputs_eq_svcInputs net roms st currRst rx
  cases currRst with
  | true =>
    have hP1 := evalCombWithInputs_rstHigh_generic net hssa hdisj hasync hnw st hsh rx
    let preW := evalCombAll net st (seedAll net st (svcInputs true rx))
    let highSt := stepSeqEdge net roms st preW false
    have hStepSh : StateShape net highSt := stepSeqEdge_shape net hdspWf roms hsh preW
    have hP2 := evalCombWithInputs_rstHigh_generic net hssa hdisj hasync hnw highSt hStepSh rx
    have hObs : evalObservedRise net roms st (svcInputs true rx) =
        (highSt, preW, evalCombAll net highSt (seedAll net highSt (svcInputs true rx))) := by
      unfold evalObservedRise; rw [hP1]; dsimp only; rw [hP2]
    refine ⟨st, hsh, hnoz, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, fun h => nomatch h⟩
    · intro hp; simp only [Bool.not_true, Bool.false_or] at hp; exact hAsyncPrev hp
    · rw [hInpEq, hObs]
    · rw [hInpEq, hObs]
    · rw [hInpEq, hObs]
  | false =>
    let r1 := evalCombWithInputs net st (svcInputs false rx)
    have hr1 := evalCombWithInputs_rstFalse_generic net hssa hdisj hasync hnw st rx
    dsimp only at hr1
    have hlowSh : StateShape net r1.1 := by
      unfold r1 evalCombWithInputs; exact applyAsyncPass_shape net hsh _
    have hlowNoZ : StateNoZ r1.1 :=
      (evalCombWithInputs_noZ net st hnoz (svcInputs false rx) (svcInputs_noZ false rx)).1
    let highSt := stepSeqEdge net roms r1.1 r1.2 false
    have hhighSh : StateShape net highSt := stepSeqEdge_shape net hdspWf roms hlowSh r1.2
    have hhighCons : AsyncResetConsistent net highSt := by
      have hSsa := evalCombAll_ssa net hssa r1.1 (seedAll net r1.1 (svcInputs false rx)) (seedAll_size net r1.1 _)
      dsimp only at hSsa
      have hSeeds := evalCombAll_seedAll_wires_generic net hssa hdisj hnw r1.1 hlowSh false rx
      dsimp only at hSeeds
      have hasync' := hasync
      unfold checkAsyncCtrlSingleInv at hasync'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hasync'
      have h33Lt := hasync'.1.1
      have hCell33 : net.combCells[33] = .inv 278 1 := by
        have hget : net.combCells.getD 33 (.gnd 0) = net.combCells[33] := by simp [Array.getD, h33Lt]
        rw [hget] at hasync'; exact combCellBeq_eq hasync'.1.2
      have hW278 : r1.2.getD 278 .x = .one := by
        rw [hr1.2.2.2.2.2.2.2]
        have hEq33 := hSsa.2.2 33 h33Lt
        rw [hCell33] at hEq33
        simp only [CombCellEq, hSeeds.2.1] at hEq33
        exact hEq33
      intro i hi
      have hget : net.dffs.getD i default = net.dffs[i] := by simp [Array.getD, hi]
      rw [hget]
      unfold highSt stepSeqEdge
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [array_getD_pos _ _ _ (by simp [hi]), Array.getElem_ofFn]
      have hdi : net.dffs[(⟨i, hi⟩ : Fin net.dffs.size)]! = net.dffs[i] := getElem!_pos net.dffs i hi
      rw [hdi]
      have hd := Array.all_eq_true.mp hasync'.2 i hi
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd
      simp only [hd.1, beq_self_eq_true, ↓reduceIte]
      cases hk : net.dffs[i].kind with
      | dffre | dffse => trivial
      | dffce =>
        have hctrl : net.dffs[i].ctrl = 278 := by
          have h2 := hd.2; rw [hk] at h2
          simp only [show (DffKind.dffce == DffKind.dffce) = true from rfl, Bool.true_or, ↓reduceIte, beq_iff_eq] at h2
          exact h2
        rw [hctrl, hW278]; rfl
      | dffpe =>
        have hctrl : net.dffs[i].ctrl = 278 := by
          have h2 := hd.2; rw [hk] at h2
          simp only [show (DffKind.dffpe == DffKind.dffpe) = true from rfl, Bool.or_true, ↓reduceIte, beq_iff_eq] at h2
          exact h2
        rw [hctrl, hW278]; rfl
    have hPostId : (evalCombWithInputs net highSt (svcInputs false rx)).1 = highSt :=
      applyAsyncPass_rstFalse_id_generic net hssa hdisj hasync hnw highSt hhighSh hhighCons rx
    have hPostW := (evalCombWithInputs_rstFalse_generic net hssa hdisj hasync hnw highSt rx).2.2.2.2.2.2.2
    rw [hPostId] at hPostW
    refine ⟨r1.1, hlowSh, hlowNoZ, hr1.1, hr1.2.1, hr1.2.2.1, hr1.2.2.2.1, hr1.2.2.2.2.1,
      fun i hi => hr1.2.2.2.2.2.1 i hi, fun _ => hr1.2.2.2.2.2.2.1, ?_, ?_, ?_, fun _ => ?_⟩
    · rw [hInpEq]; unfold evalObservedRise; exact hr1.2.2.2.2.2.2.2
    · rw [hInpEq]; unfold evalObservedRise; exact hPostId
    · rw [hInpEq]; unfold evalObservedRise; dsimp only; rw [hPostId]; exact hPostW
    · rw [hInpEq]; unfold evalObservedRise; dsimp only; rw [hPostId]; exact hhighCons

theorem evalObservedRise_step_decomp_net (net : Netlist) (roms : Array (Array Nat))
    (hwf : checkNetlistSvexWfNet net roms = true)
    (st : CircuitState)
    (hsh : StateShape net st) (hnoz : StateNoZ st)
    (prevN6 currRst rx : Bool) (hAsyncPrev : prevN6 = true → AsyncResetConsistent net st) :
    ∃ lowSt : CircuitState,
      StateShape net lowSt ∧ StateNoZ lowSt ∧
      lowSt.ram16s = st.ram16s ∧ lowSt.promBps = st.promBps ∧ lowSt.sdpbs = st.sdpbs ∧
      lowSt.sdpx9bs = st.sdpx9bs ∧ lowSt.dsps = st.dsps ∧
      (∀ i (_hi : i < net.dffs.size),
        lowSt.dffs.getD i .x =
          if currRst then st.dffs.getD i .x
          else dffAsyncResetVal (net.dffs.getD i default).kind (st.dffs.getD i .x)) ∧
      ((!currRst || prevN6) = true → AsyncResetConsistent net lowSt) ∧
      (evalObservedRise net roms st (AssertedReset.serviceInputs currRst rx)).2.1 =
        evalCombAll net lowSt (seedAll net lowSt (svcInputs currRst rx)) ∧
      (evalObservedRise net roms st (AssertedReset.serviceInputs currRst rx)).1 =
        stepSeqEdge net roms lowSt (evalObservedRise net roms st (AssertedReset.serviceInputs currRst rx)).2.1 false ∧
      (evalObservedRise net roms st (AssertedReset.serviceInputs currRst rx)).2.2 =
        evalCombAll net (evalObservedRise net roms st (AssertedReset.serviceInputs currRst rx)).1
          (seedAll net (evalObservedRise net roms st (AssertedReset.serviceInputs currRst rx)).1 (svcInputs currRst rx)) ∧
      (currRst = false → AsyncResetConsistent net (evalObservedRise net roms st (AssertedReset.serviceInputs currRst rx)).1) := by
  have hc := netlist_cone_wf net roms hwf
  exact evalObservedRise_step_decomp_generic net roms
    hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 st hsh hnoz prevN6 currRst rx hAsyncPrev

/-! ## 3. Simulation State Relation (`SvexStateRel`) & Edge-0 Soundness (`checkEdge0Case_sound`) -/

/-- Full hardware state simulation relation between Lean's `CircuitState` and ACL2 SVEX's `SvexEnv`. -/
structure SvexStateRelNet (net : Netlist) (constSeqKeys : Array (String × FourVec))
    (leanSt : CircuitState) (svexEnv : SvexEnv) : Prop where
  hShape   : StateShape net leanSt
  hNoZ     : StateNoZ leanSt
  hDffs    : ∀ i (_hi : i < net.dffs.size),
    leanSt.dffs.getD i .x ≤
      (svexEnv (svexDffBindings.getD i ("", 0)).1).bit (svexDffBindings.getD i ("", 0)).2
  hRam16s  : ∀ i (_hi : i < net.ram16s.size), ∀ pl < 4, ∀ addr < 16,
    (leanSt.ram16s.getD i (Bit4.allX 64)).getD (addr * 4 + pl) .x ≤
      (svexEnv (hierToSvar ((net.ram16s.getD i default).name ++ s!"/mem{pl}") 1)).bit addr
  hPromBps : ∀ i (_hi : i < net.proms.size), ∀ k < (net.proms.getD i default).bitWidth,
    (leanSt.promBps.getD i (Bit4.allX (net.proms.getD i default).bitWidth)).getD k .x ≤
      (svexEnv (hierToSvar ((net.proms.getD i default).name ++ "/bp_reg_sync") 1)).bit k
  hSdpbMem : ∀ i (_hi : i < net.sdpbs.size), ∀ k < 16384,
    (leanSt.sdpbs.getD i (sdpbAllX (net.sdpbs.getD i default).bitWidth)).mem.getD k .x ≤
      (svexEnv (hierToSvar ((net.sdpbs.getD i default).name ++ "/ram_MEM") 1)).bit k
  hSdpbBp  : ∀ i (_hi : i < net.sdpbs.size), ∀ k < (net.sdpbs.getD i default).bitWidth,
    (leanSt.sdpbs.getD i (sdpbAllX (net.sdpbs.getD i default).bitWidth)).bpReg.getD k .x ≤
      (svexEnv (hierToSvar ((net.sdpbs.getD i default).name ++ "/bp_reg_sync") 1)).bit k
  hSdpxMem : ∀ i (_hi : i < net.sdpx9bs.size), ∀ k < 18432,
    (leanSt.sdpx9bs.getD i sdpx9bAllX).mem.getD k .x ≤
      (svexEnv (hierToSvar ((net.sdpx9bs.getD i default).name ++ "/ram_MEM") 1)).bit k
  hSdpxBp  : ∀ i (_hi : i < net.sdpx9bs.size), ∀ k < 9,
    (leanSt.sdpx9bs.getD i sdpx9bAllX).bpReg.getD k .x ≤
      (svexEnv (hierToSvar ((net.sdpx9bs.getD i default).name ++ "/bp_reg_sync") 1)).bit k
  hDspA    : ∀ i (_hi : i < net.dsps.size), ∀ k < (net.dsps.getD i default).wa,
    (leanSt.dsps.getD i (dspAllX (net.dsps.getD i default).wa (net.dsps.getD i default).wb)).regA.getD k .x ≤
      (svexEnv (hierToSvar ((net.dsps.getD i default).name ++ "/ina_reg_sync") 1)).bit k
  hDspB    : ∀ i (_hi : i < net.dsps.size), ∀ k < (net.dsps.getD i default).wb,
    (leanSt.dsps.getD i (dspAllX (net.dsps.getD i default).wa (net.dsps.getD i default).wb)).regB.getD k .x ≤
      (svexEnv (hierToSvar ((net.dsps.getD i default).name ++ "/inb_reg_sync") 1)).bit k
  hCoreClk : svexEnv svexCoreClkDelayKey = FourVec.one
  hDspClk  : ∀ i (_hi : i < net.dsps.size),
    svexEnv (hierToSvar ((net.dsps.getD i default).name ++ "/A_CLK") 1) = FourVec.one ∧
    svexEnv (hierToSvar ((net.dsps.getD i default).name ++ "/B_CLK") 1) = FourVec.one
  hN66     : ∃ prevN6 : Bool,
    svexEnv svexN66DelayKey = FourVec.ofBool prevN6 ∧
    (prevN6 = true → AsyncResetConsistent net leanSt)
  hConsts  : ∀ i (_hi : i < constSeqKeys.size), constSeqKeys[i].2 ≤ svexEnv constSeqKeys[i].1

abbrev SvexStateRel (constSeqKeys : Array (String × FourVec))
    (leanSt : CircuitState) (svexEnv : SvexEnv) : Prop :=
  SvexStateRelNet serviceNetlist constSeqKeys leanSt svexEnv

theorem bOperandMin_le_ofInt (z : Int) :
    bOperandMin (intBit z 1) ≤ FourVec.ofInt z := by
  intro k
  rw [FourVec.bit_ofInt]
  unfold bOperandMin FourVec.bit
  cases hb : intBit z 1 with
  | true =>
    simp only [↓reduceIte, intBit_neg_one]
    by_cases hk : k = 1
    · subst hk; rw [hb]; decide
    · have h2 : intBit 2 k = false := by
        change (2 : Nat).testBit k = false
        match k with
        | 0 => decide
        | 1 => exact absurd rfl hk
        | m + 2 => exact Nat.testBit_lt_two_pow (by
            have : 4 ≤ 2 ^ (m + 2) := by
              have := Nat.pow_le_pow_right (by omega : 2 > 0) (by omega : 2 ≤ m + 2)
              simpa using this
            omega)
      rw [h2]; exact Bit4.x_le _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, intBit_zero]
    by_cases hk : k = 1
    · subst hk; rw [hb]; decide
    · have hm3 : intBit (-3) k = true := by
        change !((2 : Nat).testBit k) = true
        match k with
        | 0 => decide
        | 1 => exact absurd rfl hk
        | m + 2 =>
          rw [Nat.testBit_lt_two_pow (by
            have : 4 ≤ 2 ^ (m + 2) := by
              have := Nat.pow_le_pow_right (by omega : 2 > 0) (by omega : 2 ≤ m + 2)
              simpa using this
            omega)]
          rfl
      rw [hm3]; exact Bit4.x_le _

theorem coldMinEnv_le_s14NativeCold (m : SvexMachine) (powerup : String → Int)
    (hbMem : (lookupAlist m.seq svexBOperandKey).isSome = true) :
    SvexEnvLe (coldMinEnv (intBit (powerup svexBOperandKey) 1)) (s14NativeCold m powerup) := by
  intro k
  unfold coldMinEnv s14NativeCold
  by_cases hk : k == svexBOperandKey
  · have hEq : k = svexBOperandKey := beq_iff_eq.mp hk
    subst hEq
    simp only [beq_self_eq_true, ↓reduceIte]
    rcases Option.isSome_iff_exists.mp hbMem with ⟨nid, hnid⟩
    rw [hnid]
    exact bOperandMin_le_ofInt (powerup svexBOperandKey)
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    exact FourVec.x_le _

private theorem evalSvexProbeWord_mono {s1 s2 : SvexEnv} (hs : SvexEnvLe s1 s2)
    (bits : Array SvexProbeBit) {n : Nat} (h : evalSvexProbeWord s1 bits = some n) :
    evalSvexProbeWord s2 bits = some n := by
  unfold evalSvexProbeWord at h ⊢
  have hle : Bit4.arrayLe (bits.map (evalSvexProbeBit s1)) (bits.map (evalSvexProbeBit s2)) := by
    refine ⟨by simp, fun i h1 _ => ?_⟩
    simp only [Array.getElem_map]
    exact evalSvexProbeBit_mono hs _
  exact bitsToOptionNat_mono hle h

private theorem svexControlSample_mono {s1 s2 : SvexEnv} (hs : SvexEnvLe s1 s2)
    (name : String) {n : Nat} (h : svexControlSample name s1 = some n) :
    svexControlSample name s2 = some n := by
  unfold svexControlSample at h ⊢
  cases hfind : findSvexContact svexControlContacts name with
  | none => rw [hfind] at h; cases h
  | some bits => rw [hfind] at h; exact evalSvexProbeWord_mono hs bits h

private theorem svexIssuedConnectedWord_mono {s1 s2 : SvexEnv} (hs : SvexEnvLe s1 s2)
    (name : String) {n : Nat} (h : svexIssuedConnectedWord name s1 = some n) :
    svexIssuedConnectedWord name s2 = some n := by
  unfold svexIssuedConnectedWord at h ⊢
  cases hfind : findSvexContact svexPhysicalIssuePins name with
  | none => rw [hfind] at h; cases h
  | some bits => rw [hfind] at h; exact evalSvexProbeWord_mono hs bits h

private theorem checkAllXArray_sound (arr : Array Bit4) (h : checkAllXArray arr = true) :
    ∀ k, arr.getD k .x = .x := by
  intro k
  by_cases hk : k < arr.size
  · rw [array_getD_pos _ _ _ hk]
    exact beq_iff_eq.mp (Array.all_eq_true.mp h k hk)
  · rw [array_getD_neg _ _ _ hk]

private theorem ctrlFast_eq_svexControlSample (entries : Array (String × Nat))
    (cmap : Std.HashMap String Nat) (hMap : buildUniqueMap entries = .ok cmap)
    (vals : Array FourVec) (name : String) :
    ctrlFast cmap vals name = svexControlSample name (evalAlistToEnv entries vals) := by
  unfold ctrlFast svexControlSample
  cases findSvexContact svexControlContacts name with
  | none => rfl
  | some bits =>
    unfold evalProbeWordFast evalSvexProbeWord
    apply congrArg Bit4.bitsToOptionNat
    apply Array.ext
    · simp
    · intro i hi1 _
      have hi : i < bits.size := by simpa using hi1
      simp only [Array.getElem_map]
      exact evalProbeBitFast_eq entries cmap hMap vals bits[i]

private theorem issuePinFast_eq_svexIssuedConnectedWord (entries : Array (String × Nat))
    (cmap : Std.HashMap String Nat) (hMap : buildUniqueMap entries = .ok cmap)
    (vals : Array FourVec) (name : String) :
    issuePinFast cmap vals name = svexIssuedConnectedWord name (evalAlistToEnv entries vals) := by
  unfold issuePinFast svexIssuedConnectedWord
  cases findSvexContact svexPhysicalIssuePins name with
  | none => rfl
  | some bits =>
    unfold evalProbeWordFast evalSvexProbeWord
    apply congrArg Bit4.bitsToOptionNat
    apply Array.ext
    · simp
    · intro i hi1 _
      have hi : i < bits.size := by simpa using hi1
      simp only [Array.getElem_map]
      exact evalProbeBitFast_eq entries cmap hMap vals bits[i]

private theorem checkEdge0Lanes_ok (lanes : Array SvexLaneContact)
    (preEntries : Array (String × Nat)) (preMap : Std.HashMap String Nat)
    (hPre : buildUniqueMap preEntries = .ok preMap)
    (preVals : Array FourVec) (preS : SvexEnv)
    (hMonoPre : SvexEnvLe (evalAlistToEnv preEntries preVals) preS)
    (hL : checkArray lanes (fun lane => do
      if evalProbeBitFast preMap preVals lane.re != .zero then throw s!"Edge0: lane {lane.bank} re != 0"
      if evalProbeBitFast preMap preVals lane.we != .zero then throw s!"Edge0: lane {lane.bank} we != 0") = .ok ()) :
    ∀ lane ∈ lanes.toList,
      evalSvexProbeBit preS lane.re = .zero ∧
      evalSvexProbeBit preS lane.we = .zero := by
  intro lane hmem
  rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, rfl⟩
  have hj' : j < lanes.size := by simpa using hj
  have hlj := checkArray_ok lanes (fun lane => do
    if evalProbeBitFast preMap preVals lane.re != .zero then throw s!"Edge0: lane {lane.bank} re != 0"
    if evalProbeBitFast preMap preVals lane.we != .zero then throw s!"Edge0: lane {lane.bank} we != 0") hL j hj'
  dsimp only at hlj
  have hre : evalProbeBitFast preMap preVals lanes[j].re = .zero := by
    cases hc : evalProbeBitFast preMap preVals lanes[j].re <;> rw [hc] at hlj <;> first | rfl | cases hlj
  have hwe : evalProbeBitFast preMap preVals lanes[j].we = .zero := by
    rw [hre] at hlj; dsimp only [bne] at hlj
    cases hc : evalProbeBitFast preMap preVals lanes[j].we <;> rw [hc] at hlj <;> first | rfl | cases hlj
  have hreMin : evalSvexProbeBit (evalAlistToEnv preEntries preVals) lanes[j].re = .zero :=
    (evalProbeBitFast_eq preEntries preMap hPre preVals lanes[j].re).symm.trans hre
  have hweMin : evalSvexProbeBit (evalAlistToEnv preEntries preVals) lanes[j].we = .zero :=
    (evalProbeBitFast_eq preEntries preMap hPre preVals lanes[j].we).symm.trans hwe
  simp only [Array.getElem_toList]
  exact ⟨Bit4.eq_of_zero_le (hreMin ▸ evalSvexProbeBit_mono hMonoPre _),
         Bit4.eq_of_zero_le (hweMin ▸ evalSvexProbeBit_mono hMonoPre _)⟩

private theorem svexActivePhysicalRowsAux_nil_of_silent (preS postS : SvexEnv)
    (wp : Bool) (idx : Nat) (ls : List SvexLaneContact)
    (hl : ∀ l ∈ ls, evalSvexProbeBit preS l.re = .zero ∧ evalSvexProbeBit preS l.we = .zero) :
    svexActivePhysicalRowsAux wp preS postS idx ls = [] := by
  induction ls generalizing idx with
  | nil => rfl
  | cons l rest ih =>
    unfold svexActivePhysicalRowsAux
    have h1 := hl l List.mem_cons_self
    cases wp
    · simp only [Bool.false_eq_true, ↓reduceIte, h1.1]
      exact ih (idx + 1) fun x hx => hl x (List.mem_cons_of_mem _ hx)
    · simp only [↓reduceIte, h1.2]
      exact ih (idx + 1) fun x hx => hl x (List.mem_cons_of_mem _ hx)

private theorem checkEdge0Strobes_ok (strobes : List (String × Bool))
    (preEntries postEntries : Array (String × Nat))
    (preMap postMap : Std.HashMap String Nat)
    (hPre : buildUniqueMap preEntries = .ok preMap)
    (hPost : buildUniqueMap postEntries = .ok postMap)
    (preVals postVals : Array FourVec)
    (preS postS : SvexEnv)
    (hMonoPre : SvexEnvLe (evalAlistToEnv preEntries preVals) preS)
    (hMonoPost : SvexEnvLe (evalAlistToEnv postEntries postVals) postS)
    (hS : checkList strobes (fun (sname, isPost) => do
      let cm := if isPost then postMap else preMap
      let vs := if isPost then postVals else preVals
      match issuePinFast cm vs sname, issuePinFast cm vs ("formal/" ++ sname) with
      | some w, some f => if w != f then throw s!"Edge0: strobe alias mismatch {sname}"
      | _, _ => throw s!"Edge0: strobe unobserved {sname}") = .ok ()) :
    svexCheckTerminalAliases strobes preS postS = true := by
  unfold svexCheckTerminalAliases
  rw [List.all_eq_true]
  intro p hp
  have hsp := checkList_ok strobes _ hS p hp
  rcases p with ⟨sname, isPost⟩
  dsimp only at hsp ⊢
  have hPinEq : ∀ name, issuePinFast (if isPost then postMap else preMap)
      (if isPost then postVals else preVals) name =
      svexIssuedConnectedWord name
        (if isPost then evalAlistToEnv postEntries postVals else evalAlistToEnv preEntries preVals) := fun name => by
    cases isPost
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact issuePinFast_eq_svexIssuedConnectedWord preEntries preMap hPre preVals name
    · simp only [↓reduceIte]
      exact issuePinFast_eq_svexIssuedConnectedWord postEntries postMap hPost postVals name
  cases hw1 : issuePinFast (if isPost then postMap else preMap) (if isPost then postVals else preVals) sname with
  | none => rw [hw1] at hsp; cases hsp
  | some w =>
    cases hf1 : issuePinFast (if isPost then postMap else preMap) (if isPost then postVals else preVals) ("formal/" ++ sname) with
    | none => rw [hw1, hf1] at hsp; cases hsp
    | some f =>
      rw [hw1, hf1] at hsp
      dsimp only at hsp
      have hwf : w = f := by
        cases hne : (w != f)
        · exact bne_eq_false_iff_eq.mp hne
        · rw [hne] at hsp; cases hsp
      have hMinW : svexIssuedConnectedWord sname
          (if isPost then evalAlistToEnv postEntries postVals else evalAlistToEnv preEntries preVals) = some w := by
        rw [← hPinEq]; exact hw1
      have hMinF : svexIssuedConnectedWord ("formal/" ++ sname)
          (if isPost then evalAlistToEnv postEntries postVals else evalAlistToEnv preEntries preVals) = some f := by
        rw [← hPinEq]; exact hf1
      have hLe : SvexEnvLe
          (if isPost then evalAlistToEnv postEntries postVals else evalAlistToEnv preEntries preVals)
          (if isPost then postS else preS) := by
        cases isPost
        · exact hMonoPre
        · exact hMonoPost
      unfold svexIssuedPinWord
      rw [svexIssuedConnectedWord_mono hLe sname hMinW,
          svexIssuedConnectedWord_mono hLe ("formal/" ++ sname) hMinF, hwf]
      simp

theorem checkEdge0CaseAt_sound (net : Netlist) (leanSt : CircuitState)
    (hLSh : StateShape net leanSt) (hLNoZ : StateNoZ leanSt)
    (m : SvexMachine)
    (seqMap preMap postMap : Std.HashMap String Nat)
    (paramMap : Std.HashMap String FourVec)
    (constSeqKeys : Array (String × FourVec))
    (hSeq : buildUniqueMap m.seq = .ok seqMap)
    (hPre : buildUniqueMap m.pre = .ok preMap)
    (hPost : buildUniqueMap m.post = .ok postMap)
    (hParam : buildUniqueMap m.params = .ok paramMap)
    (hBOp : seqMap.contains svexBOperandKey = true)
    (b1 rx0 : Bool)
    (hCheck : checkEdge0CaseAt net leanSt m preMap postMap constSeqKeys b1 rx0 = .ok ())
    (powerup : String → Int) (hb1 : intBit (powerup svexBOperandKey) 1 = b1)
    (edge : Nat) (ghost : ObserverGhost) :
    let rS := s14NativeObservedRise m (s14NativeCold m powerup) false rx0
    observeSvexBoardEdge rS.2.1 rS.2.2 edge ghost =
      ({ uartTx := some true, events := [.reset] }, ObserverGhost.empty) ∧
    SvexStateRelNet net constSeqKeys leanSt rS.1 := by
  have hbMem : (lookupAlist m.seq svexBOperandKey).isSome = true := by
    rw [← buildUniqueMap_ok m.seq seqMap hSeq, ← hashMap_contains_eq]; exact hBOp
  have hColdLe : SvexEnvLe (coldMinEnv b1) (s14NativeCold m powerup) := by
    rw [← hb1]; exact coldMinEnv_le_s14NativeCold m powerup hbMem
  have hMono := s14NativeObservedRise_mono m hColdLe false rx0
  dsimp only at hMono
  -- Relate `halfClockFast` from `coldMinMap b1` to `s14NativeObservedRise m (coldMinEnv b1) false rx0`
  have hPrior0 : ∀ k, (coldMinMap b1).getD k FourVec.x = coldMinEnv b1 k := by
    intro k
    unfold coldMinMap coldMinEnv
    rw [hashMap_getD_insert]
    by_cases hk : svexBOperandKey == k
    · have h1 : k == svexBOperandKey := beq_iff_eq.mpr (beq_iff_eq.mp hk).symm
      simp [hk, h1]
    · have h1 : (k == svexBOperandKey) = false := by
        cases h2 : (k == svexBOperandKey)
        · rfl
        · exfalso; exact hk (beq_iff_eq.mpr (beq_iff_eq.mp h2).symm)
      simp only [hk, h1, Bool.false_eq_true, ↓reduceIte]
      simp
  have hHC1 := halfClockFast_eq_s14NativeHalfClock m seqMap paramMap hSeq hParam
    (coldMinMap b1) (coldMinEnv b1) hPrior0 false false rx0 false
  have hHC2 := halfClockFast_eq_s14NativeHalfClock m seqMap paramMap hSeq hParam
    (halfClockFast m (coldMinMap b1) false false rx0).2
    (s14NativeHalfClock m (coldMinEnv b1) false false rx0 false).1
    hHC1.2 true false rx0 true
  dsimp only
  unfold checkEdge0CaseAt at hCheck
  dsimp only at hCheck
  have hIf : ∀ {c : Bool} {msg : String} {k : Except String Unit},
      (if c = true then (do throw msg; k) else k) = .ok () → c = false ∧ k = .ok () := by
    intro c msg k h; cases c with
    | true => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    | false => exact ⟨rfl, h⟩
  have hIfEnd : ∀ {c : Bool} {msg : String},
      (if c = true then (throw msg : Except String Unit) else pure ()) = .ok () → c = false := by
    intro c msg h; cases c with
    | true => simp [throw, throwThe, MonadExceptOf.throw] at h
    | false => rfl
  rcases hIf hCheck with ⟨hRst0, hCheck⟩
  rcases hIf hCheck with ⟨hPerm0, hCheck⟩
  rcases hIf hCheck with ⟨hDone0, hCheck⟩
  rcases hIf hCheck with ⟨hUart0, hCheck⟩
  rcases hIf hCheck with ⟨hFast0, hCheck⟩
  rcases hIf hCheck with ⟨hGen0, hCheck⟩
  rcases hIf hCheck with ⟨hTrn0, hCheck⟩
  rcases hIf hCheck with ⟨hDiv0, hCheck⟩
  rcases hIf hCheck with ⟨hRoot0, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hLanes, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hStrobes, hCheck⟩
  rcases hIf hCheck with ⟨hClk0, hCheck⟩
  rcases hIf hCheck with ⟨hN660, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hDspClks, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hConsts, hCheck⟩
  rcases hIf hCheck with ⟨_, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hDffs, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hRam16X, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hPromX, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hSdpbX, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hSdpxX, hDspX⟩
  -- Abbreviations for minimal concrete SVEX outputs
  let preVals := (halfClockFast m (coldMinMap b1) false false rx0).1
  let lowMap  := (halfClockFast m (coldMinMap b1) false false rx0).2
  let postVals := (halfClockFast m lowMap true false rx0).1
  let highMap  := (halfClockFast m lowMap true false rx0).2
  let rMin := s14NativeObservedRise m (coldMinEnv b1) false rx0
  have hMinPreEq : evalAlistToEnv m.pre preVals = rMin.2.1 := by
    change evalAlistToEnv m.pre preVals =
      evalAlistToEnv m.pre (evalDag m.nodes (halfClockEnv m (coldMinEnv b1) false false rx0))
    dsimp only [preVals]
    rw [hHC1.1]
  have hMinPostEq : evalAlistToEnv m.post postVals = rMin.2.2 := by
    change evalAlistToEnv m.post postVals =
      evalAlistToEnv m.post (evalDag m.nodes
        (halfClockEnv m (s14NativeHalfClock m (coldMinEnv b1) false false rx0 false).1 true false rx0))
    dsimp only [postVals, lowMap]
    rw [hHC2.1]
  have hPreEq : ∀ name, ctrlFast preMap preVals name = svexControlSample name rMin.2.1 := fun name => by
    rw [ctrlFast_eq_svexControlSample m.pre preMap hPre preVals name, hMinPreEq]
  have hPostEq : ∀ name, ctrlFast postMap postVals name = svexControlSample name rMin.2.2 := fun name => by
    rw [ctrlFast_eq_svexControlSample m.post postMap hPost postVals name, hMinPostEq]
  have hNeF : ∀ {α : Type} [BEq α] [LawfulBEq α] {a b : α}, (a != b) = false → a = b := by
    intro α _ _ a b h; simp [bne] at h; exact h
  -- 1. Prove exact reset record via `observeSvexBoardEdge_reset_record`
  have hRstS  : svexControlSample ":rst"     (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.1 = some 0 :=
    svexControlSample_mono hMono.2.1 ":rst" (by rw [← hPreEq]; exact hNeF hRst0)
  have hPermS : svexControlSample ":permit"  (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.1 = some 1 :=
    svexControlSample_mono hMono.2.1 ":permit" (by rw [← hPreEq]; exact hNeF hPerm0)
  have hDoneS : svexControlSample ":done"    (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.1 = some 0 :=
    svexControlSample_mono hMono.2.1 ":done" (by rw [← hPreEq]; exact hNeF hDone0)
  have hUartS : svexObservedUartTx (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.2 = some true := by
    unfold svexObservedUartTx
    rw [svexControlSample_mono hMono.2.2 ":uart" (by rw [← hPostEq]; exact hNeF hUart0)]
    rfl
  have hFastS : svexControlSample ":fast"    (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.1 = some 0 :=
    svexControlSample_mono hMono.2.1 ":fast" (by rw [← hPreEq]; exact hNeF hFast0)
  have hGenS  : svexControlSample ":general" (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.1 = some 0 :=
    svexControlSample_mono hMono.2.1 ":general" (by rw [← hPreEq]; exact hNeF hGen0)
  have hTrnS  : svexControlSample ":trained" (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.1 = some 0 :=
    svexControlSample_mono hMono.2.1 ":trained" (by rw [← hPreEq]; exact hNeF hTrn0)
  have hDivS  : svexControlSample ":divider" (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.2 = some 0 :=
    svexControlSample_mono hMono.2.2 ":divider" (by rw [← hPostEq]; exact hNeF hDiv0)
  have hRootS : svexControlSample ":root"    (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.2 = some 0 :=
    svexControlSample_mono hMono.2.2 ":root" (by rw [← hPostEq]; exact hNeF hRoot0)
  have hNoIss : svexObservedIssueClasses
      (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.1
      (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.2 = [] := by
    unfold svexObservedIssueClasses svexSampledStrobe svexSlowLaunchStrobe
    rw [hFastS, hGenS, hTrnS, hDivS, hRootS]; rfl
  have hMonoPreAlist : SvexEnvLe (evalAlistToEnv m.pre preVals)
      (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.1 := by
    rw [hMinPreEq]; exact hMono.2.1
  have hMonoPostAlist : SvexEnvLe (evalAlistToEnv m.post postVals)
      (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.2 := by
    rw [hMinPostEq]; exact hMono.2.2
  have hLanes0 : ∀ lane ∈ svexObserverLanes.toList,
      evalSvexProbeBit (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.1 lane.re = .zero ∧
      evalSvexProbeBit (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.1 lane.we = .zero :=
    checkEdge0Lanes_ok svexObserverLanes m.pre preMap hPre preVals _ hMonoPreAlist hLanes
  have hStrS : svexCheckTerminalAliases physicalStrobeFields
      (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.1
      (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.2 = true :=
    checkEdge0Strobes_ok physicalStrobeFields m.pre m.post preMap postMap hPre hPost
      preVals postVals _ _ hMonoPreAlist hMonoPostAlist hStrobes
  have hObs : observeSvexBoardEdge
      (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.1
      (s14NativeObservedRise m (s14NativeCold m powerup) false rx0).2.2 edge ghost =
      ({ uartTx := some true, events := [.reset] }, ObserverGhost.empty) :=
    observeSvexBoardEdge_reset_record _ _ edge ghost hRstS hPermS hDoneS hUartS
      (svexActivePhysicalRowsAux_nil_of_silent _ _ false 0 svexObserverLanes.toList hLanes0)
      (svexActivePhysicalRowsAux_nil_of_silent _ _ true 0 svexObserverLanes.toList hLanes0) hNoIss hStrS

  -- 2. Prove `SvexStateRelNet net constSeqKeys leanSt rS.1`
  have hHighEq : ∀ k, highMap.getD k FourVec.x = rMin.1 k := hHC2.2
  refine ⟨hObs, ⟨hLSh, hLNoZ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- DFFs
    intro i hi
    have hdi := checkRange_ok net.dffs.size _ hDffs i hi
    rcases hIf hdi with ⟨hleB, _⟩
    simp only [Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] at hleB
    have hle1 : leanSt.dffs.getD i .x ≤
        (rMin.1 (svexDffBindings.getD i ("", 0)).1).bit (svexDffBindings.getD i ("", 0)).2 := by
      rw [← hHighEq]
      rcases hleB with hx | heq
      · rw [hx]; exact Bit4.x_le _
      · rw [heq]; exact Bit4.le_refl _
    exact Bit4.le_trans hle1 (hMono.1 (svexDffBindings.getD i ("", 0)).1 (svexDffBindings.getD i ("", 0)).2)
  · -- RAM16s all-X
    intro i hi pl _ addr _
    have hiL : i < leanSt.ram16s.size := hLSh.2.1.symm ▸ hi
    have hx := checkArray_ok _ _ hRam16X i hiL
    have hall : checkAllXArray leanSt.ram16s[i] = true := by
      have h1 := hIfEnd hx; simp at h1; exact h1
    have hget : (leanSt.ram16s.getD i (Bit4.allX 64)).getD (addr * 4 + pl) .x = .x := by
      rw [array_getD_pos _ _ _ hiL]
      exact checkAllXArray_sound _ hall _
    rw [hget]; exact Bit4.x_le _
  · -- pROM bps all-X
    intro i hi k _
    have hiL : i < leanSt.promBps.size := hLSh.2.2.2.1.symm ▸ hi
    have hx := checkArray_ok _ _ hPromX i hiL
    have hall : checkAllXArray leanSt.promBps[i] = true := by
      have h1 := hIfEnd hx; simp at h1; exact h1
    rw [array_getD_pos leanSt.promBps i _ hiL, checkAllXArray_sound _ hall k]
    exact Bit4.x_le _
  · -- SDPB mem all-X
    intro i hi k _
    have hiL : i < leanSt.sdpbs.size := hLSh.2.2.2.2.2.1.symm ▸ hi
    have hx := checkArray_ok _ _ hSdpbX i hiL
    have hall : checkAllXArray leanSt.sdpbs[i].mem = true := by
      have h1 := hIfEnd hx; simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h1; exact h1.1
    rw [array_getD_pos leanSt.sdpbs i _ hiL, checkAllXArray_sound _ hall k]
    exact Bit4.x_le _
  · -- SDPB bp all-X
    intro i hi k _
    have hiL : i < leanSt.sdpbs.size := hLSh.2.2.2.2.2.1.symm ▸ hi
    have hx := checkArray_ok _ _ hSdpbX i hiL
    have hall : checkAllXArray leanSt.sdpbs[i].bpReg = true := by
      have h1 := hIfEnd hx; simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h1; exact h1.2
    rw [array_getD_pos leanSt.sdpbs i _ hiL, checkAllXArray_sound _ hall k]
    exact Bit4.x_le _
  · -- SDPX9B mem all-X
    intro i hi k _
    have hiL : i < leanSt.sdpx9bs.size := hLSh.2.2.2.2.2.2.2.1.symm ▸ hi
    have hx := checkArray_ok _ _ hSdpxX i hiL
    have hall : checkAllXArray leanSt.sdpx9bs[i].mem = true := by
      have h1 := hIfEnd hx; simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h1; exact h1.1
    rw [array_getD_pos leanSt.sdpx9bs i _ hiL, checkAllXArray_sound _ hall k]
    exact Bit4.x_le _
  · -- SDPX9B bp all-X
    intro i hi k _
    have hiL : i < leanSt.sdpx9bs.size := hLSh.2.2.2.2.2.2.2.1.symm ▸ hi
    have hx := checkArray_ok _ _ hSdpxX i hiL
    have hall : checkAllXArray leanSt.sdpx9bs[i].bpReg = true := by
      have h1 := hIfEnd hx; simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h1; exact h1.2
    rw [array_getD_pos leanSt.sdpx9bs i _ hiL, checkAllXArray_sound _ hall k]
    exact Bit4.x_le _
  · -- DSP regA all-X
    intro i hi k _
    have hiL : i < leanSt.dsps.size := hLSh.2.2.2.2.2.2.2.2.2.1.symm ▸ hi
    have hx := checkArray_ok _ _ hDspX i hiL
    have hall : checkAllXArray leanSt.dsps[i].regA = true := by
      have h1 := hIfEnd hx; simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h1; exact h1.1
    rw [array_getD_pos leanSt.dsps i _ hiL, checkAllXArray_sound _ hall k]
    exact Bit4.x_le _
  · -- DSP regB all-X
    intro i hi k _
    have hiL : i < leanSt.dsps.size := hLSh.2.2.2.2.2.2.2.2.2.1.symm ▸ hi
    have hx := checkArray_ok _ _ hDspX i hiL
    have hall : checkAllXArray leanSt.dsps[i].regB = true := by
      have h1 := hIfEnd hx; simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h1; exact h1.2
    rw [array_getD_pos leanSt.dsps i _ hiL, checkAllXArray_sound _ hall k]
    exact Bit4.x_le _
  · -- core_clk@1 = 1
    have h1 : rMin.1 svexCoreClkDelayKey = FourVec.one := by rw [← hHighEq]; exact hNeF hClk0
    exact FourVec.eq_of_is2Vec_le rfl (h1 ▸ hMono.1 svexCoreClkDelayKey)
  · -- DSP A_CLK / B_CLK = 1
    intro i hi
    have hdi := checkArray_ok net.dsps _ hDspClks i hi
    have hget : net.dsps.getD i default = net.dsps[i] := by simp [Array.getD, hi]
    rw [hget]
    rcases hIf hdi with ⟨ha, hb'⟩
    have hb : (highMap.getD (hierToSvar (net.dsps[i].name ++ "/B_CLK") 1) FourVec.x != FourVec.one) = false :=
      hIfEnd hb'
    have ha1 : rMin.1 (hierToSvar (net.dsps[i].name ++ "/A_CLK") 1) = FourVec.one := by
      rw [← hHighEq]; exact hNeF ha
    have hb1' : rMin.1 (hierToSvar (net.dsps[i].name ++ "/B_CLK") 1) = FourVec.one := by
      rw [← hHighEq]; exact hNeF hb
    exact ⟨FourVec.eq_of_is2Vec_le rfl (ha1 ▸ hMono.1 _),
           FourVec.eq_of_is2Vec_le rfl (hb1' ▸ hMono.1 _)⟩
  · -- n6_6@1 = 1 ∧ AsyncResetConsistent net leanSt
    refine ⟨true, ?_, fun _ => ?_⟩
    · have h1 : rMin.1 svexN66DelayKey = FourVec.ofBool true := by rw [← hHighEq]; exact hNeF hN660
      exact FourVec.eq_of_is2Vec_le rfl (h1 ▸ hMono.1 svexN66DelayKey)
    · intro i hi
      have hdi := checkRange_ok net.dffs.size _ hDffs i hi
      rcases hIf hdi with ⟨_, hkind⟩
      cases hdk : (net.dffs.getD i default).kind <;> rw [hdk] at hkind
      · trivial
      · trivial
      · cases hlb : leanSt.dffs.getD i .x <;>
        cases hgt : (highMap.getD (svexDffBindings.getD i ("", 0)).1 FourVec.x).bit (svexDffBindings.getD i ("", 0)).2 <;>
        rw [hlb, hgt] at hkind <;> first | rfl | cases hkind
      · cases hlb : leanSt.dffs.getD i .x <;>
        cases hgt : (highMap.getD (svexDffBindings.getD i ("", 0)).1 FourVec.x).bit (svexDffBindings.getD i ("", 0)).2 <;>
        rw [hlb, hgt] at hkind <;> first | rfl | cases hkind
  · -- constSeqKeys
    intro i hi
    have hci := checkArray_ok constSeqKeys _ hConsts i hi
    have hleB : constSeqKeys[i].2.leBool (highMap.getD constSeqKeys[i].1 FourVec.x) = true := by
      have h1 := hIfEnd hci; simp at h1; exact h1
    rw [hHighEq, FourVec.leBool_eq_true_iff] at hleB
    exact FourVec.le_trans hleB (hMono.1 _)

/-- **Pure-Kernel Edge-0 Soundness Theorem (`checkEdge0CaseNet_sound`)**:
    For EVERY arbitrary `powerup : String → Int` with `b1 := intBit (powerup svexBOperandKey) 1`,
    if `checkEdge0CaseNet net roms m preMap postMap constSeqKeys b1 rx0 = .ok ()`, then:
    1. `observeSvexBoardEdge` emits the exact reset record `({ uartTx := some true, events := [.reset] }, .empty)`,
    2. `SvexStateRelNet net constSeqKeys (evalObservedRise net roms (coldLeanStateNet net b1) (AssertedReset.serviceInputs false rx0)).1 high` holds! -/
theorem checkEdge0CaseNet_sound (net : Netlist) (roms : Array (Array Nat))
    (hwf : checkNetlistSvexWfNet net roms = true) (m : SvexMachine)
    (seqMap preMap postMap : Std.HashMap String Nat)
    (paramMap : Std.HashMap String FourVec)
    (constSeqKeys : Array (String × FourVec))
    (hSeq : buildUniqueMap m.seq = .ok seqMap)
    (hPre : buildUniqueMap m.pre = .ok preMap)
    (hPost : buildUniqueMap m.post = .ok postMap)
    (hParam : buildUniqueMap m.params = .ok paramMap)
    (hBOp : seqMap.contains svexBOperandKey = true)
    (b1 rx0 : Bool)
    (hCheck : checkEdge0CaseNet net roms m preMap postMap constSeqKeys b1 rx0 = .ok ())
    (powerup : String → Int) (hb1 : intBit (powerup svexBOperandKey) 1 = b1)
    (edge : Nat) (ghost : ObserverGhost) :
    let rS := s14NativeObservedRise m (s14NativeCold m powerup) false rx0
    observeSvexBoardEdge rS.2.1 rS.2.2 edge ghost =
      ({ uartTx := some true, events := [.reset] }, ObserverGhost.empty) ∧
    SvexStateRelNet net constSeqKeys
      (evalObservedRise net roms (coldLeanStateNet net b1) (AssertedReset.serviceInputs false rx0)).1 rS.1 :=
  checkEdge0CaseAt_sound net
    (evalObservedRise net roms (coldLeanStateNet net b1) (AssertedReset.serviceInputs false rx0)).1
    (evalObservedRise_shape net (netlist_cone_wf net roms hwf).2.2.2.1 roms (coldLeanStateNet_shape net b1) _)
    (evalObservedRise_noZ net roms (coldLeanStateNet net b1) (coldLeanStateNet_noZ net b1) false rx0).1
    m seqMap preMap postMap paramMap constSeqKeys hSeq hPre hPost hParam hBOp b1 rx0 hCheck powerup hb1 edge ghost


theorem checkPromParamsNet_sound (roms : Array (Array Nat)) (proms : Array PromCell)
    (paramMap : Std.HashMap String FourVec)
    (h : checkPromParamsAuxNet roms proms paramMap 0 = .ok ()) :
    ∀ j (_hj : j < proms.size),
      paramMap.get? (hierToSvar ((proms.getD j default).name ++ "/ram_MEM") 0) =
        some (FourVec.ofNat (romRowsToNat (roms.getD (proms.getD j default).romIdx #[]))) := by
  intro j hj
  have hg : proms.getD j default = proms[j] := by simp [Array.getD, hj]
  rw [hg]
  exact checkPromParamsAuxNet_sound roms proms paramMap 0 h j hj (Nat.zero_le _)

end Stories260k.Proof.SvexVerifyBase
