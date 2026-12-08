/-
  Pure-Kernel Soundness of the Symbolic Bit Simplifier (`simplifyExprSet_sound`, `mkSymBitOp_sound`),
  Bitwise Vector Evaluator (`symBitwiseOp_sound`), DSP/Memory Symbolic Primitives, and
  Topological Symbolic SVEX DAG Evaluator (`evalSymCallNet_sound`, `evalDagSymNet_sound`).

  Parameterized over opaque `(net : Netlist) (roms : Array (Array Nat))` so `serviceNetlist`
  and `serviceRoms` are never unfolded in the Lean kernel (zero `sorry`, zero `native_decide`).
-/

import Stories260k.Proof.SvexVerifyTables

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

/-! ## 1. `SymBitOk` & Symbolic Bit Simplifier Soundness (`simplifyExprSet_sound`, `mkSymBitOp_sound`) -/

/-- Soundness invariant of a symbolic bit `sb : SymBit` against concrete bit `actual : Bit4`
    under virtual-wire valuation `W : Nat → Bit4`. -/
def SymBitOk (W : Nat → Bit4) (sb : SymBit) (actual : Bit4) : Prop :=
  (∀ c, sb.constVal = some c → c ≤ actual) ∧
  (∀ e ∈ sb.exprs, evalBitExpr W e ≤ actual)

theorem SymBitOk.mono {W : Nat → Bit4} {sb : SymBit} {a b : Bit4}
    (h : SymBitOk W sb a) (hab : a ≤ b) : SymBitOk W sb b :=
  ⟨fun c hc => Bit4.le_trans (h.1 c hc) hab,
   fun e he => Bit4.le_trans (h.2 e he) hab⟩

theorem symBitOk_ofConst (W : Nat → Bit4) (b : Bit4) :
    SymBitOk W (SymBit.ofConst b) b :=
  ⟨fun _ hc => by cases hc; exact Bit4.le_refl b, fun _ he => by cases he⟩

theorem symBitOk_ofX (W : Nat → Bit4) (b : Bit4) :
    SymBitOk W SymBit.ofX b :=
  ⟨fun _ hc => by cases hc; exact Bit4.x_le b, fun _ he => by cases he⟩

theorem symBitOk_ofWire (W : Nat → Bit4) (w : Nat) :
    SymBitOk W (SymBit.ofWire w) (W w) :=
  ⟨fun _ hc => (by cases hc),
   fun _ he => by rw [List.mem_singleton.mp he]; exact Bit4.le_refl (W w)⟩

theorem symBitOk_ofRes (W : Nat → Bit4) (r : ResWire) (off : Nat) :
    SymBitOk W (SymBit.ofRes r off) (evalResWire W off r) := by
  cases r with
  | const b => exact symBitOk_ofConst W b
  | wire w  => exact symBitOk_ofWire W (w + off)

theorem symBit_hasWire_le {W : Nat → Bit4} {sb : SymBit} {actual : Bit4} {w : Nat}
    (hok : SymBitOk W sb actual) (hw : sb.hasWire w = true) :
    W w ≤ actual := by
  unfold SymBit.hasWire at hw
  exact hok.2 (.wire w) (List.contains_iff_mem.mp hw)

theorem symBit_matchesRes_le {W : Nat → Bit4} {sb : SymBit} {actual : Bit4}
    {r : ResWire} {off : Nat}
    (hok : SymBitOk W sb actual) (hm : sb.matchesRes r off = true) :
    evalResWire W off r ≤ actual := by
  unfold SymBit.matchesRes at hm
  cases r with
  | const b =>
    exact hok.1 b (beq_iff_eq.mp hm)
  | wire w =>
    exact hok.2 (.wire (w + off)) (List.contains_iff_mem.mp hm)

theorem le_b4MuxStar_same {c b b1 b2 : Bit4} (h1 : b ≤ b1) (h2 : b ≤ b2) :
    b ≤ FourVec.b4MuxStar c b1 b2 := by
  cases b <;> cases b1 <;> cases b2 <;> cases c <;>
    first | decide | (exfalso; cases h1 <;> contradiction) | (exfalso; cases h2 <;> contradiction)

theorem le_b4Mux_unfloat_same {c b b1 b2 : Bit4} (h1 : b ≤ b1) (h2 : b ≤ b2) :
    FourVec.b4Unfloat b ≤ FourVec.b4Mux c b1 b2 := by
  cases b <;> cases b1 <;> cases b2 <;> cases c <;>
    first | decide | (exfalso; cases h1 <;> contradiction) | (exfalso; cases h2 <;> contradiction)

theorem symBitOk_muxStar_same {W : Nat → Bit4} {sb : SymBit} {c b1 b2 : Bit4}
    (h1 : SymBitOk W sb b1) (h2 : SymBitOk W sb b2) :
    SymBitOk W sb (FourVec.b4MuxStar c b1 b2) :=
  ⟨fun v hv => le_b4MuxStar_same (h1.1 v hv) (h2.1 v hv),
   fun e he => le_b4MuxStar_same (h1.2 e he) (h2.2 e he)⟩

theorem le_b4Unfloat_of_ne_z {a b : Bit4} (hne : a ≠ .z) (hle : a ≤ b) :
    a ≤ FourVec.b4Unfloat b := by
  cases a <;> cases b <;>
    first | decide | exact absurd rfl hne | (exfalso; cases hle <;> contradiction)

theorem bitExprNoZ_sound {W : Nat → Bit4} (hW : ∀ w, W w ≠ .z) :
    ∀ (e : BitExpr), bitExprNoZ e = true → evalBitExpr W e ≠ .z
  | .const b, h => by unfold bitExprNoZ at h; exact bne_iff_ne.mp h
  | .wire w, _ => hW w
  | .not a, _ => bit4_not_noZ _
  | .unf a, _ => by unfold evalBitExpr FourVec.b4Unfloat; cases evalBitExpr W a <;> decide
  | .and a b, _ => bit4_and_noZ _ _
  | .or a b, _ => bit4_or_noZ _ _
  | .xor a b, _ => bit4_xor_noZ _ _
  | .mux c t e, h => by
    unfold bitExprNoZ at h; simp only [Bool.and_eq_true] at h
    have ht := bitExprNoZ_sound hW t h.1.2
    have he := bitExprNoZ_sound hW e h.2
    unfold evalBitExpr FourVec.b4Mux FourVec.b4Unfloat
    cases evalBitExpr W c <;> cases hc1 : evalBitExpr W t <;> cases hc2 : evalBitExpr W e <;>
      first | decide | exact absurd hc1 ht | exact absurd hc2 he
  | .muxS c t e, h => by
    unfold bitExprNoZ at h; simp only [Bool.and_eq_true] at h
    have ht := bitExprNoZ_sound hW t h.1.2
    have he := bitExprNoZ_sound hW e h.2
    unfold evalBitExpr FourVec.b4MuxStar
    cases evalBitExpr W c <;> cases hc1 : evalBitExpr W t <;> cases hc2 : evalBitExpr W e <;>
      first | decide | exact absurd hc1 ht | exact absurd hc2 he

theorem symBitNoZ_unfloat {W : Nat → Bit4} (hW : ∀ w, W w ≠ .z) {sb : SymBit} {b : Bit4}
    (hnoz : symBitNoZ sb = true) (hok : SymBitOk W sb b) :
    SymBitOk W sb (FourVec.b4Unfloat b) := by
  unfold symBitNoZ at hnoz
  simp only [Bool.and_eq_true, List.all_eq_true] at hnoz
  refine ⟨fun c hc => ?_, fun e he => ?_⟩
  · have hne : c ≠ .z := by
      intro hz; subst hz; rw [hc] at hnoz; cases hnoz.1
    exact le_b4Unfloat_of_ne_z hne (hok.1 c hc)
  · exact le_b4Unfloat_of_ne_z (bitExprNoZ_sound hW e (hnoz.2 e he)) (hok.2 e he)

/-! ### `mergeSortedLe4` and `bitExprVars` -/

private theorem mergeSortedLe4_go_spec (rem : Nat) :
    ∀ (xs ys zs : List Nat),
      xs.Pairwise (· < ·) → ys.Pairwise (· < ·) →
      mergeSortedLe4.go xs ys rem = some zs →
      zs.Pairwise (· < ·) ∧ zs.length ≤ rem ∧ ∀ w, w ∈ zs ↔ w ∈ xs ∨ w ∈ ys := by
  induction rem with
  | zero =>
    intro xs ys zs hxs hys hgo
    cases xs with
    | nil =>
      cases ys with
      | nil =>
        unfold mergeSortedLe4.go at hgo; cases hgo
        exact ⟨List.Pairwise.nil, Nat.zero_le 0, fun _ => by simp⟩
      | cons b bs => unfold mergeSortedLe4.go at hgo; simp at hgo
    | cons a as =>
      cases ys <;> (unfold mergeSortedLe4.go at hgo; simp at hgo)
  | succ r ih =>
    intro xs ys zs hxs hys hgo
    cases xs with
    | nil =>
      cases ys with
      | nil =>
        unfold mergeSortedLe4.go at hgo; cases hgo
        exact ⟨List.Pairwise.nil, Nat.zero_le _, fun _ => by simp⟩
      | cons b bs =>
        unfold mergeSortedLe4.go at hgo
        have hr0 : ((r + 1) == 0) = false := rfl
        simp only [hr0, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, Option.map_eq_some_iff] at hgo
        rcases hgo with ⟨zs', hgo', rfl⟩
        rcases List.pairwise_cons.mp hys with ⟨hb, hbs⟩
        rcases ih [] bs zs' List.Pairwise.nil hbs hgo' with ⟨hp, hlen, hmem⟩
        refine ⟨List.pairwise_cons.mpr ⟨fun w hw => ?_, hp⟩, by simp; omega, fun w => ?_⟩
        · rcases (hmem w).mp hw with h | h; cases h; exact hb w h
        · simp only [List.mem_cons, hmem w, List.not_mem_nil, false_or]
    | cons a as =>
      rcases List.pairwise_cons.mp hxs with ⟨ha, has⟩
      have hr0 : ((r + 1) == 0) = false := rfl
      cases ys with
      | nil =>
        unfold mergeSortedLe4.go at hgo
        simp only [hr0, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, Option.map_eq_some_iff] at hgo
        rcases hgo with ⟨zs', hgo', rfl⟩
        rcases ih as [] zs' has List.Pairwise.nil hgo' with ⟨hp, hlen, hmem⟩
        refine ⟨List.pairwise_cons.mpr ⟨fun w hw => ?_, hp⟩, by simp; omega, fun w => ?_⟩
        · rcases (hmem w).mp hw with h | h; exact ha w h; cases h
        · simp only [List.mem_cons, hmem w, List.not_mem_nil, or_false]
      | cons b bs =>
        rcases List.pairwise_cons.mp hys with ⟨hb, hbs⟩
        unfold mergeSortedLe4.go at hgo
        simp only [hr0, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hgo
        by_cases hab : a == b
        · have hEq : a = b := beq_iff_eq.mp hab; subst hEq
          simp only [beq_self_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hgo
          rcases hgo with ⟨zs', hgo', rfl⟩
          rcases ih as bs zs' has hbs hgo' with ⟨hp, hlen, hmem⟩
          refine ⟨List.pairwise_cons.mpr ⟨fun w hw => ?_, hp⟩, by simp; omega, fun w => ?_⟩
          · rcases (hmem w).mp hw with h | h; exact ha w h; exact hb w h
          · simp only [List.mem_cons, hmem w]
            constructor
            · rintro (rfl | h | h); exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr h); exact Or.inr (Or.inr h)
            · rintro ((rfl | h) | (rfl | h)); exact Or.inl rfl; exact Or.inr (Or.inl h); exact Or.inl rfl; exact Or.inr (Or.inr h)
        · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hgo
          by_cases hlt : a < b
          · simp only [hlt, ↓reduceIte, Option.map_eq_some_iff] at hgo
            rcases hgo with ⟨zs', hgo', rfl⟩
            rcases ih as (b :: bs) zs' has hys hgo' with ⟨hp, hlen, hmem⟩
            refine ⟨List.pairwise_cons.mpr ⟨fun w hw => ?_, hp⟩, by simp; omega, fun w => ?_⟩
            · rcases (hmem w).mp hw with h | h
              · exact ha w h
              · rcases List.mem_cons.mp h with rfl | h'; exact hlt; exact Nat.lt_trans hlt (hb w h')
            · simp only [List.mem_cons, hmem w]
              constructor
              · rintro (rfl | h | h); exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr h); exact Or.inr h
              · rintro ((rfl | h) | h); exact Or.inl rfl; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
          · have hgt : b < a := by
              have : a ≠ b := fun h => hab (beq_iff_eq.mpr h)
              omega
            simp only [hlt, ↓reduceIte, Option.map_eq_some_iff] at hgo
            rcases hgo with ⟨zs', hgo', rfl⟩
            rcases ih (a :: as) bs zs' hxs hbs hgo' with ⟨hp, hlen, hmem⟩
            refine ⟨List.pairwise_cons.mpr ⟨fun w hw => ?_, hp⟩, by simp; omega, fun w => ?_⟩
            · rcases (hmem w).mp hw with h | h
              · rcases List.mem_cons.mp h with rfl | h'; exact hgt; exact Nat.lt_trans hgt (ha w h')
              · exact hb w h
            · simp only [List.mem_cons, hmem w]
              constructor
              · rintro (rfl | h | h); exact Or.inr (Or.inl rfl); exact Or.inl h; exact Or.inr (Or.inr h)
              · rintro (h | (rfl | h)); exact Or.inr (Or.inl h); exact Or.inl rfl; exact Or.inr (Or.inr h)

theorem mergeSortedLe4_spec {xs ys zs : List Nat}
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·))
    (h : mergeSortedLe4 xs ys = some zs) :
    zs.Pairwise (· < ·) ∧ zs.length ≤ 4 ∧ ∀ w, w ∈ zs ↔ w ∈ xs ∨ w ∈ ys :=
  mergeSortedLe4_go_spec 4 xs ys zs hxs hys h

theorem bitExprVars_spec :
    ∀ (e : BitExpr) {vs : List Nat}, bitExprVars e = some vs →
      vs.Pairwise (· < ·) ∧ vs.length ≤ 4 ∧
      ∀ (vk : VarsKey) (W : Nat → Bit4),
        vk.len ≤ 4 →
        (∀ i j, i < vk.len → j < vk.len → i ≠ j → vk.get i ≠ vk.get j) →
        (∀ w ∈ vs, ∃ j < vk.len, vk.get j = w) →
        evalBitExprAt vk (varsKeyIdx vk W) e = evalBitExpr W e
  | .const b, _, h => by
    unfold bitExprVars at h; cases h
    exact ⟨List.Pairwise.nil, Nat.zero_le 4, fun _ _ _ _ _ => rfl⟩
  | .wire w, _, h => by
    unfold bitExprVars at h; cases h
    refine ⟨List.pairwise_singleton _ w, show 1 ≤ 4 by decide, fun vk W hle hnd hmem => ?_⟩
    unfold evalBitExprAt evalBitExpr
    exact lookupVarsKey_eq vk hnd hle W w (hmem w List.mem_cons_self)
  | .not a, _, h => by
    rcases bitExprVars_spec a h with ⟨hp, hl, hev⟩
    exact ⟨hp, hl, fun vk W hle hnd hm => by
      unfold evalBitExprAt evalBitExpr; rw [hev vk W hle hnd hm]⟩
  | .unf a, _, h => by
    rcases bitExprVars_spec a h with ⟨hp, hl, hev⟩
    exact ⟨hp, hl, fun vk W hle hnd hm => by
      unfold evalBitExprAt evalBitExpr; rw [hev vk W hle hnd hm]⟩
  | .and a b, vs, h => by
    unfold bitExprVars at h
    cases ha : bitExprVars a with
    | none => rw [ha] at h; cases h
    | some va =>
      cases hb : bitExprVars b with
      | none => rw [ha, hb] at h; cases h
      | some vb =>
        rw [ha, hb] at h
        rcases bitExprVars_spec a ha with ⟨hpa, _, heva⟩
        rcases bitExprVars_spec b hb with ⟨hpb, _, hevb⟩
        rcases mergeSortedLe4_spec hpa hpb h with ⟨hp, hl, hmem⟩
        refine ⟨hp, hl, fun vk W hle hnd hm => ?_⟩
        unfold evalBitExprAt evalBitExpr
        rw [heva vk W hle hnd (fun w hw => hm w ((hmem w).mpr (Or.inl hw))),
            hevb vk W hle hnd (fun w hw => hm w ((hmem w).mpr (Or.inr hw)))]
  | .or a b, vs, h => by
    unfold bitExprVars at h
    cases ha : bitExprVars a with
    | none => rw [ha] at h; cases h
    | some va =>
      cases hb : bitExprVars b with
      | none => rw [ha, hb] at h; cases h
      | some vb =>
        rw [ha, hb] at h
        rcases bitExprVars_spec a ha with ⟨hpa, _, heva⟩
        rcases bitExprVars_spec b hb with ⟨hpb, _, hevb⟩
        rcases mergeSortedLe4_spec hpa hpb h with ⟨hp, hl, hmem⟩
        refine ⟨hp, hl, fun vk W hle hnd hm => ?_⟩
        unfold evalBitExprAt evalBitExpr
        rw [heva vk W hle hnd (fun w hw => hm w ((hmem w).mpr (Or.inl hw))),
            hevb vk W hle hnd (fun w hw => hm w ((hmem w).mpr (Or.inr hw)))]
  | .xor a b, vs, h => by
    unfold bitExprVars at h
    cases ha : bitExprVars a with
    | none => rw [ha] at h; cases h
    | some va =>
      cases hb : bitExprVars b with
      | none => rw [ha, hb] at h; cases h
      | some vb =>
        rw [ha, hb] at h
        rcases bitExprVars_spec a ha with ⟨hpa, _, heva⟩
        rcases bitExprVars_spec b hb with ⟨hpb, _, hevb⟩
        rcases mergeSortedLe4_spec hpa hpb h with ⟨hp, hl, hmem⟩
        refine ⟨hp, hl, fun vk W hle hnd hm => ?_⟩
        unfold evalBitExprAt evalBitExpr
        rw [heva vk W hle hnd (fun w hw => hm w ((hmem w).mpr (Or.inl hw))),
            hevb vk W hle hnd (fun w hw => hm w ((hmem w).mpr (Or.inr hw)))]
  | .mux c t e, vs, h => by
    unfold bitExprVars at h
    cases hc : bitExprVars c with
    | none => rw [hc] at h; cases h
    | some vc =>
      cases ht : bitExprVars t with
      | none => rw [hc, ht] at h; cases h
      | some vt =>
        cases he : bitExprVars e with
        | none => rw [hc, ht, he] at h; cases h
        | some ve =>
          rw [hc, ht, he] at h; dsimp only [] at h
          cases hm1 : mergeSortedLe4 vc vt with
          | none => rw [hm1] at h; cases h
          | some vct =>
            rw [hm1] at h
            rcases bitExprVars_spec c hc with ⟨hpc, _, hevc⟩
            rcases bitExprVars_spec t ht with ⟨hpt, _, hevt⟩
            rcases bitExprVars_spec e he with ⟨hpe, _, heve⟩
            rcases mergeSortedLe4_spec hpc hpt hm1 with ⟨hpct, _, hmct⟩
            rcases mergeSortedLe4_spec hpct hpe h with ⟨hp, hl, hmce⟩
            refine ⟨hp, hl, fun vk W hle hnd hm => ?_⟩
            unfold evalBitExprAt evalBitExpr
            rw [hevc vk W hle hnd (fun w hw => hm w ((hmce w).mpr (Or.inl ((hmct w).mpr (Or.inl hw))))),
                hevt vk W hle hnd (fun w hw => hm w ((hmce w).mpr (Or.inl ((hmct w).mpr (Or.inr hw))))),
                heve vk W hle hnd (fun w hw => hm w ((hmce w).mpr (Or.inr hw)))]
  | .muxS c t e, vs, h => by
    unfold bitExprVars at h
    cases hc : bitExprVars c with
    | none => rw [hc] at h; cases h
    | some vc =>
      cases ht : bitExprVars t with
      | none => rw [hc, ht] at h; cases h
      | some vt =>
        cases he : bitExprVars e with
        | none => rw [hc, ht, he] at h; cases h
        | some ve =>
          rw [hc, ht, he] at h; dsimp only [] at h
          cases hm1 : mergeSortedLe4 vc vt with
          | none => rw [hm1] at h; cases h
          | some vct =>
            rw [hm1] at h
            rcases bitExprVars_spec c hc with ⟨hpc, _, hevc⟩
            rcases bitExprVars_spec t ht with ⟨hpt, _, hevt⟩
            rcases bitExprVars_spec e he with ⟨hpe, _, heve⟩
            rcases mergeSortedLe4_spec hpc hpt hm1 with ⟨hpct, _, hmct⟩
            rcases mergeSortedLe4_spec hpct hpe h with ⟨hp, hl, hmce⟩
            refine ⟨hp, hl, fun vk W hle hnd hm => ?_⟩
            unfold evalBitExprAt evalBitExpr
            rw [hevc vk W hle hnd (fun w hw => hm w ((hmce w).mpr (Or.inl ((hmct w).mpr (Or.inl hw))))),
                hevt vk W hle hnd (fun w hw => hm w ((hmce w).mpr (Or.inl ((hmct w).mpr (Or.inr hw))))),
                heve vk W hle hnd (fun w hw => hm w ((hmce w).mpr (Or.inr hw)))]

/-! ### `addWireWithPost_sound`, `simplifyExprSet_sound`, and `mkSymBitOp_sound` -/

private theorem mem_of_mem_take {α : Type} (n : Nat) : ∀ {xs : List α} {x : α}, x ∈ xs.take n → x ∈ xs := by
  induction n with
  | zero => intro xs x h; simp at h
  | succ m ih =>
    intro xs x h
    cases xs with
    | nil => simp at h
    | cons y ys =>
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (ih h')

private theorem addWireWithPost_sound {net : Netlist} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    (allowPost : Bool) (w : Nat) (actual : Bit4)
    (hw : stepWireValNet net lowSt preW highSt postW w ≤ actual)
    (outWires : List BitExpr) (seenWires : Std.HashSet Nat)
    (how : ∀ e ∈ outWires, evalBitExpr (stepWireValNet net lowSt preW highSt postW) e ≤ actual) :
    ∀ e ∈ (addWireWithPost st allowPost w outWires seenWires).1,
      evalBitExpr (stepWireValNet net lowSt preW highSt postW) e ≤ actual := by
  let W := stepWireValNet net lowSt preW highSt postW
  unfold addWireWithPost
  generalize h1Eq : (if !seenWires.contains w then (BitExpr.wire w :: outWires, seenWires.insert w) else (outWires, seenWires)) = p1
  rcases p1 with ⟨ow1, sw1⟩
  dsimp only []
  have how1 : ∀ e ∈ ow1, evalBitExpr W e ≤ actual := by
    split at h1Eq
    · cases h1Eq; intro e he; rcases List.mem_cons.mp he with rfl | he'
      · exact hw
      · exact how e he'
    · cases h1Eq; exact how
  split
  · cases hget : st.preToPost.get? w with
    | none =>
      rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hget]
      simpa using how1
    | some lst =>
      have hp2p := hst.hPreToPost w lst hget
      rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hget]
      dsimp only [Option.getD]
      exact array_foldl_inv lst (ow1, sw1) _
        (fun p => ∀ e ∈ p.1, evalBitExpr W e ≤ actual) how1
        fun acc j hj hacc => by
          rcases acc with ⟨ow, sw⟩
          dsimp only []
          split
          · intro e he; rcases List.mem_cons.mp he with rfl | he'
            · exact Bit4.le_trans (hp2p lst[j] (Array.mem_toList_iff.mpr (Array.getElem_mem hj))) hw
            · exact hacc e he'
          · exact hacc
  · exact how1

private theorem simplifyExprSetAux_sound {net : Netlist} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    (allowPost : Bool)
    (cmap : Std.HashMap VarsKey (Array (Nat × Array Bit4)))
    (hcmap : ∀ vk lst, cmap.get? vk = some lst →
      vk.len ≤ 4 ∧ ∀ p ∈ lst.toList, p.2.size = pow4 vk.len ∧
        stepWireValNet net lowSt preW highSt postW p.1 ≤
          evalTT p.2 vk (stepWireValNet net lowSt preW highSt postW))
    (actual : Bit4) :
    ∀ (cands outWires outExprs : List BitExpr)
      (seenWires : Std.HashSet Nat) (seenTTs : Std.HashSet (VarsKey × Array Bit4)),
      (∀ e ∈ outWires, evalBitExpr (stepWireValNet net lowSt preW highSt postW) e ≤ actual) →
      (∀ e ∈ outExprs, evalBitExpr (stepWireValNet net lowSt preW highSt postW) e ≤ actual) →
      (∀ e ∈ cands, evalBitExpr (stepWireValNet net lowSt preW highSt postW) e ≤ actual) →
      SymBitOk (stepWireValNet net lowSt preW highSt postW)
        (simplifyExprSetAux st allowPost cmap outWires outExprs seenWires seenTTs cands) actual := by
  let W := stepWireValNet net lowSt preW highSt postW
  intro cands
  induction cands with
  | nil =>
    intro outWires outExprs seenWires seenTTs how hoe _
    unfold simplifyExprSetAux
    dsimp only []
    split
    · exact symBitOk_ofX W actual
    · refine ⟨fun _ hc => (by cases hc), fun e he => ?_⟩
      rcases List.mem_append.mp he with h1 | h2
      · exact how e (List.mem_reverse.mp h1)
      · exact hoe e (List.mem_reverse.mp (mem_of_mem_take 4 h2))
  | cons e rest ih =>
    intro outWires outExprs seenWires seenTTs how hoe hcands
    have heOk : evalBitExpr W e ≤ actual := hcands e List.mem_cons_self
    have hrestOk : ∀ e' ∈ rest, evalBitExpr W e' ≤ actual :=
      fun e' he' => hcands e' (List.mem_cons_of_mem e he')
    have ih_expr : ∀ (e0 : BitExpr),
        simplifyExprSetAux st allowPost cmap outWires outExprs seenWires seenTTs (e0 :: rest) =
          (match bitExprVars e0 with
          | none => simplifyExprSetAux st allowPost cmap outWires outExprs seenWires seenTTs rest
          | some vs =>
            match VarsKey.ofSortedList vs with
            | none => simplifyExprSetAux st allowPost cmap outWires outExprs seenWires seenTTs rest
            | some vk =>
              let fullTT := bitExprTT vk e0
              let (rvk, rtt) := reduceVarsTT vk fullTT
              if rvk.len == 0 then
                let c := rtt.getD 0 .x
                if c != .x then SymBit.ofConst c
                else simplifyExprSetAux st allowPost cmap outWires outExprs seenWires seenTTs rest
              else if rvk.len == 1 && rtt == ttId4 then
                let (ow', sw') := addWireWithPost st allowPost rvk.v0 outWires seenWires
                simplifyExprSetAux st allowPost cmap ow' outExprs sw' seenTTs rest
              else
                let (ow', sw') :=
                  (cmap.getD rvk #[]).foldl (init := (outWires, seenWires)) fun (ow, sw) (outW, cellTT) =>
                    if ttLeBool cellTT rtt && !sw.contains outW then
                      (.wire outW :: ow, sw.insert outW)
                    else (ow, sw)
                let (oe', stt') :=
                  if rvk.len <= 3 then
                    let key := (rvk, rtt)
                    if !seenTTs.contains key then (e0 :: outExprs, seenTTs.insert key)
                    else (outExprs, seenTTs)
                  else (outExprs, seenTTs)
                simplifyExprSetAux st allowPost cmap ow' oe' sw' stt' rest) →
        evalBitExpr W e0 ≤ actual →
        SymBitOk W (simplifyExprSetAux st allowPost cmap outWires outExprs seenWires seenTTs (e0 :: rest)) actual := by
      intro e0 hstep he0Ok
      rw [hstep]
      cases hvs : bitExprVars e0 with
      | none => exact ih outWires outExprs seenWires seenTTs how hoe hrestOk
      | some vs =>
        dsimp only []
        cases hvk : VarsKey.ofSortedList vs with
        | none => exact ih outWires outExprs seenWires seenTTs how hoe hrestOk
        | some vk =>
          dsimp only []
          rcases bitExprVars_spec e0 hvs with ⟨hsorted, _, hevalAt⟩
          rcases varsKey_ofSortedList_len hvk with ⟨hvkLen, hvkLe4, hvkGet⟩
          have hnd := varsKey_ofSortedList_nodup (hsorted.imp fun h => Nat.ne_of_lt h) hvk
          have hmemVk : ∀ w ∈ vs, ∃ j < vk.len, vk.get j = w := fun w hw => by
            rcases List.mem_iff_getElem.mp hw with ⟨j, hj, rfl⟩
            exact ⟨j, hvkLen.symm ▸ hj, hvkGet j (hvkLen.symm ▸ hj)⟩
          have hFullEq : evalTT (bitExprTT vk e0) vk W = evalBitExpr W e0 := by
            rw [evalTT_eq_getD, bitExprTT, array_getD_pos _ _ _ (by simp [varsKeyIdx_lt]), Array.getElem_ofFn]
            exact hevalAt vk W hvkLe4 hnd hmemVk
          have hRed := reduceVarsTT_sound vk hvkLe4 (bitExprTT vk e0) W
          cases hredEq : reduceVarsTT vk (bitExprTT vk e0) with
          | mk rvk rtt =>
            rw [hredEq] at hRed
            dsimp only [] at hRed ⊢
            have hRttLe : evalTT rtt rvk W ≤ actual := by
              rw [hRed.2.2, hFullEq]; exact he0Ok
            split
            · rename_i hlen0
              split
              · have h0 : rvk.len = 0 := beq_iff_eq.mp hlen0
                have hcLe : rtt.getD 0 .x ≤ actual := by
                  have : evalTT rtt rvk W = rtt.getD 0 .x := by unfold evalTT; simp [h0]
                  rw [← this]; exact hRttLe
                exact (symBitOk_ofConst W _).mono hcLe
              · exact ih outWires outExprs seenWires seenTTs how hoe hrestOk
            · split
              · rename_i hId
                simp only [Bool.and_eq_true, beq_iff_eq] at hId
                have hv0Le : W rvk.v0 ≤ actual := by
                  have : evalTT rtt rvk W = W rvk.v0 := by
                    rw [hId.2]; unfold evalTT ttId4; simp only [hId.1]; cases W rvk.v0 <;> rfl
                  rw [← this]; exact hRttLe
                generalize hAdd : addWireWithPost st allowPost rvk.v0 outWires seenWires = p
                rcases p with ⟨ow', sw'⟩
                have how' : ∀ e' ∈ ow', evalBitExpr W e' ≤ actual := by
                  have h1 := addWireWithPost_sound hst allowPost rvk.v0 actual hv0Le outWires seenWires how
                  rw [hAdd] at h1; exact h1
                exact ih ow' outExprs sw' seenTTs how' hoe hrestOk
              · generalize hFold : (cmap.getD rvk #[]).foldl _ (outWires, seenWires) = p1
                rcases p1 with ⟨ow', sw'⟩
                generalize hOe : (if rvk.len ≤ 3 then _ else (outExprs, seenTTs)) = p2
                rcases p2 with ⟨oe', stt'⟩
                have how' : ∀ e' ∈ ow', evalBitExpr W e' ≤ actual := by
                  have h1 : ∀ e' ∈ ((cmap.getD rvk #[]).foldl
                      (fun (ow, sw) (outW, cellTT) =>
                        if ttLeBool cellTT rtt && !sw.contains outW then (BitExpr.wire outW :: ow, sw.insert outW)
                        else (ow, sw))
                      (outWires, seenWires)).1, evalBitExpr W e' ≤ actual := by
                    cases hget : cmap.get? rvk with
                    | none =>
                      rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hget]
                      simpa using how
                    | some lst =>
                      rcases hcmap rvk lst hget with ⟨_, hall⟩
                      rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hget]
                      dsimp only [Option.getD]
                      exact array_foldl_inv lst (outWires, seenWires) _
                        (fun p => ∀ e' ∈ p.1, evalBitExpr W e' ≤ actual) how
                        fun acc j hj hacc => by
                          rcases acc with ⟨ow, sw⟩
                          rcases hlj : lst[j] with ⟨outW, cellTT⟩
                          dsimp only []
                          split
                          · rename_i hcond
                            simp only [Bool.and_eq_true] at hcond
                            have hmemL : (outW, cellTT) ∈ lst.toList := by
                              rw [← hlj]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hj)
                            rcases hall (outW, cellTT) hmemL with ⟨hsz, hwLe⟩
                            have hCellLe : evalTT cellTT rvk W ≤ evalTT rtt rvk W :=
                              ttLeBool_sound cellTT rtt rvk W hsz hcond.1
                            intro e' he'
                            rcases List.mem_cons.mp he' with rfl | he''
                            · exact Bit4.le_trans hwLe (Bit4.le_trans hCellLe hRttLe)
                            · exact hacc e' he''
                          · exact hacc
                  rw [hFold] at h1; exact h1
                have hoe' : ∀ e' ∈ oe', evalBitExpr W e' ≤ actual := by
                  split at hOe
                  · split at hOe
                    · cases hOe; intro e' he'; rcases List.mem_cons.mp he' with rfl | he''
                      · exact he0Ok
                      · exact hoe e' he''
                    · cases hOe; exact hoe
                  · cases hOe; exact hoe
                exact ih ow' oe' sw' stt' how' hoe' hrestOk
    cases e with
    | const b =>
      unfold simplifyExprSetAux
      dsimp only []
      split
      · exact (symBitOk_ofConst W b).mono heOk
      · exact ih outWires outExprs seenWires seenTTs how hoe hrestOk
    | wire w =>
      unfold simplifyExprSetAux
      dsimp only []
      generalize hAdd : addWireWithPost st allowPost w outWires seenWires = p
      rcases p with ⟨ow', sw'⟩
      dsimp only []
      have how' : ∀ e' ∈ ow', evalBitExpr W e' ≤ actual := by
        have h1 := addWireWithPost_sound hst allowPost w actual heOk outWires seenWires how
        rw [hAdd] at h1; exact h1
      exact ih ow' outExprs sw' seenTTs how' hoe hrestOk
    | not a => exact ih_expr (.not a) rfl heOk
    | unf a => exact ih_expr (.unf a) rfl heOk
    | and a b => exact ih_expr (.and a b) rfl heOk
    | or a b => exact ih_expr (.or a b) rfl heOk
    | xor a b => exact ih_expr (.xor a b) rfl heOk
    | mux c t e0 => exact ih_expr (.mux c t e0) rfl heOk
    | muxS c t e0 => exact ih_expr (.muxS c t e0) rfl heOk

theorem simplifyExprSet_sound {net : Netlist} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    (allowPost : Bool) (cands : List BitExpr) (actual : Bit4)
    (hcands : ∀ e ∈ cands, evalBitExpr (stepWireValNet net lowSt preW highSt postW) e ≤ actual) :
    SymBitOk (stepWireValNet net lowSt preW highSt postW)
      (simplifyExprSet st allowPost cands) actual := by
  let W := stepWireValNet net lowSt preW highSt postW
  unfold simplifyExprSet
  apply simplifyExprSetAux_sound hst allowPost _ _ actual cands [] [] {} {}
    (fun _ h => by cases h) (fun _ h => by cases h) hcands
  cases allowPost with
  | true => exact hst.hAllByVars
  | false =>
    intro vk lst hget
    rcases hst.hPreTbl.hByVars vk lst hget with ⟨hlen, hvkLt, hall⟩
    refine ⟨hlen, fun p hp => ?_⟩
    rcases hall p hp with ⟨hsz, hpLt, hpEq⟩
    have hTT : evalTT p.2 vk (fun u => preW.getD u .x) = evalTT p.2 vk W := by
      unfold evalTT; dsimp only [W]
      match hl : vk.len with
      | 0 => rfl
      | 1 =>
        have h0 := hvkLt 0 (by omega); simp only [VarsKey.get] at h0
        rw [stepWireValNet_pre lowSt preW highSt postW h0]; rfl
      | 2 =>
        have h0 := hvkLt 0 (by omega); have h1 := hvkLt 1 (by omega)
        simp only [VarsKey.get] at h0 h1
        rw [stepWireValNet_pre lowSt preW highSt postW h0, stepWireValNet_pre lowSt preW highSt postW h1]; rfl
      | 3 =>
        have h0 := hvkLt 0 (by omega); have h1 := hvkLt 1 (by omega); have h2 := hvkLt 2 (by omega)
        simp only [VarsKey.get] at h0 h1 h2
        rw [stepWireValNet_pre lowSt preW highSt postW h0, stepWireValNet_pre lowSt preW highSt postW h1,
            stepWireValNet_pre lowSt preW highSt postW h2]; rfl
      | 4 =>
        have h0 := hvkLt 0 (by omega); have h1 := hvkLt 1 (by omega)
        have h2 := hvkLt 2 (by omega); have h3 := hvkLt 3 (by omega)
        simp only [VarsKey.get] at h0 h1 h2 h3
        rw [stepWireValNet_pre lowSt preW highSt postW h0, stepWireValNet_pre lowSt preW highSt postW h1,
            stepWireValNet_pre lowSt preW highSt postW h2, stepWireValNet_pre lowSt preW highSt postW h3]
      | _ + 5 => omega
    dsimp only [W] at hTT ⊢
    rw [stepWireValNet_pre _ _ _ _ hpLt, hpEq, hTT]
    exact ⟨hsz, Bit4.le_refl _⟩

@[inline] def evalBitOpKind : BitOpKind → Bit4 → Bit4 → Bit4 → Bit4
  | .not,  a, _, _ => a.not
  | .unf,  a, _, _ => FourVec.b4Unfloat a
  | .and,  a, b, _ => Bit4.and a b
  | .or,   a, b, _ => Bit4.or a b
  | .xor,  a, b, _ => Bit4.xor a b
  | .mux,  a, b, c => FourVec.b4Mux a b c
  | .muxS, a, b, c => FourVec.b4MuxStar a b c

private theorem symBitCands_ok {W : Nat → Bit4} {sb : SymBit} {actual : Bit4}
    (h : SymBitOk W sb actual) :
    ∀ e ∈ (match sb.constVal with | some v => [BitExpr.const v] | none => sb.exprs),
      evalBitExpr W e ≤ actual := by
  cases hc : sb.constVal with
  | some v =>
    intro e he; rcases List.mem_singleton.mp he with rfl
    exact h.1 v hc
  | none => exact h.2

theorem mkSymBitOp_sound {net : Netlist} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    (allowPost : Bool) (op : BitOpKind)
    {a b c : SymBit} {va vb vc : Bit4}
    (ha : SymBitOk (stepWireValNet net lowSt preW highSt postW) a va)
    (hb : SymBitOk (stepWireValNet net lowSt preW highSt postW) b vb)
    (hc : SymBitOk (stepWireValNet net lowSt preW highSt postW) c vc) :
    SymBitOk (stepWireValNet net lowSt preW highSt postW)
      (mkSymBitOp st allowPost op a b c) (evalBitOpKind op va vb vc) := by
  let W := stepWireValNet net lowSt preW highSt postW
  cases op with
  | not =>
    unfold mkSymBitOp evalBitOpKind
    cases hca : a.constVal with
    | some v => exact (symBitOk_ofConst W v.not).mono (Bit4.not_mono (ha.1 v hca))
    | none =>
      apply simplifyExprSet_sound hst allowPost _ va.not
      intro e he; rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      exact Bit4.not_mono (ha.2 e0 he0)
  | unf =>
    unfold mkSymBitOp evalBitOpKind
    cases hca : a.constVal with
    | some v => exact (symBitOk_ofConst W (FourVec.b4Unfloat v)).mono (FourVec.b4Unfloat_mono (ha.1 v hca))
    | none =>
      apply simplifyExprSet_sound hst allowPost _ (FourVec.b4Unfloat va)
      intro e he; rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      exact FourVec.b4Unfloat_mono (ha.2 e0 he0)
  | and | or | xor =>
    have hl0 := symBitCands_ok ha
    have hl1 := symBitCands_ok hb
    have hBinCands : ∀ (opB : BitOpKind),
        (∀ x0 y0 x1 y1, x0 ≤ y0 → x1 ≤ y1 →
          evalBitExpr W (match opB with | .and => BitExpr.and (.const x0) (.const x1) | .or => BitExpr.or (.const x0) (.const x1) | _ => BitExpr.xor (.const x0) (.const x1)) ≤
            evalBitOpKind opB y0 y1 vc) →
        ∀ e ∈ ((match a.constVal with | some v => [BitExpr.const v] | none => a.exprs).flatMap fun e0 =>
          (match b.constVal with | some v => [BitExpr.const v] | none => b.exprs).filterMap fun e1 =>
            match bitExprVars e0, bitExprVars e1 with
            | some v0, some v1 =>
              match mergeSortedLe4 v0 v1 with
              | some _ => some (match opB with | .and => BitExpr.and e0 e1 | .or => BitExpr.or e0 e1 | _ => BitExpr.xor e0 e1)
              | none => none
            | _, _ => none),
          evalBitExpr W e ≤ evalBitOpKind opB va vb vc := by
      intro opB hmono e he
      rcases List.mem_flatMap.mp he with ⟨e0, he0, he1⟩
      rcases List.mem_filterMap.mp he1 with ⟨e1, he1m, hfm⟩
      have h0 := hl0 e0 he0
      have h1 := hl1 e1 he1m
      cases hv0 : bitExprVars e0 <;> cases hv1 : bitExprVars e1 <;> rw [hv0, hv1] at hfm <;> dsimp only [] at hfm
      any_goals cases hfm
      rename_i v0 v1
      cases hm : mergeSortedLe4 v0 v1 <;> rw [hm] at hfm <;> dsimp only [] at hfm
      · cases hfm
      · injection hfm with hfm'; subst hfm'
        cases opB <;> exact hmono _ _ _ _ h0 h1
    first
    | (unfold mkSymBitOp; dsimp only []
       have hCand := hBinCands .and fun _ _ _ _ => Bit4.and_mono
       cases hca : a.constVal <;> cases hcb : b.constVal <;> rw [hca, hcb] at hCand <;> dsimp only [] at hCand ⊢
       · exact simplifyExprSet_sound hst allowPost _ _ hCand
       · rename_i cb
         split
         · rename_i hz
           have hcb0 : some cb = some .zero := by simpa [beq_iff_eq] using hz
           cases hcb0
           have hvb0 : vb = .zero := Bit4.eq_of_zero_le (hb.1 .zero hcb)
           subst hvb0
           have : evalBitOpKind .and va .zero vc = .zero := by cases va <;> rfl
           rw [this]; exact symBitOk_ofConst W .zero
         · split
           · rename_i h1; cases h1
           · exact simplifyExprSet_sound hst allowPost _ _ hCand
       · rename_i ca
         split
         · rename_i hz
           have hca0 : some ca = some .zero := by simpa [beq_iff_eq] using hz
           cases hca0
           have hva0 : va = .zero := Bit4.eq_of_zero_le (ha.1 .zero hca)
           subst hva0
           have : evalBitOpKind .and .zero vb vc = .zero := by cases vb <;> rfl
           rw [this]; exact symBitOk_ofConst W .zero
         · split
           · rename_i h1; cases h1
           · exact simplifyExprSet_sound hst allowPost _ _ hCand
       · rename_i ca cb
         exact (symBitOk_ofConst W _).mono (Bit4.and_mono (ha.1 ca hca) (hb.1 cb hcb)))
    | (unfold mkSymBitOp; dsimp only []
       have hCand := hBinCands .or fun _ _ _ _ => Bit4.or_mono
       cases hca : a.constVal <;> cases hcb : b.constVal <;> rw [hca, hcb] at hCand <;> dsimp only [] at hCand ⊢
       · exact simplifyExprSet_sound hst allowPost _ _ hCand
       · rename_i cb
         split
         · rename_i h1; cases h1
         · split
           · rename_i ho
             have hcb1 : some cb = some .one := by simpa [beq_iff_eq] using ho
             cases hcb1
             have hvb1 : vb = .one := Bit4.eq_of_one_le (hb.1 .one hcb)
             subst hvb1
             have : evalBitOpKind .or va .one vc = .one := by cases va <;> rfl
             rw [this]; exact symBitOk_ofConst W .one
           · exact simplifyExprSet_sound hst allowPost _ _ hCand
       · rename_i ca
         split
         · rename_i h1; cases h1
         · split
           · rename_i ho
             have hca1 : some ca = some .one := by simpa [beq_iff_eq] using ho
             cases hca1
             have hva1 : va = .one := Bit4.eq_of_one_le (ha.1 .one hca)
             subst hva1
             have : evalBitOpKind .or .one vb vc = .one := by cases vb <;> rfl
             rw [this]; exact symBitOk_ofConst W .one
           · exact simplifyExprSet_sound hst allowPost _ _ hCand
       · rename_i ca cb
         exact (symBitOk_ofConst W _).mono (Bit4.or_mono (ha.1 ca hca) (hb.1 cb hcb)))
    | (unfold mkSymBitOp; dsimp only []
       have hCand := hBinCands .xor fun _ _ _ _ => Bit4.xor_mono
       cases hca : a.constVal <;> cases hcb : b.constVal <;> rw [hca, hcb] at hCand <;> dsimp only [] at hCand ⊢
       · exact simplifyExprSet_sound hst allowPost _ _ hCand
       · exact simplifyExprSet_sound hst allowPost _ _ hCand
       · exact simplifyExprSet_sound hst allowPost _ _ hCand
       · rename_i ca cb
         exact (symBitOk_ofConst W _).mono (Bit4.xor_mono (ha.1 ca hca) (hb.1 cb hcb)))
  | mux | muxS =>
    unfold mkSymBitOp; dsimp only []
    have hlt := symBitCands_ok ha
    have hla := symBitCands_ok hb
    have hlb := symBitCands_ok hc
    split
    · rename_i ha0
      have hva0 : va = .zero := Bit4.eq_of_zero_le (ha.1 .zero (beq_iff_eq.mp ha0))
      subst hva0
      exact simplifyExprSet_sound hst allowPost _ vc hlb
    · split
      · rename_i ha1
        have hva1 : va = .one := Bit4.eq_of_one_le (ha.1 .one (beq_iff_eq.mp ha1))
        subst hva1
        exact simplifyExprSet_sound hst allowPost _ vb hla
      · split
        · rename_i hbc
          have hEq : b = c := beq_iff_eq.mp hbc; subst hEq
          first
          | (dsimp only [beq_self_eq_true, ↓reduceIte, evalBitOpKind]
             cases hcb : b.constVal with
             | some v =>
               exact (symBitOk_ofConst W _).mono (le_b4Mux_unfloat_same (hb.1 v hcb) (hc.1 v hcb))
             | none =>
               apply simplifyExprSet_sound hst allowPost
               intro e he; rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
               exact le_b4Mux_unfloat_same (hb.2 e0 he0) (hc.2 e0 he0))
          | (change SymBitOk W b (FourVec.b4MuxStar va vb vc)
             exact symBitOk_muxStar_same hb hc)
        · apply simplifyExprSet_sound hst allowPost
          intro e he
          rcases List.mem_flatMap.mp he with ⟨et, het, he1⟩
          rcases List.mem_flatMap.mp he1 with ⟨ea, hea, he2⟩
          rcases List.mem_filterMap.mp he2 with ⟨eb, heb, hfm⟩
          have ht := hlt et het
          have h1 := hla ea hea
          have h2 := hlb eb heb
          cases hvt : bitExprVars et <;> cases hva : bitExprVars ea <;> cases hvb : bitExprVars eb <;>
            rw [hvt, hva, hvb] at hfm <;> dsimp only [] at hfm
          any_goals cases hfm
          rename_i vt vta vtb
          cases hm1 : mergeSortedLe4 vt vta <;> rw [hm1] at hfm <;> dsimp only [] at hfm
          · cases hfm
          · rename_i vta'
            cases hm2 : mergeSortedLe4 vta' vtb <;> rw [hm2] at hfm <;> dsimp only [] at hfm
            · cases hfm
            · injection hfm with hfm'; subst hfm'
              first
                | exact FourVec.b4Mux_mono ht h1 h2
                | exact FourVec.b4MuxStar_mono ht h1 h2

/-! ## 2. `SymAddrOk`, `MemRdBitOk`, `SymWriteChain`, `AluSignExt45`, & `SymValOkNet` -/

def addrVecMatch (W : Nat → Bit4) (abits : Array SymBit) (v0 : FourVec) : Prop :=
  (∀ k (hk : k < abits.size), SymBitOk W abits[k] (v0.bit k)) ∧
  (∀ k, abits.size ≤ k → v0.bit k = .zero)

def SymAddrOk (W : Nat → Bit4) : SymAddr → FourVec → Prop
  | .sh abits off, actual =>
    ∃ v0 : FourVec, addrVecMatch W abits v0 ∧
      (v0.is2Vec = true → v0.upper.toNat + off < 16384 →
        actual = FourVec.ofNat (v0.upper.toNat + off))
  | .m9 abits off, actual =>
    ∃ v0 : FourVec, addrVecMatch W abits v0 ∧
      (v0.is2Vec = true → v0.upper.toNat * 9 + off < 32768 →
        actual = FourVec.ofNat (v0.upper.toNat * 9 + off))

theorem fourVec_ofInt_is2Vec (z : Int) : (FourVec.ofInt z).is2Vec = true := beq_self_eq_true z
theorem fourVec_ofNat_is2Vec (n : Nat) : (FourVec.ofNat n).is2Vec = true := beq_self_eq_true (Int.ofNat n)

theorem SymAddrOk.mono {W : Nat → Bit4} {ad : SymAddr} {a1 a2 : FourVec}
    (h : SymAddrOk W ad a1) (hle : a1 ≤ a2) : SymAddrOk W ad a2 := by
  cases ad with
  | sh abits off =>
    rcases h with ⟨v0, hm, h2⟩
    refine ⟨v0, hm, fun hv hlt => ?_⟩
    have h1 := h2 hv hlt; rw [h1] at hle
    exact FourVec.eq_of_is2Vec_le (fourVec_ofNat_is2Vec _) hle
  | m9 abits off =>
    rcases h with ⟨v0, hm, h2⟩
    refine ⟨v0, hm, fun hv hlt => ?_⟩
    have h1 := h2 hv hlt; rw [h1] at hle
    exact FourVec.eq_of_is2Vec_le (fourVec_ofNat_is2Vec _) hle

def srcMemBit (net : Netlist) (roms : Array (Array Nat)) (lowSt : CircuitState) :
    SymMemSrc → Nat → Bit4
  | .promRom pidx, bitIdx =>
    if bitIdx < 16384 then
      let pr := net.proms.getD pidx default
      Bit4.ofBool ((romRowsToNat (roms.getD pr.romIdx #[])).testBit bitIdx)
    else .x
  | .sdpbMem sidx, bitIdx =>
    if bitIdx < 16384 then (lowSt.sdpbs.getD sidx default).mem.getD bitIdx .x else .x
  | .sdpx9bMem, bitIdx =>
    if bitIdx < 18432 then (lowSt.sdpx9bs.getD 0 default).mem.getD bitIdx .x else .x

def MemRdBitOk (net : Netlist) (roms : Array (Array Nat)) (lowSt : CircuitState)
    (W : Nat → Bit4) (src : SymMemSrc) : SymAddr → Bit4 → Prop
  | .sh abits off, b =>
    ∃ v0 : FourVec, addrVecMatch W abits v0 ∧
      (v0.is2Vec = true → v0.upper.toNat + off < 16384 →
        srcMemBit net roms lowSt src (v0.upper.toNat + off) ≤ b)
  | .m9 abits off, b =>
    ∃ v0 : FourVec, addrVecMatch W abits v0 ∧
      (v0.is2Vec = true → v0.upper.toNat * 9 + off < 32768 →
        srcMemBit net roms lowSt src (v0.upper.toNat * 9 + off) ≤ b)

theorem MemRdBitOk.mono {net : Netlist} {roms : Array (Array Nat)} {lowSt : CircuitState}
    {W : Nat → Bit4} {src : SymMemSrc} {ad : SymAddr} {b1 b2 : Bit4}
    (h : MemRdBitOk net roms lowSt W src ad b1) (hle : b1 ≤ b2) :
    MemRdBitOk net roms lowSt W src ad b2 := by
  cases ad with
  | sh abits off =>
    rcases h with ⟨v0, hm, h2⟩
    exact ⟨v0, hm, fun hv hlt => Bit4.le_trans (h2 hv hlt) hle⟩
  | m9 abits off =>
    rcases h with ⟨v0, hm, h2⟩
    exact ⟨v0, hm, fun hv hlt => Bit4.le_trans (h2 hv hlt) hle⟩

inductive SymWriteChain (W : Nat → Bit4) (memLen : Nat) (baseMem : Nat → Bit4) :
    List (SymAddr × SymBit) → FourVec → Prop where
  | nil {actual : FourVec} :
      (∀ k < memLen, baseMem k ≤ actual.bit k) →
      SymWriteChain W memLen baseMem [] actual
  | snoc {wrs : List (SymAddr × SymBit)} {ad : SymAddr} {vb : SymBit}
      {prev addrVec valVec actual : FourVec} :
      SymWriteChain W memLen baseMem wrs prev →
      SymAddrOk W ad addrVec →
      SymBitOk W vb (valVec.bit 0) →
      (∀ k < memLen, (FourVec.partinst addrVec (FourVec.ofNat 1) prev valVec).bit k ≤ actual.bit k) →
      SymWriteChain W memLen baseMem (wrs ++ [(ad, vb)]) actual

theorem SymWriteChain.mono {W : Nat → Bit4} {memLen : Nat} {baseMem : Nat → Bit4}
    {wrs : List (SymAddr × SymBit)} {a1 a2 : FourVec}
    (h : SymWriteChain W memLen baseMem wrs a1)
    (hle : ∀ k < memLen, a1.bit k ≤ a2.bit k) :
    SymWriteChain W memLen baseMem wrs a2 := by
  cases h with
  | nil h0 => exact .nil fun k hk => Bit4.le_trans (h0 k hk) (hle k hk)
  | snoc hprev had hvb hp =>
    exact .snoc hprev had hvb fun k hk => Bit4.le_trans (hp k hk) (hle k hk)

def aluBit (st : StepTables) (W : Nat → Bit4) (didx : Nat) (isPost : Bool) (k : Nat) : Bit4 :=
  let douts := if isPost then st.multAluPost.getD didx #[] else st.multAluPre.getD didx #[]
  let off := if isPost then POST_OFF else 0
  evalResWire W off (douts.getD k (.const .x))

def AluSignExt45 (st : StepTables) (W : Nat → Bit4) (didx : Nat) (isPost : Bool) : Prop :=
  (aluBit st W didx isPost 45 = aluBit st W didx isPost 44 ∧
   aluBit st W didx isPost 46 = aluBit st W didx isPost 44 ∧
   aluBit st W didx isPost 47 = aluBit st W didx isPost 44) ∧
  ((∀ k < 48, aluBit st W didx isPost k = .x) ∨
   (∀ k < 48, (aluBit st W didx isPost k).isBinary = true))

/-- Full soundness invariant relating abstract `SymVal` to concrete `FourVec`
    over opaque `(net, roms, st, lowSt, preW, highSt, postW)`. -/
def SymValOkNet (net : Netlist) (roms : Array (Array Nat)) (st : StepTables)
    (lowSt : CircuitState) (preW : Array Bit4)
    (highSt : CircuitState) (postW : Array Bit4)
    (sv : SymVal) (actual : FourVec) : Prop :=
  let W := stepWireValNet net lowSt preW highSt postW
  match sv with
  | .x => True
  | .q v => v ≤ actual
  | .bits lo hi =>
    (∀ k (hk : k < lo.size), SymBitOk W lo[k] (actual.bit k)) ∧
    (∀ k, lo.size ≤ k → hi ≤ actual.bit k)
  | .signxBits lo signSb =>
    (∀ k (hk : k < lo.size), SymBitOk W lo[k] (actual.bit k)) ∧
    (∀ k, lo.size ≤ k → SymBitOk W signSb (actual.bit k))
  | .promRom pidx =>
    pidx < net.proms.size ∧
    let pr := net.proms.getD pidx default
    ∀ k < 16384,
      Bit4.ofBool ((romRowsToNat (roms.getD pr.romIdx #[])).testBit k) ≤ actual.bit k
  | .ram16 ridx pl isPost =>
    ridx < net.ram16s.size ∧ pl < 4 ∧
    let stC := if isPost then highSt else lowSt
    ∀ addr < 16, (stC.ram16s.getD ridx #[]).getD (addr * 4 + pl) .x ≤ actual.bit addr
  | .sdpbMem sidx isPost =>
    sidx < net.sdpbs.size ∧
    let stC := if isPost then highSt else lowSt
    ∀ k < 16384, (stC.sdpbs.getD sidx default).mem.getD k .x ≤ actual.bit k
  | .sdpx9bMem isPost =>
    0 < net.sdpx9bs.size ∧
    let stC := if isPost then highSt else lowSt
    ∀ k < 18432, (stC.sdpx9bs.getD 0 default).mem.getD k .x ≤ actual.bit k
  | .addr ad =>
    SymAddrOk W ad actual
  | .memRd src ad =>
    MemRdBitOk net roms lowSt W src ad (actual.bit 0)
  | .memRdVec rds =>
    ∀ k (hk : k < rds.size), MemRdBitOk net roms lowSt W rds[k].1 rds[k].2 (actual.bit k)
  | .promRdOk pidx =>
    pidx < net.proms.size ∧
    let pr := net.proms.getD pidx default
    ∀ k < pr.bitWidth,
      (promLookup (roms.getD pr.romIdx #[]) pr.bitWidth (getWires preW pr.ad)).getD k .x ≤ actual.bit k
  | .sdpbRdOk sidx =>
    sidx < net.sdpbs.size ∧
    let s := net.sdpbs.getD sidx default
    ∀ k < s.bitWidth,
      (sdpbReadBits (lowSt.sdpbs.getD sidx default).mem s.bitWidth (getWires preW s.adb)).getD k .x ≤ actual.bit k
  | .sdpx9bRdOk =>
    0 < net.sdpx9bs.size ∧
    let s := net.sdpx9bs.getD 0 default
    let rdBits := match Bit4.bitsToOptionNat ((getWires preW s.adb).extract 3 14) with
      | some wordIdx => Array.ofFn (n := 9) fun i => (lowSt.sdpx9bs.getD 0 default).mem.getD (wordIdx * 9 + i.val) .x
      | none => Bit4.allX 9
    ∀ k < 9, rdBits.getD k .x ≤ actual.bit k
  | .ram16Wr ridx pl wad di =>
    ridx < net.ram16s.size ∧ pl < 4 ∧
    ∃ addrVec valVec baseVec : FourVec,
      addrVecMatch W wad addrVec ∧
      SymBitOk W di (valVec.bit 0) ∧
      (∀ addr < 16, (lowSt.ram16s.getD ridx #[]).getD (addr * 4 + pl) .x ≤ baseVec.bit addr) ∧
      ∀ addr < 16, (FourVec.partinst addrVec (FourVec.ofNat 1) baseVec valVec).bit addr ≤ actual.bit addr
  | .sdpbWr sidx writes =>
    sidx < net.sdpbs.size ∧
    SymWriteChain W 16384 (fun k => (lowSt.sdpbs.getD sidx default).mem.getD k .x) writes.toList actual
  | .sdpx9bWr writes =>
    0 < net.sdpx9bs.size ∧
    SymWriteChain W 18432 (fun k => (lowSt.sdpx9bs.getD 0 default).mem.getD k .x) writes.toList actual
  | .multAluRaw45 didx isPost =>
    (∀ k < 45, aluBit st W didx isPost k ≤ actual.bit k) ∧
    AluSignExt45 st W didx isPost
  | .multAluSignBit didx isPost =>
    aluBit st W didx isPost 44 ≤ actual.bit 0 ∧
    (∀ k, 1 ≤ k → .zero ≤ actual.bit k) ∧
    AluSignExt45 st W didx isPost
  | .multAluSignX didx isPost =>
    (∀ k, aluBit st W didx isPost 44 ≤ actual.bit k) ∧
    AluSignExt45 st W didx isPost
  | .multAluExt3 didx isPost =>
    (∀ k < 3, aluBit st W didx isPost 44 ≤ actual.bit k) ∧
    (∀ k, 3 ≤ k → .zero ≤ actual.bit k) ∧
    AluSignExt45 st W didx isPost
  | .multAluOut didx isPost hi =>
    (∀ k < 48, aluBit st W didx isPost k ≤ actual.bit k) ∧
    (∀ k, 48 ≤ k → hi ≤ actual.bit k) ∧
    ((∀ k < 48, aluBit st W didx isPost k = .x) ∨
     (∀ k < 48, (aluBit st W didx isPost k).isBinary = true))
  | .multAluXdet didx isPost =>
    (∀ k < 48, aluBit st W didx isPost k ≤ actual.bit k) ∧
    ((∀ k < 48, aluBit st W didx isPost k = .x) ∨
     ((∀ k < 48, (aluBit st W didx isPost k).isBinary = true) ∧
      (∀ k, 48 ≤ k → .zero ≤ actual.bit k)))

theorem SymValOkNet.mono {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    {sv : SymVal} {a1 a2 : FourVec}
    (h : SymValOkNet net roms st lowSt preW highSt postW sv a1) (hle : a1 ≤ a2) :
    SymValOkNet net roms st lowSt preW highSt postW sv a2 := by
  cases sv with
  | x => trivial
  | q v => exact FourVec.le_trans h hle
  | bits lo hi =>
    exact ⟨fun k hk => (h.1 k hk).mono (hle k), fun k hk => Bit4.le_trans (h.2 k hk) (hle k)⟩
  | signxBits lo s =>
    exact ⟨fun k hk => (h.1 k hk).mono (hle k), fun k hk => (h.2 k hk).mono (hle k)⟩
  | promRom _ => exact ⟨h.1, fun k hk => Bit4.le_trans (h.2 k hk) (hle k)⟩
  | ram16 _ _ _ => exact ⟨h.1, h.2.1, fun a ha => Bit4.le_trans (h.2.2 a ha) (hle a)⟩
  | sdpbMem _ _ => exact ⟨h.1, fun k hk => Bit4.le_trans (h.2 k hk) (hle k)⟩
  | sdpx9bMem _ => exact ⟨h.1, fun k hk => Bit4.le_trans (h.2 k hk) (hle k)⟩
  | addr _ => exact SymAddrOk.mono h hle
  | memRd _ _ => exact MemRdBitOk.mono h (hle 0)
  | memRdVec rds => exact fun k hk => MemRdBitOk.mono (h k hk) (hle k)
  | promRdOk _ => exact ⟨h.1, fun k hk => Bit4.le_trans (h.2 k hk) (hle k)⟩
  | sdpbRdOk _ => exact ⟨h.1, fun k hk => Bit4.le_trans (h.2 k hk) (hle k)⟩
  | sdpx9bRdOk => exact ⟨h.1, fun k hk => Bit4.le_trans (h.2 k hk) (hle k)⟩
  | ram16Wr _ _ _ _ =>
    rcases h with ⟨h1, h2, av, vv, bv, ha, hv, hb, hp⟩
    exact ⟨h1, h2, av, vv, bv, ha, hv, hb, fun a ha' => Bit4.le_trans (hp a ha') (hle a)⟩
  | sdpbWr _ _ => exact ⟨h.1, SymWriteChain.mono h.2 fun k _ => hle k⟩
  | sdpx9bWr _ => exact ⟨h.1, SymWriteChain.mono h.2 fun k _ => hle k⟩
  | multAluRaw45 _ _ => exact ⟨fun k hk => Bit4.le_trans (h.1 k hk) (hle k), h.2⟩
  | multAluSignBit _ _ =>
    exact ⟨Bit4.le_trans h.1 (hle 0), fun k hk => Bit4.le_trans (h.2.1 k hk) (hle k), h.2.2⟩
  | multAluSignX _ _ => exact ⟨fun k => Bit4.le_trans (h.1 k) (hle k), h.2⟩
  | multAluExt3 _ _ =>
    exact ⟨fun k hk => Bit4.le_trans (h.1 k hk) (hle k), fun k hk => Bit4.le_trans (h.2.1 k hk) (hle k), h.2.2⟩
  | multAluOut _ _ _ =>
    exact ⟨fun k hk => Bit4.le_trans (h.1 k hk) (hle k), fun k hk => Bit4.le_trans (h.2.1 k hk) (hle k), h.2.2⟩
  | multAluXdet _ _ =>
    exact ⟨fun k hk => Bit4.le_trans (h.1 k hk) (hle k),
           match h.2 with
           | Or.inl hX => Or.inl hX
           | Or.inr ⟨hB, hHi⟩ => Or.inr ⟨hB, fun k hk => Bit4.le_trans (hHi k hk) (hle k)⟩⟩

/-! ### Meet (`FourVec.qstar FourVec.x`) Closure of `SymValOkNet` -/

private theorem qstar_x_bit_eq (a b : FourVec) (k : Nat) :
    (FourVec.qstar FourVec.x a b).bit k = FourVec.b4MuxStar .x (a.bit k) (b.bit k) := by
  unfold FourVec.qstar FourVec.unfloat FourVec.x
  have hu : intOr (-1) 0 ≠ 0 := by decide
  have hl : intAnd (-1) 0 = 0 := by decide
  simp only [beq_iff_eq, hu, ↓reduceIte, bne_iff_ne, ne_eq, hl, not_true_eq_false]
  unfold FourVec.bit FourVec.b4MuxStar
  rw [intBit_intOr, intBit_intOr, intBit_intXor, intBit_intAnd, intBit_intNot, intBit_intXor, intBit_intAnd]
  cases intBit a.upper k <;> cases intBit a.lower k <;>
  cases intBit b.upper k <;> cases intBit b.lower k <;> rfl

private theorem qstar_x_le_left (a b : FourVec) : FourVec.qstar FourVec.x a b ≤ a := fun k => by
  rw [qstar_x_bit_eq]; unfold FourVec.b4MuxStar
  cases a.bit k <;> cases b.bit k <;> decide

private theorem qstar_x_le_right (a b : FourVec) : FourVec.qstar FourVec.x a b ≤ b := fun k => by
  rw [qstar_x_bit_eq]; unfold FourVec.b4MuxStar
  cases a.bit k <;> cases b.bit k <;> decide

private theorem le_qstar_x {u a b : FourVec} (h1 : u ≤ a) (h2 : u ≤ b) :
    u ≤ FourVec.qstar FourVec.x a b := fun k => by
  rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (h1 k) (h2 k)

private theorem addrVecMatch_meet {W : Nat → Bit4} {abits : Array SymBit} {v1 v2 : FourVec}
    (h1 : addrVecMatch W abits v1) (h2 : addrVecMatch W abits v2) :
    addrVecMatch W abits (FourVec.qstar FourVec.x v1 v2) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [qstar_x_bit_eq]; exact symBitOk_muxStar_same (h1.1 k hk) (h2.1 k hk)
  · rw [qstar_x_bit_eq, h1.2 k hk, h2.2 k hk]; rfl

private theorem symAddrOk_meet {W : Nat → Bit4} {ad : SymAddr} {a1 a2 : FourVec}
    (h1 : SymAddrOk W ad a1) (h2 : SymAddrOk W ad a2) :
    SymAddrOk W ad (FourVec.qstar FourVec.x a1 a2) := by
  cases ad with
  | sh abits off =>
    rcases h1 with ⟨v1, hm1, heq1⟩
    rcases h2 with ⟨v2, hm2, heq2⟩
    refine ⟨FourVec.qstar FourVec.x v1 v2, addrVecMatch_meet hm1 hm2, fun hv0 hlt => ?_⟩
    have hv1 : v1 = FourVec.qstar FourVec.x v1 v2 := FourVec.eq_of_is2Vec_le hv0 (qstar_x_le_left v1 v2)
    have hv2 : v2 = FourVec.qstar FourVec.x v1 v2 := FourVec.eq_of_is2Vec_le hv0 (qstar_x_le_right v1 v2)
    rw [hv1] at heq1; rw [hv2] at heq2
    rw [heq1 hv0 hlt, heq2 hv0 hlt]
    apply FourVec.ext_bit; intro k
    rw [qstar_x_bit_eq]; unfold FourVec.b4MuxStar; simp
  | m9 abits off =>
    rcases h1 with ⟨v1, hm1, heq1⟩
    rcases h2 with ⟨v2, hm2, heq2⟩
    refine ⟨FourVec.qstar FourVec.x v1 v2, addrVecMatch_meet hm1 hm2, fun hv0 hlt => ?_⟩
    have hv1 : v1 = FourVec.qstar FourVec.x v1 v2 := FourVec.eq_of_is2Vec_le hv0 (qstar_x_le_left v1 v2)
    have hv2 : v2 = FourVec.qstar FourVec.x v1 v2 := FourVec.eq_of_is2Vec_le hv0 (qstar_x_le_right v1 v2)
    rw [hv1] at heq1; rw [hv2] at heq2
    rw [heq1 hv0 hlt, heq2 hv0 hlt]
    apply FourVec.ext_bit; intro k
    rw [qstar_x_bit_eq]; unfold FourVec.b4MuxStar; simp

private theorem memRdBitOk_meet {net : Netlist} {roms : Array (Array Nat)} {lowSt : CircuitState}
    {W : Nat → Bit4} {src : SymMemSrc} {ad : SymAddr} {b1 b2 : Bit4}
    (h1 : MemRdBitOk net roms lowSt W src ad b1)
    (h2 : MemRdBitOk net roms lowSt W src ad b2) :
    MemRdBitOk net roms lowSt W src ad (FourVec.b4MuxStar .x b1 b2) := by
  cases ad with
  | sh abits off =>
    rcases h1 with ⟨v1, hm1, hle1⟩
    rcases h2 with ⟨v2, hm2, hle2⟩
    refine ⟨FourVec.qstar FourVec.x v1 v2, addrVecMatch_meet hm1 hm2, fun hv0 hlt => ?_⟩
    have hv1 : v1 = FourVec.qstar FourVec.x v1 v2 := FourVec.eq_of_is2Vec_le hv0 (qstar_x_le_left v1 v2)
    have hv2 : v2 = FourVec.qstar FourVec.x v1 v2 := FourVec.eq_of_is2Vec_le hv0 (qstar_x_le_right v1 v2)
    rw [hv1] at hle1; rw [hv2] at hle2
    exact le_b4MuxStar_same (hle1 hv0 hlt) (hle2 hv0 hlt)
  | m9 abits off =>
    rcases h1 with ⟨v1, hm1, hle1⟩
    rcases h2 with ⟨v2, hm2, hle2⟩
    refine ⟨FourVec.qstar FourVec.x v1 v2, addrVecMatch_meet hm1 hm2, fun hv0 hlt => ?_⟩
    have hv1 : v1 = FourVec.qstar FourVec.x v1 v2 := FourVec.eq_of_is2Vec_le hv0 (qstar_x_le_left v1 v2)
    have hv2 : v2 = FourVec.qstar FourVec.x v1 v2 := FourVec.eq_of_is2Vec_le hv0 (qstar_x_le_right v1 v2)
    rw [hv1] at hle1; rw [hv2] at hle2
    exact le_b4MuxStar_same (hle1 hv0 hlt) (hle2 hv0 hlt)

private theorem symWriteChain_meet {W : Nat → Bit4} {memLen : Nat} {baseMem : Nat → Bit4}
    {wrs : List (SymAddr × SymBit)} {a1 a2 : FourVec}
    (h1 : SymWriteChain W memLen baseMem wrs a1)
    (h2 : SymWriteChain W memLen baseMem wrs a2) :
    SymWriteChain W memLen baseMem wrs (FourVec.qstar FourVec.x a1 a2) := by
  induction h1 generalizing a2 with
  | nil hb1 =>
    generalize hEq : ([] : List (SymAddr × SymBit)) = ys at h2
    cases h2 with
    | nil hb2 =>
      exact .nil fun k hk => by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (hb1 k hk) (hb2 k hk)
    | snoc => exfalso; have := congrArg List.length hEq; simp at this
  | @snoc xs ad vb prev1 av1 vv1 act1 _ ha1 hv1 hle1 ih =>
    have hinv2 : ∃ prev2 av2 vv2,
        SymWriteChain W memLen baseMem xs prev2 ∧ SymAddrOk W ad av2 ∧ SymBitOk W vb (vv2.bit 0) ∧
        ∀ k < memLen, (FourVec.partinst av2 (FourVec.ofNat 1) prev2 vv2).bit k ≤ a2.bit k := by
      generalize hEq : xs ++ [(ad, vb)] = ys at h2
      cases h2 with
      | nil => exfalso; have := congrArg List.length hEq; simp at this
      | @snoc wrs' ad' vb' prev2 av2 vv2 _ hp2 ha2 hv2 hle2 =>
        have hlenEq : wrs'.length = xs.length := by
          have := congrArg List.length hEq; simp at this; omega
        rcases List.append_inj hEq.symm hlenEq with ⟨rfl, hpair⟩
        cases hpair
        exact ⟨prev2, av2, vv2, hp2, ha2, hv2, hle2⟩
    rcases hinv2 with ⟨prev2, av2, vv2, hp2, ha2, hv2, hle2⟩
    refine .snoc (ih hp2) (symAddrOk_meet ha1 ha2)
      (by rw [qstar_x_bit_eq]; exact symBitOk_muxStar_same hv1 hv2) (fun k hk => ?_)
    rw [qstar_x_bit_eq]
    have hm1 := FourVec.partinst_mono (qstar_x_le_left av1 av2) (FourVec.le_refl (FourVec.ofNat 1))
      (qstar_x_le_left prev1 prev2) (qstar_x_le_left vv1 vv2) k
    have hm2 := FourVec.partinst_mono (qstar_x_le_right av1 av2) (FourVec.le_refl (FourVec.ofNat 1))
      (qstar_x_le_right prev1 prev2) (qstar_x_le_right vv1 vv2) k
    exact le_b4MuxStar_same (Bit4.le_trans hm1 (hle1 k hk)) (Bit4.le_trans hm2 (hle2 k hk))

theorem SymValOkNet.qstar_same {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    {sv : SymVal} {t a1 a2 : FourVec}
    (h1 : SymValOkNet net roms st lowSt preW highSt postW sv a1)
    (h2 : SymValOkNet net roms st lowSt preW highSt postW sv a2) :
    SymValOkNet net roms st lowSt preW highSt postW sv (FourVec.qstar t a1 a2) := by
  suffices hm : SymValOkNet net roms st lowSt preW highSt postW sv (FourVec.qstar FourVec.x a1 a2) from
    hm.mono (FourVec.qstar_mono (FourVec.x_le t) (FourVec.le_refl a1) (FourVec.le_refl a2))
  cases sv with
  | x => trivial
  | q v => exact le_qstar_x h1 h2
  | bits lo hi =>
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [qstar_x_bit_eq]; exact symBitOk_muxStar_same (h1.1 k hk) (h2.1 k hk)
    · rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (h1.2 k hk) (h2.2 k hk)
  | signxBits lo s =>
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [qstar_x_bit_eq]; exact symBitOk_muxStar_same (h1.1 k hk) (h2.1 k hk)
    · rw [qstar_x_bit_eq]; exact symBitOk_muxStar_same (h1.2 k hk) (h2.2 k hk)
  | promRom _ =>
    exact ⟨h1.1, fun k hk => by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (h1.2 k hk) (h2.2 k hk)⟩
  | ram16 _ _ _ =>
    exact ⟨h1.1, h1.2.1, fun a ha => by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (h1.2.2 a ha) (h2.2.2 a ha)⟩
  | sdpbMem _ _ =>
    exact ⟨h1.1, fun k hk => by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (h1.2 k hk) (h2.2 k hk)⟩
  | sdpx9bMem _ =>
    exact ⟨h1.1, fun k hk => by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (h1.2 k hk) (h2.2 k hk)⟩
  | addr _ => exact symAddrOk_meet h1 h2
  | memRd _ _ => dsimp only [SymValOkNet]; rw [qstar_x_bit_eq]; exact memRdBitOk_meet h1 h2
  | memRdVec rds =>
    intro k hk; rw [qstar_x_bit_eq]; exact memRdBitOk_meet (h1 k hk) (h2 k hk)
  | promRdOk _ =>
    exact ⟨h1.1, fun k hk => by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (h1.2 k hk) (h2.2 k hk)⟩
  | sdpbRdOk _ =>
    exact ⟨h1.1, fun k hk => by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (h1.2 k hk) (h2.2 k hk)⟩
  | sdpx9bRdOk =>
    exact ⟨h1.1, fun k hk => by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (h1.2 k hk) (h2.2 k hk)⟩
  | ram16Wr _ _ _ _ =>
    rcases h1 with ⟨hr, hp, av1, vv1, bv1, ha1, hv1, hb1, hp1⟩
    rcases h2 with ⟨_, _, av2, vv2, bv2, ha2, hv2, hb2, hp2⟩
    refine ⟨hr, hp, FourVec.qstar FourVec.x av1 av2, FourVec.qstar FourVec.x vv1 vv2,
            FourVec.qstar FourVec.x bv1 bv2, addrVecMatch_meet ha1 ha2,
            by rw [qstar_x_bit_eq]; exact symBitOk_muxStar_same hv1 hv2,
            fun a ha => by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (hb1 a ha) (hb2 a ha),
            fun a ha => ?_⟩
    rw [qstar_x_bit_eq]
    have hm1 := FourVec.partinst_mono (qstar_x_le_left av1 av2) (FourVec.le_refl (FourVec.ofNat 1))
      (qstar_x_le_left bv1 bv2) (qstar_x_le_left vv1 vv2) a
    have hm2 := FourVec.partinst_mono (qstar_x_le_right av1 av2) (FourVec.le_refl (FourVec.ofNat 1))
      (qstar_x_le_right bv1 bv2) (qstar_x_le_right vv1 vv2) a
    exact le_b4MuxStar_same (Bit4.le_trans hm1 (hp1 a ha)) (Bit4.le_trans hm2 (hp2 a ha))
  | sdpbWr _ wrs => exact ⟨h1.1, symWriteChain_meet h1.2 h2.2⟩
  | sdpx9bWr wrs => exact ⟨h1.1, symWriteChain_meet h1.2 h2.2⟩
  | multAluRaw45 _ _ =>
    exact ⟨fun k hk => by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (h1.1 k hk) (h2.1 k hk), h1.2⟩
  | multAluSignBit _ _ =>
    exact ⟨by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same h1.1 h2.1,
           fun k hk => by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (h1.2.1 k hk) (h2.2.1 k hk), h1.2.2⟩
  | multAluSignX _ _ =>
    exact ⟨fun k => by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (h1.1 k) (h2.1 k), h1.2⟩
  | multAluExt3 _ _ =>
    exact ⟨fun k hk => by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (h1.1 k hk) (h2.1 k hk),
           fun k hk => by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (h1.2.1 k hk) (h2.2.1 k hk), h1.2.2⟩
  | multAluOut _ _ _ =>
    exact ⟨fun k hk => by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (h1.1 k hk) (h2.1 k hk),
           fun k hk => by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (h1.2.1 k hk) (h2.2.1 k hk), h1.2.2⟩
  | multAluXdet _ _ =>
    refine ⟨fun k hk => by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (h1.1 k hk) (h2.1 k hk), ?_⟩
    rcases h1.2 with hX | ⟨hB, hHi1⟩
    · exact Or.inl hX
    · rcases h2.2 with hX2 | ⟨_, hHi2⟩
      · exact Or.inl hX2
      · exact Or.inr ⟨hB, fun k hk => by rw [qstar_x_bit_eq]; exact le_b4MuxStar_same (hHi1 k hk) (hHi2 k hk)⟩

/-! ### `symGetBit_sound`, `symHi_sound`, and `symBitwiseOp_sound` -/

private theorem nat_lt_two_pow_log2_succ (n : Nat) : n < 2 ^ (n.log2 + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.log2_def]
    split
    · have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have h1 := ih (n / 2) hlt
      rw [Nat.pow_succ]; omega
    · simp; omega

private theorem intBit_ge_intSignLen (z : Int) (k : Nat) (hk : intSignLen z ≤ k) :
    intBit z k = decide (z < 0) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact intBit_zero k
    | succ m =>
      unfold intSignLen at hk
      change (m + 1).testBit k = false
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (nat_lt_two_pow_log2_succ (m + 1)) (Nat.pow_le_pow_right (by omega) hk))
  | negSucc n =>
    cases n with
    | zero => exact intBit_neg_one k
    | succ m =>
      unfold intSignLen at hk
      change (!((m + 1).testBit k)) = true
      rw [Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (nat_lt_two_pow_log2_succ (m + 1)) (Nat.pow_le_pow_right (by omega) hk))]
      rfl

theorem fourVec_bit_ge_bitLen (v : FourVec) (k : Nat) (hk : fourVecBitLen v ≤ k) :
    v.bit k = fourVecSignBit v := by
  unfold fourVecBitLen at hk
  unfold FourVec.bit fourVecSignBit
  rw [intBit_ge_intSignLen v.upper k (Nat.le_trans (Nat.le_max_left _ _) hk),
      intBit_ge_intSignLen v.lower k (Nat.le_trans (Nat.le_max_right _ _) hk)]
  cases decide (v.upper < 0) <;> cases decide (v.lower < 0) <;> rfl

theorem symGetBit_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    {sv : SymVal} {actual : FourVec}
    (hok : SymValOkNet net roms st lowSt preW highSt postW sv actual) (k : Nat) :
    SymBitOk (stepWireValNet net lowSt preW highSt postW) (symGetBit st sv k) (actual.bit k) := by
  let W := stepWireValNet net lowSt preW highSt postW
  cases sv with
  | q v => exact (symBitOk_ofConst W (v.bit k)).mono (hok k)
  | bits lo hi =>
    unfold symGetBit
    by_cases hk : k < lo.size
    · simp only [hk, ↓reduceDIte]; exact hok.1 k hk
    · simp only [hk, ↓reduceDIte]
      exact (symBitOk_ofConst W hi).mono (hok.2 k (by omega))
  | signxBits lo s =>
    unfold symGetBit
    by_cases hk : k < lo.size
    · simp only [hk, ↓reduceDIte]; exact hok.1 k hk
    · simp only [hk, ↓reduceDIte]; exact hok.2 k (by omega)
  | multAluOut didx isPost hi =>
    unfold symGetBit
    by_cases hk : k < 48
    · simp only [hk, ↓reduceIte]
      exact (symBitOk_ofRes W _ _).mono (hok.1 k hk)
    · simp only [hk, ↓reduceIte]
      exact (symBitOk_ofConst W hi).mono (hok.2.1 k (by omega))
  | _ => exact symBitOk_ofX W (actual.bit k)

theorem symHi_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    {sv : SymVal} {actual : FourVec}
    (hbl : symIsBitlike sv = true)
    (hok : SymValOkNet net roms st lowSt preW highSt postW sv actual)
    (k : Nat) (hk : symLen sv ≤ k) :
    symHi sv ≤ actual.bit k := by
  cases sv with
  | q v =>
    unfold symLen at hk
    dsimp only [symHi]
    rw [← fourVec_bit_ge_bitLen v k (Nat.le_trans (Nat.le_max_right 1 _) hk)]
    exact hok k
  | bits lo hi => exact hok.2 k hk
  | signxBits lo s =>
    have hs := hok.2 k hk
    dsimp only [symHi]
    cases hcv : s.constVal with
    | some c => exact hs.1 c hcv
    | none   => exact Bit4.x_le _
  | multAluOut _ _ hi => exact hok.2.1 k hk
  | _ => cases hbl

private theorem bit_qmark_all (t a b : FourVec) (k : Nat) :
    FourVec.b4Mux .x (a.bit k) (b.bit k) ≤ (FourVec.qmark t a b).bit k := by
  have hm := FourVec.qmark_mono (FourVec.x_le t) (FourVec.le_refl a) (FourVec.le_refl b) k
  have hx : (FourVec.qmark FourVec.x a b).bit k = FourVec.b4Mux .x (a.bit k) (b.bit k) := by
    unfold FourVec.qmark FourVec.unfloat FourVec.x
    have hu : intOr (-1) 0 ≠ 0 := by decide
    have hl : intAnd (-1) 0 = 0 := by decide
    simp only [beq_iff_eq, hu, ↓reduceIte, bne_iff_ne, ne_eq, hl, not_true_eq_false]
    unfold FourVec.bit FourVec.b4Mux FourVec.b4Unfloat
    rw [intBit_intOr, intBit_intOr, intBit_intOr, intBit_intAnd, intBit_intAnd, intBit_intAnd]
    cases intBit a.upper k <;> cases intBit a.lower k <;>
    cases intBit b.upper k <;> cases intBit b.lower k <;> rfl
  rw [← hx]; exact hm

private theorem bit_qstar_all (t a b : FourVec) (k : Nat) :
    FourVec.b4MuxStar .x (a.bit k) (b.bit k) ≤ (FourVec.qstar t a b).bit k := by
  rw [← qstar_x_bit_eq]
  exact FourVec.qstar_mono (FourVec.x_le t) (FourVec.le_refl a) (FourVec.le_refl b) k

private theorem bit_qmark_width1 (t a b : FourVec) (ht : ∀ j, 1 ≤ j → t.bit j = .zero) (k : Nat) :
    (FourVec.qmark t a b).bit k = FourVec.b4Mux (t.bit 0) (a.bit k) (b.bit k) := by
  have htu : ∀ j, 1 ≤ j → intBit (FourVec.unfloat t).upper j = false ∧ intBit (FourVec.unfloat t).lower j = false := by
    intro j hj
    have h0 := (FourVec.bit_eq_iff t j .zero).mp (ht j hj)
    simp [FourVec.unfloat, intBit_intOr, intBit_intAnd, FourVec.bit4Upper, FourVec.bit4Lower, h0.1, h0.2]
  unfold FourVec.qmark
  cases ht0 : t.bit 0 with
  | zero =>
    have h0 := (FourVec.bit_eq_iff t 0 .zero).mp ht0
    have hu0 : (FourVec.unfloat t).upper = 0 := (int_eq_zero_iff_all_false _).mpr fun j => by
      cases j with
      | zero => simp [FourVec.unfloat, intBit_intOr, FourVec.bit4Upper, FourVec.bit4Lower, h0.1, h0.2]
      | succ m => exact (htu (m + 1) (by omega)).1
    simp [hu0, FourVec.b4Mux]
  | one =>
    have h1 := (FourVec.bit_eq_iff t 0 .one).mp ht0
    have hu1 : (FourVec.unfloat t).upper ≠ 0 := fun hz => by
      have := (int_eq_zero_iff_all_false _).mp hz 0
      simp [FourVec.unfloat, intBit_intOr, FourVec.bit4Upper, h1.1] at this
    have hl1 : (FourVec.unfloat t).lower ≠ 0 := fun hz => by
      have := (int_eq_zero_iff_all_false _).mp hz 0
      simp [FourVec.unfloat, intBit_intAnd, FourVec.bit4Upper, FourVec.bit4Lower, h1.1, h1.2] at this
    simp [hu1, hl1, FourVec.b4Mux]
  | x | z =>
    have hxz : intBit (FourVec.unfloat t).upper 0 = true ∧ intBit (FourVec.unfloat t).lower 0 = false := by
      unfold FourVec.bit at ht0
      simp only [FourVec.unfloat, intBit_intOr, intBit_intAnd]
      cases h1 : intBit t.upper 0 <;> cases h2 : intBit t.lower 0 <;> simp [h1, h2] at ht0 ⊢
    have hu : (FourVec.unfloat t).upper ≠ 0 := fun hz => by
      have := (int_eq_zero_iff_all_false _).mp hz 0; rw [hxz.1] at this; cases this
    have hl : (FourVec.unfloat t).lower = 0 := (int_eq_zero_iff_all_false _).mpr fun j => by
      cases j with
      | zero => exact hxz.2
      | succ m => exact (htu (m + 1) (by omega)).2
    simp only [beq_iff_eq, hu, ↓reduceIte, bne_iff_ne, ne_eq, hl, not_true_eq_false]
    unfold FourVec.bit FourVec.b4Mux FourVec.b4Unfloat
    rw [intBit_intOr, intBit_intOr, intBit_intOr, intBit_intAnd, intBit_intAnd, intBit_intAnd]
    cases intBit a.upper k <;> cases intBit a.lower k <;>
    cases intBit b.upper k <;> cases intBit b.lower k <;> rfl

private theorem bit_qstar_width1 (t a b : FourVec) (ht : ∀ j, 1 ≤ j → t.bit j = .zero) (k : Nat) :
    (FourVec.qstar t a b).bit k = FourVec.b4MuxStar (t.bit 0) (a.bit k) (b.bit k) := by
  have htu : ∀ j, 1 ≤ j → intBit (FourVec.unfloat t).upper j = false ∧ intBit (FourVec.unfloat t).lower j = false := by
    intro j hj
    have h0 := (FourVec.bit_eq_iff t j .zero).mp (ht j hj)
    simp [FourVec.unfloat, intBit_intOr, intBit_intAnd, FourVec.bit4Upper, FourVec.bit4Lower, h0.1, h0.2]
  unfold FourVec.qstar
  cases ht0 : t.bit 0 with
  | zero =>
    have h0 := (FourVec.bit_eq_iff t 0 .zero).mp ht0
    have hu0 : (FourVec.unfloat t).upper = 0 := (int_eq_zero_iff_all_false _).mpr fun j => by
      cases j with
      | zero => simp [FourVec.unfloat, intBit_intOr, FourVec.bit4Upper, FourVec.bit4Lower, h0.1, h0.2]
      | succ m => exact (htu (m + 1) (by omega)).1
    simp [hu0, FourVec.b4MuxStar]
  | one =>
    have h1 := (FourVec.bit_eq_iff t 0 .one).mp ht0
    have hu1 : (FourVec.unfloat t).upper ≠ 0 := fun hz => by
      have := (int_eq_zero_iff_all_false _).mp hz 0
      simp [FourVec.unfloat, intBit_intOr, FourVec.bit4Upper, h1.1] at this
    have hl1 : (FourVec.unfloat t).lower ≠ 0 := fun hz => by
      have := (int_eq_zero_iff_all_false _).mp hz 0
      simp [FourVec.unfloat, intBit_intAnd, FourVec.bit4Upper, FourVec.bit4Lower, h1.1, h1.2] at this
    simp [hu1, hl1, FourVec.b4MuxStar]
  | x | z =>
    have hxz : intBit (FourVec.unfloat t).upper 0 = true ∧ intBit (FourVec.unfloat t).lower 0 = false := by
      unfold FourVec.bit at ht0
      simp only [FourVec.unfloat, intBit_intOr, intBit_intAnd]
      cases h1 : intBit t.upper 0 <;> cases h2 : intBit t.lower 0 <;> simp [h1, h2] at ht0 ⊢
    have hu : (FourVec.unfloat t).upper ≠ 0 := fun hz => by
      have := (int_eq_zero_iff_all_false _).mp hz 0; rw [hxz.1] at this; cases this
    have hl : (FourVec.unfloat t).lower = 0 := (int_eq_zero_iff_all_false _).mpr fun j => by
      cases j with
      | zero => exact hxz.2
      | succ m => exact (htu (m + 1) (by omega)).2
    simp only [beq_iff_eq, hu, ↓reduceIte, bne_iff_ne, ne_eq, hl, not_true_eq_false]
    unfold FourVec.bit FourVec.b4MuxStar
    rw [intBit_intOr, intBit_intOr, intBit_intXor, intBit_intAnd, intBit_intNot, intBit_intXor, intBit_intAnd]
    cases intBit a.upper k <;> cases intBit a.lower k <;>
    cases intBit b.upper k <;> cases intBit b.lower k <;> rfl

theorem symBitwiseOp_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    (allowPost : Bool) (op : SvexOp)
    {a0 a1 a2 : SymVal} {v0 v1 v2 v3 : FourVec} (capW : Nat)
    (h0 : SymValOkNet net roms st lowSt preW highSt postW a0 v0)
    (h1 : SymValOkNet net roms st lowSt preW highSt postW a1 v1)
    (h2 : SymValOkNet net roms st lowSt preW highSt postW a2 v2)
    (hbl : match op with
      | .qmark | .qstar => symIsBitlike a1 = true ∧ symIsBitlike a2 = true
      | .bitnot | .unfloat => symIsBitlike a0 = true
      | .bitand | .bitor | .bitxor => symIsBitlike a0 = true ∧ symIsBitlike a1 = true
      | _ => True) :
    SymValOkNet net roms st lowSt preW highSt postW
      (symBitwiseOp st allowPost op a0 a1 a2 capW) (evalSvexOp op v0 v1 v2 v3) := by
  let W := stepWireValNet net lowSt preW highSt postW
  cases op with
  | qmark | qstar =>
    unfold symBitwiseOp
    cases a0 with
    | bits tbits hi0 =>
      cases hi0 with
      | zero =>
        dsimp only []
        split
        · rename_i hsz1
          have hsz : tbits.size = 1 := beq_iff_eq.mp hsz1
          have htHi : ∀ j, 1 ≤ j → v0.bit j = .zero := fun j hj =>
            Bit4.eq_of_zero_le (h0.2 j (hsz ▸ hj))
          have htb : SymBitOk W (tbits.getD 0 SymBit.ofX) (v0.bit 0) := by
            have h0lt : 0 < tbits.size := by omega
            rw [array_getD_pos _ _ _ h0lt]; exact h0.1 0 h0lt
          refine ⟨fun k hk => ?_, fun k hk => ?_⟩
          · simp only [Array.size_ofFn] at hk
            rw [Array.getElem_ofFn]
            first
            | (rw [evalSvexOp, bit_qmark_width1 v0 v1 v2 htHi k]
               exact mkSymBitOp_sound hst allowPost .mux htb (symGetBit_sound h1 k) (symGetBit_sound h2 k))
            | (rw [evalSvexOp, bit_qstar_width1 v0 v1 v2 htHi k]
               exact mkSymBitOp_sound hst allowPost .muxS htb (symGetBit_sound h1 k) (symGetBit_sound h2 k))
          · simp only [Array.size_ofFn] at hk
            split
            · exact Bit4.x_le _
            · rename_i hnotlt
              have hk1 : symLen a1 ≤ k := by omega
              have hk2 : symLen a2 ≤ k := by omega
              have hh1 := symHi_sound hbl.1 h1 k hk1
              have hh2 := symHi_sound hbl.2 h2 k hk2
              first
              | exact Bit4.le_trans (FourVec.b4Mux_mono (Bit4.le_refl .x) hh1 hh2) (bit_qmark_all v0 v1 v2 k)
              | exact Bit4.le_trans (FourVec.b4MuxStar_mono (Bit4.le_refl .x) hh1 hh2) (bit_qstar_all v0 v1 v2 k)
        · trivial
      | _ => trivial
    | _ => trivial
  | bitnot =>
    unfold symBitwiseOp evalSvexOp
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · simp only [Array.size_ofFn] at hk
      rw [Array.getElem_ofFn, FourVec.bit_bitnot]
      exact mkSymBitOp_sound hst allowPost .not (symGetBit_sound h0 k) (symBitOk_ofX W .x) (symBitOk_ofX W .x)
    · simp only [Array.size_ofFn] at hk
      split
      · exact Bit4.x_le _
      · rw [FourVec.bit_bitnot]
        exact Bit4.not_mono (symHi_sound hbl h0 k (by omega))
  | unfloat =>
    unfold symBitwiseOp evalSvexOp
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · simp only [Array.size_ofFn] at hk
      rw [Array.getElem_ofFn, FourVec.bit_unfloat]
      exact mkSymBitOp_sound hst allowPost .unf (symGetBit_sound h0 k) (symBitOk_ofX W .x) (symBitOk_ofX W .x)
    · simp only [Array.size_ofFn] at hk
      split
      · exact Bit4.x_le _
      · rw [FourVec.bit_unfloat]
        exact FourVec.b4Unfloat_mono (symHi_sound hbl h0 k (by omega))
  | bitand | bitor | bitxor =>
    unfold symBitwiseOp; dsimp only []
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · simp only [Array.size_ofFn] at hk
      rw [Array.getElem_ofFn]
      first
      | (rw [evalSvexOp, FourVec.bit_bitand]
         exact mkSymBitOp_sound hst allowPost .and (symGetBit_sound h0 k) (symGetBit_sound h1 k) (symBitOk_ofX W .x))
      | (rw [evalSvexOp, FourVec.bit_bitor]
         exact mkSymBitOp_sound hst allowPost .or (symGetBit_sound h0 k) (symGetBit_sound h1 k) (symBitOk_ofX W .x))
      | (rw [evalSvexOp, FourVec.bit_bitxor]
         exact mkSymBitOp_sound hst allowPost .xor (symGetBit_sound h0 k) (symGetBit_sound h1 k) (symBitOk_ofX W .x))
    · simp only [Array.size_ofFn] at hk
      split
      · exact Bit4.x_le _
      · have hh0 := symHi_sound hbl.1 h0 k (by omega)
        have hh1 := symHi_sound hbl.2 h1 k (by omega)
        first
        | (rw [evalSvexOp, FourVec.bit_bitand]; exact Bit4.and_mono hh0 hh1)
        | (rw [evalSvexOp, FourVec.bit_bitor]; exact Bit4.or_mono hh0 hh1)
        | (rw [evalSvexOp, FourVec.bit_bitxor]; exact Bit4.xor_mono hh0 hh1)
  | _ => trivial

/-! ## 3. Bit-Level `FourVec` Operator Lemmas, Two's-Complement Arithmetic, DSP & BRAM Helpers -/

theorem is2VecSymQ_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    {sv : SymVal} {actual : FourVec} {z : Int}
    (h : is2VecSymQ sv = some z)
    (hok : SymValOkNet net roms st lowSt preW highSt postW sv actual) :
    actual = FourVec.ofInt z := by
  cases sv with
  | q v =>
    dsimp only [is2VecSymQ] at h
    cases h2 : v.is2Vec with
    | false => rw [h2] at h; cases h
    | true =>
      rw [h2] at h; simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      have hveq : v = FourVec.ofInt v.upper := by
        cases v with | mk u l =>
        have hl : u = l := beq_iff_eq.mp h2
        subst hl; rfl
      rw [hveq] at hok
      exact FourVec.eq_of_is2Vec_le (fourVec_ofInt_is2Vec _) hok
  | _ => cases h

theorem isConstSymQ_zero_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    {sv : SymVal} {actual : FourVec}
    (h : isConstSymQ sv 0 0 = true)
    (hok : SymValOkNet net roms st lowSt preW highSt postW sv actual) :
    actual = FourVec.zero := by
  cases sv with
  | q v =>
    unfold isConstSymQ at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hv0 : v = FourVec.zero := by cases v; dsimp only at h; rw [h.1, h.2]; rfl
    rw [hv0] at hok
    exact FourVec.eq_of_is2Vec_le (fourVec_ofNat_is2Vec 0) hok
  | _ => cases h

theorem fourVec_bitand_zero_left (b : FourVec) : FourVec.bitand FourVec.zero b = FourVec.zero := by
  apply FourVec.ext_bit; intro k; rw [FourVec.bit_bitand, FourVec.bit_zero]; cases b.bit k <;> rfl

theorem fourVec_bitand_zero_right (a : FourVec) : FourVec.bitand a FourVec.zero = FourVec.zero := by
  apply FourVec.ext_bit; intro k; rw [FourVec.bit_bitand, FourVec.bit_zero]; cases a.bit k <;> rfl

theorem fourVec_bitor_zero_left (b : FourVec) : FourVec.bitor FourVec.zero b = FourVec.unfloat b := by
  apply FourVec.ext_bit; intro k; rw [FourVec.bit_bitor, FourVec.bit_unfloat, FourVec.bit_zero]; cases b.bit k <;> rfl

theorem fourVec_bitor_zero_right (a : FourVec) : FourVec.bitor a FourVec.zero = FourVec.unfloat a := by
  apply FourVec.ext_bit; intro k; rw [FourVec.bit_bitor, FourVec.bit_unfloat, FourVec.bit_zero]; cases a.bit k <;> rfl

theorem bit_signx_ofInt {z : Int} (hz : z > 0) (v : FourVec) (k : Nat) :
    (FourVec.signx (FourVec.ofInt z) v).bit k = if k < z.toNat then v.bit k else v.bit (z.toNat - 1) := by
  unfold FourVec.signx
  have h2 := fourVec_ofInt_is2Vec z
  have hup : (FourVec.ofInt z).upper > 0 := hz
  have hcond : ((FourVec.ofInt z).is2Vec && decide ((FourVec.ofInt z).upper > 0)) = true := by
    simp [h2, hup]
  simp only [hcond, ↓reduceIte]
  have hpos : 0 < z.toNat := by omega
  unfold FourVec.bit FourVec.ofInt
  rw [intBit_intLogext _ hpos, intBit_intLogext _ hpos]
  by_cases hk : k < z.toNat <;> simp [hk]

theorem bit_concat_ofInt {z : Int} (hz : z ≥ 0) (lo hi : FourVec) (k : Nat) :
    (FourVec.concat (FourVec.ofInt z) lo hi).bit k = if k < z.toNat then lo.bit k else hi.bit (k - z.toNat) := by
  unfold FourVec.concat
  have h2 := fourVec_ofInt_is2Vec z
  have hup : (FourVec.ofInt z).upper ≥ 0 := hz
  have hcond : ((FourVec.ofInt z).is2Vec && decide ((FourVec.ofInt z).upper ≥ 0)) = true := by
    simp [h2, hup]
  simp only [hcond, ↓reduceIte]
  dsimp only [FourVec.ofInt]
  by_cases h0 : z.toNat == 0
  · have hz0 : z.toNat = 0 := beq_iff_eq.mp h0
    simp [hz0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    unfold FourVec.bit
    rw [intBit_intLogapp, intBit_intLogapp]
    by_cases hk : k < z.toNat <;> simp [hk]

theorem concat_ofNat_zero {z : Int} (hz : z ≥ 0) {n : Nat} (hn : n < 2 ^ z.toNat) :
    FourVec.concat (FourVec.ofInt z) (FourVec.ofNat n) FourVec.zero = FourVec.ofNat n := by
  apply FourVec.ext_bit; intro k
  rw [bit_concat_ofInt hz]
  by_cases hk : k < z.toNat
  · simp [hk]
  · simp only [hk, ↓reduceIte, FourVec.bit_zero, FourVec.bit_ofNat]
    have hge : z.toNat ≤ k := by omega
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hge))]
    rfl

theorem bit_rsh_ofInt {z : Int} (hz : z ≥ 0) (v : FourVec) (k : Nat) :
    (FourVec.rsh (FourVec.ofInt z) v).bit k = v.bit (z.toNat + k) := by
  unfold FourVec.rsh
  have h2 := fourVec_ofInt_is2Vec z
  simp only [h2, ↓reduceIte]
  dsimp only [FourVec.ofInt]
  simp only [hz, ↓reduceIte]
  unfold FourVec.bit
  rw [intBit_intRsh, intBit_intRsh]

theorem bit_partsel_ofInt {lz wz : Int} (hl : lz ≥ 0) (hw : wz ≥ 0) (v : FourVec) (k : Nat) :
    (FourVec.partsel (FourVec.ofInt lz) (FourVec.ofInt wz) v).bit k =
      if k < wz.toNat then v.bit (lz.toNat + k) else .zero := by
  unfold FourVec.partsel
  have hl2 := fourVec_ofInt_is2Vec lz
  have hw2 := fourVec_ofInt_is2Vec wz
  have hwup : (FourVec.ofInt wz).upper ≥ 0 := hw
  have hc1 : ((FourVec.ofInt lz).is2Vec && (FourVec.ofInt wz).is2Vec && decide ((FourVec.ofInt wz).upper ≥ 0)) = true := by
    simp [hl2, hw2, hwup]
  simp only [hc1, ↓reduceIte]
  have hlu : (FourVec.ofInt lz).upper ≥ 0 := hl
  simp only [hlu, ↓reduceIte]
  unfold FourVec.zerox
  have hc2 : ((FourVec.ofInt wz).is2Vec && decide ((FourVec.ofInt wz).upper ≥ 0)) = true := by
    simp [hw2, hwup]
  simp only [hc2, ↓reduceIte]
  have hrsh := bit_rsh_ofInt hl v k
  unfold FourVec.bit at hrsh ⊢
  change (match (intLoghead wz.toNat (FourVec.rsh (FourVec.ofInt lz) v).upper).testBit k,
                (intLoghead wz.toNat (FourVec.rsh (FourVec.ofInt lz) v).lower).testBit k with
          | false, false => Bit4.zero | true, true => Bit4.one | true, false => Bit4.x | false, true => Bit4.z) = _
  rw [nat_testBit_intLoghead, nat_testBit_intLoghead]
  by_cases hk : k < wz.toNat
  · simp only [hk, ↓reduceIte]; exact hrsh
  · simp [hk]

theorem bit_partinst_one_ofNat (idx : Nat) (inp val : FourVec) (k : Nat) :
    (FourVec.partinst (FourVec.ofNat idx) (FourVec.ofNat 1) inp val).bit k =
      if k = idx then val.bit 0 else inp.bit k := by
  unfold FourVec.partinst
  have hi2 := fourVec_ofNat_is2Vec idx
  have h12 := fourVec_ofNat_is2Vec 1
  have h1up : (FourVec.ofNat 1).upper ≥ 0 := by decide
  have hc : ((FourVec.ofNat idx).is2Vec && (FourVec.ofNat 1).is2Vec && decide ((FourVec.ofNat 1).upper ≥ 0)) = true := by
    simp [hi2, h12, h1up]
  simp only [hc, ↓reduceIte]
  have hnn : (FourVec.ofNat idx).upper ≥ 0 := Int.natCast_nonneg idx
  simp only [hnn, ↓reduceIte]
  have hIdxEq : FourVec.ofNat idx = FourVec.ofInt (idx : Int) := rfl
  have h1Eq : FourVec.ofNat 1 = FourVec.ofInt 1 := rfl
  have hUpIdx : (FourVec.ofNat idx).upper = (idx : Int) := rfl
  have hUp1 : (FourVec.ofNat 1).upper = 1 := rfl
  rw [hUpIdx, hUp1, hIdxEq, h1Eq]
  rw [bit_concat_ofInt (Int.natCast_nonneg idx)]
  have htoIdx : (idx : Int).toNat = idx := rfl
  rw [htoIdx]
  by_cases hlt : k < idx
  · have hne : k ≠ idx := by omega
    simp [hlt, hne]
  · simp only [hlt, ↓reduceIte]
    rw [bit_concat_ofInt (by decide : (1 : Int) ≥ 0)]
    have hto1 : (1 : Int).toNat = 1 := rfl
    rw [hto1]
    by_cases heq : k = idx
    · subst heq; simp
    · have hgt : ¬ (k - idx < 1) := by omega
      simp only [hgt, ↓reduceIte, heq]
      rw [bit_rsh_ofInt (by omega : (idx : Int) + 1 ≥ 0)]
      have hadd : ((idx : Int) + 1).toNat + (k - idx - 1) = k := by omega
      rw [hadd]

theorem bit_eq4_width1_one (a : FourVec) (ha : ∀ j, 1 ≤ j → a.bit j = .zero) (k : Nat) :
    (FourVec.eq4 a (FourVec.ofInt 1)).bit k = FourVec.b4Unfloat (a.bit 0) := by
  let d := FourVec.bitnot (FourVec.bitxor (FourVec.unfloat a) (FourVec.unfloat (FourVec.ofInt 1)))
  have hdHi : ∀ j, 1 ≤ j → d.bit j = .one := fun j hj => by
    dsimp only [d]
    rw [FourVec.bit_bitnot, FourVec.bit_bitxor, FourVec.bit_unfloat, FourVec.bit_unfloat, ha j hj]
    have h1j : (FourVec.ofInt 1).bit j = .zero := by
      rw [FourVec.bit_ofInt]
      change Bit4.ofBool ((1 : Nat).testBit j) = .zero
      cases j with
      | zero => omega
      | succ m => rw [Nat.testBit_succ]; simp [Nat.zero_testBit]; rfl
    rw [h1j]; rfl
  have hd0 : d.bit 0 = FourVec.b4Unfloat (a.bit 0) := by
    dsimp only [d]
    rw [FourVec.bit_bitnot, FourVec.bit_bitxor, FourVec.bit_unfloat, FourVec.bit_unfloat]
    have h10 : (FourVec.ofInt 1).bit 0 = .one := rfl
    rw [h10]
    cases a.bit 0 <;> rfl
  have huHi : ∀ j, 1 ≤ j → intBit (FourVec.unfloat d).upper j = true ∧ intBit (FourVec.unfloat d).lower j = true := by
    intro j hj
    have h1 := (FourVec.bit_eq_iff (FourVec.unfloat d) j .one).mp (by rw [FourVec.bit_unfloat, hdHi j hj]; rfl)
    exact h1
  change (FourVec.uand d).bit k = FourVec.b4Unfloat (a.bit 0)
  unfold FourVec.uand
  cases hb0 : a.bit 0 with
  | one =>
    have hd01 : d.bit 0 = .one := by rw [hd0, hb0]; rfl
    have h0 := (FourVec.bit_eq_iff (FourVec.unfloat d) 0 .one).mp (by rw [FourVec.bit_unfloat, hd01]; rfl)
    have hu : (FourVec.unfloat d).upper = -1 := (int_eq_neg_one_iff_all_true _).mpr fun j => by
      cases j with | zero => exact h0.1 | succ m => exact (huHi (m + 1) (by omega)).1
    have hl : (FourVec.unfloat d).lower = -1 := (int_eq_neg_one_iff_all_true _).mpr fun j => by
      cases j with | zero => exact h0.2 | succ m => exact (huHi (m + 1) (by omega)).2
    simp only [hu, hl, beq_self_eq_true, ↓reduceIte]
    exact FourVec.bit_allTrue k
  | zero =>
    have hd00 : d.bit 0 = .zero := by rw [hd0, hb0]; rfl
    have h0 := (FourVec.bit_eq_iff (FourVec.unfloat d) 0 .zero).mp (by rw [FourVec.bit_unfloat, hd00]; rfl)
    have hu : (FourVec.unfloat d).upper ≠ -1 := fun hm1 => by
      have := (int_eq_neg_one_iff_all_true _).mp hm1 0; rw [h0.1] at this; cases this
    have hl : (FourVec.unfloat d).lower ≠ -1 := fun hm1 => by
      have := (int_eq_neg_one_iff_all_true _).mp hm1 0; rw [h0.2] at this; cases this
    simp only [beq_iff_eq, hu, hl, ↓reduceIte]
    exact FourVec.bit_zero k
  | x | z =>
    have hd0x : d.bit 0 = .x := by rw [hd0, hb0]; rfl
    have h0 := (FourVec.bit_eq_iff (FourVec.unfloat d) 0 .x).mp (by rw [FourVec.bit_unfloat, hd0x]; rfl)
    have hu : (FourVec.unfloat d).upper = -1 := (int_eq_neg_one_iff_all_true _).mpr fun j => by
      cases j with | zero => exact h0.1 | succ m => exact (huHi (m + 1) (by omega)).1
    have hl : (FourVec.unfloat d).lower ≠ -1 := fun hm1 => by
      have := (int_eq_neg_one_iff_all_true _).mp hm1 0; rw [h0.2] at this; cases this
    simp only [beq_iff_eq, hu, hl, ↓reduceIte]
    exact FourVec.bit_x k

theorem qmark_ofInt (tv : Int) (a b : FourVec) :
    FourVec.qmark (FourVec.ofInt tv) a b = if tv != 0 then a else b := by
  have hunf : FourVec.unfloat (FourVec.ofInt tv) = FourVec.ofInt tv := by
    apply FourVec.ext_bit; intro k
    rw [FourVec.bit_unfloat, FourVec.bit_ofInt]
    cases intBit tv k <;> rfl
  unfold FourVec.qmark
  rw [hunf]
  dsimp only [FourVec.ofInt]
  by_cases h0 : tv = 0
  · subst h0; simp
  · simp [h0]

theorem qstar_ofInt (tv : Int) (a b : FourVec) :
    FourVec.qstar (FourVec.ofInt tv) a b = if tv != 0 then a else b := by
  have hunf : FourVec.unfloat (FourVec.ofInt tv) = FourVec.ofInt tv := by
    apply FourVec.ext_bit; intro k
    rw [FourVec.bit_unfloat, FourVec.bit_ofInt]
    cases intBit tv k <;> rfl
  unfold FourVec.qstar
  rw [hunf]
  dsimp only [FourVec.ofInt]
  by_cases h0 : tv = 0
  · subst h0; simp
  · simp [h0]

/-! ### `addrVecMatch`, `highBitsZeroFrom`, `bitsToOptionNat` & Address Decoding -/

theorem addrVecMatch_nonneg {W : Nat → Bit4} {abits : Array SymBit} {v0 : FourVec}
    (hm : addrVecMatch W abits v0) (h2 : v0.is2Vec = true) :
    0 ≤ v0.upper ∧ v0 = FourVec.ofNat v0.upper.toNat := by
  let k := max abits.size (intSignLen v0.upper)
  have hk0 : v0.bit k = .zero := hm.2 k (Nat.le_max_left _ _)
  have hu0 : intBit v0.upper k = false := ((FourVec.bit_eq_iff v0 k .zero).mp hk0).1
  rw [intBit_ge_intSignLen v0.upper k (Nat.le_max_right _ _)] at hu0
  have hnn : 0 ≤ v0.upper := by
    have : ¬ (v0.upper < 0) := of_decide_eq_false hu0
    omega
  refine ⟨hnn, ?_⟩
  cases v0 with | mk u l =>
  have hul : u = l := beq_iff_eq.mp h2
  subst hul
  dsimp only [FourVec.ofNat] at hnn ⊢
  have hto : Int.ofNat u.toNat = u := Int.toNat_of_nonneg hnn
  rw [hto]

theorem highBitsZeroFrom_bit {W : Nat → Bit4} {arr : Array SymBit} {start : Nat} {v : FourVec}
    (hhz : highBitsZeroFrom arr start = true)
    (hlo : ∀ k (hk : k < arr.size), SymBitOk W arr[k] (v.bit k))
    (hhi : ∀ k, arr.size ≤ k → .zero ≤ v.bit k) :
    ∀ k, start ≤ k → v.bit k = .zero := by
  unfold highBitsZeroFrom at hhz
  rw [List.all_eq_true] at hhz
  intro k hk
  by_cases hlt : k < arr.size
  · have hj : k - start < arr.size - start := by omega
    have h1 := hhz (k - start) (List.mem_range.mpr hj)
    have hadd : start + (k - start) = k := by omega
    rw [hadd, array_getD_pos _ _ _ hlt, beq_iff_eq] at h1
    exact Bit4.eq_of_zero_le ((hlo k hlt).1 .zero h1)
  · exact Bit4.eq_of_zero_le (hhi k (by omega))

private theorem bitsToOptionNatAux_spec (bits : Array Bit4) (i acc : Nat)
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
      have ih := bitsToOptionNatAux_spec bits (i + 1) acc (by omega)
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
      have ih := bitsToOptionNatAux_spec bits (i + 1) (acc ||| (1 <<< i)) (by omega) hacc1 v h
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
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨fun j hj hij => by omega, fun _ _ => rfl, fun j hj => hacc j (by omega)⟩
termination_by bits.size - i

theorem bitsToOptionNat_spec {bits : Array Bit4} {v : Nat}
    (h : Bit4.bitsToOptionNat bits = some v) :
    v < 2 ^ bits.size ∧
    (∀ k (hk : k < bits.size), bits[k] = Bit4.ofBool (v.testBit k)) ∧
    (∀ k, bits.size ≤ k → v.testBit k = false) := by
  have hsp := bitsToOptionNatAux_spec bits 0 0 (Nat.zero_le _) (fun _ _ => by simp) v h
  have hmod : v % 2 ^ bits.size = v := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases hj : j < bits.size
    · simp [hj]
    · simp [hj, hsp.2.2 j (by omega)]
  refine ⟨by rw [← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos _),
          fun k hk => hsp.1 k hk (Nat.zero_le _),
          fun k hk => hsp.2.2 k hk⟩

private theorem bitsToOptionNatAux_of_spec (bits : Array Bit4) (i acc v : Nat)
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
      exact bitsToOptionNatAux_of_spec bits (i + 1) acc v
        (fun j hj hij => h1 j hj (by omega))
        (fun j hj => by
          by_cases heq : j = i
          · subst heq; rw [hv, h3 j (Nat.le_refl _)]
          · exact h2 j (by omega))
        (fun j hj => h3 j (by omega)) h4
    | true =>
      simp only [hv, Bit4.ofBool] at hi
      simp only [hi]
      exact bitsToOptionNatAux_of_spec bits (i + 1) (acc ||| (1 <<< i)) v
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
            cases hji : j - i with | zero => omega | succ _ => simp [Nat.testBit_succ]
          simp [h3 j (by omega), h1']) h4
  · congr 1; apply Nat.eq_of_testBit_eq; intro j
    by_cases hlt : j < i
    · exact (h2 j hlt).symm
    · exact (h3 j (by omega)).trans (h4 j (by omega)).symm
termination_by bits.size - i

theorem bitsToOptionNat_natToBits_eq (w n : Nat) (hn : n < 2 ^ w) :
    Bit4.bitsToOptionNat (Bit4.natToBits w n) = some n := by
  refine bitsToOptionNatAux_of_spec (Bit4.natToBits w n) 0 0 n
    (fun j hj _ => by simp [Bit4.natToBits]) (fun _ h => by omega) (fun _ _ => by simp) (fun j hj => ?_)
  simp only [Bit4.natToBits, Array.size_ofFn] at hj
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hj))

theorem addrVecMatch_sh_decode {W : Nat → Bit4} {abits : Array SymBit} {v0 : FourVec}
    {sh hi : Nat} (hsh : sh ≤ 14) (hhi : hi < 2 ^ (14 - sh))
    (hm : addrVecMatch W abits v0)
    (hsz : abits.size ≥ 14)
    (hhz : highBitsZeroFrom abits 14 = true)
    (hlo0 : (List.range sh).all (fun k => (abits.getD k SymBit.ofX).constVal == some .zero) = true)
    (hhiBits : ∀ j < 14 - sh, Bit4.ofBool (hi.testBit j) ≤ v0.bit (sh + j)) :
    v0 = FourVec.ofNat (hi <<< sh) ∧ hi <<< sh ≤ 16384 - 2 ^ sh := by
  have hpow : 2 ^ (14 - sh) * 2 ^ sh = 16384 := by
    have : 2 ^ ((14 - sh) + sh) = 16384 := by
      have h14 : (14 - sh) + sh = 14 := by omega
      rw [h14]
    rw [← Nat.pow_add]; exact this
  have hshEq : hi <<< sh = hi * 2 ^ sh := Nat.shiftLeft_eq hi sh
  have hbound : hi <<< sh ≤ 16384 - 2 ^ sh := by
    rw [hshEq]
    have h1 : (hi + 1) * 2 ^ sh ≤ 2 ^ (14 - sh) * 2 ^ sh :=
      Nat.mul_le_mul_right _ hhi
    rw [hpow, Nat.add_mul, Nat.one_mul] at h1
    omega
  refine ⟨?_, hbound⟩
  apply FourVec.ext_bit; intro k
  rw [FourVec.bit_ofNat, Nat.testBit_shiftLeft]
  by_cases hk1 : k < sh
  · have hge : ¬ (sh ≤ k) := by omega
    simp only [hge, decide_false, Bool.false_and, Bit4.ofBool]
    have h1 := List.all_eq_true.mp hlo0 k (List.mem_range.mpr hk1)
    have hkLt : k < abits.size := by omega
    rw [array_getD_pos _ _ _ hkLt, beq_iff_eq] at h1
    exact Bit4.eq_of_zero_le ((hm.1 k hkLt).1 .zero h1)
  · by_cases hk2 : k < 14
    · have hge : sh ≤ k := by omega
      simp only [hge, decide_true, Bool.true_and]
      have hj : k - sh < 14 - sh := by omega
      have hle := hhiBits (k - sh) hj
      have hadd : sh + (k - sh) = k := by omega
      rw [hadd] at hle
      exact Bit4.ofBool_le_eq hle
    · have hzero := highBitsZeroFrom_bit hhz hm.1 (fun j hj => by rw [hm.2 j hj]; exact Bit4.le_refl .zero) k (by omega)
      rw [hzero]
      have hge : sh ≤ k := by omega
      simp only [hge, decide_true, Bool.true_and]
      have htb0 : hi.testBit (k - sh) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [htb0]; rfl

theorem addrVecMatch_m9_decode {W : Nat → Bit4} {abits : Array SymBit} {v0 : FourVec}
    {wordIdx : Nat} (hw : wordIdx < 2 ^ 11)
    (hm : addrVecMatch W abits v0)
    (_hsz : abits.size ≥ 11)
    (hhz : highBitsZeroFrom abits 11 = true)
    (hbits : ∀ k < 11, Bit4.ofBool (wordIdx.testBit k) ≤ v0.bit k) :
    v0 = FourVec.ofNat wordIdx := by
  apply FourVec.ext_bit; intro k
  rw [FourVec.bit_ofNat]
  by_cases hk : k < 11
  · exact Bit4.ofBool_le_eq (hbits k hk)
  · have hzero := highBitsZeroFrom_bit hhz hm.1 (fun j hj => by rw [hm.2 j hj]; exact Bit4.le_refl .zero) k (by omega)
    rw [hzero, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega)))]
    rfl

/-! ### Two's-Complement Modulo Congruence, `intToBits`, `signExtendInt`, and DSP Soundness -/

private theorem int_add_emod_self (a b : Int) : (a + b) % b = a % b := by
  rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]

private theorem testBit_two_pow_sub_one_sub :
    ∀ (k w u : Nat), k < w → u < 2 ^ w → (2 ^ w - 1 - u).testBit k = !(u.testBit k)
  | 0, w, u, hk, _ => by
    cases w with
    | zero => omega
    | succ w' =>
      have hpow : 2 ^ (w' + 1) = 2 * 2 ^ w' := by rw [Nat.pow_succ]; omega
      unfold Nat.testBit
      rw [Nat.shiftRight_zero, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]
      have hpos : 0 < 2 ^ w' := Nat.two_pow_pos w'
      by_cases hodd : u % 2 = 1
      · have hev : (2 ^ (w' + 1) - 1 - u) % 2 = 0 := by omega
        simp [hodd, hev]
      · have hu0 : u % 2 = 0 := by omega
        have hod : (2 ^ (w' + 1) - 1 - u) % 2 = 1 := by omega
        simp [hu0, hod]
  | k + 1, w, u, hk, hu => by
    cases w with
    | zero => omega
    | succ w' =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hpow : 2 ^ (w' + 1) = 2 * 2 ^ w' := by rw [Nat.pow_succ]; omega
      have hdiv : (2 ^ (w' + 1) - 1 - u) / 2 = 2 ^ w' - 1 - u / 2 := by omega
      rw [hdiv]
      exact testBit_two_pow_sub_one_sub k w' (u / 2) (by omega) (by omega)

theorem intBit_eq_emod_toNat_testBit (z : Int) (w k : Nat) (hk : k < w) :
    intBit z k = ((z % (2 ^ w : Int)).toNat).testBit k := by
  let m : Nat := 2 ^ w
  have hmPos : 0 < m := Nat.two_pow_pos w
  have hMconv : (2 ^ w : Int) = (m : Int) := by dsimp only [m]; rw [Int.natCast_pow]; rfl
  rw [hMconv]
  cases z with
  | ofNat n =>
    have hmod : ((n : Int) % (m : Int)).toNat = n % m := by
      rw [← Int.natCast_emod, Int.toNat_natCast]
    change n.testBit k = (((n : Int) % (m : Int)).toNat).testBit k
    rw [hmod, Nat.testBit_mod_two_pow]
    simp [hk]
  | negSucc n =>
    let r := n % m
    have hrLt : r < m := Nat.mod_lt n hmPos
    have hdivEq : (n / m) * m + r = n := by
      dsimp only [r]; rw [Nat.mul_comm]; exact Nat.div_add_mod n m
    have hAddEq : Int.negSucc n + ((m : Int) * ((n / m + 1 : Nat) : Int)) = ((m - 1 - r : Nat) : Int) := by
      have hmulNat : m * (n / m + 1) = (n / m) * m + m := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
      have : (m : Int) * ((n / m + 1 : Nat) : Int) = (((n / m) * m + m : Nat) : Int) := by
        exact_mod_cast hmulNat
      rw [this]; omega
    have hModEq : Int.negSucc n % (m : Int) = ((m - 1 - r : Nat) : Int) := by
      rw [← Int.add_mul_emod_self_left (Int.negSucc n) (m : Int) ((n / m + 1 : Nat) : Int),
          hAddEq, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show m - 1 - r < m by omega))]
    rw [hModEq, Int.toNat_natCast]
    dsimp only [intBit, m]
    rw [testBit_two_pow_sub_one_sub k w r hk hrLt]
    dsimp only [r, m]; rw [Nat.testBit_mod_two_pow]; simp [hk]

theorem emod_two_pow_eq_iff_intBit_eq (a b : Int) (w : Nat) :
    a % (2 ^ w : Int) = b % (2 ^ w : Int) ↔ ∀ k < w, intBit a k = intBit b k := by
  constructor
  · intro hmod k hk
    rw [intBit_eq_emod_toNat_testBit a w k hk, intBit_eq_emod_toNat_testBit b w k hk, hmod]
  · intro hbits
    let M : Int := ((2 ^ w : Nat) : Int)
    have hMconv : (2 ^ w : Int) = M := by dsimp only [M]; rw [Int.natCast_pow]; rfl
    have hMpos : 0 < M := by dsimp only [M]; exact_mod_cast Nat.two_pow_pos w
    have ha0 : 0 ≤ a % M := Int.emod_nonneg a (by omega)
    have hb0 : 0 ≤ b % M := Int.emod_nonneg b (by omega)
    have haLt : (a % M).toNat < 2 ^ w := by
      have h1 : ((a % M).toNat : Int) < ((2 ^ w : Nat) : Int) := by
        rw [Int.toNat_of_nonneg ha0]; exact Int.emod_lt_of_pos a hMpos
      exact_mod_cast h1
    have hbLt : (b % M).toNat < 2 ^ w := by
      have h1 : ((b % M).toNat : Int) < ((2 ^ w : Nat) : Int) := by
        rw [Int.toNat_of_nonneg hb0]; exact Int.emod_lt_of_pos b hMpos
      exact_mod_cast h1
    have hNatEq : (a % M).toNat = (b % M).toNat := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < w
      · have h1 := intBit_eq_emod_toNat_testBit a w k hk
        have h2 := intBit_eq_emod_toNat_testBit b w k hk
        rw [hMconv] at h1 h2
        rw [← h1, ← h2, hbits k hk]
      · have hge : w ≤ k := by omega
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le haLt (Nat.pow_le_pow_right (by omega) hge)),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hbLt (Nat.pow_le_pow_right (by omega) hge))]
    rw [hMconv, ← Int.toNat_of_nonneg ha0, ← Int.toNat_of_nonneg hb0, hNatEq]

theorem intToBits_getD_eq_intBit (w : Nat) (z : Int) (k : Nat) (hk : k < w) :
    (intToBits w z).getD k .x = Bit4.ofBool (intBit z k) := by
  unfold intToBits
  dsimp only []
  have hsh : ((1 <<< w : Nat) : Int) = (2 ^ w : Int) := by
    have : (1 <<< w : Nat) = 2 ^ w := by simp [Nat.shiftLeft_eq]
    rw [this, Int.natCast_pow]; rfl
  have hmodEq : (z % (2 ^ w : Int) + (2 ^ w : Int)) % (2 ^ w : Int) = z % (2 ^ w : Int) := by
    rw [int_add_emod_self (z % (2 ^ w : Int)) (2 ^ w : Int), Int.emod_emod]
  rw [array_getD_pos _ _ _ (by simp [Bit4.natToBits, hk])]
  simp only [Bit4.natToBits, Array.getElem_ofFn, hsh, hmodEq]
  rw [← intBit_eq_emod_toNat_testBit z w k hk]

private theorem nat_and_one_shiftLeft_ne_zero (v s : Nat) :
    ((v &&& (1 <<< s)) != 0) = v.testBit s := by
  cases htb : v.testBit s with
  | false =>
    have h0 : v &&& (1 <<< s) = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft]
      by_cases hjs : s ≤ j
      · simp only [hjs, decide_true, Bool.true_and]
        cases hd : j - s with
        | zero =>
          have : j = s := by omega
          subst this; rw [htb, Bool.false_and]
        | succ m =>
          rw [Nat.testBit_succ]
          change (v.testBit j && (0 : Nat).testBit m) = false
          rw [Nat.zero_testBit, Bool.and_false]
      · simp [hjs]
    simp [h0]
  | true =>
    have hne : v &&& (1 <<< s) ≠ 0 := fun h0 => by
      have := congrArg (fun x => x.testBit s) h0
      simp [Nat.testBit_and, htb, Nat.testBit_shiftLeft] at this
    simp [hne]

theorem intBit_signExtendInt {w v : Nat} (hw : 0 < w) (hv : v < 2 ^ w) (k : Nat) :
    intBit (signExtendInt w v) k = if k < w then v.testBit k else v.testBit (w - 1) := by
  have hw0 : (w == 0) = false := by cases w with | zero => omega | succ _ => rfl
  have hsh : 1 <<< w = 2 ^ w := by simp [Nat.shiftLeft_eq]
  have hmask : v &&& ((1 <<< w) - 1) = v := by
    rw [hsh, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv]
  unfold signExtendInt
  simp only [hw0, Bool.false_eq_true, ↓reduceIte, hmask, nat_and_one_shiftLeft_ne_zero]
  cases hsign : v.testBit (w - 1) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [intBit]
    by_cases hkw : k < w
    · simp [hkw]
    · simp only [hkw, ↓reduceIte]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
  | true =>
    simp only [↓reduceIte, hsh]
    have hcast : ((v : Int) - ((2 ^ w : Nat) : Int)) = Int.negSucc (2 ^ w - 1 - v) := by omega
    rw [hcast]; dsimp only [intBit]
    by_cases hkw : k < w
    · simp only [hkw, ↓reduceIte]
      rw [testBit_two_pow_sub_one_sub k w v hkw hv, Bool.not_not]
    · simp only [hkw, ↓reduceIte]
      have hlt : 2 ^ w - 1 - v < 2 ^ k :=
        Nat.lt_of_lt_of_le (by omega : 2 ^ w - 1 - v < 2 ^ w) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hlt]; rfl

theorem signExtendInt_bounds {w v : Nat} (hw : 0 < w) (hv : v < 2 ^ w) :
    -((2 ^ (w - 1) : Nat) : Int) ≤ signExtendInt w v ∧
    signExtendInt w v < ((2 ^ (w - 1) : Nat) : Int) := by
  have hw0 : (w == 0) = false := by cases w with | zero => omega | succ _ => rfl
  have hsh : 1 <<< w = 2 ^ w := by simp [Nat.shiftLeft_eq]
  have hmask : v &&& ((1 <<< w) - 1) = v := by
    rw [hsh, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv]
  have hpow2 : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
    cases w with | zero => omega | succ w' => simp [Nat.pow_succ]; omega
  simp only [signExtendInt, hw0, Bool.false_eq_true, ↓reduceIte, hmask, nat_and_one_shiftLeft_ne_zero]
  cases hsign : v.testBit (w - 1) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hvHalf : v < 2 ^ (w - 1) := by
      apply Classical.byContradiction; intro hge
      have hdiv : v / 2 ^ (w - 1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have h1 : v.testBit (w - 1) = true := by simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      rw [hsign] at h1; cases h1
    omega
  | true =>
    simp only [↓reduceIte, hsh]
    have hvHalf : 2 ^ (w - 1) ≤ v := by
      apply Classical.byContradiction; intro hlt
      have h0 : v.testBit (w - 1) = false := Nat.testBit_lt_two_pow (by omega)
      rw [hsign] at h0; cases h0
    omega

theorem fourVec_is2Vec_of_all_binary (v : FourVec) (h : ∀ k : Nat, (v.bit k).isBinary = true) :
    v.is2Vec = true ∧ v = FourVec.ofInt v.upper := by
  have heq : v.upper = v.lower := by
    apply int_eq_of_intBit_eq; intro k
    have hk := h k
    unfold FourVec.bit Bit4.isBinary at hk
    cases h1 : intBit v.upper k <;> cases h2 : intBit v.lower k <;> simp [h1, h2] at hk ⊢
  cases v with | mk u l =>
  dsimp only at heq; subst heq
  exact ⟨beq_self_eq_true u, rfl⟩

theorem checkDspSextForNet_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hnwLe : net.numWires ≤ DSP_A_OFF)
    (hlowSh : StateShape net lowSt) (hhighSh : StateShape net highSt)
    (hdsp3 : net.dsps.size = 3)
    {sv : SymVal} {actual : FourVec} {didx : Nat} {isB isPost : Bool}
    (hchk : checkDspSextForNet net sv didx isB isPost = true)
    (hok : SymValOkNet net roms st lowSt preW highSt postW sv actual) :
    let dd := net.dsps.getD didx default
    let w := if isB then dd.wb else dd.wa
    let targetW := dd.wa + dd.wb
    let stC := if isPost then highSt else lowSt
    let reg := if isB then (stC.dsps.getD didx (dspAllX dd.wa dd.wb)).regB
               else (stC.dsps.getD didx (dspAllX dd.wa dd.wb)).regA
    w ≤ 40 → dd.wa ≤ 40 → dd.wb ≤ 40 →
    ∀ regVal : Nat, Bit4.bitsToOptionNat reg = some regVal → reg.size = w →
      ∃ u : Int, actual = FourVec.ofInt u ∧
        u % (2 ^ targetW : Int) = (signExtendInt w regVal) % (2 ^ targetW : Int) := by
  unfold checkDspSextForNet at hchk
  by_cases hdLt : didx < net.dsps.size
  · simp only [hdLt, ↓reduceIte] at hchk
    have hd3 : didx < 3 := hdsp3 ▸ hdLt
    intro dd w targetW stC reg hwLe40 hwaLe40 hwbLe40 regVal hregOpt hregSz
    rcases bitsToOptionNat_spec hregOpt with ⟨hregLt, hregBit, _⟩
    rw [hregSz] at hregLt
    have hVfnEq : ∀ k < w, stepWireValNet net lowSt preW highSt postW
        ((if isB then dspBVar didx k else dspAVar didx k) + (if isPost then POST_OFF else 0)) =
        Bit4.ofBool (regVal.testBit k) := fun k hkw => by
      have hk40 : k < 40 := Nat.lt_of_lt_of_le hkw hwLe40
      have hkr : k < reg.size := hregSz ▸ hkw
      have hdEq : stC.dsps.getD didx (dspAllX 27 36) = stC.dsps.getD didx (dspAllX dd.wa dd.wb) := by
        cases isPost with
        | false =>
          have hlt : didx < lowSt.dsps.size := hlowSh.2.2.2.2.2.2.2.2.2.1.symm ▸ hdLt
          simp [stC, Array.getD, hlt]
        | true =>
          have hlt : didx < highSt.dsps.size := hhighSh.2.2.2.2.2.2.2.2.2.1.symm ▸ hdLt
          simp [stC, Array.getD, hlt]
      cases isB <;> cases isPost <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;>
        (dsimp only [stC] at hdEq; simp only [Bool.false_eq_true, ↓reduceIte] at hdEq)
      · rw [stepWireValNet_dspA hnwLe _ _ _ _ hd3 hk40, hdEq]; dsimp only [reg, stC] at hkr hregBit
        simp only [Bool.false_eq_true, ↓reduceIte] at hkr hregBit
        rw [array_getD_pos _ _ _ hkr, hregBit k hkr]
      · rw [Nat.add_comm, stepWireValNet_postDspA hnwLe _ _ _ _ hd3 hk40, hdEq]; dsimp only [reg, stC] at hkr hregBit
        simp only [Bool.false_eq_true, ↓reduceIte] at hkr hregBit
        rw [array_getD_pos _ _ _ hkr, hregBit k hkr]
      · rw [stepWireValNet_dspB hnwLe _ _ _ _ hd3 hk40, hdEq]; dsimp only [reg, stC] at hkr hregBit
        simp only [Bool.false_eq_true, ↓reduceIte] at hkr hregBit
        rw [array_getD_pos _ _ _ hkr, hregBit k hkr]
      · rw [Nat.add_comm, stepWireValNet_postDspB hnwLe _ _ _ _ hd3 hk40, hdEq]; dsimp only [reg, stC] at hkr hregBit
        simp only [↓reduceIte] at hkr hregBit
        rw [array_getD_pos _ _ _ hkr, hregBit k hkr]
    dsimp only [w, dd, targetW] at hVfnEq hregLt hwLe40 hwaLe40 hwbLe40 ⊢
    cases sv with
    | signxBits bits signSb =>
      dsimp only [] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
      rcases hchk with ⟨⟨⟨⟨hwPos, hszGe⟩, hlo⟩, hmid⟩, hsign⟩
      let w0 := if isB then (net.dsps.getD didx default).wb else (net.dsps.getD didx default).wa
      change 0 < w0 at hwPos; change bits.size ≥ w0 at hszGe
      have hBitEq : ∀ k : Nat, actual.bit k = Bit4.ofBool (if k < w0 then regVal.testBit k else regVal.testBit (w0 - 1)) := by
        intro k
        by_cases hkw : k < w0
        · simp only [hkw, ↓reduceIte]
          have hkb : k < bits.size := Nat.lt_of_lt_of_le hkw hszGe
          have hw1 := hlo k hkw
          rw [array_getD_pos _ _ _ hkb] at hw1
          have hle := symBit_hasWire_le (hok.1 k hkb) hw1
          rw [hVfnEq k hkw] at hle
          exact Bit4.ofBool_le_eq hle
        · simp only [hkw, ↓reduceIte]
          have hwm1 : w0 - 1 < w0 := by omega
          by_cases hkb : k < bits.size
          · have hw1 := hmid (k - w0) (by omega)
            have hadd : w0 + (k - w0) = k := by omega
            rw [hadd, array_getD_pos _ _ _ hkb] at hw1
            have hle := symBit_hasWire_le (hok.1 k hkb) hw1
            rw [hVfnEq (w0 - 1) hwm1] at hle
            exact Bit4.ofBool_le_eq hle
          · have hle := symBit_hasWire_le (hok.2 k (by omega)) hsign
            rw [hVfnEq (w0 - 1) hwm1] at hle
            exact Bit4.ofBool_le_eq hle
      have hActEq : actual = FourVec.ofInt (signExtendInt w0 regVal) := by
        apply FourVec.ext_bit; intro k
        rw [hBitEq k, FourVec.bit_ofInt, intBit_signExtendInt hwPos hregLt k]
      exact ⟨signExtendInt w0 regVal, hActEq, rfl⟩
    | bits bits hi =>
      cases hi with
      | zero =>
        dsimp only [] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
        rcases hchk with ⟨⟨⟨hwPos, hszGe⟩, hlo⟩, hmid⟩
        let w0 := if isB then (net.dsps.getD didx default).wb else (net.dsps.getD didx default).wa
        let tw0 := (net.dsps.getD didx default).wa + (net.dsps.getD didx default).wb
        change 0 < w0 at hwPos; change bits.size ≥ tw0 at hszGe
        have hwLeTw : w0 ≤ tw0 := by
          dsimp only [w0, tw0]; cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        have hBitLo : ∀ k < bits.size, actual.bit k = Bit4.ofBool (if k < w0 then regVal.testBit k else regVal.testBit (w0 - 1)) := by
          intro k hkb
          by_cases hkw : k < w0
          · simp only [hkw, ↓reduceIte]
            have hw1 := hlo k hkw
            rw [array_getD_pos _ _ _ hkb] at hw1
            have hle := symBit_hasWire_le (hok.1 k hkb) hw1
            rw [hVfnEq k hkw] at hle
            exact Bit4.ofBool_le_eq hle
          · simp only [hkw, ↓reduceIte]
            have hwm1 : w0 - 1 < w0 := by omega
            have hw1 := hmid (k - w0) (by omega)
            have hadd : w0 + (k - w0) = k := by omega
            rw [hadd, array_getD_pos _ _ _ hkb] at hw1
            have hle := symBit_hasWire_le (hok.1 k hkb) hw1
            rw [hVfnEq (w0 - 1) hwm1] at hle
            exact Bit4.ofBool_le_eq hle
        have hAllBin : ∀ k : Nat, (actual.bit k).isBinary = true := fun k => by
          by_cases hkb : k < bits.size
          · rw [hBitLo k hkb]; cases (if k < w0 then regVal.testBit k else regVal.testBit (w0 - 1)) <;> rfl
          · rw [Bit4.eq_of_zero_le (hok.2 k (by omega))]; rfl
        rcases fourVec_is2Vec_of_all_binary actual hAllBin with ⟨_, hActEq⟩
        refine ⟨actual.upper, hActEq, (emod_two_pow_eq_iff_intBit_eq _ _ tw0).mpr fun k hkt => ?_⟩
        have hkb : k < bits.size := Nat.lt_of_lt_of_le hkt hszGe
        have hb1 : actual.bit k = Bit4.ofBool (intBit actual.upper k) := by
          rw [← FourVec.bit_ofInt]
          exact congrArg (fun x => x.bit k) hActEq
        rw [hBitLo k hkb] at hb1
        rw [intBit_signExtendInt hwPos hregLt k]
        cases h1 : intBit actual.upper k <;>
        cases h2 : (if k < w0 then regVal.testBit k else regVal.testBit (w0 - 1)) <;>
          simp [h1, h2, Bit4.ofBool] at hb1 ⊢
      | _ => cases hchk
    | _ => cases hchk
  · simp [hdLt] at hchk

theorem checkDspSextNet_sound {net : Netlist} {sv : SymVal} {isB : Bool} {didx : Nat} {isPost : Bool}
    (h : checkDspSextNet net sv isB = some (didx, isPost)) :
    checkDspSextForNet net sv didx isB isPost = true := by
  unfold checkDspSextNet at h
  dsimp only [List.findSome?] at h
  by_cases h0f : checkDspSextForNet net sv 0 isB false
  · simp only [h0f, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact h0f
  · simp only [h0f, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h0t : checkDspSextForNet net sv 0 isB true
    · simp only [h0t, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact h0t
    · simp only [h0t, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h1f : checkDspSextForNet net sv 1 isB false
      · simp only [h1f, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact h1f
      · simp only [h1f, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h1t : checkDspSextForNet net sv 1 isB true
        · simp only [h1t, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact h1t
        · simp only [h1t, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h2f : checkDspSextForNet net sv 2 isB false
          · simp only [h2f, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact h2f
          · simp only [h2f, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h2t : checkDspSextForNet net sv 2 isB true
            · simp only [h2t, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact h2t
            · simp [h2t] at h

theorem multAlu_prod_sign_ext {av bv : Nat} (hav : av < 2 ^ 27) (hbv : bv < 2 ^ 18) :
    let prod := signExtendInt 27 av * signExtendInt 18 bv
    intBit prod 45 = intBit prod 44 ∧
    intBit prod 46 = intBit prod 44 ∧
    intBit prod 47 = intBit prod 44 := by
  have ha := signExtendInt_bounds (by decide : 0 < 27) hav
  have hb := signExtendInt_bounds (by decide : 0 < 18) hbv
  let sa := signExtendInt 27 av
  let sb := signExtendInt 18 bv
  have ha' : -67108864 ≤ sa ∧ sa ≤ 67108864 := by
    have h26 : ((2 ^ (27 - 1) : Nat) : Int) = 67108864 := by decide
    rw [h26] at ha; exact ⟨ha.1, by omega⟩
  have hb' : -131072 ≤ sb ∧ sb ≤ 131072 := by
    have h17 : ((2 ^ (18 - 1) : Nat) : Int) = 131072 := by decide
    rw [h17] at hb; exact ⟨hb.1, by omega⟩
  have hprod : -17592186044416 ≤ sa * sb ∧ sa * sb < 17592186044416 := by
    by_cases hsb0 : 0 ≤ sb
    · have h1 : (-67108864 : Int) * sb ≤ sa * sb := Int.mul_le_mul_of_nonneg_right ha'.1 hsb0
      have h2 : sa * sb ≤ (67108864 : Int) * sb := Int.mul_le_mul_of_nonneg_right ha'.2 hsb0
      omega
    · have hnsb0 : 0 ≤ -sb := by omega
      have h1 : (-67108864 : Int) * (-sb) ≤ (-sa) * (-sb) :=
        Int.mul_le_mul_of_nonneg_right (by omega : -67108864 ≤ -sa) hnsb0
      have h2 : (-sa) * (-sb) ≤ (67108864 : Int) * (-sb) :=
        Int.mul_le_mul_of_nonneg_right (by omega : -sa ≤ 67108864) hnsb0
      have hmulEq : (-sa) * (-sb) = sa * sb := by rw [Int.neg_mul_neg]
      rw [hmulEq] at h1 h2
      omega
  have hBitGe44 : ∀ k, 44 ≤ k → intBit (sa * sb) k = decide (sa * sb < 0) := fun k hk => by
    have h44 : (2 ^ 44 : Nat) = 17592186044416 := by decide
    cases hp : sa * sb with
    | ofNat n =>
      have hltI : (n : Int) < ((17592186044416 : Nat) : Int) := by
        change Int.ofNat n < 17592186044416; rw [← hp]; exact hprod.2
      have hn : n < 2 ^ 44 := by rw [h44]; exact_mod_cast hltI
      dsimp only [intBit]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hk))
    | negSucc n =>
      have hgeI : -(17592186044416 : Int) ≤ Int.negSucc n := by rw [← hp]; exact hprod.1
      have hn : n < 2 ^ 44 := by rw [h44]; omega
      dsimp only [intBit]
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hk))]
      have hneg : Int.negSucc n < 0 := by omega
      simp [hneg]
  dsimp only
  rw [hBitGe44 44 (by omega), hBitGe44 45 (by omega), hBitGe44 46 (by omega), hBitGe44 47 (by omega)]
  exact ⟨rfl, rfl, rfl⟩

/-! ### `sdpbWriteRange` & `SymWriteChain` Full-Word Update Soundness -/

private theorem set!_getD_bit4 (arr : Array Bit4) (i j : Nat) (v d : Bit4) (hi : i < arr.size) :
    (arr.set! i v).getD j d = if j = i then v else arr.getD j d := by
  by_cases hji : j = i
  · subst hji; simp [Array.getD, Array.set!, Array.setIfInBounds, hi]
  · by_cases hlt : j < arr.size
    · simp [hji, Array.getD, Array.set!, Array.setIfInBounds, hi, hlt, Array.getElem_set_ne hi hlt (Ne.symm hji)]
    · simp [hji, Array.getD, Array.set!, Array.setIfInBounds, hi, hlt]

theorem sdpbWriteRangeAux_getD (di : Array Bit4) (base diOff : Nat) :
    ∀ (rem : Nat) (mem : Array Bit4) (k idx : Nat), base + k + rem ≤ mem.size →
      (sdpbWriteRangeAux mem base di diOff k rem).getD idx .x =
        if base + k ≤ idx ∧ idx < base + k + rem then di.getD (diOff + (idx - base)) .x
        else mem.getD idx .x := by
  intro rem
  induction rem with
  | zero =>
    intro mem k idx _; unfold sdpbWriteRangeAux
    have hnot : ¬ (base + k ≤ idx ∧ idx < base + k + 0) := by omega
    simp only [hnot, ↓reduceIte]
  | succ r ih =>
    intro mem k idx hle
    unfold sdpbWriteRangeAux
    have hlt : base + k < mem.size := by omega
    simp only [hlt, ↓reduceIte]
    rw [ih (mem.set! (base + k) (di.getD (diOff + k) .x)) (k + 1) idx (by simp; omega)]
    rw [set!_getD_bit4 mem (base + k) idx _ .x hlt]
    by_cases h1 : base + (k + 1) ≤ idx ∧ idx < base + (k + 1) + r
    · have h2 : base + k ≤ idx ∧ idx < base + k + (r + 1) := by omega
      simp [h1.1, h1.2, h2.1, h2.2]
    · simp only [h1, ↓reduceIte]
      by_cases heq : idx = base + k
      · subst heq
        have h2 : base + k < base + k + (r + 1) := by omega
        have hsub : base + k - base = k := by omega
        simp [h2, hsub]
      · have hnot : ¬ (base + k ≤ idx ∧ idx < base + k + (r + 1)) := by omega
        simp [heq, hnot]

theorem sdpbByteStep_one_getD (mem : Array Bit4) (base : Nat) (di : Array Bit4) (byteIdx idx : Nat)
    (hle : base + byteIdx * 8 + 8 ≤ mem.size) :
    (sdpbByteStep mem base di .one byteIdx).getD idx .x =
      if base + byteIdx * 8 ≤ idx ∧ idx < base + byteIdx * 8 + 8 then di.getD (idx - base) .x
      else mem.getD idx .x := by
  unfold sdpbByteStep sdpbWriteRange
  rw [sdpbWriteRangeAux_getD di (base + byteIdx * 8) (byteIdx * 8) 8 mem 0 idx (by omega)]
  simp only [Nat.add_zero]
  by_cases h : base + byteIdx * 8 ≤ idx ∧ idx < base + byteIdx * 8 + 8
  · have hadd : byteIdx * 8 + (idx - (base + byteIdx * 8)) = idx - base := by omega
    simp [h.1, h.2, hadd]
  · simp [h]

theorem symWriteChain_full_word_sound {W : Nat → Bit4} {memLen targetBase bw : Nat}
    {baseMem diVal : Nat → Bit4}
    (hbnd : targetBase + bw ≤ memLen)
    (stepCheck : SymAddr × SymBit → Bool × Nat)
    (hStepSound : ∀ (ad : SymAddr) (vb : SymBit) (av vv : FourVec),
      (stepCheck (ad, vb)).1 = true →
      SymAddrOk W ad av → SymBitOk W vb (vv.bit 0) →
      ∃ off < bw, (stepCheck (ad, vb)).2 = off ∧
        av = FourVec.ofNat (targetBase + off) ∧ diVal off ≤ vv.bit 0) :
    ∀ (wrs : List (SymAddr × SymBit)) {actual : FourVec},
      SymWriteChain W memLen baseMem wrs actual →
      let res := wrs.foldl (fun (ok, mask) p =>
        if !ok then (false, mask)
        else let r := stepCheck p; if r.1 then (true, mask ||| (1 <<< r.2)) else (false, mask)) (true, 0)
      res.1 = true →
      (∀ k < memLen, (k < targetBase ∨ targetBase + bw ≤ k) → baseMem k ≤ actual.bit k) ∧
      (∀ off < bw, res.2.testBit off = true → diVal off ≤ actual.bit (targetBase + off)) := by
  let foldFn := fun (acc : Bool × Nat) (p : SymAddr × SymBit) =>
    if !acc.1 then (false, acc.2)
    else let r := stepCheck p; if r.1 then (true, acc.2 ||| (1 <<< r.2)) else (false, acc.2)
  intro wrs actual hchain
  change (wrs.foldl foldFn (true, 0)).1 = true →
    (∀ k < memLen, (k < targetBase ∨ targetBase + bw ≤ k) → baseMem k ≤ actual.bit k) ∧
    (∀ off < bw, (wrs.foldl foldFn (true, 0)).2.testBit off = true → diVal off ≤ actual.bit (targetBase + off))
  induction hchain with
  | nil h0 =>
    intro _
    refine ⟨fun k hk _ => h0 k hk, fun off _ htb => ?_⟩
    simp [List.foldl] at htb
  | @snoc xs ad vb prev av vv act _ had hvb hpart ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hPrev : xs.foldl foldFn (true, 0) = prevRes
    rcases prevRes with ⟨okP, maskP⟩
    cases okP with
    | false => intro h; dsimp only [foldFn] at h; cases h
    | true =>
      dsimp only [foldFn]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hsc : (stepCheck (ad, vb)).1 with
      | false => intro h; cases h
      | true =>
        simp only [↓reduceIte]
        intro _
        rcases ih (by rw [hPrev]) with ⟨hOutPrev, hInPrev⟩
        rw [hPrev] at hInPrev
        rcases hStepSound ad vb av vv hsc had hvb with ⟨off0, hoff0, hsc2, havEq, hdiLe⟩
        rw [hsc2]
        rw [havEq] at hpart
        refine ⟨fun k hk hout => ?_, fun off hoff htb => ?_⟩
        · have hne : k ≠ targetBase + off0 := by omega
          have hp := hpart k hk
          rw [bit_partinst_one_ofNat] at hp
          simp only [hne, ↓reduceIte] at hp
          exact Bit4.le_trans (hOutPrev k hk hout) hp
        · have hp := hpart (targetBase + off) (by omega)
          rw [bit_partinst_one_ofNat] at hp
          by_cases heq : off = off0
          · subst heq
            simp only [↓reduceIte] at hp
            exact Bit4.le_trans hdiLe hp
          · have hne : targetBase + off ≠ targetBase + off0 := by omega
            simp only [hne, ↓reduceIte] at hp
            rw [Nat.testBit_or, Nat.testBit_shiftLeft] at htb
            have hsh0 : (decide (off0 ≤ off) && (1 : Nat).testBit (off - off0)) = false := by
              by_cases hle : off0 ≤ off
              · cases hd : off - off0 with
                | zero => omega
                | succ m => simp [hle, Nat.testBit_succ, Nat.zero_testBit]
              · simp [hle]
            rw [hsh0, Bool.or_false] at htb
            exact Bit4.le_trans (hInPrev off hoff htb) hp

/-! ### `.qstar` Sequential Memory & Read-Register Update Lemmas (`RAM16`, `pROM`, `SDPB`, `SDPX9B`) -/

theorem unfloat_qstar_x_le_qmark (t a b : FourVec) :
    FourVec.unfloat (FourVec.qstar FourVec.x a b) ≤ FourVec.qmark t a b := fun k => by
  rw [FourVec.bit_unfloat, qstar_x_bit_eq]
  have h1 : FourVec.b4Unfloat (FourVec.b4MuxStar .x (a.bit k) (b.bit k)) ≤
      FourVec.b4Mux .x (a.bit k) (b.bit k) := by
    cases a.bit k <;> cases b.bit k <;> decide
  exact Bit4.le_trans h1 (bit_qmark_all t a b k)

private theorem qstar_cond_zero {t a b : FourVec}
    (ht0 : .zero ≤ t.bit 0) (htHi : ∀ j, 1 ≤ j → t.bit j = .zero) :
    FourVec.qstar t a b = b := by
  have hb0 : t.bit 0 = .zero := Bit4.eq_of_zero_le ht0
  apply FourVec.ext_bit; intro k
  rw [bit_qstar_width1 t a b htHi k, hb0]; rfl

private theorem qstar_cond_one {t a b : FourVec}
    (ht1 : .one ≤ t.bit 0) (htHi : ∀ j, 1 ≤ j → t.bit j = .zero) :
    FourVec.qstar t a b = a := by
  have hb1 : t.bit 0 = .one := Bit4.eq_of_one_le ht1
  apply FourVec.ext_bit; intro k
  rw [bit_qstar_width1 t a b htHi k, hb1]; rfl

theorem qstar_ram16Wr_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hwf : checkNetlistSvexWfNet net roms = true)
    (hlowSh : StateShape net lowSt)
    (hHighSt : highSt = stepSeqEdge net roms lowSt preW false)
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    {cond : SymBit} {v0 v1 v2 : FourVec}
    (hCondOk : SymBitOk (stepWireValNet net lowSt preW highSt postW) cond (v0.bit 0))
    (hv0Hi : ∀ j, 1 ≤ j → v0.bit j = .zero)
    {ridx pl : Nat} {wad : Array SymBit} {diB : SymBit}
    (h1 : SymValOkNet net roms st lowSt preW highSt postW (.ram16Wr ridx pl wad diB) v1)
    (h2 : SymValOkNet net roms st lowSt preW highSt postW (.ram16 ridx pl false) v2)
    (hrLt : ridx < net.ram16s.size)
    (hhz : highBitsZeroFrom wad 4 = true)
    (hWre : cond.matchesRes (st.preTbl.resolve (net.ram16s.getD ridx default).wre) 0 = true)
    (hWad : (List.range 4).all (fun k =>
      (if h : k < wad.size then wad[k] else SymBit.ofConst .zero).matchesRes
        (st.preTbl.resolve ((net.ram16s.getD ridx default).wad.getD k 0)) 0) = true)
    (hDi : diB.matchesRes (st.preTbl.resolve ((net.ram16s.getD ridx default).di.getD pl 0)) 0 = true) :
    SymValOkNet net roms st lowSt preW highSt postW (.ram16 ridx pl true) (FourVec.qstar v0 v1 v2) := by
  let W := stepWireValNet net lowSt preW highSt postW
  rcases h1 with ⟨_, hpl, addrVec, valVec, baseVec, hAddrM, hValOk, hBaseOk, hPartOk⟩
  have hRamWf := netlist_ram16_wf hwf ridx hrLt
  dsimp only [] at hRamWf
  rcases hRamWf with ⟨hwadSz, hdiSz, hwreLt, hwadBnd, hdiBnd⟩
  let r := net.ram16s.getD ridx default
  have hrGet : net.ram16s[ridx] = r := by dsimp only [r]; simp [Array.getD, hrLt]
  have hrLowLt : ridx < lowSt.ram16s.size := hlowSh.2.1.symm ▸ hrLt
  have hMem64 : (lowSt.ram16s.getD ridx #[]).size = 64 := by
    rw [array_getD_pos _ _ _ hrLowLt]; exact hlowSh.2.2.1 ridx hrLowLt
  have hHighMem : highSt.ram16s.getD ridx #[] =
      ram16Write (lowSt.ram16s.getD ridx #[]) (preW.getD r.wre .x) (getWires preW r.wad) (getWires preW r.di) := by
    rw [hHighSt]; unfold stepSeqEdge; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [array_getD_pos (Array.ofFn _) ridx _ (by simp [hrLt]), Array.getElem_ofFn]
    have hri : net.ram16s[(⟨ridx, hrLt⟩ : Fin net.ram16s.size)]! = r := (getElem!_pos net.ram16s ridx hrLt).trans hrGet
    dsimp only []; rw [hri]
    have hEqD : lowSt.ram16s.getD ridx (Bit4.allX 64) = lowSt.ram16s.getD ridx #[] := by
      simp [Array.getD, hrLowLt]
    rw [hEqD]
  have hWreLe : preW.getD r.wre .x ≤ v0.bit 0 := by
    rw [← evalResWire_pre_eq hst.hPreTbl hwreLt]
    exact symBit_matchesRes_le hCondOk hWre
  refine ⟨hrLt, hpl, fun addr haddr => ?_⟩
  simp only [↓reduceIte]
  rw [hHighMem]
  unfold ram16Write
  cases hwreVal : preW.getD r.wre .x with
  | zero =>
    rw [hwreVal] at hWreLe
    rw [qstar_cond_zero hWreLe hv0Hi]
    exact h2.2.2 addr haddr
  | one =>
    rw [hwreVal] at hWreLe
    rw [qstar_cond_one hWreLe hv0Hi]
    cases hwadOpt : Bit4.bitsToOptionNat (getWires preW r.wad) with
    | none =>
      have h64 : addr * 4 + pl < 64 := by omega
      simp [Bit4.allX, Array.getD, h64]
      exact Bit4.x_le _
    | some targetAddr =>
      rcases bitsToOptionNat_spec hwadOpt with ⟨htLt, htBits, _⟩
      have hgwSz : (getWires preW r.wad).size = 4 := by
        dsimp only [getWires]; rw [Array.size_map]; exact hwadSz
      rw [hgwSz] at htLt
      have hAddrEq : addrVec = FourVec.ofNat targetAddr := by
        apply FourVec.ext_bit; intro k
        rw [FourVec.bit_ofNat]
        by_cases hk4 : k < 4
        · have hm := List.all_eq_true.mp hWad k (List.mem_range.mpr hk4)
          have hkw : k < r.wad.size := hwadSz ▸ hk4
          have hwidLt : r.wad.getD k 0 < net.numWires := by
            rw [array_getD_pos _ _ _ hkw]
            exact of_decide_eq_true (Array.all_eq_true.mp hwadBnd k hkw)
          have hgwBit : preW.getD (r.wad.getD k 0) .x = Bit4.ofBool (targetAddr.testBit k) := by
            have hb := htBits k (hgwSz ▸ hk4)
            simp only [getWires, Array.getElem_map] at hb
            rw [array_getD_pos _ _ _ hkw]; exact hb
          have hsbOk : SymBitOk W (if h : k < wad.size then wad[k] else SymBit.ofConst .zero) (addrVec.bit k) := by
            by_cases hkl : k < wad.size
            · simp only [hkl, ↓reduceDIte]; exact hAddrM.1 k hkl
            · simp only [hkl, ↓reduceDIte]; rw [hAddrM.2 k (by omega)]; exact symBitOk_ofConst W .zero
          have hle := symBit_matchesRes_le hsbOk hm
          rw [evalResWire_pre_eq hst.hPreTbl hwidLt, hgwBit] at hle
          exact Bit4.ofBool_le_eq hle
        · have hz := highBitsZeroFrom_bit hhz hAddrM.1 (fun j hj => by rw [hAddrM.2 j hj]; exact Bit4.le_refl .zero) k (by omega)
          rw [hz, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le htLt (Nat.pow_le_pow_right (by omega) (by omega)))]
          rfl
      rw [hAddrEq] at hPartOk
      have hmod16 : targetAddr % 16 = targetAddr := Nat.mod_eq_of_lt htLt
      dsimp only []
      rw [hmod16]
      have h0lt : targetAddr * 4 < 64 := by omega
      have h1lt : targetAddr * 4 + 1 < 64 := by omega
      have h2lt : targetAddr * 4 + 2 < 64 := by omega
      have h3lt : targetAddr * 4 + 3 < 64 := by omega
      let m := lowSt.ram16s.getD ridx #[]
      change ((((m.set! (targetAddr * 4) _).set! (targetAddr * 4 + 1) _).set!
               (targetAddr * 4 + 2) _).set! (targetAddr * 4 + 3) _).getD (addr * 4 + pl) .x ≤ _
      rw [set!_getD_bit4 _ _ _ _ .x (by dsimp only [m]; simp only [Array.size_set!]; rw [hMem64]; omega),
          set!_getD_bit4 _ _ _ _ .x (by dsimp only [m]; simp only [Array.size_set!]; rw [hMem64]; omega),
          set!_getD_bit4 _ _ _ _ .x (by dsimp only [m]; simp only [Array.size_set!]; rw [hMem64]; omega),
          set!_getD_bit4 _ _ _ _ .x (by dsimp only [m]; rw [hMem64]; exact h0lt)]
      have hp := hPartOk addr haddr
      rw [bit_partinst_one_ofNat] at hp
      by_cases heq : addr = targetAddr
      · subst heq
        simp only [↓reduceIte] at hp
        have hplSz : pl < r.di.size := hdiSz ▸ hpl
        have hdiWireLt : r.di.getD pl 0 < net.numWires := by
          rw [array_getD_pos _ _ _ hplSz]
          exact of_decide_eq_true (Array.all_eq_true.mp hdiBnd pl hplSz)
        have hDiLe : (getWires preW r.di).getD pl .x ≤ valVec.bit 0 := by
          have h1 := symBit_matchesRes_le hValOk hDi
          rw [evalResWire_pre_eq hst.hPreTbl hdiWireLt] at h1
          have hgw : (getWires preW r.di).getD pl .x = preW.getD (r.di.getD pl 0) .x := by
            simp [getWires, Array.getD, hplSz]
          rw [hgw]; exact h1
        have hplCases : pl = 0 ∨ pl = 1 ∨ pl = 2 ∨ pl = 3 := by omega
        rcases hplCases with rfl | rfl | rfl | rfl
        · simp only [Nat.add_zero,
                     show addr * 4 ≠ addr * 4 + 3 by omega,
                     show addr * 4 ≠ addr * 4 + 2 by omega,
                     show addr * 4 ≠ addr * 4 + 1 by omega, ↓reduceIte]
          exact Bit4.le_trans hDiLe hp
        · simp only [show addr * 4 + 1 ≠ addr * 4 + 3 by omega,
                     show addr * 4 + 1 ≠ addr * 4 + 2 by omega, ↓reduceIte]
          exact Bit4.le_trans hDiLe hp
        · simp only [show addr * 4 + 2 ≠ addr * 4 + 3 by omega, ↓reduceIte]
          exact Bit4.le_trans hDiLe hp
        · simp only [↓reduceIte]
          exact Bit4.le_trans hDiLe hp
      · simp only [heq, ↓reduceIte] at hp
        have hne3 : addr * 4 + pl ≠ targetAddr * 4 + 3 := by omega
        have hne2 : addr * 4 + pl ≠ targetAddr * 4 + 2 := by omega
        have hne1 : addr * 4 + pl ≠ targetAddr * 4 + 1 := by omega
        have hne0 : addr * 4 + pl ≠ targetAddr * 4 := by omega
        simp only [hne3, hne2, hne1, hne0, ↓reduceIte]
        exact Bit4.le_trans (hBaseOk addr haddr) hp
  | x | z =>
    have h64 : addr * 4 + pl < 64 := by omega
    simp [Bit4.allX, Array.getD, h64]
    exact Bit4.x_le _

theorem qstar_sdpbWr_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hwf : checkNetlistSvexWfNet net roms = true)
    (hlowSh : StateShape net lowSt)
    (hHighSt : highSt = stepSeqEdge net roms lowSt preW false)
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    {cond : SymBit} {v0 v1 v2 : FourVec}
    (hCondOk : SymBitOk (stepWireValNet net lowSt preW highSt postW) cond (v0.bit 0))
    (hv0Hi : ∀ j, 1 ≤ j → v0.bit j = .zero)
    {sidx : Nat} {wrs : Array (SymAddr × SymBit)}
    (h1 : SymValOkNet net roms st lowSt preW highSt postW (.sdpbWr sidx wrs) v1)
    (h2 : SymValOkNet net roms st lowSt preW highSt postW (.sdpbMem sidx false) v2)
    (hsLt : sidx < net.sdpbs.size) :
    let s := net.sdpbs.getD sidx default
    let bw := s.bitWidth
    let sh := if bw == 1 then 0 else if bw == 16 then 4 else 5
    let beCnt := if bw == 1 then 0 else if bw == 16 then 2 else 4
    (bw == 1 || bw == 16 || bw == 32) = true →
    cond.matchesRes (st.preTbl.resolve s.cea) 0 = true →
    ((List.range beCnt).all fun k => st.preTbl.resolve (s.ada.getD k 0) == .const .one) = true →
    let foldRes := wrs.foldl (init := (true, (0 : Nat))) fun (ok, mask) (addr, vb) =>
      if !ok then (false, mask)
      else match addr with
      | .sh abits off =>
        let lo0 := (List.range sh).all fun k => (abits.getD k SymBit.ofX).constVal == some .zero
        let hiOk := (List.range (14 - sh)).all fun j =>
          let k := sh + j
          (abits.getD k SymBit.ofX).matchesRes (st.preTbl.resolve (s.ada.getD k 0)) 0
        if abits.size >= 14 && highBitsZeroFrom abits 14 && lo0 && hiOk && off < bw &&
           vb.matchesRes (st.preTbl.resolve (s.di.getD off 0)) 0 then
          (true, mask ||| (1 <<< off))
        else (false, mask)
      | _ => (false, mask)
    (foldRes.1 && foldRes.2 == (1 <<< bw) - 1) = true →
    SymValOkNet net roms st lowSt preW highSt postW (.sdpbMem sidx true) (FourVec.qstar v0 v1 v2) := by
  let W := stepWireValNet net lowSt preW highSt postW
  intro s bw sh beCnt hbwOr hCea hBe foldRes hFoldOk
  simp only [Bool.and_eq_true, beq_iff_eq] at hFoldOk
  have hSdpbWf := netlist_sdpb_wf hwf sidx hsLt
  dsimp only [] at hSdpbWf
  rcases hSdpbWf with ⟨_, hadaSz, _, hdiSz, _, hceaLt, _, _, hadaBnd, _, hdiBnd, _⟩
  have hsGet : net.sdpbs[sidx] = s := by dsimp only [s]; simp [Array.getD, hsLt]
  have hsLowLt : sidx < lowSt.sdpbs.size := hlowSh.2.2.2.2.2.1.symm ▸ hsLt
  have hMemSz : (lowSt.sdpbs.getD sidx default).mem.size = 16384 := by
    rw [array_getD_pos _ _ _ hsLowLt]; exact (hlowSh.2.2.2.2.2.2.1 sidx hsLowLt hsLt).1
  have hHighMem : (highSt.sdpbs.getD sidx default).mem =
      (sdpbNext bw (lowSt.sdpbs.getD sidx default)
        (preW.getD s.cea .x) (preW.getD s.ceb .x) (preW.getD s.rst .x)
        (getWires preW s.ada) (getWires preW s.adb) (getWires preW s.di)).mem := by
    rw [hHighSt]; unfold stepSeqEdge; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [array_getD_pos (Array.ofFn _) sidx _ (by simp [hsLt]), Array.getElem_ofFn]
    have hsi : net.sdpbs[(⟨sidx, hsLt⟩ : Fin net.sdpbs.size)]! = s := (getElem!_pos net.sdpbs sidx hsLt).trans hsGet
    dsimp only []; rw [hsi]
    have hEqD : lowSt.sdpbs.getD sidx (sdpbAllX s.bitWidth) = lowSt.sdpbs.getD sidx default := by
      simp [Array.getD, hsLowLt]
    rw [hEqD]
  have hCeaLe : preW.getD s.cea .x ≤ v0.bit 0 := by
    rw [← evalResWire_pre_eq hst.hPreTbl hceaLt]
    exact symBit_matchesRes_le hCondOk hCea
  refine ⟨hsLt, fun k hk16 => ?_⟩
  simp only [↓reduceIte]
  rw [hHighMem]; unfold sdpbNext; dsimp only []
  cases hceaVal : preW.getD s.cea .x with
  | zero =>
    rw [hceaVal] at hCeaLe
    rw [qstar_cond_zero hCeaLe hv0Hi]
    exact h2.2 k hk16
  | x | z =>
    simp [Bit4.allX, Array.getD, hk16]; exact Bit4.x_le _
  | one =>
    rw [hceaVal] at hCeaLe
    rw [qstar_cond_one hCeaLe hv0Hi]
    let adaW := getWires preW s.ada
    let diW := getWires preW s.di
    have hadaWSz : adaW.size = 14 := by dsimp only [adaW, getWires]; rw [Array.size_map]; exact hadaSz
    have hBeVal : ∀ j < beCnt, adaW.getD j .x = .one := fun j hj => by
      have hj14 : j < 14 := by
        dsimp only [beCnt] at hj
        by_cases hb1 : (bw == 1) = true
        · simp [hb1] at hj
        · by_cases hb16 : (bw == 16) = true <;> (simp [hb1, hb16] at hj; omega)
      have hja : j < s.ada.size := hadaSz ▸ hj14
      have h1 := beq_iff_eq.mp (List.all_eq_true.mp hBe j (List.mem_range.mpr hj))
      have hres := spaceTable_resolve_eq hst.hPreTbl (s.ada.getD j 0)
      rw [h1] at hres
      have hgw : adaW.getD j .x = preW.getD (s.ada.getD j 0) .x := by
        simp [adaW, getWires, Array.getD, hja]
      rw [hgw]; exact hres.symm
    let stepCheck : SymAddr × SymBit → Bool × Nat := fun (addr, vb) =>
      match addr with
      | .sh abits off =>
        let lo0 := (List.range sh).all fun j => (abits.getD j SymBit.ofX).constVal == some .zero
        let hiOk := (List.range (14 - sh)).all fun j =>
          let kj := sh + j
          (abits.getD kj SymBit.ofX).matchesRes (st.preTbl.resolve (s.ada.getD kj 0)) 0
        if abits.size >= 14 && highBitsZeroFrom abits 14 && lo0 && hiOk && off < bw &&
           vb.matchesRes (st.preTbl.resolve (s.di.getD off 0)) 0 then (true, off)
        else (false, 0)
      | _ => (false, 0)
    have hFoldEq : foldRes = wrs.toList.foldl (fun (ok, mask) p =>
        if !ok then (false, mask)
        else let r := stepCheck p; if r.1 then (true, mask ||| (1 <<< r.2)) else (false, mask)) (true, 0) := by
      dsimp only [foldRes]; rw [← Array.foldl_toList]
      apply congrArg (fun fn => wrs.toList.foldl fn (true, 0))
      funext p1 p2
      rcases p1 with ⟨ok, mask⟩
      rcases p2 with ⟨addr, vb⟩
      cases ok
      · rfl
      · cases addr with
        | m9 _ _ => rfl
        | sh abits off =>
          dsimp only [stepCheck]
          by_cases hc : (decide (abits.size ≥ 14) && highBitsZeroFrom abits 14 &&
            ((List.range sh).all fun k => (abits.getD k SymBit.ofX).constVal == some .zero) &&
            ((List.range (14 - sh)).all fun j => (abits.getD (sh + j) SymBit.ofX).matchesRes (st.preTbl.resolve (s.ada.getD (sh + j) 0)) 0) &&
            decide (off < bw) && vb.matchesRes (st.preTbl.resolve (s.di.getD off 0)) 0) = true <;>
            simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- Unified proof given `hi : Nat` with `Bit4.bitsToOptionNat (adaW.extract sh 14) = some hi`!
    have hFromHi : ∀ (hi : Nat),
        Bit4.bitsToOptionNat (adaW.extract sh 14) = some hi →
        sh ≤ 14 → bw = 2 ^ sh →
        (if hi <<< sh ≤ k ∧ k < (hi <<< sh) + bw then diW.getD (k - (hi <<< sh)) .x
         else (lowSt.sdpbs.getD sidx default).mem.getD k .x) ≤ v1.bit k := by
      intro hi hHiOpt hsh14 hbwPow
      rcases bitsToOptionNat_spec hHiOpt with ⟨hHiLt, hHiBits, _⟩
      have hexSz : (adaW.extract sh 14).size = 14 - sh := by simp [Array.size_extract, hadaWSz]
      rw [hexSz] at hHiLt
      have hBaseBound : (hi <<< sh) + bw ≤ 16384 := by
        have hpow : 2 ^ (14 - sh) * 2 ^ sh = 16384 := by
          have : 2 ^ ((14 - sh) + sh) = 16384 := by
            have h14 : (14 - sh) + sh = 14 := by omega
            rw [h14]
          rw [← Nat.pow_add]; exact this
        rw [Nat.shiftLeft_eq, hbwPow]
        have h1 := Nat.mul_le_mul_right (2 ^ sh) hHiLt
        rw [hpow, Nat.succ_mul] at h1; exact h1
      have hChain := symWriteChain_full_word_sound hBaseBound stepCheck
        (diVal := fun off => diW.getD off .x)
        (fun ad vb av vv hsc hadOk hvbOk => by
          cases ad with
          | m9 _ _ => cases hsc
          | sh abits off =>
            dsimp only [stepCheck] at hsc
            split at hsc
            · rename_i hcond
              have hcondRaw := hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              rcases hcond with ⟨⟨⟨⟨⟨habSz, hhz⟩, hlo0⟩, hhiOk⟩, hoffBw⟩, hvbM⟩
              rcases hadOk with ⟨v0a, hm, havEq⟩
              have hhiBits : ∀ j < 14 - sh, Bit4.ofBool (hi.testBit j) ≤ v0a.bit (sh + j) := fun j hj => by
                have hm1 := List.all_eq_true.mp hhiOk j (List.mem_range.mpr hj)
                have hkj14 : sh + j < 14 := by omega
                have hkja : sh + j < s.ada.size := hadaSz ▸ hkj14
                have hkjLt : s.ada.getD (sh + j) 0 < net.numWires := by
                  rw [array_getD_pos _ _ _ hkja]
                  exact of_decide_eq_true (Array.all_eq_true.mp hadaBnd (sh + j) hkja)
                have hkjAb : sh + j < abits.size := by omega
                rw [array_getD_pos _ _ _ hkjAb] at hm1
                have hle := symBit_matchesRes_le (hm.1 (sh + j) hkjAb) hm1
                rw [evalResWire_pre_eq hst.hPreTbl hkjLt] at hle
                have hexBit := hHiBits j (hexSz ▸ hj)
                rw [Array.getElem_extract] at hexBit
                simp only [adaW, getWires, Array.getElem_map] at hexBit
                rw [array_getD_pos _ _ _ hkja, hexBit] at hle
                exact hle
              rcases addrVecMatch_sh_decode hsh14 hHiLt hm habSz hhz hlo0 hhiBits with ⟨hv0Eq, _⟩
              have havFinal : av = FourVec.ofNat ((hi <<< sh) + off) := by
                have h2 : v0a.is2Vec = true := by rw [hv0Eq]; exact fourVec_ofNat_is2Vec _
                have hto : v0a.upper.toNat = hi <<< sh := by rw [hv0Eq]; rfl
                have hlt16 : v0a.upper.toNat + off < 16384 := by omega
                rw [havEq h2 hlt16, hto]
              have hoffDi : off < s.di.size := hdiSz ▸ hoffBw
              have hdiWireLt : s.di.getD off 0 < net.numWires := by
                rw [array_getD_pos _ _ _ hoffDi]
                exact of_decide_eq_true (Array.all_eq_true.mp hdiBnd off hoffDi)
              have hdiLe : diW.getD off .x ≤ vv.bit 0 := by
                have h1 := symBit_matchesRes_le hvbOk hvbM
                rw [evalResWire_pre_eq hst.hPreTbl hdiWireLt] at h1
                have hgw : diW.getD off .x = preW.getD (s.di.getD off 0) .x := by
                  simp [diW, getWires, Array.getD, hoffDi]
                rw [hgw]; exact h1
              refine ⟨off, hoffBw, ?_, havFinal, hdiLe⟩
              dsimp only [stepCheck]
              simp only [hcondRaw, ↓reduceIte]
            · cases hsc)
        wrs.toList h1.2 (by rw [← hFoldEq]; exact hFoldOk.1)
      by_cases hIn : hi <<< sh ≤ k ∧ k < (hi <<< sh) + bw
      · simp only [hIn, and_self, ↓reduceIte]
        have hoff : k - (hi <<< sh) < bw := by omega
        have htb : foldRes.2.testBit (k - (hi <<< sh)) = true := by
          rw [hFoldOk.2, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
          exact decide_eq_true hoff
        rw [hFoldEq] at htb
        have hle := hChain.2 (k - (hi <<< sh)) hoff htb
        have hadd : (hi <<< sh) + (k - (hi <<< sh)) = k := by omega
        rw [hadd] at hle; exact hle
      · simp only [hIn, ↓reduceIte]
        exact hChain.1 k hk16 (by omega)
    simp only [Bool.or_eq_true, beq_iff_eq] at hbwOr
    rcases hbwOr with (hbw1 | hbw16) | hbw32
    · -- bitWidth = 1
      have hsh0 : sh = 0 := by dsimp only [sh]; simp [hbw1]
      rw [hbw1]
      cases hadaOpt : Bit4.bitsToOptionNat adaW with
      | none => simp [Bit4.allX, Array.getD, hk16]; exact Bit4.x_le _
      | some adVal =>
        rcases bitsToOptionNat_spec hadaOpt with ⟨hadLt, _, _⟩
        rw [hadaWSz] at hadLt
        have hex0 : adaW.extract 0 14 = adaW := by
          apply Array.ext
          · simp [Array.size_extract, hadaWSz]
          · intro j hj1 hj2; simp [Array.getElem_extract]
        have hOpt0 : Bit4.bitsToOptionNat (adaW.extract sh 14) = some adVal := by
          rw [hsh0, hex0]; exact hadaOpt
        have hMask : adVal &&& 0x3FFF = adVal := by
          have : (0x3FFF : Nat) = 2 ^ 14 - 1 := by decide
          rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hadLt]
        dsimp only []
        rw [hMask]
        have hltSz : adVal < (lowSt.sdpbs.getD sidx default).mem.size := by rw [hMemSz]; exact hadLt
        simp only [hltSz, ↓reduceIte]
        rw [set!_getD_bit4 _ _ _ _ .x hltSz]
        have hRes := hFromHi adVal hOpt0 (by omega) (by rw [hbw1, hsh0])
        rw [hsh0, hbw1] at hRes; simp only [Nat.shiftLeft_zero] at hRes
        by_cases heq : k = adVal
        · subst heq; simp only [↓reduceIte, Nat.le_refl, Nat.lt_succ_self, and_self, Nat.sub_self] at hRes ⊢; exact hRes
        · have hnot : ¬ (adVal ≤ k ∧ k < adVal + 1) := by omega
          simp only [heq, hnot, ↓reduceIte] at hRes ⊢; exact hRes
    · -- bitWidth = 16
      have hsh4 : sh = 4 := by dsimp only [sh]; simp [hbw16]
      have hbe2 : beCnt = 2 := by dsimp only [beCnt]; simp [hbw16]
      rw [hbw16]
      cases hOpt4 : Bit4.bitsToOptionNat ((getWires preW s.ada).extract 4 14) with
      | none => simp [Bit4.allX, Array.getD, hk16]; exact Bit4.x_le _
      | some hi =>
        rcases bitsToOptionNat_spec hOpt4 with ⟨hHiLt, _, _⟩
        have hexSz : ((getWires preW s.ada).extract 4 14).size = 10 := by
          change (adaW.extract 4 14).size = 10; simp [Array.size_extract, hadaWSz]
        rw [hexSz] at hHiLt
        have h210 : 2 ^ 10 = 1024 := by decide
        have hbBound : (hi <<< 4) + 16 ≤ 16384 := by rw [Nat.shiftLeft_eq]; omega
        dsimp only []
        change (sdpbByteStep (sdpbByteStep (lowSt.sdpbs.getD sidx default).mem (hi <<< 4) diW (adaW.getD 0 .x) 0)
          (hi <<< 4) diW (adaW.getD 1 .x) 1).getD k .x ≤ v1.bit k
        rw [hBeVal 0 (by omega), hBeVal 1 (by omega)]
        rw [sdpbByteStep_one_getD _ _ _ 1 k (by rw [sdpbByteStep_size, hMemSz]; omega),
            sdpbByteStep_one_getD _ _ _ 0 k (by rw [hMemSz]; omega)]
        have hRes := hFromHi hi (hsh4 ▸ hOpt4) (by omega) (by rw [hbw16, hsh4])
        rw [hsh4, hbw16] at hRes
        by_cases h1 : (hi <<< 4) + 1 * 8 ≤ k ∧ k < (hi <<< 4) + 1 * 8 + 8
        · have hw : hi <<< 4 ≤ k ∧ k < (hi <<< 4) + 16 := by omega
          simp only [h1, hw, and_self, ↓reduceIte] at hRes ⊢; exact hRes
        · simp only [h1, ↓reduceIte]
          by_cases h0 : (hi <<< 4) + 0 * 8 ≤ k ∧ k < (hi <<< 4) + 0 * 8 + 8
          · have hw : hi <<< 4 ≤ k ∧ k < (hi <<< 4) + 16 := by omega
            simp only [h0, hw, and_self, ↓reduceIte] at hRes ⊢; exact hRes
          · have hnot : ¬ (hi <<< 4 ≤ k ∧ k < (hi <<< 4) + 16) := by omega
            simp only [h0, hnot, ↓reduceIte] at hRes ⊢; exact hRes
    · -- bitWidth = 32
      have hsh5 : sh = 5 := by dsimp only [sh]; simp [hbw32]
      have hbe4 : beCnt = 4 := by dsimp only [beCnt]; simp [hbw32]
      rw [hbw32]
      cases hOpt5 : Bit4.bitsToOptionNat ((getWires preW s.ada).extract 5 14) with
      | none => simp [Bit4.allX, Array.getD, hk16]; exact Bit4.x_le _
      | some hi =>
        rcases bitsToOptionNat_spec hOpt5 with ⟨hHiLt, _, _⟩
        have hexSz : ((getWires preW s.ada).extract 5 14).size = 9 := by
          change (adaW.extract 5 14).size = 9; simp [Array.size_extract, hadaWSz]
        rw [hexSz] at hHiLt
        have h209 : 2 ^ 9 = 512 := by decide
        have hbBound : (hi <<< 5) + 32 ≤ 16384 := by rw [Nat.shiftLeft_eq]; omega
        dsimp only []
        change (sdpbByteStep (sdpbByteStep (sdpbByteStep (sdpbByteStep
          (lowSt.sdpbs.getD sidx default).mem (hi <<< 5) diW (adaW.getD 0 .x) 0)
          (hi <<< 5) diW (adaW.getD 1 .x) 1)
          (hi <<< 5) diW (adaW.getD 2 .x) 2)
          (hi <<< 5) diW (adaW.getD 3 .x) 3).getD k .x ≤ v1.bit k
        rw [hBeVal 0 (by omega), hBeVal 1 (by omega), hBeVal 2 (by omega), hBeVal 3 (by omega)]
        rw [sdpbByteStep_one_getD _ _ _ 3 k (by rw [sdpbByteStep_size, sdpbByteStep_size, sdpbByteStep_size, hMemSz]; omega),
            sdpbByteStep_one_getD _ _ _ 2 k (by rw [sdpbByteStep_size, sdpbByteStep_size, hMemSz]; omega),
            sdpbByteStep_one_getD _ _ _ 1 k (by rw [sdpbByteStep_size, hMemSz]; omega),
            sdpbByteStep_one_getD _ _ _ 0 k (by rw [hMemSz]; omega)]
        have hRes := hFromHi hi (hsh5 ▸ hOpt5) (by omega) (by rw [hbw32, hsh5])
        rw [hsh5, hbw32] at hRes
        by_cases h3 : (hi <<< 5) + 3 * 8 ≤ k ∧ k < (hi <<< 5) + 3 * 8 + 8
        · have hw : hi <<< 5 ≤ k ∧ k < (hi <<< 5) + 32 := by omega
          simp only [h3, hw, and_self, ↓reduceIte] at hRes ⊢; exact hRes
        · simp only [h3, ↓reduceIte]
          by_cases h2b : (hi <<< 5) + 2 * 8 ≤ k ∧ k < (hi <<< 5) + 2 * 8 + 8
          · have hw : hi <<< 5 ≤ k ∧ k < (hi <<< 5) + 32 := by omega
            simp only [h2b, hw, and_self, ↓reduceIte] at hRes ⊢; exact hRes
          · simp only [h2b, ↓reduceIte]
            by_cases h1b : (hi <<< 5) + 1 * 8 ≤ k ∧ k < (hi <<< 5) + 1 * 8 + 8
            · have hw : hi <<< 5 ≤ k ∧ k < (hi <<< 5) + 32 := by omega
              simp only [h1b, hw, and_self, ↓reduceIte] at hRes ⊢; exact hRes
            · simp only [h1b, ↓reduceIte]
              by_cases h0b : (hi <<< 5) + 0 * 8 ≤ k ∧ k < (hi <<< 5) + 0 * 8 + 8
              · have hw : hi <<< 5 ≤ k ∧ k < (hi <<< 5) + 32 := by omega
                simp only [h0b, hw, and_self, ↓reduceIte] at hRes ⊢; exact hRes
              · have hnot : ¬ (hi <<< 5 ≤ k ∧ k < (hi <<< 5) + 32) := by omega
                simp only [h0b, hnot, ↓reduceIte] at hRes ⊢; exact hRes

theorem qstar_sdpx9bWr_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hwf : checkNetlistSvexWfNet net roms = true)
    (hlowSh : StateShape net lowSt)
    (hHighSt : highSt = stepSeqEdge net roms lowSt preW false)
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    {cond : SymBit} {v0 v1 v2 : FourVec}
    (hCondOk : SymBitOk (stepWireValNet net lowSt preW highSt postW) cond (v0.bit 0))
    (hv0Hi : ∀ j, 1 ≤ j → v0.bit j = .zero)
    {wrs : Array (SymAddr × SymBit)}
    (h1 : SymValOkNet net roms st lowSt preW highSt postW (.sdpx9bWr wrs) v1)
    (h2 : SymValOkNet net roms st lowSt preW highSt postW (.sdpx9bMem false) v2)
    (hsLt : 0 < net.sdpx9bs.size) :
    let s := net.sdpx9bs.getD 0 default
    cond.matchesRes (st.preTbl.resolve s.cea) 0 = true →
    let foldRes := wrs.foldl (init := (true, (0 : Nat))) fun (ok, mask) (addr, vb) =>
      if !ok then (false, mask)
      else match addr with
      | .m9 abits off =>
        let hiOk := (List.range 11).all fun k =>
          (abits.getD k SymBit.ofX).matchesRes (st.preTbl.resolve (s.ada.getD (k + 3) 0)) 0
        if abits.size >= 11 && highBitsZeroFrom abits 11 && hiOk && off < 9 &&
           vb.matchesRes (st.preTbl.resolve (s.di.getD off 0)) 0 then
          (true, mask ||| (1 <<< off))
        else (false, mask)
      | _ => (false, mask)
    (foldRes.1 && foldRes.2 == (1 <<< 9) - 1) = true →
    SymValOkNet net roms st lowSt preW highSt postW (.sdpx9bMem true) (FourVec.qstar v0 v1 v2) := by
  let W := stepWireValNet net lowSt preW highSt postW
  intro s hCea foldRes hFoldOk
  simp only [Bool.and_eq_true, beq_iff_eq] at hFoldOk
  have hSdpxWf := (netlist_sdpx9b_wf hwf).2 0 hsLt
  dsimp only [] at hSdpxWf
  rcases hSdpxWf with ⟨hadaSz, _, hdiSz, _, hceaLt, _, _, hadaBnd, _, hdiBnd, _⟩
  have hsGet : net.sdpx9bs[0] = s := by dsimp only [s]; simp [Array.getD, hsLt]
  have hsLowLt : 0 < lowSt.sdpx9bs.size := hlowSh.2.2.2.2.2.2.2.1.symm ▸ hsLt
  have hMemSz : (lowSt.sdpx9bs.getD 0 default).mem.size = 18432 := by
    rw [array_getD_pos _ _ _ hsLowLt]; exact (hlowSh.2.2.2.2.2.2.2.2.1 0 hsLowLt).1
  have hHighMem : (highSt.sdpx9bs.getD 0 default).mem =
      (sdpx9bNext (lowSt.sdpx9bs.getD 0 default)
        (preW.getD s.cea .x) (preW.getD s.ceb .x) (preW.getD s.rst .x)
        (getWires preW s.ada) (getWires preW s.adb) (getWires preW s.di)).mem := by
    rw [hHighSt]; unfold stepSeqEdge; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [array_getD_pos (Array.ofFn _) 0 _ (by simp [hsLt]), Array.getElem_ofFn]
    have hsi : net.sdpx9bs[(⟨0, hsLt⟩ : Fin net.sdpx9bs.size)]! = s := (getElem!_pos net.sdpx9bs 0 hsLt).trans hsGet
    dsimp only []; rw [hsi]
    have hEqD : lowSt.sdpx9bs.getD 0 sdpx9bAllX = lowSt.sdpx9bs.getD 0 default := by
      simp [Array.getD, hsLowLt]
    rw [hEqD]
  have hCeaLe : preW.getD s.cea .x ≤ v0.bit 0 := by
    rw [← evalResWire_pre_eq hst.hPreTbl hceaLt]
    exact symBit_matchesRes_le hCondOk hCea
  refine ⟨hsLt, fun k hk18 => ?_⟩
  simp only [↓reduceIte]
  rw [hHighMem]; unfold sdpx9bNext; dsimp only []
  cases hceaVal : preW.getD s.cea .x with
  | zero =>
    rw [hceaVal] at hCeaLe
    rw [qstar_cond_zero hCeaLe hv0Hi]
    exact h2.2 k hk18
  | x | z =>
    simp [Bit4.allX, Array.getD, hk18]; exact Bit4.x_le _
  | one =>
    rw [hceaVal] at hCeaLe
    rw [qstar_cond_one hCeaLe hv0Hi]
    let adaW := getWires preW s.ada
    let diW := getWires preW s.di
    have hadaWSz : adaW.size = 14 := by dsimp only [adaW, getWires]; rw [Array.size_map]; exact hadaSz
    cases hOpt : Bit4.bitsToOptionNat (adaW.extract 3 14) with
    | none => simp [Bit4.allX, Array.getD, hk18]; exact Bit4.x_le _
    | some wordIdx =>
      rcases bitsToOptionNat_spec hOpt with ⟨hwLt, hwBits, _⟩
      have hexSz : (adaW.extract 3 14).size = 11 := by simp [Array.size_extract, hadaWSz]
      rw [hexSz] at hwLt
      have h211 : 2 ^ 11 = 2048 := by decide
      have hBaseBound : wordIdx * 9 + 9 ≤ 18432 := by omega
      let stepCheck : SymAddr × SymBit → Bool × Nat := fun (addr, vb) =>
        match addr with
        | .m9 abits off =>
          let hiOk := (List.range 11).all fun j =>
            (abits.getD j SymBit.ofX).matchesRes (st.preTbl.resolve (s.ada.getD (j + 3) 0)) 0
          if abits.size >= 11 && highBitsZeroFrom abits 11 && hiOk && off < 9 &&
             vb.matchesRes (st.preTbl.resolve (s.di.getD off 0)) 0 then (true, off)
          else (false, 0)
        | _ => (false, 0)
      have hFoldEq : foldRes = wrs.toList.foldl (fun (ok, mask) p =>
          if !ok then (false, mask)
          else let r := stepCheck p; if r.1 then (true, mask ||| (1 <<< r.2)) else (false, mask)) (true, 0) := by
        dsimp only [foldRes]; rw [← Array.foldl_toList]
        apply congrArg (fun fn => wrs.toList.foldl fn (true, 0))
        funext p1 p2
        rcases p1 with ⟨ok, mask⟩
        rcases p2 with ⟨addr, vb⟩
        cases ok
        · rfl
        · cases addr with
          | sh _ _ => rfl
          | m9 abits off =>
            dsimp only [stepCheck]
            by_cases hc : (decide (abits.size ≥ 11) && highBitsZeroFrom abits 11 &&
              ((List.range 11).all fun k => (abits.getD k SymBit.ofX).matchesRes (st.preTbl.resolve (s.ada.getD (k + 3) 0)) 0) &&
              decide (off < 9) && vb.matchesRes (st.preTbl.resolve (s.di.getD off 0)) 0) = true <;>
              simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hChain := symWriteChain_full_word_sound hBaseBound stepCheck
        (diVal := fun off => diW.getD off .x)
        (fun ad vb av vv hsc hadOk hvbOk => by
          cases ad with
          | sh _ _ => cases hsc
          | m9 abits off =>
            dsimp only [stepCheck] at hsc
            split at hsc
            · rename_i hcond
              have hcondRaw := hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              rcases hcond with ⟨⟨⟨⟨habSz, hhz⟩, hhiOk⟩, hoff9⟩, hvbM⟩
              rcases hadOk with ⟨v0a, hm, havEq⟩
              have hbits : ∀ j < 11, Bit4.ofBool (wordIdx.testBit j) ≤ v0a.bit j := fun j hj => by
                have hm1 := List.all_eq_true.mp hhiOk j (List.mem_range.mpr hj)
                have hja : j + 3 < s.ada.size := by dsimp only [s]; omega
                have hjLt : s.ada.getD (j + 3) 0 < net.numWires := by
                  rw [array_getD_pos _ _ _ hja]
                  exact of_decide_eq_true (Array.all_eq_true.mp hadaBnd (j + 3) hja)
                have hjAb : j < abits.size := by omega
                rw [array_getD_pos _ _ _ hjAb] at hm1
                have hle := symBit_matchesRes_le (hm.1 j hjAb) hm1
                rw [evalResWire_pre_eq hst.hPreTbl hjLt] at hle
                have hexBit := hwBits j (hexSz ▸ hj)
                rw [Array.getElem_extract] at hexBit
                have hexBit' : preW.getD (s.ada.getD (j + 3) 0) .x = Bit4.ofBool (wordIdx.testBit j) := by
                  have h1 : adaW[3 + j]'(by omega) = preW.getD (s.ada.getD (j + 3) 0) .x := by
                    simp only [adaW, getWires, Array.getElem_map, Nat.add_comm 3 j]
                    rw [array_getD_pos _ _ _ hja]
                  rw [← h1]; exact hexBit
                rw [hexBit'] at hle
                exact hle
              have hv0Eq := addrVecMatch_m9_decode hwLt hm habSz hhz hbits
              have havFinal : av = FourVec.ofNat (wordIdx * 9 + off) := by
                have h2 : v0a.is2Vec = true := by rw [hv0Eq]; exact fourVec_ofNat_is2Vec _
                have hto : v0a.upper.toNat = wordIdx := by rw [hv0Eq]; rfl
                have hlt32 : v0a.upper.toNat * 9 + off < 32768 := by omega
                rw [havEq h2 hlt32, hto]
              have hoffDi : off < s.di.size := hdiSz ▸ hoff9
              have hdiWireLt : s.di.getD off 0 < net.numWires := by
                rw [array_getD_pos _ _ _ hoffDi]
                exact of_decide_eq_true (Array.all_eq_true.mp hdiBnd off hoffDi)
              have hdiLe : diW.getD off .x ≤ vv.bit 0 := by
                have h1 := symBit_matchesRes_le hvbOk hvbM
                rw [evalResWire_pre_eq hst.hPreTbl hdiWireLt] at h1
                have hgw : diW.getD off .x = preW.getD (s.di.getD off 0) .x := by
                  simp [diW, getWires, Array.getD, hoffDi]
                rw [hgw]; exact h1
              refine ⟨off, hoff9, ?_, havFinal, hdiLe⟩
              dsimp only [stepCheck]
              simp only [hcondRaw, ↓reduceIte]
            · cases hsc)
        wrs.toList h1.2 (by rw [← hFoldEq]; exact hFoldOk.1)
      dsimp only [sdpbWriteRange]
      rw [sdpbWriteRangeAux_getD diW (wordIdx * 9) 0 9 _ 0 k (by rw [hMemSz]; exact hBaseBound)]
      simp only [Nat.add_zero, Nat.zero_add]
      by_cases hIn : wordIdx * 9 ≤ k ∧ k < wordIdx * 9 + 9
      · simp only [hIn, and_self, ↓reduceIte]
        have hoff : k - wordIdx * 9 < 9 := by omega
        have htb : foldRes.2.testBit (k - wordIdx * 9) = true := by
          rw [hFoldOk.2, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
          exact decide_eq_true hoff
        rw [hFoldEq] at htb
        have hle := hChain.2 (k - wordIdx * 9) hoff htb
        have hadd : wordIdx * 9 + (k - wordIdx * 9) = k := by omega
        rw [hadd] at hle; exact hle
      · simp only [hIn, ↓reduceIte]
        exact hChain.1 k hk18 (by omega)

theorem qstar_promRdOk_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hwf : checkNetlistSvexWfNet net roms = true)
    (hlowSh : StateShape net lowSt)
    {currRst rx : Bool}
    (hPreW : preW = evalCombAll net lowSt (seedAll net lowSt (svcInputs currRst rx)))
    (hHighSt : highSt = stepSeqEdge net roms lowSt preW false)
    (hPostW : postW = evalCombAll net highSt (seedAll net highSt (svcInputs currRst rx)))
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    {cond : SymBit} {a2 : SymVal} {v0 v1 v2 : FourVec}
    (hCondOk : SymBitOk (stepWireValNet net lowSt preW highSt postW) cond (v0.bit 0))
    (hv0Hi : ∀ j, 1 ≤ j → v0.bit j = .zero)
    {pidx : Nat}
    (h1 : SymValOkNet net roms st lowSt preW highSt postW (.promRdOk pidx) v1)
    (h2 : SymValOkNet net roms st lowSt preW highSt postW a2 v2)
    (hpLt : pidx < net.proms.size) :
    let pr := net.proms.getD pidx default
    st.preTbl.resolve pr.rst == .const .zero →
    cond.matchesRes (st.preTbl.resolve pr.ce) 0 = true →
    ((List.range pr.bitWidth).all fun k => (symGetBit st a2 k).matchesRes (st.preTbl.resolve (pr.dout.getD k 0)) 0) = true →
    SymValOkNet net roms st lowSt preW highSt postW
      (.bits (pr.dout.map fun w => SymBit.ofRes (st.postTbl.resolve w) POST_OFF) .x)
      (FourVec.qstar v0 v1 v2) := by
  let W := stepWireValNet net lowSt preW highSt postW
  intro pr hRst0 hCe hDoutPrev
  rcases netlist_cone_wf net roms hwf with ⟨hssa, hdisj, _, hdspWf, hnw, hnwLe⟩
  have hPromWf := netlist_prom_wf hwf pidx hpLt
  dsimp only [] at hPromWf
  rcases hPromWf with ⟨_, _, hdoutSz, _, hceLt, _, _, hdoutBnd, _⟩
  have hpGet : net.proms[pidx] = pr := by dsimp only [pr]; simp [Array.getD, hpLt]
  have hhighSh : StateShape net highSt := hHighSt ▸ stepSeqEdge_shape net hdspWf roms hlowSh preW
  have hPreSeed := (evalCombAll_seedAll_wires_generic net hssa hdisj hnw lowSt hlowSh currRst rx).2.2.2.2.1 pidx hpLt
  have hPostSeed := (evalCombAll_seedAll_wires_generic net hssa hdisj hnw highSt hhighSh currRst rx).2.2.2.2.1 pidx hpLt
  rw [← hPreW] at hPreSeed; rw [← hPostW] at hPostSeed
  have hrstZero : preW.getD pr.rst .x = .zero := by
    have hres := spaceTable_resolve_eq hst.hPreTbl pr.rst
    rw [beq_iff_eq.mp hRst0] at hres; exact hres.symm
  have hCeLe : preW.getD pr.ce .x ≤ v0.bit 0 := by
    rw [← evalResWire_pre_eq hst.hPreTbl hceLt]
    exact symBit_matchesRes_le hCondOk hCe
  refine ⟨fun k hk => ?_, fun _ _ => Bit4.x_le _⟩
  simp only [Array.size_map] at hk
  have hkBw : k < pr.bitWidth := hdoutSz ▸ hk
  rw [Array.getElem_map]
  have hwLt : pr.dout[k] < net.numWires :=
    of_decide_eq_true (Array.all_eq_true.mp hdoutBnd k hk)
  apply (symBitOk_ofRes W (st.postTbl.resolve pr.dout[k]) POST_OFF).mono
  rw [evalResWire_post_eq hnwLe hst.hPostTbl hwLt]
  have hkNet : k < net.proms[pidx].dout.size := by rw [hpGet]; exact hk
  have hkBwNet : k < net.proms[pidx].bitWidth := by rw [hpGet]; exact hkBw
  rw [show pr.dout[k] = net.proms[pidx].dout[k] from by simp [hpGet], hPostSeed k hkNet hkBwNet]
  rw [hHighSt]; unfold stepSeqEdge; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [array_getD_pos (Array.ofFn _) pidx _ (by simp [hpLt]), Array.getElem_ofFn]
  have hpi : net.proms[(⟨pidx, hpLt⟩ : Fin net.proms.size)]! = pr := (getElem!_pos net.proms pidx hpLt).trans hpGet
  dsimp only []; rw [hpi]; unfold promNext; rw [hrstZero]
  cases hceVal : preW.getD pr.ce .x with
  | zero =>
    rw [hceVal] at hCeLe
    rw [qstar_cond_zero hCeLe hv0Hi]
    dsimp only []
    have hPreEq := hPreSeed k hkNet hkBwNet
    have hdoutK : net.proms[pidx].dout[k] = pr.dout[k] := by simp [hpGet]
    have hbwEq : net.proms[pidx].bitWidth = pr.bitWidth := congrArg PromCell.bitWidth hpGet
    rw [hdoutK, hbwEq] at hPreEq; rw [← hPreEq]
    have hm := List.all_eq_true.mp hDoutPrev k (List.mem_range.mpr hkBw)
    have hgetK : pr.dout.getD k 0 = pr.dout[k] := by simp [Array.getD, hk]
    rw [hgetK] at hm
    have hle := symBit_matchesRes_le (symGetBit_sound h2 k) hm
    rw [evalResWire_pre_eq hst.hPreTbl hwLt] at hle; exact hle
  | one =>
    rw [hceVal] at hCeLe
    rw [qstar_cond_one hCeLe hv0Hi]
    exact h1.2 k hkBw
  | x | z =>
    simp [Bit4.allX, Array.getD, hkBw]; exact Bit4.x_le _

theorem qstar_sdpbRdOk_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hwf : checkNetlistSvexWfNet net roms = true)
    (hlowSh : StateShape net lowSt)
    {currRst rx : Bool}
    (hPreW : preW = evalCombAll net lowSt (seedAll net lowSt (svcInputs currRst rx)))
    (hHighSt : highSt = stepSeqEdge net roms lowSt preW false)
    (hPostW : postW = evalCombAll net highSt (seedAll net highSt (svcInputs currRst rx)))
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    {cond : SymBit} {a2 : SymVal} {v0 v1 v2 : FourVec}
    (hCondOk : SymBitOk (stepWireValNet net lowSt preW highSt postW) cond (v0.bit 0))
    (hv0Hi : ∀ j, 1 ≤ j → v0.bit j = .zero)
    {sidx : Nat}
    (h1 : SymValOkNet net roms st lowSt preW highSt postW (.sdpbRdOk sidx) v1)
    (h2 : SymValOkNet net roms st lowSt preW highSt postW a2 v2)
    (hsLt : sidx < net.sdpbs.size) :
    let s := net.sdpbs.getD sidx default
    st.preTbl.resolve s.rst == .const .zero →
    cond.matchesRes (st.preTbl.resolve s.ceb) 0 = true →
    ((List.range s.bitWidth).all fun k => (symGetBit st a2 k).matchesRes (st.preTbl.resolve (s.dout.getD k 0)) 0) = true →
    SymValOkNet net roms st lowSt preW highSt postW
      (.bits (s.dout.map fun w => SymBit.ofRes (st.postTbl.resolve w) POST_OFF) .x)
      (FourVec.qstar v0 v1 v2) := by
  let W := stepWireValNet net lowSt preW highSt postW
  intro s hRst0 hCeb hDoutPrev
  rcases netlist_cone_wf net roms hwf with ⟨hssa, hdisj, _, hdspWf, hnw, hnwLe⟩
  have hSdpbWf := netlist_sdpb_wf hwf sidx hsLt
  dsimp only [] at hSdpbWf
  rcases hSdpbWf with ⟨_, _, _, _, hdoutSz, _, hcebLt, _, _, _, _, hdoutBnd⟩
  have hsGet : net.sdpbs[sidx] = s := by dsimp only [s]; simp [Array.getD, hsLt]
  have hsLowLt : sidx < lowSt.sdpbs.size := hlowSh.2.2.2.2.2.1.symm ▸ hsLt
  have hhighSh : StateShape net highSt := hHighSt ▸ stepSeqEdge_shape net hdspWf roms hlowSh preW
  have hPreSeed := (evalCombAll_seedAll_wires_generic net hssa hdisj hnw lowSt hlowSh currRst rx).2.2.2.2.2.1 sidx hsLt
  have hPostSeed := (evalCombAll_seedAll_wires_generic net hssa hdisj hnw highSt hhighSh currRst rx).2.2.2.2.2.1 sidx hsLt
  rw [← hPreW] at hPreSeed; rw [← hPostW] at hPostSeed
  have hrstZero : preW.getD s.rst .x = .zero := by
    have hres := spaceTable_resolve_eq hst.hPreTbl s.rst
    rw [beq_iff_eq.mp hRst0] at hres; exact hres.symm
  have hCebLe : preW.getD s.ceb .x ≤ v0.bit 0 := by
    rw [← evalResWire_pre_eq hst.hPreTbl hcebLt]
    exact symBit_matchesRes_le hCondOk hCeb
  refine ⟨fun k hk => ?_, fun _ _ => Bit4.x_le _⟩
  simp only [Array.size_map] at hk
  have hkBw : k < s.bitWidth := hdoutSz ▸ hk
  rw [Array.getElem_map]
  have hwLt : s.dout[k] < net.numWires :=
    of_decide_eq_true (Array.all_eq_true.mp hdoutBnd k hk)
  apply (symBitOk_ofRes W (st.postTbl.resolve s.dout[k]) POST_OFF).mono
  rw [evalResWire_post_eq hnwLe hst.hPostTbl hwLt]
  have hkNet : k < net.sdpbs[sidx].dout.size := by rw [hsGet]; exact hk
  have hkBwNet : k < net.sdpbs[sidx].bitWidth := by rw [hsGet]; exact hkBw
  rw [show s.dout[k] = net.sdpbs[sidx].dout[k] from by simp [hsGet], hPostSeed k hkNet hkBwNet]
  rw [hHighSt]; unfold stepSeqEdge; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [array_getD_pos (Array.ofFn _) sidx _ (by simp [hsLt]), Array.getElem_ofFn]
  have hsi : net.sdpbs[(⟨sidx, hsLt⟩ : Fin net.sdpbs.size)]! = s := (getElem!_pos net.sdpbs sidx hsLt).trans hsGet
  dsimp only []; rw [hsi]; unfold sdpbNext; dsimp only []; rw [hrstZero]
  cases hcebVal : preW.getD s.ceb .x with
  | zero =>
    rw [hcebVal] at hCebLe
    rw [qstar_cond_zero hCebLe hv0Hi]
    dsimp only []
    have hPreEq := hPreSeed k hkNet hkBwNet
    have hdoutK : net.sdpbs[sidx].dout[k] = s.dout[k] := by simp [hsGet]
    have hbwEq : net.sdpbs[sidx].bitWidth = s.bitWidth := congrArg SdpbCell.bitWidth hsGet
    rw [hdoutK, hbwEq] at hPreEq; rw [← hPreEq]
    have hm := List.all_eq_true.mp hDoutPrev k (List.mem_range.mpr hkBw)
    have hgetK : s.dout.getD k 0 = s.dout[k] := by simp [Array.getD, hk]
    rw [hgetK] at hm
    have hle := symBit_matchesRes_le (symGetBit_sound h2 k) hm
    rw [evalResWire_pre_eq hst.hPreTbl hwLt] at hle; exact hle
  | one =>
    rw [hcebVal] at hCebLe
    rw [qstar_cond_one hCebLe hv0Hi]
    have hEqD : lowSt.sdpbs.getD sidx (sdpbAllX s.bitWidth) = lowSt.sdpbs.getD sidx default := by
      simp [Array.getD, hsLowLt]
    rw [hEqD]
    exact h1.2 k hkBw
  | x | z =>
    simp [Bit4.allX, Array.getD, hkBw]; exact Bit4.x_le _

theorem qstar_sdpx9bRdOk_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hwf : checkNetlistSvexWfNet net roms = true)
    (hlowSh : StateShape net lowSt)
    {currRst rx : Bool}
    (hPreW : preW = evalCombAll net lowSt (seedAll net lowSt (svcInputs currRst rx)))
    (hHighSt : highSt = stepSeqEdge net roms lowSt preW false)
    (hPostW : postW = evalCombAll net highSt (seedAll net highSt (svcInputs currRst rx)))
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    {cond : SymBit} {a2 : SymVal} {v0 v1 v2 : FourVec}
    (hCondOk : SymBitOk (stepWireValNet net lowSt preW highSt postW) cond (v0.bit 0))
    (hv0Hi : ∀ j, 1 ≤ j → v0.bit j = .zero)
    (h1 : SymValOkNet net roms st lowSt preW highSt postW .sdpx9bRdOk v1)
    (h2 : SymValOkNet net roms st lowSt preW highSt postW a2 v2)
    (hsLt : 0 < net.sdpx9bs.size) :
    let s := net.sdpx9bs.getD 0 default
    st.preTbl.resolve s.rst == .const .zero →
    cond.matchesRes (st.preTbl.resolve s.ceb) 0 = true →
    ((List.range 9).all fun k => (symGetBit st a2 k).matchesRes (st.preTbl.resolve (s.dout.getD k 0)) 0) = true →
    SymValOkNet net roms st lowSt preW highSt postW
      (.bits (s.dout.map fun w => SymBit.ofRes (st.postTbl.resolve w) POST_OFF) .x)
      (FourVec.qstar v0 v1 v2) := by
  let W := stepWireValNet net lowSt preW highSt postW
  intro s hRst0 hCeb hDoutPrev
  rcases netlist_cone_wf net roms hwf with ⟨hssa, hdisj, _, hdspWf, hnw, hnwLe⟩
  have hSdpxWf := (netlist_sdpx9b_wf hwf).2 0 hsLt
  dsimp only [] at hSdpxWf
  rcases hSdpxWf with ⟨_, _, _, hdoutSz, _, hcebLt, _, _, _, _, hdoutBnd⟩
  have hsGet : net.sdpx9bs[0] = s := by dsimp only [s]; simp [Array.getD, hsLt]
  have hsLowLt : 0 < lowSt.sdpx9bs.size := hlowSh.2.2.2.2.2.2.2.1.symm ▸ hsLt
  have hhighSh : StateShape net highSt := hHighSt ▸ stepSeqEdge_shape net hdspWf roms hlowSh preW
  have hPreSeed := (evalCombAll_seedAll_wires_generic net hssa hdisj hnw lowSt hlowSh currRst rx).2.2.2.2.2.2 0 hsLt
  have hPostSeed := (evalCombAll_seedAll_wires_generic net hssa hdisj hnw highSt hhighSh currRst rx).2.2.2.2.2.2 0 hsLt
  rw [← hPreW] at hPreSeed; rw [← hPostW] at hPostSeed
  have hrstZero : preW.getD s.rst .x = .zero := by
    have hres := spaceTable_resolve_eq hst.hPreTbl s.rst
    rw [beq_iff_eq.mp hRst0] at hres; exact hres.symm
  have hCebLe : preW.getD s.ceb .x ≤ v0.bit 0 := by
    rw [← evalResWire_pre_eq hst.hPreTbl hcebLt]
    exact symBit_matchesRes_le hCondOk hCeb
  refine ⟨fun k hk => ?_, fun _ _ => Bit4.x_le _⟩
  simp only [Array.size_map] at hk
  have hk9 : k < 9 := hdoutSz ▸ hk
  rw [Array.getElem_map]
  have hwLt : s.dout[k] < net.numWires :=
    of_decide_eq_true (Array.all_eq_true.mp hdoutBnd k hk)
  apply (symBitOk_ofRes W (st.postTbl.resolve s.dout[k]) POST_OFF).mono
  rw [evalResWire_post_eq hnwLe hst.hPostTbl hwLt]
  have hkNet : k < net.sdpx9bs[0].dout.size := by rw [hsGet]; exact hk
  rw [show s.dout[k] = net.sdpx9bs[0].dout[k] from by simp [hsGet], hPostSeed k hkNet hk9]
  rw [hHighSt]; unfold stepSeqEdge; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [array_getD_pos (Array.ofFn _) 0 _ (by simp [hsLt]), Array.getElem_ofFn]
  have hsi : net.sdpx9bs[(⟨0, hsLt⟩ : Fin net.sdpx9bs.size)]! = s := (getElem!_pos net.sdpx9bs 0 hsLt).trans hsGet
  dsimp only []; rw [hsi]; unfold sdpx9bNext; dsimp only []; rw [hrstZero]
  cases hcebVal : preW.getD s.ceb .x with
  | zero =>
    rw [hcebVal] at hCebLe
    rw [qstar_cond_zero hCebLe hv0Hi]
    dsimp only []
    have hPreEq := hPreSeed k hkNet hk9
    have hdoutK : net.sdpx9bs[0].dout[k] = s.dout[k] := by simp [hsGet]
    rw [hdoutK] at hPreEq; rw [← hPreEq]
    have hm := List.all_eq_true.mp hDoutPrev k (List.mem_range.mpr hk9)
    have hgetK : s.dout.getD k 0 = s.dout[k] := by simp [Array.getD, hk]
    rw [hgetK] at hm
    have hle := symBit_matchesRes_le (symGetBit_sound h2 k) hm
    rw [evalResWire_pre_eq hst.hPreTbl hwLt] at hle; exact hle
  | one =>
    rw [hcebVal] at hCebLe
    rw [qstar_cond_one hCebLe hv0Hi]
    have hEqD : lowSt.sdpx9bs.getD 0 sdpx9bAllX = lowSt.sdpx9bs.getD 0 default := by
      simp [Array.getD, hsLowLt]
    rw [hEqD]
    exact h1.2 k hk9
  | x | z =>
    simp [Bit4.allX, Array.getD, hk9]; exact Bit4.x_le _

/-! ## 4. Full Symbolic Operator Soundness (`evalSymCallNet_sound`) & DAG Soundness (`evalDagSymNet_sound`) -/

private theorem evalSymCall_concat_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    {wv : Int} (hwv : wv ≥ 0)
    {a1 a2 : SymVal} {v1 v2 : FourVec}
    (h1 : SymValOkNet net roms st lowSt preW highSt postW a1 v1)
    (h2 : SymValOkNet net roms st lowSt preW highSt postW a2 v2) :
    SymValOkNet net roms st lowSt preW highSt postW
      (evalSymConcat st wv.toNat a1 a2)
      (FourVec.concat (FourVec.ofInt wv) v1 v2) := by
  unfold evalSymConcat
  let w := wv.toNat
  change SymValOkNet net roms st lowSt preW highSt postW (if w == 0 then a2 else _) _
  by_cases hw0 : w == 0
  · simp only [hw0, ↓reduceIte]
    have hwEq0 : wv.toNat = 0 := beq_iff_eq.mp hw0
    have hcEq : FourVec.concat (FourVec.ofInt wv) v1 v2 = v2 := by
      apply FourVec.ext_bit; intro k
      rw [bit_concat_ofInt hwv, hwEq0]; simp
    rw [hcEq]; exact h2
  · simp only [hw0, Bool.false_eq_true, ↓reduceIte]
    have hLoA : ∀ k (hk : k < w), SymBitOk (stepWireValNet net lowSt preW highSt postW)
        (symGetBit st a1 k) ((FourVec.concat (FourVec.ofInt wv) v1 v2).bit k) := fun k hk => by
      rw [bit_concat_ofInt hwv]; simp only [show k < wv.toNat from hk, ↓reduceIte]
      exact symGetBit_sound h1 k
    have hBitlikeQ : ∀ (zv : FourVec),
        SymValOkNet net roms st lowSt preW highSt postW (.q zv) v2 →
        SymValOkNet net roms st lowSt preW highSt postW
          (let loA := Array.ofFn (n := w) fun k => symGetBit st a1 k.val
           if zv == FourVec.zero then .bits loA .zero
           else if zv == FourVec.allTrue then .bits loA .one
           else if zv == FourVec.x then .bits loA .x
           else .x)
          (FourVec.concat (FourVec.ofInt wv) v1 v2) := fun zv hz2 => by
      dsimp only []
      split
      · rename_i hz; have hEq := beq_iff_eq.mp hz; subst hEq
        refine ⟨fun k hk => by rw [Array.getElem_ofFn]; exact hLoA k (by simpa using hk), fun k hk => ?_⟩
        simp only [Array.size_ofFn] at hk
        rw [bit_concat_ofInt hwv]; simp only [show ¬ (k < wv.toNat) by omega, ↓reduceIte]
        rw [← FourVec.bit_zero (k - wv.toNat)]; exact hz2 _
      · split
        · rename_i ho; have hEq := beq_iff_eq.mp ho; subst hEq
          refine ⟨fun k hk => by rw [Array.getElem_ofFn]; exact hLoA k (by simpa using hk), fun k hk => ?_⟩
          simp only [Array.size_ofFn] at hk
          rw [bit_concat_ofInt hwv]; simp only [show ¬ (k < wv.toNat) by omega, ↓reduceIte]
          rw [← FourVec.bit_allTrue (k - wv.toNat)]; exact hz2 _
        · split
          · exact ⟨fun k hk => by rw [Array.getElem_ofFn]; exact hLoA k (by simpa using hk), fun _ _ => Bit4.x_le _⟩
          · trivial
    have hBitlikeBits : ∀ (loB : Array SymBit) (hiB : Bit4),
        SymValOkNet net roms st lowSt preW highSt postW (.bits loB hiB) v2 →
        SymValOkNet net roms st lowSt preW highSt postW
          (.bits ((Array.ofFn (n := w) fun k => symGetBit st a1 k.val) ++ loB) hiB)
          (FourVec.concat (FourVec.ofInt wv) v1 v2) := fun loB hiB hb2 => by
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · simp only [Array.size_append, Array.size_ofFn] at hk
        by_cases hkw : k < w
        · rw [Array.getElem_append_left (by simp [hkw]), Array.getElem_ofFn]
          exact hLoA k hkw
        · rw [Array.getElem_append_right (by simp; omega)]
          simp only [Array.size_ofFn]
          rw [bit_concat_ofInt hwv]; simp only [show ¬ (k < wv.toNat) by omega, ↓reduceIte]
          exact hb2.1 (k - w) (by omega)
      · simp only [Array.size_append, Array.size_ofFn] at hk
        rw [bit_concat_ofInt hwv]; simp only [show ¬ (k < wv.toNat) by omega, ↓reduceIte]
        exact hb2.2 (k - wv.toNat) (by omega)
    have hBitlikeSignx : ∀ (loB : Array SymBit) (sB : SymBit),
        SymValOkNet net roms st lowSt preW highSt postW (.signxBits loB sB) v2 →
        SymValOkNet net roms st lowSt preW highSt postW
          (.signxBits ((Array.ofFn (n := w) fun k => symGetBit st a1 k.val) ++ loB) sB)
          (FourVec.concat (FourVec.ofInt wv) v1 v2) := fun loB sB hs2 => by
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · simp only [Array.size_append, Array.size_ofFn] at hk
        by_cases hkw : k < w
        · rw [Array.getElem_append_left (by simp [hkw]), Array.getElem_ofFn]
          exact hLoA k hkw
        · rw [Array.getElem_append_right (by simp; omega)]
          simp only [Array.size_ofFn]
          rw [bit_concat_ofInt hwv]; simp only [show ¬ (k < wv.toNat) by omega, ↓reduceIte]
          exact hs2.1 (k - w) (by omega)
      · simp only [Array.size_append, Array.size_ofFn] at hk
        rw [bit_concat_ofInt hwv]; simp only [show ¬ (k < wv.toNat) by omega, ↓reduceIte]
        exact hs2.2 (k - wv.toNat) (by omega)
    have hBitlikeAlu : ∀ (d2 : Nat) (p2 : Bool) (hiB : Bit4),
        SymValOkNet net roms st lowSt preW highSt postW (.multAluOut d2 p2 hiB) v2 →
        SymValOkNet net roms st lowSt preW highSt postW
          (.bits ((Array.ofFn (n := w) fun k => symGetBit st a1 k.val) ++
                  (Array.ofFn (n := 48) fun k => symGetBit st (.multAluOut d2 p2 hiB) k.val)) hiB)
          (FourVec.concat (FourVec.ofInt wv) v1 v2) := fun d2 p2 hiB ha2 => by
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · simp only [Array.size_append, Array.size_ofFn] at hk
        by_cases hkw : k < w
        · rw [Array.getElem_append_left (by simp [hkw]), Array.getElem_ofFn]
          exact hLoA k hkw
        · rw [Array.getElem_append_right (by simp; omega)]
          simp only [Array.size_ofFn, Array.getElem_ofFn]
          rw [bit_concat_ofInt hwv]; simp only [show ¬ (k < wv.toNat) by omega, ↓reduceIte]
          exact symGetBit_sound ha2 (k - w)
      · simp only [Array.size_append, Array.size_ofFn] at hk
        rw [bit_concat_ofInt hwv]; simp only [show ¬ (k < wv.toNat) by omega, ↓reduceIte]
        exact ha2.2.1 (k - wv.toNat) (by omega)
    -- Dispatch all pattern pairs `(a1, a2)` explicitly by constructor name (zero `.match_N` duplication!):
    cases a1 with
    | x | promRdOk _ | sdpbRdOk _ | sdpx9bRdOk | multAluSignBit _ _ | multAluExt3 _ _ => trivial
    | q _ | bits _ _ | signxBits _ _ =>
      cases a2 with
      | q zv => exact hBitlikeQ zv h2
      | bits loB hiB => exact hBitlikeBits loB hiB h2
      | signxBits loB sB => exact hBitlikeSignx loB sB h2
      | multAluOut d2 p2 hiB => exact hBitlikeAlu d2 p2 hiB h2
      | _ => trivial
    | multAluSignX d1 p1 =>
      cases a2 with
      | multAluSignBit d2 p2 =>
        dsimp only []; split
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with ⟨⟨hw2, hd12⟩, hp12⟩; subst hd12; subst hp12
          refine ⟨fun k hk => ?_, fun k hk => ?_, h1.2⟩
          · rw [bit_concat_ofInt hwv]
            by_cases hk2 : k < 2
            · simp only [show k < wv.toNat by omega, ↓reduceIte]; exact h1.1 k
            · have hkEq2 : k = 2 := by omega
              subst hkEq2; simp only [show ¬ (2 < wv.toNat) by omega, ↓reduceIte]
              have hsub : 2 - wv.toNat = 0 := by omega
              rw [hsub]; exact h2.1
          · rw [bit_concat_ofInt hwv]; simp only [show ¬ (k < wv.toNat) by omega, ↓reduceIte]
            exact h2.2.1 (k - wv.toNat) (by omega)
        · trivial
      | _ => trivial
    | multAluRaw45 d1 p1 =>
      cases a2 with
      | multAluExt3 d2 p2 =>
        dsimp only []; split
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with ⟨⟨hw45, hd12⟩, hp12⟩; subst hd12; subst hp12
          rcases h1.2 with ⟨⟨hext45, hext46, hext47⟩, hDich⟩
          refine ⟨fun k hk => ?_, fun k hk => ?_, hDich⟩
          · rw [bit_concat_ofInt hwv]
            by_cases hk45 : k < 45
            · simp only [show k < wv.toNat by omega, ↓reduceIte]; exact h1.1 k hk45
            · simp only [show ¬ (k < wv.toNat) by omega, ↓reduceIte]
              have hkCases : k = 45 ∨ k = 46 ∨ k = 47 := by omega
              rcases hkCases with rfl | rfl | rfl
              · rw [hext45, show 45 - wv.toNat = 0 by omega]; exact h2.1 0 (by omega)
              · rw [hext46, show 46 - wv.toNat = 1 by omega]; exact h2.1 1 (by omega)
              · rw [hext47, show 47 - wv.toNat = 2 by omega]; exact h2.1 2 (by omega)
          · rw [bit_concat_ofInt hwv]; simp only [show ¬ (k < wv.toNat) by omega, ↓reduceIte]
            exact h2.2.1 (k - wv.toNat) (by omega)
        · trivial
      | _ => trivial
    | multAluOut d1 p1 hi =>
      cases a2 with
      | q zv =>
        dsimp only []
        split
        · rename_i hc; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          rcases hc with ⟨hzv, hw48 | ⟨hwGt, hhi⟩⟩
          · subst hzv
            refine ⟨fun k hk => ?_, fun k hk => ?_, h1.2.2⟩
            · rw [bit_concat_ofInt hwv]; simp only [show k < wv.toNat by omega, ↓reduceIte]; exact h1.1 k hk
            · rw [bit_concat_ofInt hwv]; simp only [show ¬ (k < wv.toNat) by omega, ↓reduceIte]
              rw [← FourVec.bit_zero (k - wv.toNat)]; exact h2 _
          · subst hzv; subst hhi
            refine ⟨fun k hk => ?_, fun k hk => ?_, h1.2.2⟩
            · rw [bit_concat_ofInt hwv]; simp only [show k < wv.toNat by omega, ↓reduceIte]; exact h1.1 k hk
            · rw [bit_concat_ofInt hwv]
              by_cases hkw : k < wv.toNat
              · simp only [hkw, ↓reduceIte]; exact h1.2.1 k hk
              · simp only [hkw, ↓reduceIte]; rw [← FourVec.bit_zero (k - wv.toNat)]; exact h2 _
        · split
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            rcases hc with ⟨⟨hzv, hwGt⟩, hhi⟩; subst hzv; subst hhi
            refine ⟨fun k hk => ?_, fun _ _ => Bit4.x_le _, h1.2.2⟩
            rw [bit_concat_ofInt hwv]; simp only [show k < wv.toNat by omega, ↓reduceIte]; exact h1.1 k hk
          · exact hBitlikeQ zv h2
      | bits loB hiB => exact hBitlikeBits loB hiB h2
      | signxBits loB sB => exact hBitlikeSignx loB sB h2
      | multAluOut d2 p2 hiB => exact hBitlikeAlu d2 p2 hiB h2
      | _ => trivial
    | multAluXdet d1 p1 =>
      cases a2 with
      | q zv =>
        dsimp only []; split
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          rcases hc with ⟨hzv, hw48⟩; subst hzv
          refine ⟨fun k hk => ?_, ?_⟩
          · rw [bit_concat_ofInt hwv]; simp only [show k < wv.toNat by omega, ↓reduceIte]; exact h1.1 k hk
          · rcases h1.2 with hX | ⟨hB, hHi⟩
            · exact Or.inl hX
            · refine Or.inr ⟨hB, fun k hk => ?_⟩
              rw [bit_concat_ofInt hwv]
              by_cases hkw : k < wv.toNat
              · simp only [hkw, ↓reduceIte]; exact hHi k hk
              · simp only [hkw, ↓reduceIte]; rw [← FourVec.bit_zero (k - wv.toNat)]; exact h2 _
        · trivial
      | _ => trivial
    | memRd src addr =>
      cases a2 with
      | q zv =>
        dsimp only []; split
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          intro k hk; simp at hk; subst hk
          rw [bit_concat_ofInt hwv]; simp only [show 0 < wv.toNat by omega, ↓reduceIte]
          exact h1
        · trivial
      | memRd s2 ad2 =>
        dsimp only []; split
        · rename_i hc; have hw1 : wv.toNat = 1 := beq_iff_eq.mp hc
          intro k hk
          have hk01 : k = 0 ∨ k = 1 := by simp at hk; omega
          rcases hk01 with rfl | rfl
          · rw [bit_concat_ofInt hwv]; simp only [show 0 < wv.toNat by omega, ↓reduceIte]; exact h1
          · rw [bit_concat_ofInt hwv]; simp only [show ¬ (1 < wv.toNat) by omega, ↓reduceIte, show 1 - wv.toNat = 0 by omega]; exact h2
        · trivial
      | memRdVec rds =>
        dsimp only []; split
        · rename_i hc; have hw1 : wv.toNat = 1 := beq_iff_eq.mp hc
          intro k hk
          simp only [Array.size_append] at hk
          by_cases hk0 : k = 0
          · subst hk0
            rw [Array.getElem_append_left (by simp), bit_concat_ofInt hwv]
            simp only [show 0 < wv.toNat by omega, ↓reduceIte]; exact h1
          · rw [Array.getElem_append_right (by simp; omega)]
            simp only [List.size_toArray, List.length_singleton]
            rw [bit_concat_ofInt hwv]; simp only [show ¬ (k < wv.toNat) by omega, ↓reduceIte, show k - wv.toNat = k - 1 by omega]
            exact h2 (k - 1) (by simp at hk; omega)
        · trivial
      | _ => trivial
    | memRdVec rds =>
      cases a2 with
      | q zv =>
        dsimp only []; split
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          intro k hk
          rw [bit_concat_ofInt hwv]; simp only [show k < wv.toNat by omega, ↓reduceIte]; exact h1 k hk
        · trivial
      | _ => trivial
    | ram16 ridx pl isPost =>
      cases a2 with
      | q zv =>
        dsimp only []; split
        · rename_i hc; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
          refine ⟨h1.1, h1.2.1, fun addr haddr => ?_⟩
          rw [bit_concat_ofInt hwv]; simp only [show addr < wv.toNat by omega, ↓reduceIte]; exact h1.2.2 addr haddr
        · trivial
      | _ => trivial
    | ram16Wr ridx pl wad di =>
      cases a2 with
      | q zv =>
        dsimp only []; split
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rcases h1 with ⟨hr, hp, av, vv, bv, ha, hv, hb, hpart⟩
          refine ⟨hr, hp, av, vv, bv, ha, hv, hb, fun addr haddr => ?_⟩
          rw [bit_concat_ofInt hwv]; simp only [show addr < wv.toNat by omega, ↓reduceIte]; exact hpart addr haddr
        · trivial
      | _ => trivial
    | promRom pidx =>
      cases a2 with
      | q zv =>
        dsimp only []; split
        · rename_i hc; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
          refine ⟨h1.1, fun k hk => ?_⟩
          rw [bit_concat_ofInt hwv]; simp only [show k < wv.toNat by omega, ↓reduceIte]; exact h1.2 k hk
        · trivial
      | _ => trivial
    | sdpbMem sidx isPost =>
      cases a2 with
      | q zv =>
        dsimp only []; split
        · rename_i hc; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
          refine ⟨h1.1, fun k hk => ?_⟩
          rw [bit_concat_ofInt hwv]; simp only [show k < wv.toNat by omega, ↓reduceIte]; exact h1.2 k hk
        · trivial
      | _ => trivial
    | sdpbWr sidx wrs =>
      cases a2 with
      | q zv =>
        dsimp only []; split
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          refine ⟨h1.1, SymWriteChain.mono h1.2 fun k hk => ?_⟩
          rw [bit_concat_ofInt hwv]; simp only [show k < wv.toNat by omega, ↓reduceIte]; exact Bit4.le_refl _
        · trivial
      | _ => trivial
    | sdpx9bMem isPost =>
      cases a2 with
      | q zv =>
        dsimp only []; split
        · rename_i hc; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
          refine ⟨h1.1, fun k hk => ?_⟩
          rw [bit_concat_ofInt hwv]; simp only [show k < wv.toNat by omega, ↓reduceIte]; exact h1.2 k hk
        · trivial
      | _ => trivial
    | sdpx9bWr wrs =>
      cases a2 with
      | q zv =>
        dsimp only []; split
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          refine ⟨h1.1, SymWriteChain.mono h1.2 fun k hk => ?_⟩
          rw [bit_concat_ofInt hwv]; simp only [show k < wv.toNat by omega, ↓reduceIte]; exact Bit4.le_refl _
        · trivial
      | _ => trivial
    | addr ad =>
      cases a2 with
      | q zv =>
        cases ad with
        | sh abits off =>
          dsimp only []; split
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            rcases hc with ⟨hzv, hwGe⟩; subst hzv
            have hv20 : v2 = FourVec.zero := FourVec.eq_of_is2Vec_le (fourVec_ofNat_is2Vec 0) h2
            subst hv20
            rcases h1 with ⟨v0a, hm, heq⟩
            refine ⟨v0a, hm, fun hv0 hlt => ?_⟩
            rw [heq hv0 hlt]
            have hpow : 16384 ≤ 2 ^ wv.toNat := by
              have : 2 ^ 14 = 16384 := by decide
              rw [← this]; exact Nat.pow_le_pow_right (by omega) hwGe
            exact concat_ofNat_zero hwv (Nat.lt_of_lt_of_le hlt hpow)
          · trivial
        | m9 abits off =>
          dsimp only []; split
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            rcases hc with ⟨hzv, hwGe⟩; subst hzv
            have hv20 : v2 = FourVec.zero := FourVec.eq_of_is2Vec_le (fourVec_ofNat_is2Vec 0) h2
            subst hv20
            rcases h1 with ⟨v0a, hm, heq⟩
            refine ⟨v0a, hm, fun hv0 hlt => ?_⟩
            rw [heq hv0 hlt]
            have hpow : 32768 ≤ 2 ^ wv.toNat := by
              have : 2 ^ 15 = 32768 := by decide
              rw [← this]; exact Nat.pow_le_pow_right (by omega) hwGe
            exact concat_ofNat_zero hwv (Nat.lt_of_lt_of_le hlt hpow)
          · trivial
      | _ => trivial

private theorem evalSymCall_times_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hwf : checkNetlistSvexWfNet net roms = true)
    (hlowSh : StateShape net lowSt)
    (hHighSt : highSt = stepSeqEdge net roms lowSt preW false)
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    (allowPost : Bool) {a0 a1 : SymVal} {v0 v1 : FourVec}
    (h0 : SymValOkNet net roms st lowSt preW highSt postW a0 v0)
    (h1 : SymValOkNet net roms st lowSt preW highSt postW a1 v1) :
    SymValOkNet net roms st lowSt preW highSt postW
      (evalSymTimes net st allowPost a0 a1)
      (FourVec.times v0 v1) := by
  unfold evalSymTimes
  let W := stepWireValNet net lowSt preW highSt postW
  rcases netlist_cone_wf net roms hwf with ⟨_, _, _, hdspWf, _, hnwLe⟩
  have hhighSh : StateShape net highSt := hHighSt ▸ stepSeqEdge_shape net hdspWf roms hlowSh preW
  rcases netlist_dsp_svex_wf hwf with ⟨hdsp3, hdspBounds⟩
  have hMult12Branch : ∀ (lo : Array SymBit) (aArr dArr : Array ResWire) (off : Nat),
      SymValOkNet net roms st lowSt preW highSt postW (.bits lo .zero) v0 →
      v1 = FourVec.ofInt 172 →
      lo.size = 12 →
      aArr.size = 12 ∧ dArr.size = 24 ∧
        evalResWire W off (aArr.getD 11 (.const .x)) = .zero ∧
        (∀ k < 24, evalResWire W off (dArr.getD k (.const .x)) =
          (signedMul4 12 12 24 (aArr.map (evalResWire W off)) (Bit4.natToBits 12 172)).getD k .x) →
      ((List.range 12).all fun k => (lo.getD k SymBit.ofX).matchesRes (aArr.getD k (.const .x)) off) = true →
      SymValOkNet net roms st lowSt preW highSt postW
        (.bits (dArr.map fun w => SymBit.ofRes w off) .x) (FourVec.times v0 v1) := by
    intro lo aArr dArr off hloOk hv1Eq hlo12 ⟨haSz, hdSz, ha11, hdEq⟩ hAll12
    subst hv1Eq
    refine ⟨fun k hk => ?_, fun _ _ => Bit4.x_le _⟩
    simp only [Array.size_map] at hk
    have hk24 : k < 24 := hdSz ▸ hk
    rw [Array.getElem_map]
    apply (symBitOk_ofRes W dArr[k] off).mono
    have hdGet : dArr.getD k (.const .x) = dArr[k] := by simp [Array.getD, hk]
    rw [← hdGet, hdEq k hk24]
    unfold signedMul4
    cases haOpt : Bit4.bitsToOptionNat (aArr.map (evalResWire W off)) with
    | none => simp [Bit4.allX, Array.getD, hk24]; exact Bit4.x_le _
    | some av =>
      rw [bitsToOptionNat_natToBits_eq 12 172 (by decide)]
      rcases bitsToOptionNat_spec haOpt with ⟨havLt, havBits, _⟩
      have hmapSz : (aArr.map (evalResWire W off)).size = 12 := by simp [haSz]
      rw [hmapSz] at havLt
      have htb11 : av.testBit 11 = false := by
        have hb11 := havBits 11 (by rw [hmapSz]; decide)
        simp only [Array.getElem_map] at hb11
        have hg11 : aArr.getD 11 (.const .x) = aArr[11]'(by omega) := by simp [Array.getD, haSz]
        rw [← hg11, ha11] at hb11
        cases htb : av.testBit 11
        · rfl
        · rw [htb] at hb11; cases hb11
      have hv0Eq : v0 = FourVec.ofNat av := by
        apply FourVec.ext_bit; intro j
        rw [FourVec.bit_ofNat]
        by_cases hj12 : j < 12
        · have hjl : j < lo.size := hlo12 ▸ hj12
          have hja : j < aArr.size := haSz ▸ hj12
          have hm := List.all_eq_true.mp hAll12 j (List.mem_range.mpr hj12)
          rw [array_getD_pos _ _ _ hjl, array_getD_pos _ _ _ hja] at hm
          have hle := symBit_matchesRes_le (hloOk.1 j hjl) hm
          have hbj := havBits j (hmapSz ▸ hj12)
          simp only [Array.getElem_map] at hbj
          rw [hbj] at hle
          exact Bit4.ofBool_le_eq hle
        · rw [Bit4.eq_of_zero_le (hloOk.2 j (by omega)),
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le havLt (Nat.pow_le_pow_right (by omega) (by omega)))]
          rfl
      rw [hv0Eq]
      have hseA : signExtendInt 12 av = (av : Int) := by
        have hw0 : ((12 : Nat) == 0) = false := rfl
        have hsh : 1 <<< 12 = 2 ^ 12 := rfl
        have hmask : av &&& ((1 <<< 12) - 1) = av := by
          rw [hsh, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt havLt]
        simp only [signExtendInt, hw0, Bool.false_eq_true, ↓reduceIte, hmask, nat_and_one_shiftLeft_ne_zero, htb11]
      have hse172 : signExtendInt 12 172 = 172 := by decide
      dsimp only []
      rw [hseA, hse172, intToBits_getD_eq_intBit 24 _ k hk24]
      have hTimesEq : FourVec.times (FourVec.ofNat av) (FourVec.ofInt 172) = FourVec.ofInt ((av : Int) * 172) := by
        unfold FourVec.times
        simp only [fourVec_ofNat_is2Vec, fourVec_ofInt_is2Vec, Bool.and_self, ↓reduceIte]
        rfl
      rw [hTimesEq, FourVec.bit_ofInt]
      exact Bit4.le_refl _
  have hFallback : ∀ {a0x : SymVal},
      SymValOkNet net roms st lowSt preW highSt postW a0x v0 →
      SymValOkNet net roms st lowSt preW highSt postW
        (match a0x, is2VecSymQ a1 with
         | .bits lo .zero, some 172 =>
           if lo.size == 12 then
             if st.mult12PreOk &&
                (List.range 12).all (fun k => (lo.getD k SymBit.ofX).matchesRes (st.mult12PreA.getD k (.const .x)) 0) then
               .bits (st.mult12PreDout.map fun w => SymBit.ofRes w 0) .x
             else if allowPost && st.mult12PostOk &&
                (List.range 12).all (fun k => (lo.getD k SymBit.ofX).matchesRes (st.mult12PostA.getD k (.const .x)) POST_OFF) then
               .bits (st.mult12PostDout.map fun w => SymBit.ofRes w POST_OFF) .x
             else .x
           else .x
         | .bits lo .zero, some 9 => .addr (.m9 lo 0)
         | _, _ => .x)
        (FourVec.times v0 v1) := fun {a0x} h0x => by
    cases a0x with
    | bits lo hi0 =>
      cases hi0 with
      | zero =>
        cases hq1 : is2VecSymQ a1 with
        | none => exact True.intro
        | some c =>
          by_cases hc172 : c = 172
          · subst hc172
            have hv1Eq := is2VecSymQ_sound hq1 h1
            change SymValOkNet net roms st lowSt preW highSt postW (if lo.size == 12 then _ else .x) _
            by_cases hsz12 : (lo.size == 12) = true
            · simp only [hsz12, ↓reduceIte]
              have h12 : lo.size = 12 := beq_iff_eq.mp hsz12
              by_cases hp1 : (st.mult12PreOk &&
                  (List.range 12).all (fun k => (lo.getD k SymBit.ofX).matchesRes (st.mult12PreA.getD k (.const .x)) 0)) = true
              · simp only [hp1, ↓reduceIte]
                simp only [Bool.and_eq_true] at hp1
                exact hMult12Branch lo st.mult12PreA st.mult12PreDout 0 h0x hv1Eq h12 (hst.hMult12Pre hp1.1) hp1.2
              · simp only [hp1]
                by_cases hp2 : (allowPost && st.mult12PostOk &&
                    (List.range 12).all (fun k => (lo.getD k SymBit.ofX).matchesRes (st.mult12PostA.getD k (.const .x)) POST_OFF)) = true
                · simp only [hp2, ↓reduceIte]
                  simp only [Bool.and_eq_true] at hp2
                  exact hMult12Branch lo st.mult12PostA st.mult12PostDout POST_OFF h0x hv1Eq h12 (hst.hMult12Post hp2.1.2) hp2.2
                · simp only [hp2]; exact True.intro
            · simp only [hsz12]; exact True.intro
          · by_cases hc9 : c = 9
            · subst hc9
              have hv1Eq := is2VecSymQ_sound hq1 h1
              refine ⟨v0, ⟨h0x.1, fun k hk => Bit4.eq_of_zero_le (h0x.2 k hk)⟩, fun hv0 _ => ?_⟩
              rcases addrVecMatch_nonneg ⟨h0x.1, fun k hk => Bit4.eq_of_zero_le (h0x.2 k hk)⟩ hv0 with ⟨_, hv0Nat⟩
              rw [hv1Eq, hv0Nat]
              unfold FourVec.times
              simp only [fourVec_ofNat_is2Vec, fourVec_ofInt_is2Vec, Bool.and_self, ↓reduceIte, Nat.add_zero]
              rfl
            · cases c with
              | negSucc _ => exact True.intro
              | ofNat n =>
                match n with
                | 9 => exact absurd rfl hc9
                | 172 => exact absurd rfl hc172
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => exact True.intro
                | m + 10 =>
                  by_cases hm : m = 162
                  · subst hm; exact absurd rfl hc172
                  · have hne172 : Int.ofNat (m + 10) ≠ 172 := by omega
                    have hne9 : Int.ofNat (m + 10) ≠ 9 := by omega
                    have hEqX : (match SymVal.bits lo Bit4.zero, (some (Int.ofNat (m + 10)) : Option Int) with
                      | .bits lo .zero, some 172 =>
                        if lo.size == 12 then
                          if st.mult12PreOk &&
                             (List.range 12).all (fun k => (lo.getD k SymBit.ofX).matchesRes (st.mult12PreA.getD k (.const .x)) 0) then
                            .bits (st.mult12PreDout.map fun w => SymBit.ofRes w 0) .x
                          else if allowPost && st.mult12PostOk &&
                             (List.range 12).all (fun k => (lo.getD k SymBit.ofX).matchesRes (st.mult12PostA.getD k (.const .x)) POST_OFF) then
                            .bits (st.mult12PostDout.map fun w => SymBit.ofRes w POST_OFF) .x
                          else .x
                        else .x
                      | .bits lo .zero, some 9 => .addr (.m9 lo 0)
                      | _, _ => .x) = SymVal.x := by
                      split
                      · rename_i _ h1; cases h1; exact absurd rfl hne172
                      · rename_i _ h2; cases h2
                      · rfl
                    rw [hEqX]; exact True.intro
      | _ => exact True.intro
    | _ => exact True.intro
  cases hdA : checkDspSextNet net a0 false with
  | none => dsimp only []; exact hFallback h0
  | some pA =>
    cases hdB : checkDspSextNet net a1 true with
    | none => dsimp only []; exact hFallback h0
    | some pB =>
      rcases pA with ⟨da, pa⟩
      rcases pB with ⟨db, pb⟩
      dsimp only []
      split
      · rename_i hEqAB; simp only [Bool.and_eq_true, beq_iff_eq] at hEqAB
        rcases hEqAB with ⟨hdaEq, hpaEq⟩; subst hdaEq; subst hpaEq
        have hSextA := checkDspSextForNet_sound hnwLe hlowSh hhighSh hdsp3 (checkDspSextNet_sound hdA) h0
        have hSextB := checkDspSextForNet_sound hnwLe hlowSh hhighSh hdsp3 (checkDspSextNet_sound hdB) h1
        simp only [Bool.false_eq_true, ↓reduceIte] at hSextA hSextB
        let m27 := if pa then st.mult27Post else st.mult27Pre
        let malu := if pa then st.multAluPost else st.multAluPre
        let off := if pa then POST_OFF else 0
        let stC := if pa then highSt else lowSt
        cases hm27 : m27.get? da with
        | some douts =>
          have hmSpec : da < net.dsps.size ∧ douts.size = 63 ∧
              (net.dsps.getD da default).wa = 27 ∧ (net.dsps.getD da default).wb = 36 ∧
              ∀ k < 63, evalResWire W off (douts.getD k (.const .x)) =
                (signedMul4 27 36 63
                  (stC.dsps.getD da (dspAllX 27 36)).regA
                  (stC.dsps.getD da (dspAllX 27 36)).regB).getD k .x := by
            cases pa
            · exact hst.hMult27Pre da douts hm27
            · exact hst.hMult27Post da douts hm27
          rcases hmSpec with ⟨hdaLt, hdSz, hwa27, hwb36, hdEq⟩
          have hdCSh : (stC.dsps.getD da (dspAllX 27 36)).regA.size = 27 ∧
              (stC.dsps.getD da (dspAllX 27 36)).regB.size = 36 := by
            have hget : net.dsps[da] = net.dsps.getD da default := by simp [Array.getD, hdaLt]
            cases pa
            · have hlt : da < lowSt.dsps.size := hlowSh.2.2.2.2.2.2.2.2.2.1.symm ▸ hdaLt
              have hsh := hlowSh.2.2.2.2.2.2.2.2.2.2 da hlt hdaLt
              rw [hget, hwa27, hwb36] at hsh
              simpa [stC, Array.getD, hlt] using hsh
            · have hlt : da < highSt.dsps.size := hhighSh.2.2.2.2.2.2.2.2.2.1.symm ▸ hdaLt
              have hsh := hhighSh.2.2.2.2.2.2.2.2.2.2 da hlt hdaLt
              rw [hget, hwa27, hwb36] at hsh
              simpa [stC, Array.getD, hlt] using hsh
          refine ⟨fun k hk => ?_, fun _ _ => Bit4.x_le _⟩
          simp only [Array.size_map] at hk
          have hk63 : k < 63 := hdSz ▸ hk
          rw [Array.getElem_map]
          apply (symBitOk_ofRes W douts[k] off).mono
          have hdGet : douts.getD k (.const .x) = douts[k] := by simp [Array.getD, hk]
          rw [← hdGet, hdEq k hk63]
          unfold signedMul4
          cases hOptA : Bit4.bitsToOptionNat (stC.dsps.getD da (dspAllX 27 36)).regA with
          | none => simp [Bit4.allX, Array.getD, hk63]; exact Bit4.x_le _
          | some av =>
            cases hOptB : Bit4.bitsToOptionNat (stC.dsps.getD da (dspAllX 27 36)).regB with
            | none => simp [Bit4.allX, Array.getD, hk63]; exact Bit4.x_le _
            | some bv =>
              rw [hwa27, hwb36] at hSextA hSextB
              rcases hSextA (by decide) (by decide) (by decide) av hOptA hdCSh.1 with ⟨uA, hv0Eq, hModA⟩
              rcases hSextB (by decide) (by decide) (by decide) bv hOptB hdCSh.2 with ⟨uB, hv1Eq, hModB⟩
              have hModMul : (uA * uB) % (2 ^ (27 + 36) : Int) =
                  (signExtendInt 27 av * signExtendInt 36 bv) % (2 ^ (27 + 36) : Int) := by
                rw [Int.mul_emod, hModA, hModB, ← Int.mul_emod]
              have hBitEq := (emod_two_pow_eq_iff_intBit_eq _ _ 63).mp hModMul k hk63
              dsimp only []
              rw [intToBits_getD_eq_intBit 63 _ k hk63, ← hBitEq, hv0Eq, hv1Eq]
              unfold FourVec.times
              simp only [fourVec_ofInt_is2Vec, Bool.and_self, ↓reduceIte, FourVec.bit_ofInt]
              exact Bit4.le_refl _
        | none =>
          change SymValOkNet net roms st lowSt preW highSt postW
            (if malu.contains da then .multAluRaw45 da pa else .x) (FourVec.times v0 v1)
          by_cases hHasAlu : malu.contains da = true
          · simp only [hHasAlu, ↓reduceIte]
            have hSomeAlu : ∃ douts, malu.get? da = some douts := by
              rw [Std.HashMap.get?_eq_getElem?]
              rw [Std.HashMap.contains_eq_isSome_getElem?] at hHasAlu
              exact Option.isSome_iff_exists.mp hHasAlu
            rcases hSomeAlu with ⟨douts, hmaluGet⟩
            have hmSpec : da < net.dsps.size ∧ douts.size = 48 ∧
                (net.dsps.getD da default).wa = 27 ∧ (net.dsps.getD da default).wb = 18 ∧
                ∀ k < 48, evalResWire W off (douts.getD k (.const .x)) =
                  (signedMul4 27 18 48
                    (stC.dsps.getD da (dspAllX 27 18)).regA
                    (stC.dsps.getD da (dspAllX 27 18)).regB).getD k .x := by
              cases pa
              · exact hst.hMultAluPre da douts hmaluGet
              · exact hst.hMultAluPost da douts hmaluGet
            rcases hmSpec with ⟨hdaLt, _, hwa27, hwb18, hdEq⟩
            have hAluBitEq : ∀ k < 48, aluBit st W da pa k =
                (signedMul4 27 18 48
                  (stC.dsps.getD da (dspAllX 27 18)).regA
                  (stC.dsps.getD da (dspAllX 27 18)).regB).getD k .x := fun k hk => by
              unfold aluBit
              have hgetD : (if pa then st.multAluPost.getD da #[] else st.multAluPre.getD da #[]) = douts := by
                cases pa <;>
                  (simp only [malu, Bool.false_eq_true, ↓reduceIte] at hmaluGet ⊢
                   rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hmaluGet]; rfl)
              rw [hgetD]; exact hdEq k hk
            have hdCSh : (stC.dsps.getD da (dspAllX 27 18)).regA.size = 27 ∧
                (stC.dsps.getD da (dspAllX 27 18)).regB.size = 18 := by
              have hget : net.dsps[da] = net.dsps.getD da default := by simp [Array.getD, hdaLt]
              cases pa
              · have hlt : da < lowSt.dsps.size := hlowSh.2.2.2.2.2.2.2.2.2.1.symm ▸ hdaLt
                have hsh := hlowSh.2.2.2.2.2.2.2.2.2.2 da hlt hdaLt
                rw [hget, hwa27, hwb18] at hsh
                simpa [stC, Array.getD, hlt] using hsh
              · have hlt : da < highSt.dsps.size := hhighSh.2.2.2.2.2.2.2.2.2.1.symm ▸ hdaLt
                have hsh := hhighSh.2.2.2.2.2.2.2.2.2.2 da hlt hdaLt
                rw [hget, hwa27, hwb18] at hsh
                simpa [stC, Array.getD, hlt] using hsh
            cases hOptA : Bit4.bitsToOptionNat (stC.dsps.getD da (dspAllX 27 18)).regA with
            | none =>
              have hAllX : ∀ k < 48, aluBit st W da pa k = .x := fun k hk => by
                rw [hAluBitEq k hk]; unfold signedMul4; rw [hOptA]; simp [Bit4.allX, Array.getD, hk]
              exact ⟨fun k hk => by rw [hAllX k (by omega)]; exact Bit4.x_le _,
                     ⟨⟨by rw [hAllX 45 (by omega), hAllX 44 (by omega)],
                       by rw [hAllX 46 (by omega), hAllX 44 (by omega)],
                       by rw [hAllX 47 (by omega), hAllX 44 (by omega)]⟩, Or.inl hAllX⟩⟩
            | some av =>
              cases hOptB : Bit4.bitsToOptionNat (stC.dsps.getD da (dspAllX 27 18)).regB with
              | none =>
                have hAllX : ∀ k < 48, aluBit st W da pa k = .x := fun k hk => by
                  rw [hAluBitEq k hk]; unfold signedMul4; rw [hOptA, hOptB]; simp [Bit4.allX, Array.getD, hk]
                exact ⟨fun k hk => by rw [hAllX k (by omega)]; exact Bit4.x_le _,
                       ⟨⟨by rw [hAllX 45 (by omega), hAllX 44 (by omega)],
                         by rw [hAllX 46 (by omega), hAllX 44 (by omega)],
                         by rw [hAllX 47 (by omega), hAllX 44 (by omega)]⟩, Or.inl hAllX⟩⟩
              | some bv =>
                rcases bitsToOptionNat_spec hOptA with ⟨havLt, _, _⟩
                rcases bitsToOptionNat_spec hOptB with ⟨hbvLt, _, _⟩
                rw [hdCSh.1] at havLt; rw [hdCSh.2] at hbvLt
                rw [hwa27, hwb18] at hSextA hSextB
                rcases hSextA (by decide) (by decide) (by decide) av hOptA hdCSh.1 with ⟨uA, hv0Eq, hModA⟩
                rcases hSextB (by decide) (by decide) (by decide) bv hOptB hdCSh.2 with ⟨uB, hv1Eq, hModB⟩
                let prod := signExtendInt 27 av * signExtendInt 18 bv
                have hAluVal : ∀ k < 48, aluBit st W da pa k = Bit4.ofBool (intBit prod k) := fun k hk => by
                  rw [hAluBitEq k hk]; unfold signedMul4; rw [hOptA, hOptB]
                  exact intToBits_getD_eq_intBit 48 prod k hk
                have hModMul : (uA * uB) % (2 ^ (27 + 18) : Int) = prod % (2 ^ (27 + 18) : Int) := by
                  dsimp only [prod]; rw [Int.mul_emod, hModA, hModB, ← Int.mul_emod]
                rcases multAlu_prod_sign_ext havLt hbvLt with ⟨he45, he46, he47⟩
                refine ⟨fun k hk => ?_, ⟨⟨?_, ?_, ?_⟩, Or.inr fun k hk => ?_⟩⟩
                · rw [hAluVal k (by omega)]
                  have hBitEq := (emod_two_pow_eq_iff_intBit_eq _ _ 45).mp hModMul k hk
                  rw [← hBitEq, hv0Eq, hv1Eq]
                  unfold FourVec.times
                  simp only [fourVec_ofInt_is2Vec, Bool.and_self, ↓reduceIte, FourVec.bit_ofInt]
                  exact Bit4.le_refl _
                · rw [hAluVal 45 (by omega), hAluVal 44 (by omega), he45]
                · rw [hAluVal 46 (by omega), hAluVal 44 (by omega), he46]
                · rw [hAluVal 47 (by omega), hAluVal 44 (by omega), he47]
                · rw [hAluVal k hk]; cases intBit prod k <;> rfl
          · simp only [hHasAlu]; trivial
      · trivial

private theorem symValOkNet_ite {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (c : Bool) (t e : SymVal) (v : FourVec)
    (ht : c = true → SymValOkNet net roms st lowSt preW highSt postW t v)
    (hf : c = false → SymValOkNet net roms st lowSt preW highSt postW e v) :
    SymValOkNet net roms st lowSt preW highSt postW (if c then t else e) v := by
  cases c with
  | true  => exact ht rfl
  | false => exact hf rfl

theorem seedAll_svcInputs_noZ (net : Netlist) (st : CircuitState) (hst : StateNoZ st) (rst rx : Bool) :
    ArrayNoZ (seedAll net st (svcInputs rst rx)) :=
  seedSdpx9bsAux_noZ net st hst _ 0 _
    (seedSdpbsAux_noZ net st hst _ 0 _
      (seedPromsAux_noZ net st hst _ 0 _
        (seedDffsAux_noZ net st hst _ 0 _
          (seedInputs_noZ _ (svcInputs rst rx) (arrayNoZ_allX _) (svcInputs_noZ rst rx)))))

private theorem fourVec_ofNat_toNat_eq {x : Int} (hx : x ≥ 0) :
    FourVec.ofNat x.toNat = FourVec.ofInt x := by
  have h : Int.ofNat x.toNat = x := Int.toNat_of_nonneg hx
  unfold FourVec.ofNat FourVec.ofInt; rw [h]

private theorem fourVec_ofNat_plus_ofInt (a : Nat) {off : Int} (hoff : off ≥ 0) :
    FourVec.plus (FourVec.ofNat a) (FourVec.ofInt off) = FourVec.ofNat (a + off.toNat) := by
  have hto : Int.ofNat off.toNat = off := Int.toNat_of_nonneg hoff
  have hadd : Int.ofNat (a + off.toNat) = Int.ofNat a + off := by
    simp only [Int.ofNat_eq_natCast] at hto ⊢; omega
  unfold FourVec.plus
  simp only [fourVec_ofNat_is2Vec, fourVec_ofInt_is2Vec, Bool.and_self, ↓reduceIte]
  unfold FourVec.ofNat FourVec.ofInt; dsimp only []
  rw [hadd]

private theorem srcMemBit_noZ (net : Netlist) (roms : Array (Array Nat))
    (lowSt : CircuitState) (hlowNoZ : StateNoZ lowSt)
    (src : SymMemSrc) (idx : Nat) :
    srcMemBit net roms lowSt src idx ≠ .z := by
  cases src with
  | promRom _ =>
    unfold srcMemBit; dsimp only []
    by_cases h : idx < 16384 <;> simp only [h, ↓reduceIte]
    · exact bit4_ofBool_ne_z _
    · decide
  | sdpbMem sidx =>
    unfold srcMemBit; dsimp only []
    by_cases h : idx < 16384 <;> simp only [h, ↓reduceIte]
    · by_cases hlt : sidx < lowSt.sdpbs.size
      · have heq : lowSt.sdpbs.getD sidx default = lowSt.sdpbs.getD sidx (sdpbAllX 1) := by
          simp [Array.getD, hlt]
        rw [heq]; exact (hlowNoZ.2.2.2.1 sidx 1).1 idx
      · rw [array_getD_neg lowSt.sdpbs sidx default hlt]
        change #[].getD idx Bit4.x ≠ Bit4.z
        rw [array_getD_neg #[] idx Bit4.x (by simp)]
        decide
    · decide
  | sdpx9bMem =>
    unfold srcMemBit; dsimp only []
    by_cases h : idx < 18432 <;> simp only [h, ↓reduceIte]
    · by_cases hlt : 0 < lowSt.sdpx9bs.size
      · have heq : lowSt.sdpx9bs.getD 0 default = lowSt.sdpx9bs.getD 0 sdpx9bAllX := by
          simp [Array.getD, hlt]
        rw [heq]; exact (hlowNoZ.2.2.2.2.1 0).1 idx
      · rw [array_getD_neg lowSt.sdpx9bs 0 default hlt]
        change #[].getD idx Bit4.x ≠ Bit4.z
        rw [array_getD_neg #[] idx Bit4.x (by simp)]
        decide
    · decide

private theorem bit_partinst_one_unfloat_le (av bv vv : FourVec) (k : Nat) :
    (FourVec.partinst av (FourVec.ofNat 1) (FourVec.unfloat bv) (FourVec.unfloat vv)).bit k ≤
      FourVec.b4Unfloat ((FourVec.partinst av (FourVec.ofNat 1) bv vv).bit k) := by
  by_cases hc : (av.is2Vec && (FourVec.ofNat 1).is2Vec && decide ((FourVec.ofNat 1).upper ≥ 0)) = true
  · have hav2 : av.is2Vec = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc).1).1
    have havEq : av = FourVec.ofInt av.upper := by
      cases av with | mk u l => have : u = l := beq_iff_eq.mp hav2; subst this; rfl
    by_cases hnn : av.upper ≥ 0
    · have havNat : av = FourVec.ofNat av.upper.toNat :=
        havEq.trans (fourVec_ofNat_toNat_eq hnn).symm
      rw [havNat, bit_partinst_one_ofNat, bit_partinst_one_ofNat]
      by_cases heq : k = av.upper.toNat <;> simp [heq, FourVec.bit_unfloat, Bit4.le_refl]
    · unfold FourVec.partinst
      have hle1 : (FourVec.ofNat 1).upper ≤ -av.upper := by change (1 : Int) ≤ -av.upper; omega
      simp [hc, hnn, hle1, FourVec.bit_unfloat, Bit4.le_refl]
  · unfold FourVec.partinst
    simp [hc, FourVec.bit_x, Bit4.x_le]

private theorem evalSymUnfloat_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hlowSh : StateShape net lowSt) (hhighSh : StateShape net highSt)
    (hlowNoZ : StateNoZ lowSt) (hhiZ : StateNoZ highSt)
    (hWNoZ : ∀ w, stepWireValNet net lowSt preW highSt postW w ≠ .z)
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    (allowPost : Bool) (capW : Nat) {sv : SymVal} {v : FourVec}
    (hsv : SymValOkNet net roms st lowSt preW highSt postW sv v) :
    SymValOkNet net roms st lowSt preW highSt postW
      (evalSymUnfloat st allowPost capW sv) (FourVec.unfloat v) := by
  let W := stepWireValNet net lowSt preW highSt postW
  unfold evalSymUnfloat
  cases sv with
  | q qv => exact FourVec.unfloat_mono hsv
  | bits lo hi =>
    dsimp only []; split
    · rename_i hnz; simp only [Bool.and_eq_true, bne_iff_ne] at hnz
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · rw [FourVec.bit_unfloat]
        exact symBitNoZ_unfloat hWNoZ (Array.all_eq_true.mp hnz.2 k hk) (hsv.1 k hk)
      · rw [FourVec.bit_unfloat]
        exact le_b4Unfloat_of_ne_z hnz.1 (hsv.2 k hk)
    · exact symBitwiseOp_sound (v1 := FourVec.x) (v2 := FourVec.x) (v3 := FourVec.x)
        hst allowPost .unfloat capW hsv (by trivial) (by trivial) rfl
  | signxBits lo s =>
    dsimp only []; split
    · rename_i hnz; simp only [Bool.and_eq_true] at hnz
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · rw [FourVec.bit_unfloat]
        exact symBitNoZ_unfloat hWNoZ (Array.all_eq_true.mp hnz.2 k hk) (hsv.1 k hk)
      · rw [FourVec.bit_unfloat]
        exact symBitNoZ_unfloat hWNoZ hnz.1 (hsv.2 k hk)
    · trivial
  | multAluOut d p hi =>
    refine ⟨fun k hk => ?_, fun k hk => ?_, hsv.2.2⟩
    · rw [FourVec.bit_unfloat]
      have hneZ : aluBit st W d p k ≠ .z := by
        rcases hsv.2.2 with hX | hB
        · rw [hX k hk]; decide
        · have hb := hB k hk; cases ha : aluBit st W d p k <;> rw [ha] at hb <;> first | decide | cases hb
      exact le_b4Unfloat_of_ne_z hneZ (hsv.1 k hk)
    · rw [FourVec.bit_unfloat]; exact FourVec.b4Unfloat_mono (hsv.2.1 k hk)
  | x => trivial
  | promRom pidx =>
    refine ⟨hsv.1, fun k hk => ?_⟩
    rw [FourVec.bit_unfloat]
    exact le_b4Unfloat_of_ne_z (bit4_ofBool_ne_z _) (hsv.2 k hk)
  | ram16 ridx pl isPost =>
    refine ⟨hsv.1, hsv.2.1, fun a ha => ?_⟩
    rw [FourVec.bit_unfloat]
    have hneZ : ((if isPost then highSt else lowSt).ram16s.getD ridx #[]).getD (a * 4 + pl) .x ≠ .z := by
      cases isPost
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt : ridx < lowSt.ram16s.size := hlowSh.2.1.symm ▸ hsv.1
        have heq : lowSt.ram16s.getD ridx #[] = lowSt.ram16s.getD ridx (Bit4.allX 64) := by simp [Array.getD, hlt]
        rw [heq]; exact hlowNoZ.2.1 ridx _
      · simp only [↓reduceIte]
        have hlt : ridx < highSt.ram16s.size := hhighSh.2.1.symm ▸ hsv.1
        have heq : highSt.ram16s.getD ridx #[] = highSt.ram16s.getD ridx (Bit4.allX 64) := by simp [Array.getD, hlt]
        rw [heq]; exact hhiZ.2.1 ridx _
    exact le_b4Unfloat_of_ne_z hneZ (hsv.2.2 a ha)
  | sdpbMem sidx isPost =>
    refine ⟨hsv.1, fun k hk => ?_⟩
    rw [FourVec.bit_unfloat]
    have hneZ : ((if isPost then highSt else lowSt).sdpbs.getD sidx default).mem.getD k .x ≠ .z := by
      cases isPost
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt : sidx < lowSt.sdpbs.size := hlowSh.2.2.2.2.2.1.symm ▸ hsv.1
        have heq : lowSt.sdpbs.getD sidx default = lowSt.sdpbs.getD sidx (sdpbAllX 1) := by simp [Array.getD, hlt]
        rw [heq]; exact (hlowNoZ.2.2.2.1 sidx 1).1 k
      · simp only [↓reduceIte]
        have hlt : sidx < highSt.sdpbs.size := hhighSh.2.2.2.2.2.1.symm ▸ hsv.1
        have heq : highSt.sdpbs.getD sidx default = highSt.sdpbs.getD sidx (sdpbAllX 1) := by simp [Array.getD, hlt]
        rw [heq]; exact (hhiZ.2.2.2.1 sidx 1).1 k
    exact le_b4Unfloat_of_ne_z hneZ (hsv.2 k hk)
  | sdpx9bMem isPost =>
    refine ⟨hsv.1, fun k hk => ?_⟩
    rw [FourVec.bit_unfloat]
    have hneZ : ((if isPost then highSt else lowSt).sdpx9bs.getD 0 default).mem.getD k .x ≠ .z := by
      cases isPost
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt : 0 < lowSt.sdpx9bs.size := hlowSh.2.2.2.2.2.2.2.1.symm ▸ hsv.1
        have heq : lowSt.sdpx9bs.getD 0 default = lowSt.sdpx9bs.getD 0 sdpx9bAllX := by simp [Array.getD, hlt]
        rw [heq]; exact (hlowNoZ.2.2.2.2.1 0).1 k
      · simp only [↓reduceIte]
        have hlt : 0 < highSt.sdpx9bs.size := hhighSh.2.2.2.2.2.2.2.1.symm ▸ hsv.1
        have heq : highSt.sdpx9bs.getD 0 default = highSt.sdpx9bs.getD 0 sdpx9bAllX := by simp [Array.getD, hlt]
        rw [heq]; exact (hhiZ.2.2.2.2.1 0).1 k
    exact le_b4Unfloat_of_ne_z hneZ (hsv.2 k hk)
  | addr ad =>
    cases ad with
    | sh abits off =>
      rcases hsv with ⟨v0a, hm, heq⟩
      refine ⟨v0a, hm, fun hv0 hlt => ?_⟩
      rw [heq hv0 hlt]; apply FourVec.ext_bit; intro k
      rw [FourVec.bit_unfloat, FourVec.bit_ofNat]; cases (v0a.upper.toNat + off).testBit k <;> rfl
    | m9 abits off =>
      rcases hsv with ⟨v0a, hm, heq⟩
      refine ⟨v0a, hm, fun hv0 hlt => ?_⟩
      rw [heq hv0 hlt]; apply FourVec.ext_bit; intro k
      rw [FourVec.bit_unfloat, FourVec.bit_ofNat]; cases (v0a.upper.toNat * 9 + off).testBit k <;> rfl
  | memRd src ad =>
    dsimp only [SymValOkNet]; rw [FourVec.bit_unfloat]
    cases ad with
    | sh abits off =>
      rcases hsv with ⟨v0a, hm, hle⟩
      exact ⟨v0a, hm, fun hv0 hlt => le_b4Unfloat_of_ne_z (srcMemBit_noZ net roms lowSt hlowNoZ src _) (hle hv0 hlt)⟩
    | m9 abits off =>
      rcases hsv with ⟨v0a, hm, hle⟩
      exact ⟨v0a, hm, fun hv0 hlt => le_b4Unfloat_of_ne_z (srcMemBit_noZ net roms lowSt hlowNoZ src _) (hle hv0 hlt)⟩
  | memRdVec rds =>
    intro k hk; rw [FourVec.bit_unfloat]
    have hk0 := hsv k hk
    cases had : rds[k].2 with
    | sh abits off =>
      rw [had] at hk0; rcases hk0 with ⟨v0a, hm, hle⟩
      exact ⟨v0a, hm, fun hv0 hlt => le_b4Unfloat_of_ne_z (srcMemBit_noZ net roms lowSt hlowNoZ rds[k].1 _) (hle hv0 hlt)⟩
    | m9 abits off =>
      rw [had] at hk0; rcases hk0 with ⟨v0a, hm, hle⟩
      exact ⟨v0a, hm, fun hv0 hlt => le_b4Unfloat_of_ne_z (srcMemBit_noZ net roms lowSt hlowNoZ rds[k].1 _) (hle hv0 hlt)⟩
  | promRdOk pidx =>
    refine ⟨hsv.1, fun k hk => ?_⟩
    rw [FourVec.bit_unfloat]
    have hneZ : (promLookup (roms.getD (net.proms.getD pidx default).romIdx #[])
        (net.proms.getD pidx default).bitWidth (getWires preW (net.proms.getD pidx default).ad)).getD k .x ≠ .z := by
      unfold promLookup; cases Bit4.bitsToOptionNat _
      · exact arrayNoZ_allX _ k
      · exact arrayNoZ_ofFn _ (fun _ => bit4_ofBool_ne_z _) k
    exact le_b4Unfloat_of_ne_z hneZ (hsv.2 k hk)
  | sdpbRdOk sidx =>
    refine ⟨hsv.1, fun k hk => ?_⟩
    rw [FourVec.bit_unfloat]
    have hneZ : (sdpbReadBits (lowSt.sdpbs.getD sidx default).mem
        (net.sdpbs.getD sidx default).bitWidth (getWires preW (net.sdpbs.getD sidx default).adb)).getD k .x ≠ .z := by
      unfold sdpbReadBits; cases Bit4.bitsToOptionNat _
      · exact arrayNoZ_allX _ k
      · apply arrayNoZ_ofFn _ (fun _ => ?_) k
        have hlt : sidx < lowSt.sdpbs.size := hlowSh.2.2.2.2.2.1.symm ▸ hsv.1
        have heq : lowSt.sdpbs.getD sidx default = lowSt.sdpbs.getD sidx (sdpbAllX 1) := by simp [Array.getD, hlt]
        rw [heq]; exact (hlowNoZ.2.2.2.1 sidx 1).1 _
    exact le_b4Unfloat_of_ne_z hneZ (hsv.2 k hk)
  | sdpx9bRdOk =>
    refine ⟨hsv.1, fun k hk => ?_⟩
    rw [FourVec.bit_unfloat]
    apply le_b4Unfloat_of_ne_z _ (hsv.2 k hk)
    cases Bit4.bitsToOptionNat _
    · exact arrayNoZ_allX _ k
    · apply arrayNoZ_ofFn _ (fun _ => ?_) k
      have hlt : 0 < lowSt.sdpx9bs.size := hlowSh.2.2.2.2.2.2.2.1.symm ▸ hsv.1
      have heq : lowSt.sdpx9bs.getD 0 default = lowSt.sdpx9bs.getD 0 sdpx9bAllX := by simp [Array.getD, hlt]
      rw [heq]; exact (hlowNoZ.2.2.2.2.1 0).1 _
  | ram16Wr ridx pl wad di =>
    dsimp only []; split
    · rename_i hnoz
      rcases hsv with ⟨hr, hp, av, vv, bv, ha, hv, hb, hpart⟩
      have hvv' : SymBitOk W di ((FourVec.unfloat vv).bit 0) := by
        rw [FourVec.bit_unfloat]; exact symBitNoZ_unfloat hWNoZ hnoz hv
      have hbv' : ∀ addr < 16, (lowSt.ram16s.getD ridx #[]).getD (addr * 4 + pl) .x ≤ (FourVec.unfloat bv).bit addr := by
        intro addr haddr; rw [FourVec.bit_unfloat]
        have hlt : ridx < lowSt.ram16s.size := hlowSh.2.1.symm ▸ hr
        have heq : lowSt.ram16s.getD ridx #[] = lowSt.ram16s.getD ridx (Bit4.allX 64) := by simp [Array.getD, hlt]
        have hneZ : (lowSt.ram16s.getD ridx #[]).getD (addr * 4 + pl) .x ≠ .z := by
          rw [heq]; exact hlowNoZ.2.1 ridx _
        exact le_b4Unfloat_of_ne_z hneZ (hb addr haddr)
      refine ⟨hr, hp, av, FourVec.unfloat vv, FourVec.unfloat bv, ha, hvv', hbv', fun addr haddr => ?_⟩
      rw [FourVec.bit_unfloat]
      exact Bit4.le_trans (bit_partinst_one_unfloat_le av bv vv addr) (FourVec.b4Unfloat_mono (hpart addr haddr))
    · trivial
  | sdpbWr sidx wrs =>
    dsimp only []; split
    · rename_i hAllNoZ
      have hListNoZ : ∀ p ∈ wrs.toList, symBitNoZ p.2 = true := by
        intro p hp
        rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hp) with ⟨i, hi, rfl⟩
        exact Array.all_eq_true.mp hAllNoZ i hi
      have hBaseNoZ : ∀ k < 16384, (lowSt.sdpbs.getD sidx default).mem.getD k .x ≠ .z := fun k _ => by
        have hlt : sidx < lowSt.sdpbs.size := hlowSh.2.2.2.2.2.1.symm ▸ hsv.1
        have heq : lowSt.sdpbs.getD sidx default = lowSt.sdpbs.getD sidx (sdpbAllX 1) := by simp [Array.getD, hlt]
        rw [heq]; exact (hlowNoZ.2.2.2.1 sidx 1).1 k
      have hChainUnf : ∀ (ws : List (SymAddr × SymBit)) (act : FourVec),
          (∀ p ∈ ws, symBitNoZ p.2 = true) →
          SymWriteChain W 16384 (fun k => (lowSt.sdpbs.getD sidx default).mem.getD k .x) ws act →
          SymWriteChain W 16384 (fun k => (lowSt.sdpbs.getD sidx default).mem.getD k .x) ws (FourVec.unfloat act) := by
        intro ws act hws hc; induction hc with
        | nil h0 => exact .nil fun k hk => by rw [FourVec.bit_unfloat]; exact le_b4Unfloat_of_ne_z (hBaseNoZ k hk) (h0 k hk)
        | @snoc xs ad vb prev av vv act1 _ had hvb hp ih =>
          have hxsNoZ : ∀ p ∈ xs, symBitNoZ p.2 = true := fun p hp => hws p (List.mem_append_left _ hp)
          have hvbNoZ : symBitNoZ vb = true := hws (ad, vb) (List.mem_append_right _ List.mem_cons_self)
          have hvb' : SymBitOk W vb ((FourVec.unfloat vv).bit 0) := by
            rw [FourVec.bit_unfloat]; exact symBitNoZ_unfloat hWNoZ hvbNoZ hvb
          refine .snoc (ih hxsNoZ) had hvb' (fun k hk => ?_)
          rw [FourVec.bit_unfloat]
          exact Bit4.le_trans (bit_partinst_one_unfloat_le av prev vv k) (FourVec.b4Unfloat_mono (hp k hk))
      exact ⟨hsv.1, hChainUnf wrs.toList v hListNoZ hsv.2⟩
    · trivial
  | sdpx9bWr wrs =>
    dsimp only []; split
    · rename_i hAllNoZ
      have hListNoZ : ∀ p ∈ wrs.toList, symBitNoZ p.2 = true := by
        intro p hp
        rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hp) with ⟨i, hi, rfl⟩
        exact Array.all_eq_true.mp hAllNoZ i hi
      have hBaseNoZ : ∀ k < 18432, (lowSt.sdpx9bs.getD 0 default).mem.getD k .x ≠ .z := fun k _ => by
        have hlt : 0 < lowSt.sdpx9bs.size := hlowSh.2.2.2.2.2.2.2.1.symm ▸ hsv.1
        have heq : lowSt.sdpx9bs.getD 0 default = lowSt.sdpx9bs.getD 0 sdpx9bAllX := by simp [Array.getD, hlt]
        rw [heq]; exact (hlowNoZ.2.2.2.2.1 0).1 k
      have hChainUnf : ∀ (ws : List (SymAddr × SymBit)) (act : FourVec),
          (∀ p ∈ ws, symBitNoZ p.2 = true) →
          SymWriteChain W 18432 (fun k => (lowSt.sdpx9bs.getD 0 default).mem.getD k .x) ws act →
          SymWriteChain W 18432 (fun k => (lowSt.sdpx9bs.getD 0 default).mem.getD k .x) ws (FourVec.unfloat act) := by
        intro ws act hws hc; induction hc with
        | nil h0 => exact .nil fun k hk => by rw [FourVec.bit_unfloat]; exact le_b4Unfloat_of_ne_z (hBaseNoZ k hk) (h0 k hk)
        | @snoc xs ad vb prev av vv act1 _ had hvb hp ih =>
          have hxsNoZ : ∀ p ∈ xs, symBitNoZ p.2 = true := fun p hp => hws p (List.mem_append_left _ hp)
          have hvbNoZ : symBitNoZ vb = true := hws (ad, vb) (List.mem_append_right _ List.mem_cons_self)
          have hvb' : SymBitOk W vb ((FourVec.unfloat vv).bit 0) := by
            rw [FourVec.bit_unfloat]; exact symBitNoZ_unfloat hWNoZ hvbNoZ hvb
          refine .snoc (ih hxsNoZ) had hvb' (fun k hk => ?_)
          rw [FourVec.bit_unfloat]
          exact Bit4.le_trans (bit_partinst_one_unfloat_le av prev vv k) (FourVec.b4Unfloat_mono (hp k hk))
      exact ⟨hsv.1, hChainUnf wrs.toList v hListNoZ hsv.2⟩
    · trivial
  | multAluRaw45 d p =>
    refine ⟨fun k hk => ?_, hsv.2⟩
    rw [FourVec.bit_unfloat]
    have hneZ : aluBit st W d p k ≠ .z := by
      rcases hsv.2.2 with hX | hB
      · rw [hX k (by omega)]; decide
      · have hb := hB k (by omega); cases ha : aluBit st W d p k <;> rw [ha] at hb <;> first | decide | cases hb
    exact le_b4Unfloat_of_ne_z hneZ (hsv.1 k hk)
  | multAluSignBit d p =>
    have hneZ : aluBit st W d p 44 ≠ .z := by
      rcases hsv.2.2.2 with hX | hB
      · rw [hX 44 (by omega)]; decide
      · have hb := hB 44 (by omega); cases ha : aluBit st W d p 44 <;> rw [ha] at hb <;> first | decide | cases hb
    exact ⟨by rw [FourVec.bit_unfloat]; exact le_b4Unfloat_of_ne_z hneZ hsv.1,
           fun k hk => by rw [FourVec.bit_unfloat]; exact le_b4Unfloat_of_ne_z (by decide) (hsv.2.1 k hk),
           hsv.2.2⟩
  | multAluSignX d p =>
    have hneZ : aluBit st W d p 44 ≠ .z := by
      rcases hsv.2.2 with hX | hB
      · rw [hX 44 (by omega)]; decide
      · have hb := hB 44 (by omega); cases ha : aluBit st W d p 44 <;> rw [ha] at hb <;> first | decide | cases hb
    exact ⟨fun k => by rw [FourVec.bit_unfloat]; exact le_b4Unfloat_of_ne_z hneZ (hsv.1 k), hsv.2⟩
  | multAluExt3 d p =>
    have hneZ : aluBit st W d p 44 ≠ .z := by
      rcases hsv.2.2.2 with hX | hB
      · rw [hX 44 (by omega)]; decide
      · have hb := hB 44 (by omega); cases ha : aluBit st W d p 44 <;> rw [ha] at hb <;> first | decide | cases hb
    exact ⟨fun k hk => by rw [FourVec.bit_unfloat]; exact le_b4Unfloat_of_ne_z hneZ (hsv.1 k hk),
           fun k hk => by rw [FourVec.bit_unfloat]; exact le_b4Unfloat_of_ne_z (by decide) (hsv.2.1 k hk),
           hsv.2.2⟩
  | multAluXdet _ _ => trivial

private theorem symValOkNet_ite_prop {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    {P : Prop} [Decidable P] {t e : SymVal} {v : FourVec}
    (ht : P → SymValOkNet net roms st lowSt preW highSt postW t v)
    (hf : ¬ P → SymValOkNet net roms st lowSt preW highSt postW e v) :
    SymValOkNet net roms st lowSt preW highSt postW (if P then t else e) v := by
  by_cases h : P <;> simp only [h, ↓reduceIte]
  · exact ht h
  · exact hf h

private theorem evalSymChosenPost_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hlowSh : StateShape net lowSt)
    (hHighSt : highSt = stepSeqEdge net roms lowSt preW false)
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    (allowPost : Bool) (tv : Int) {chosen : SymVal} {v : FourVec}
    (hChosenOk : SymValOkNet net roms st lowSt preW highSt postW chosen v) :
    SymValOkNet net roms st lowSt preW highSt postW
      (evalSymChosenPost net st allowPost tv chosen) v := by
  unfold evalSymChosenPost
  cases allowPost with
  | false => exact hChosenOk
  | true =>
    simp only [↓reduceIte]
    cases chosen with
    | bits lo hi =>
      dsimp only []
      refine ⟨fun k hk => ?_, fun k hk => by simp only [Array.size_map] at hk; exact hChosenOk.2 k hk⟩
      simp only [Array.size_map] at hk
      rw [Array.getElem_map]
      exact simplifyExprSet_sound hst true _ _ (symBitCands_ok (hChosenOk.1 k hk))
    | ram16 ridx pl isPost =>
      cases isPost with
      | true => exact hChosenOk
      | false =>
        apply symValOkNet_ite
        · intro hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨_, hrLt⟩, hwre0⟩
          have hrGet : net.ram16s[ridx] = net.ram16s.getD ridx default := by simp [Array.getD, hrLt]
          have hrLowLt : ridx < lowSt.ram16s.size := hlowSh.2.1.symm ▸ hrLt
          have hwreZero : preW.getD (net.ram16s.getD ridx default).wre .x = .zero := by
            have hres := spaceTable_resolve_eq hst.hPreTbl (net.ram16s.getD ridx default).wre
            rw [hwre0] at hres; exact hres.symm
          have hSame : highSt.ram16s.getD ridx #[] = lowSt.ram16s.getD ridx #[] := by
            rw [hHighSt]; unfold stepSeqEdge; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [array_getD_pos (Array.ofFn _) ridx _ (by simp [hrLt]), Array.getElem_ofFn]
            have hri : net.ram16s[(⟨ridx, hrLt⟩ : Fin net.ram16s.size)]! = net.ram16s.getD ridx default :=
              (getElem!_pos net.ram16s ridx hrLt).trans hrGet
            dsimp only []; rw [hri, hwreZero]; unfold ram16Write
            simp [Array.getD, hrLowLt]
          exact ⟨hChosenOk.1, hChosenOk.2.1, fun a ha => by simp only [↓reduceIte]; rw [hSame]; exact hChosenOk.2.2 a ha⟩
        · intro _; exact hChosenOk
    | sdpbMem sidx isPost =>
      cases isPost with
      | true => exact hChosenOk
      | false =>
        apply symValOkNet_ite
        · intro hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨_, hsLt⟩, hcea0⟩
          have hsGet : net.sdpbs[sidx] = net.sdpbs.getD sidx default := by simp [Array.getD, hsLt]
          have hsLowLt : sidx < lowSt.sdpbs.size := hlowSh.2.2.2.2.2.1.symm ▸ hsLt
          have hceaZero : preW.getD (net.sdpbs.getD sidx default).cea .x = .zero := by
            have hres := spaceTable_resolve_eq hst.hPreTbl (net.sdpbs.getD sidx default).cea
            rw [hcea0] at hres; exact hres.symm
          have hSame : (highSt.sdpbs.getD sidx default).mem = (lowSt.sdpbs.getD sidx default).mem := by
            rw [hHighSt]; unfold stepSeqEdge; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [array_getD_pos (Array.ofFn _) sidx _ (by simp [hsLt]), Array.getElem_ofFn]
            have hsi : net.sdpbs[(⟨sidx, hsLt⟩ : Fin net.sdpbs.size)]! = net.sdpbs.getD sidx default :=
              (getElem!_pos net.sdpbs sidx hsLt).trans hsGet
            dsimp only []; rw [hsi]; unfold sdpbNext; rw [hceaZero]; dsimp only []
            simp [Array.getD, hsLowLt]
          exact ⟨hChosenOk.1, fun k hk => by simp only [↓reduceIte]; rw [hSame]; exact hChosenOk.2 k hk⟩
        · intro _; exact hChosenOk
    | sdpx9bMem isPost =>
      cases isPost with
      | true => exact hChosenOk
      | false =>
        apply symValOkNet_ite
        · intro hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨_, hsLt⟩, hcea0⟩
          have hsGet : net.sdpx9bs[0] = net.sdpx9bs.getD 0 default := by simp [Array.getD, hsLt]
          have hsLowLt : 0 < lowSt.sdpx9bs.size := hlowSh.2.2.2.2.2.2.2.1.symm ▸ hsLt
          have hceaZero : preW.getD (net.sdpx9bs.getD 0 default).cea .x = .zero := by
            have hres := spaceTable_resolve_eq hst.hPreTbl (net.sdpx9bs.getD 0 default).cea
            rw [hcea0] at hres; exact hres.symm
          have hSame : (highSt.sdpx9bs.getD 0 default).mem = (lowSt.sdpx9bs.getD 0 default).mem := by
            rw [hHighSt]; unfold stepSeqEdge; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [array_getD_pos (Array.ofFn _) 0 _ (by simp [hsLt]), Array.getElem_ofFn]
            have hsi : net.sdpx9bs[(⟨0, hsLt⟩ : Fin net.sdpx9bs.size)]! = net.sdpx9bs.getD 0 default :=
              (getElem!_pos net.sdpx9bs 0 hsLt).trans hsGet
            dsimp only []; rw [hsi]; unfold sdpx9bNext; rw [hceaZero]; dsimp only []
            simp [Array.getD, hsLowLt]
          exact ⟨hChosenOk.1, fun k hk => by simp only [↓reduceIte]; rw [hSame]; exact hChosenOk.2 k hk⟩
        · intro _; exact hChosenOk
    | _ => exact hChosenOk

/-- **Pure-Kernel Symbolic SVEX Operator Soundness (`evalSymCallNet_sound`)**:
    For every `op : SvexOp`, every `capW : Nat`, and every symbolic argument tuple
    `(a0, a1, a2, a3)` soundly bounding `(v0, v1, v2, v3)`, `evalSymCallNet` produces a
    `SymVal` soundly bounding `evalSvexOp op v0 v1 v2 v3`! -/
theorem evalSymCallNet_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hwf : checkNetlistSvexWfNet net roms = true)
    (hlowSh : StateShape net lowSt) (hlowNoZ : StateNoZ lowSt)
    {currRst rx : Bool}
    (hPreW : preW = evalCombAll net lowSt (seedAll net lowSt (svcInputs currRst rx)))
    (hHighSt : highSt = stepSeqEdge net roms lowSt preW false)
    (hPostW : postW = evalCombAll net highSt (seedAll net highSt (svcInputs currRst rx)))
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    (allowPost : Bool) (op : SvexOp)
    {a0 a1 a2 a3 : SymVal} {v0 v1 v2 v3 : FourVec} (capW : Nat)
    (h0 : SymValOkNet net roms st lowSt preW highSt postW a0 v0)
    (h1 : SymValOkNet net roms st lowSt preW highSt postW a1 v1)
    (h2 : SymValOkNet net roms st lowSt preW highSt postW a2 v2)
    (h3 : SymValOkNet net roms st lowSt preW highSt postW a3 v3) :
    SymValOkNet net roms st lowSt preW highSt postW
      (evalSymCallNet net st allowPost op a0 a1 a2 a3 capW)
      (evalSvexOp op v0 v1 v2 v3) := by
  let W := stepWireValNet net lowSt preW highSt postW
  rcases netlist_cone_wf net roms hwf with ⟨_, _, _, hdspWf, _, hnwLe⟩
  have hhighSh : StateShape net highSt := hHighSt ▸ stepSeqEdge_shape net hdspWf roms hlowSh preW
  have hpreZ : ArrayNoZ preW := hPreW ▸ evalCombAll_noZ net lowSt hlowNoZ _ (seedAll_svcInputs_noZ net lowSt hlowNoZ currRst rx)
  have hhiZ : StateNoZ highSt := hHighSt ▸ stepSeqEdge_noZ net roms lowSt hlowNoZ preW hpreZ
  have hpostZ : ArrayNoZ postW := hPostW ▸ evalCombAll_noZ net highSt hhiZ _ (seedAll_svcInputs_noZ net highSt hhiZ currRst rx)
  have hWNoZ : ∀ w, W w ≠ .z := stepWireValNet_noZ lowSt hlowNoZ preW hpreZ highSt hhiZ postW hpostZ
  unfold evalSymCallNet
  dsimp only []
  apply symValOkNet_ite
  · intro _
    cases a0 with
    | q q0 =>
      cases a1 with
      | q q1 =>
        cases a2 with
        | q q2 =>
          cases a3 with
          | q q3 => exact evalSvexOp_mono op h0 h1 h2 h3
          | _    => exact evalSvexOp_mono op h0 h1 h2 (FourVec.x_le v3)
        | _ => exact evalSvexOp_mono op h0 h1 (FourVec.x_le v2) (FourVec.x_le v3)
      | _ => exact evalSvexOp_mono op h0 (FourVec.x_le v1) (FourVec.x_le v2) (FourVec.x_le v3)
    | _ => trivial
  · intro _
    -- Non-constant symbolic operator dispatch
    cases op with
    | uor | bitsel => trivial
    | unfloat =>
      dsimp only []; split
      · rename_i hbl
        exact symBitwiseOp_sound hst allowPost .unfloat capW h0 h1 h2 ((Bool.and_eq_true _ _).mp hbl).1
      · trivial
    | bitnot =>
      dsimp only []; split
      · rename_i hbl
        exact symBitwiseOp_sound hst allowPost .bitnot capW h0 h1 h2 ((Bool.and_eq_true _ _).mp hbl).1
      · trivial
    | bitxor =>
      dsimp only []; split
      · rename_i hbl
        exact symBitwiseOp_sound hst allowPost .bitxor capW h0 h1 h2 ((Bool.and_eq_true _ _).mp hbl)
      · trivial
    | signx =>
      dsimp only [evalSvexOp]
      cases hq0 : is2VecSymQ a0 with
      | none => trivial
      | some wv =>
        dsimp only []; split
        · rename_i hwPos
          rw [is2VecSymQ_sound hq0 h0]
          cases a1 with
          | bits lo hi =>
            dsimp only []
            have hsb := symGetBit_sound h1 (wv.toNat - 1)
            cases hcv : (symGetBit st (.bits lo hi) (wv.toNat - 1)).constVal with
            | some c =>
              refine ⟨fun k hk => ?_, fun k hk => ?_⟩
              · simp only [Array.size_ofFn] at hk
                rw [Array.getElem_ofFn, bit_signx_ofInt hwPos]; simp only [hk, ↓reduceIte]
                exact symGetBit_sound h1 k
              · simp only [Array.size_ofFn] at hk
                rw [bit_signx_ofInt hwPos]; simp only [show ¬ (k < wv.toNat) by omega, ↓reduceIte]
                exact hsb.1 c hcv
            | none =>
              refine ⟨fun k hk => ?_, fun k hk => ?_⟩
              · simp only [Array.size_ofFn] at hk
                rw [Array.getElem_ofFn, bit_signx_ofInt hwPos]; simp only [hk, ↓reduceIte]
                exact symGetBit_sound h1 k
              · simp only [Array.size_ofFn] at hk
                rw [bit_signx_ofInt hwPos]; simp only [show ¬ (k < wv.toNat) by omega, ↓reduceIte]
                exact hsb
          | multAluSignBit didx isPost =>
            dsimp only []; split
            · rename_i hw1; have h1Eq : wv.toNat = 1 := beq_iff_eq.mp hw1
              refine ⟨fun k => ?_, h1.2.2⟩
              rw [bit_signx_ofInt hwPos, h1Eq]
              by_cases hk : k < 1
              · have hk0 : k = 0 := by omega
                subst hk0; simp [h1.1]
              · simp [hk, h1.1]
            · trivial
          | _ => trivial
        · trivial
    | concat =>
      dsimp only [evalSvexOp]
      cases hq0 : is2VecSymQ a0 with
      | none => trivial
      | some wv =>
        dsimp only []; split
        · rename_i hwv
          rw [is2VecSymQ_sound hq0 h0]
          exact evalSymCall_concat_sound hwv h1 h2
        · trivial
    | rsh =>
      dsimp only [evalSvexOp]
      cases hq0 : is2VecSymQ a0 with
      | none => trivial
      | some shv =>
        dsimp only []; split
        · rename_i hshv
          rw [is2VecSymQ_sound hq0 h0]
          cases a1 with
          | bits lo hi =>
            dsimp only []
            refine ⟨fun k hk => ?_, fun k hk => ?_⟩
            · simp only [Array.size_extract] at hk
              rw [Array.getElem_extract, bit_rsh_ofInt hshv]
              exact h1.1 (shv.toNat + k) (by omega)
            · simp only [Array.size_extract] at hk
              rw [bit_rsh_ofInt hshv]
              exact h1.2 (shv.toNat + k) (by omega)
          | q v =>
            rw [← fourVec_ofNat_toNat_eq hshv]
            exact FourVec.rsh_mono (FourVec.le_refl _) h1
          | multAluOut didx isPost hi =>
            dsimp only []
            refine ⟨fun k hk => ?_, fun k hk => ?_⟩
            · simp only [Array.size_ofFn] at hk
              rw [Array.getElem_ofFn, bit_rsh_ofInt hshv]
              exact symGetBit_sound h1 (shv.toNat + k)
            · simp only [Array.size_ofFn] at hk
              rw [bit_rsh_ofInt hshv]
              exact h1.2.1 (shv.toNat + k) (by split at hk <;> omega)
          | _ => trivial
        · trivial
    | plus =>
      dsimp only [evalSvexOp]
      cases hq1 : is2VecSymQ a1 with
      | none =>
        cases a0 with
        | bits _ hi => cases hi <;> trivial
        | addr ad => cases ad <;> trivial
        | _ => trivial
      | some off =>
        have hv1Eq := is2VecSymQ_sound hq1 h1
        cases a0 with
        | bits lo hi =>
          cases hi with
          | zero =>
            dsimp only []; split
            · rename_i hoff
              refine ⟨v0, ⟨h0.1, fun k hk => Bit4.eq_of_zero_le (h0.2 k hk)⟩, fun hv0 _ => ?_⟩
              rcases addrVecMatch_nonneg ⟨h0.1, fun k hk => Bit4.eq_of_zero_le (h0.2 k hk)⟩ hv0 with ⟨_, hv0Nat⟩
              rw [hv1Eq]
              exact (congrArg (fun x => FourVec.plus x (FourVec.ofInt off)) hv0Nat).trans
                (fourVec_ofNat_plus_ofInt v0.upper.toNat hoff)
            · trivial
          | _ => trivial
        | addr ad =>
          cases ad with
          | sh lo o0 =>
            dsimp only []; split
            · rename_i hoff
              rcases h0 with ⟨v0a, hm, heq0⟩
              refine ⟨v0a, hm, fun hv0 hlt => ?_⟩
              rw [heq0 hv0 (by omega), hv1Eq, fourVec_ofNat_plus_ofInt _ hoff, Nat.add_assoc]
            · trivial
          | m9 lo o0 =>
            dsimp only []; split
            · rename_i hoff
              rcases h0 with ⟨v0a, hm, heq0⟩
              refine ⟨v0a, hm, fun hv0 hlt => ?_⟩
              rw [heq0 hv0 (by omega), hv1Eq, fourVec_ofNat_plus_ofInt _ hoff, Nat.add_assoc]
            · trivial
        | _ => trivial
    | partsel =>
      dsimp only [evalSvexOp]
      cases hq1 : is2VecSymQ a1 with
      | none => trivial
      | some wv =>
        dsimp only []; split
        · rename_i hwv
          have hv1Eq := is2VecSymQ_sound hq1 h1
          cases hq0 : is2VecSymQ a0 with
          | some lv =>
            dsimp only []; split
            · rename_i hlv
              rw [is2VecSymQ_sound hq0 h0, hv1Eq]
              cases a2 with
              | multAluXdet didx isPost =>
                dsimp only []; split
                · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
                  refine ⟨fun k hk => ?_, fun k hk => ?_, ?_⟩
                  · rw [bit_partsel_ofInt hlv hwv]; simp only [hc.1, hc.2, hk, ↓reduceIte, Nat.zero_add]
                    exact h2.1 k hk
                  · rw [bit_partsel_ofInt hlv hwv]; simp only [hc.2, show ¬ (k < 48) by omega, ↓reduceIte]
                    exact Bit4.le_refl .zero
                  · rcases h2.2 with hX | ⟨hB, _⟩
                    · exact Or.inl hX
                    · exact Or.inr hB
                · trivial
              | multAluRaw45 didx isPost =>
                dsimp only []; split
                · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
                  refine ⟨?_, fun k hk => ?_, h2.2⟩
                  · rw [bit_partsel_ofInt hlv hwv]; simp only [hc.1, hc.2, Nat.zero_lt_one, ↓reduceIte, Nat.add_zero]
                    exact h2.1 44 (by omega)
                  · rw [bit_partsel_ofInt hlv hwv]; simp only [hc.2, show ¬ (k < 1) by omega, ↓reduceIte]
                    exact Bit4.le_refl .zero
                · trivial
              | bits _ _ | multAluOut _ _ _ =>
                dsimp only []
                refine ⟨fun k hk => ?_, fun k hk => ?_⟩
                · simp only [Array.size_ofFn] at hk
                  rw [Array.getElem_ofFn, bit_partsel_ofInt hlv hwv]; simp only [hk, ↓reduceIte]
                  exact symGetBit_sound h2 (lv.toNat + k)
                · simp only [Array.size_ofFn] at hk
                  rw [bit_partsel_ofInt hlv hwv]; simp only [show ¬ (k < wv.toNat) by omega, ↓reduceIte]
                  exact Bit4.le_refl .zero
              | q v =>
                rw [← fourVec_ofNat_toNat_eq hlv, ← fourVec_ofNat_toNat_eq hwv]
                exact FourVec.partsel_mono (FourVec.le_refl _) (FourVec.le_refl _) h2
              | _ => trivial
            · trivial
          | none =>
            dsimp only []; split
            · rename_i hw1; have hwEq1 : wv.toNat = 1 := beq_iff_eq.mp hw1
              have hv1One : v1 = FourVec.ofInt 1 := by
                rw [hv1Eq, ← fourVec_ofNat_toNat_eq hwv, hwEq1]; rfl
              rw [hv1One]
              have hMemRdFromAddr : ∀ (src : SymMemSrc) (ad : SymAddr),
                  SymAddrOk W ad v0 →
                  (∀ bitIdx : Nat, srcMemBit net roms lowSt src bitIdx ≤ v2.bit bitIdx) →
                  MemRdBitOk net roms lowSt W src ad ((FourVec.partsel v0 (FourVec.ofInt 1) v2).bit 0) := by
                intro src ad hadOk hSrc
                cases ad with
                | sh abits off =>
                  rcases hadOk with ⟨v0a, hm, heq⟩
                  refine ⟨v0a, hm, fun hv0 hlt => ?_⟩
                  rw [heq hv0 hlt]
                  have hps := bit_partsel_ofInt (Int.natCast_nonneg (v0a.upper.toNat + off)) (by decide : (1 : Int) ≥ 0) v2 0
                  change (FourVec.partsel (FourVec.ofNat (v0a.upper.toNat + off)) (FourVec.ofInt 1) v2).bit 0 = _ at hps
                  rw [hps]; simp only [show (0 : Nat) < (1 : Int).toNat by decide, ↓reduceIte, Nat.add_zero]
                  exact hSrc _
                | m9 abits off =>
                  rcases hadOk with ⟨v0a, hm, heq⟩
                  refine ⟨v0a, hm, fun hv0 hlt => ?_⟩
                  rw [heq hv0 hlt]
                  have hps := bit_partsel_ofInt (Int.natCast_nonneg (v0a.upper.toNat * 9 + off)) (by decide : (1 : Int) ≥ 0) v2 0
                  change (FourVec.partsel (FourVec.ofNat (v0a.upper.toNat * 9 + off)) (FourVec.ofInt 1) v2).bit 0 = _ at hps
                  rw [hps]; simp only [show (0 : Nat) < (1 : Int).toNat by decide, ↓reduceIte, Nat.add_zero]
                  exact hSrc _
              have hSh0Ok : ∀ (lo : Array SymBit),
                  SymValOkNet net roms st lowSt preW highSt postW (.bits lo .zero) v0 →
                  SymAddrOk W (.sh lo 0) v0 := fun lo hlo => by
                refine ⟨v0, ⟨hlo.1, fun k hk => Bit4.eq_of_zero_le (hlo.2 k hk)⟩, fun hv0 _ => ?_⟩
                rcases addrVecMatch_nonneg ⟨hlo.1, fun k hk => Bit4.eq_of_zero_le (hlo.2 k hk)⟩ hv0 with ⟨_, hNat⟩
                simpa using hNat
              cases a2 with
              | ram16 ridx pl isPost =>
                cases a0 with
                | bits lo hi0 =>
                  cases hi0 with
                  | zero =>
                    dsimp only []; split
                    · rename_i hhz4
                      generalize hFind : (if isPost then st.ram16RdPost else st.ram16RdPre).find? _ = found
                      cases found with
                      | none => trivial
                      | some entry =>
                        rcases entry with ⟨ri, pi, radT, ow⟩
                        dsimp only []
                        refine ⟨fun k hk => ?_, fun _ _ => Bit4.x_le _⟩
                        have hk0 : k = 0 := by simp at hk; omega
                        subst hk0
                        simp only [List.getElem_toArray, List.getElem_cons_zero]
                        have hMemE : (ri, pi, radT, ow) ∈ (if isPost then st.ram16RdPost else st.ram16RdPre).toList :=
                          Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hFind)
                        have hPred := Array.find?_some hFind
                        dsimp only [] at hPred
                        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hPred
                        rcases hPred with ⟨⟨rfl, rfl⟩, hRadM⟩
                        let off := if isPost then POST_OFF else 0
                        let stC := if isPost then highSt else lowSt
                        have hEntrySpec : ri < net.ram16s.size ∧ pi < 4 ∧ radT.size = 4 ∧
                            evalResWire W off ow =
                              (ram16Read (stC.ram16s.getD ri (Bit4.allX 64)) (radT.map (evalResWire W off))).getD pi .x := by
                          cases isPost
                          · exact hst.hRam16Pre _ hMemE
                          · exact hst.hRam16Post _ hMemE
                        rcases hEntrySpec with ⟨hriLt, hpi4, hradSz, howEq⟩
                        apply (symBitOk_ofRes W ow off).mono
                        rw [howEq]; unfold ram16Read
                        cases hRadOpt : Bit4.bitsToOptionNat (radT.map (evalResWire W off)) with
                        | none => simp [Bit4.allX, Array.getD, hpi4]; exact Bit4.x_le _
                        | some addr =>
                          rcases bitsToOptionNat_spec hRadOpt with ⟨haddrLt, haddrBits, _⟩
                          have hmapSz : (radT.map (evalResWire W off)).size = 4 := by simp [hradSz]
                          rw [hmapSz] at haddrLt
                          have hv0Eq : v0 = FourVec.ofNat addr := by
                            apply FourVec.ext_bit; intro j
                            rw [FourVec.bit_ofNat]
                            by_cases hj4 : j < 4
                            · have hm1 := hRadM j hj4
                              have hjr : j < radT.size := hradSz ▸ hj4
                              rw [array_getD_pos _ _ _ hjr] at hm1
                              have hle := symBit_matchesRes_le (symGetBit_sound (sv := .bits lo .zero) h0 j) hm1
                              have hbj := haddrBits j (hmapSz ▸ hj4)
                              simp only [Array.getElem_map] at hbj
                              rw [hbj] at hle; exact Bit4.ofBool_le_eq hle
                            · rw [highBitsZeroFrom_bit hhz4 h0.1 h0.2 j (by omega),
                                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le haddrLt (Nat.pow_le_pow_right (by omega) (by omega)))]
                              rfl
                          rw [hv0Eq]
                          have hps := bit_partsel_ofInt (Int.natCast_nonneg addr) (by decide : (1 : Int) ≥ 0) v2 0
                          change (FourVec.partsel (FourVec.ofNat addr) (FourVec.ofInt 1) v2).bit 0 = _ at hps
                          rw [hps]; simp only [show (0 : Nat) < (1 : Int).toNat by decide, ↓reduceIte, Nat.add_zero]
                          have hmod16 : addr % 16 = addr := Nat.mod_eq_of_lt haddrLt
                          have hEqD : stC.ram16s.getD ri (Bit4.allX 64) = stC.ram16s.getD ri #[] := by
                            cases isPost
                            · have hlt : ri < lowSt.ram16s.size := hlowSh.2.1.symm ▸ hriLt
                              simp [stC, Array.getD, hlt]
                            · have hlt : highSt.ram16s.size > ri := hhighSh.2.1.symm ▸ hriLt
                              simp [stC, Array.getD, hlt]
                          rw [hmod16, hEqD]
                          have hpiCases : pi = 0 ∨ pi = 1 ∨ pi = 2 ∨ pi = 3 := by omega
                          rcases hpiCases with rfl | rfl | rfl | rfl <;>
                            simpa [Array.getD] using h2.2.2 addr haddrLt
                    · trivial
                  | _ => trivial
                | _ => trivial
              | promRom pidx =>
                have hSrc : ∀ bIdx, srcMemBit net roms lowSt (.promRom pidx) bIdx ≤ v2.bit bIdx := fun bIdx => by
                  unfold srcMemBit; by_cases hlt : bIdx < 16384
                  · simp only [hlt, ↓reduceIte]; exact h2.2 bIdx hlt
                  · simp only [hlt, ↓reduceIte]; exact Bit4.x_le _
                cases a0 with
                | bits lo hi0 =>
                  cases hi0 with
                  | zero => exact hMemRdFromAddr (.promRom pidx) (.sh lo 0) (hSh0Ok lo h0) hSrc
                  | _ => trivial
                | addr ad => exact hMemRdFromAddr (.promRom pidx) ad h0 hSrc
                | _ => trivial
              | sdpbMem sidx isPost =>
                cases isPost with
                | true => cases a0 <;> (try cases ‹Bit4›) <;> trivial
                | false =>
                  have hSrc : ∀ bIdx, srcMemBit net roms lowSt (.sdpbMem sidx) bIdx ≤ v2.bit bIdx := fun bIdx => by
                    unfold srcMemBit; by_cases hlt : bIdx < 16384
                    · simp only [hlt, ↓reduceIte]; exact h2.2 bIdx hlt
                    · simp only [hlt, ↓reduceIte]; exact Bit4.x_le _
                  cases a0 with
                  | bits lo hi0 =>
                    cases hi0 with
                    | zero => exact hMemRdFromAddr (.sdpbMem sidx) (.sh lo 0) (hSh0Ok lo h0) hSrc
                    | _ => trivial
                  | addr ad => exact hMemRdFromAddr (.sdpbMem sidx) ad h0 hSrc
                  | _ => trivial
              | sdpx9bMem isPost =>
                cases isPost with
                | true => cases a0 <;> (try cases ‹Bit4›) <;> trivial
                | false =>
                  have hSrc : ∀ bIdx, srcMemBit net roms lowSt .sdpx9bMem bIdx ≤ v2.bit bIdx := fun bIdx => by
                    unfold srcMemBit; by_cases hlt : bIdx < 18432
                    · simp only [hlt, ↓reduceIte]; exact h2.2 bIdx hlt
                    · simp only [hlt, ↓reduceIte]; exact Bit4.x_le _
                  cases a0 with
                  | bits lo hi0 =>
                    cases hi0 with
                    | zero => exact hMemRdFromAddr .sdpx9bMem (.sh lo 0) (hSh0Ok lo h0) hSrc
                    | _ => trivial
                  | addr ad => exact hMemRdFromAddr .sdpx9bMem ad h0 hSrc
                  | _ => trivial
              | _ => trivial
            · trivial
        · trivial
    | partinst =>
      dsimp only [evalSvexOp]
      cases hq1 : is2VecSymQ a1 with
      | none => trivial
      | some w1 =>
        by_cases hw1 : w1 = 1
        · subst hw1
          have hv1Eq : v1 = FourVec.ofNat 1 := is2VecSymQ_sound hq1 h1
          rw [hv1Eq]
          have hVb : SymBitOk W (symGetBit st a3 0) (v3.bit 0) := symGetBit_sound h3 0
          have hSh0Ok : ∀ (lo : Array SymBit),
              SymValOkNet net roms st lowSt preW highSt postW (.bits lo .zero) v0 →
              SymAddrOk W (.sh lo 0) v0 := fun lo hlo => by
            refine ⟨v0, ⟨hlo.1, fun k hk => Bit4.eq_of_zero_le (hlo.2 k hk)⟩, fun hv0 _ => ?_⟩
            rcases addrVecMatch_nonneg ⟨hlo.1, fun k hk => Bit4.eq_of_zero_le (hlo.2 k hk)⟩ hv0 with ⟨_, hNat⟩
            simpa using hNat
          cases a2 with
          | ram16 ridx pl isPost =>
            cases isPost with
            | true => cases a0 <;> trivial
            | false =>
              cases a0 with
              | bits lo hi0 =>
                cases hi0 with
                | zero =>
                  exact ⟨h2.1, h2.2.1, v0, v3, v2,
                         ⟨h0.1, fun k hk => Bit4.eq_of_zero_le (h0.2 k hk)⟩,
                         hVb, h2.2.2, fun _ _ => Bit4.le_refl _⟩
                | _ => trivial
              | _ => trivial
          | sdpbMem sidx isPost =>
            cases isPost with
            | true => cases a0 <;> trivial
            | false =>
              cases a0 with
              | bits lo hi0 =>
                cases hi0 with
                | zero =>
                  exact ⟨h2.1, SymWriteChain.snoc (wrs := []) (.nil h2.2) (hSh0Ok lo h0) hVb (fun _ _ => Bit4.le_refl _)⟩
                | _ => trivial
              | addr ad =>
                exact ⟨h2.1, SymWriteChain.snoc (wrs := []) (.nil h2.2) h0 hVb (fun _ _ => Bit4.le_refl _)⟩
              | _ => trivial
          | sdpbWr sidx wrs =>
            cases a0 with
            | bits lo hi0 =>
              cases hi0 with
              | zero =>
                refine ⟨h2.1, ?_⟩
                rw [Array.toList_push]
                exact .snoc h2.2 (hSh0Ok lo h0) hVb (fun _ _ => Bit4.le_refl _)
              | _ => trivial
            | addr ad =>
              refine ⟨h2.1, ?_⟩
              rw [Array.toList_push]
              exact .snoc h2.2 h0 hVb (fun _ _ => Bit4.le_refl _)
            | _ => trivial
          | sdpx9bMem isPost =>
            cases isPost with
            | true => cases a0 <;> trivial
            | false =>
              cases a0 with
              | addr ad =>
                exact ⟨h2.1, SymWriteChain.snoc (wrs := []) (.nil h2.2) h0 hVb (fun _ _ => Bit4.le_refl _)⟩
              | _ => trivial
          | sdpx9bWr wrs =>
            cases a0 with
            | addr ad =>
              refine ⟨h2.1, ?_⟩
              rw [Array.toList_push]
              exact .snoc h2.2 h0 hVb (fun _ _ => Bit4.le_refl _)
            | _ => trivial
          | _ => trivial
        · cases w1 with
          | ofNat n =>
            match n with
            | 0 => trivial
            | 1 => exact absurd rfl hw1
            | _ + 2 => trivial
          | negSucc _ => trivial
    | times =>
      dsimp only [evalSvexOp]
      exact evalSymCall_times_sound hwf hlowSh hHighSt hst allowPost h0 h1
    | xdet =>
      dsimp only [evalSvexOp]
      cases a0 with
      | multAluOut didx isPost hi =>
        dsimp only []; split
        · rename_i hhi0
          have hhiEq : hi = .zero := beq_iff_eq.mp hhi0
          subst hhiEq
          rcases h0.2.2 with hAllX | hAllBin
          · exact ⟨fun k hk => by rw [hAllX k hk]; exact Bit4.x_le _, Or.inl hAllX⟩
          · have hv0Bin : ∀ k : Nat, (v0.bit k).isBinary = true := fun k => by
              by_cases hk : k < 48
              · have hle := h0.1 k hk
                have hb := hAllBin k hk
                cases ha : aluBit st W didx isPost k <;> rw [ha] at hb hle
                · rw [Bit4.eq_of_zero_le hle]; rfl
                · rw [Bit4.eq_of_one_le hle]; rfl
                · cases hb
                · cases hb
              · rw [Bit4.eq_of_zero_le (h0.2.1 k (by omega))]; rfl
            rcases fourVec_is2Vec_of_all_binary v0 hv0Bin with ⟨h2v, _⟩
            have hxdetEq : FourVec.xdet v0 = v0 := by unfold FourVec.xdet; simp [h2v]
            rw [hxdetEq]
            exact ⟨h0.1, Or.inr ⟨hAllBin, h0.2.1⟩⟩
        · split
          · rename_i hhi1
            have hhiEq : hi = .one := beq_iff_eq.mp hhi1
            subst hhiEq
            rcases h0.2.2 with hAllX | hAllBin
            · exact ⟨fun k hk => by rw [hAllX k hk]; exact Bit4.x_le _,
                     fun _ _ => Bit4.x_le _, Or.inl hAllX⟩
            · have hv0Bin : ∀ k : Nat, (v0.bit k).isBinary = true := fun k => by
                by_cases hk : k < 48
                · have hle := h0.1 k hk
                  have hb := hAllBin k hk
                  cases ha : aluBit st W didx isPost k <;> rw [ha] at hb hle
                  · rw [Bit4.eq_of_zero_le hle]; rfl
                  · rw [Bit4.eq_of_one_le hle]; rfl
                  · cases hb
                  · cases hb
                · rw [Bit4.eq_of_one_le (h0.2.1 k (by omega))]; rfl
              rcases fourVec_is2Vec_of_all_binary v0 hv0Bin with ⟨h2v, _⟩
              have hxdetEq : FourVec.xdet v0 = v0 := by unfold FourVec.xdet; simp [h2v]
              rw [hxdetEq]
              exact ⟨h0.1, fun _ _ => Bit4.x_le _, Or.inr hAllBin⟩
          · trivial
      | multAluXdet didx isPost =>
        dsimp only []
        rcases h0.2 with hAllX | ⟨hAllBin, hHi0⟩
        · exact ⟨fun k hk => by rw [hAllX k hk]; exact Bit4.x_le _, Or.inl hAllX⟩
        · have hv0Bin : ∀ k : Nat, (v0.bit k).isBinary = true := fun k => by
            by_cases hk : k < 48
            · have hle := h0.1 k hk
              have hb := hAllBin k hk
              cases ha : aluBit st W didx isPost k <;> rw [ha] at hb hle
              · rw [Bit4.eq_of_zero_le hle]; rfl
              · rw [Bit4.eq_of_one_le hle]; rfl
              · cases hb
              · cases hb
            · rw [Bit4.eq_of_zero_le (hHi0 k (by omega))]; rfl
          rcases fourVec_is2Vec_of_all_binary v0 hv0Bin with ⟨h2v, _⟩
          have hxdetEq : FourVec.xdet v0 = v0 := by unfold FourVec.xdet; simp [h2v]
          rw [hxdetEq]
          exact ⟨h0.1, Or.inr ⟨hAllBin, hHi0⟩⟩
      | _ => trivial
    | bitand =>
      dsimp only []
      split
      · rename_i hcz; simp only [Bool.or_eq_true] at hcz
        dsimp only [evalSvexOp]
        rcases hcz with hz0 | hz1
        · rw [isConstSymQ_zero_sound hz0 h0, fourVec_bitand_zero_left]; exact FourVec.le_refl _
        · rw [isConstSymQ_zero_sound hz1 h1, fourVec_bitand_zero_right]; exact FourVec.le_refl _
      · split
        · rename_i hbl; simp only [Bool.and_eq_true] at hbl
          exact symBitwiseOp_sound hst allowPost .bitand capW h0 h1 h2 hbl
        · trivial
    | bitor =>
      dsimp only []
      split
      · rename_i hz0; dsimp only [evalSvexOp]
        rw [isConstSymQ_zero_sound hz0 h0, fourVec_bitor_zero_left]
        exact evalSymUnfloat_sound hlowSh hhighSh hlowNoZ hhiZ hWNoZ hst allowPost capW h1
      · split
        · rename_i hz1; dsimp only [evalSvexOp]
          rw [isConstSymQ_zero_sound hz1 h1, fourVec_bitor_zero_right]
          exact evalSymUnfloat_sound hlowSh hhighSh hlowNoZ hhiZ hWNoZ hst allowPost capW h0
        · split
          · rename_i hbl; simp only [Bool.and_eq_true] at hbl
            exact symBitwiseOp_sound hst allowPost .bitor capW h0 h1 h2 hbl
          · trivial
    | eq4 =>
      dsimp only [evalSvexOp]
      cases a0 with
      | bits lo hi =>
        cases hi with
        | zero =>
          cases hq1 : is2VecSymQ a1 with
          | none => trivial
          | some c1 =>
            by_cases hc1 : c1 = 1
            · subst hc1
              change SymValOkNet net roms st lowSt preW highSt postW (if lo.size == 1 then _ else .x) _
              apply symValOkNet_ite
              · intro hsz1; have h1Sz : lo.size = 1 := beq_iff_eq.mp hsz1
                rw [is2VecSymQ_sound hq1 h1]
                have hv0Hi : ∀ j, 1 ≤ j → v0.bit j = .zero := fun j hj =>
                  Bit4.eq_of_zero_le (h0.2 j (h1Sz ▸ hj))
                have hlo0 : SymBitOk W (lo.getD 0 SymBit.ofX) (v0.bit 0) := by
                  have hlt0 : 0 < lo.size := by omega
                  rw [array_getD_pos _ _ _ hlt0]; exact h0.1 0 hlt0
                have hb0 := mkSymBitOp_sound hst allowPost .unf hlo0 (symBitOk_ofX W .x) (symBitOk_ofX W .x)
                dsimp only [evalBitOpKind] at hb0
                refine ⟨fun k hk => ?_, fun k _ => ?_⟩
                · have hk0 : k = 0 := by simp at hk; omega
                  subst hk0
                  rw [bit_eq4_width1_one v0 hv0Hi 0]
                  simpa using hb0
                · rw [bit_eq4_width1_one v0 hv0Hi k]
                  cases hcv : (mkSymBitOp st allowPost .unf (lo.getD 0 SymBit.ofX) SymBit.ofX SymBit.ofX).constVal with
                  | some c => exact hb0.1 c hcv
                  | none   => exact Bit4.x_le _
              · intro _; exact True.intro
            · cases c1 with
              | ofNat n =>
                match n with
                | 0 => trivial
                | 1 => exact absurd rfl hc1
                | _ + 2 => trivial
              | negSucc _ => trivial
        | _ => trivial
      | _ => trivial
    | qmark =>
      dsimp only [evalSvexOp]
      cases hq0 : is2VecSymQ a0 with
      | some tv =>
        dsimp only []
        rw [is2VecSymQ_sound hq0 h0, qmark_ofInt tv v1 v2]
        have hChosenOk : SymValOkNet net roms st lowSt preW highSt postW
            (if tv != 0 then a1 else a2) (if tv != 0 then v1 else v2) := by
          by_cases htv : tv != 0 <;> simp [htv, h1, h2]
        exact evalSymChosenPost_sound hlowSh hHighSt hst allowPost tv hChosenOk
      | none =>
        dsimp only []
        apply symValOkNet_ite
        · intro hc; cases hc
        · intro _
          apply symValOkNet_ite
          · intro hc2
            have hSame : a1 = a2 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hc2).2
            subst hSame
            have hMeet : SymValOkNet net roms st lowSt preW highSt postW a1 (FourVec.qstar FourVec.x v1 v2) :=
              SymValOkNet.qstar_same h1 h2
            have hLeQm := unfloat_qstar_x_le_qmark v0 v1 v2
            cases a1 with
            | q _ => exact FourVec.le_trans (FourVec.unfloat_mono hMeet) hLeQm
            | _ =>
              apply symValOkNet_ite
              · intro hbl1
                exact (symBitwiseOp_sound (a1 := .x) (a2 := .x)
                  (v1 := FourVec.x) (v2 := FourVec.x) (v3 := FourVec.x)
                  hst allowPost .unfloat capW hMeet True.intro True.intro hbl1).mono hLeQm
              · intro _; exact True.intro
          · intro _
            apply symValOkNet_ite
            · intro hc3; cases hc3
            · intro _
              apply symValOkNet_ite
              · intro hbl; simp only [Bool.and_eq_true] at hbl
                exact symBitwiseOp_sound (v3 := v3) hst allowPost .qmark capW h0 h1 h2 ⟨hbl.1.2, hbl.2⟩
              · intro _; trivial
    | qstar =>
      dsimp only [evalSvexOp]
      cases hq0 : is2VecSymQ a0 with
      | some tv =>
        dsimp only []
        rw [is2VecSymQ_sound hq0 h0, qstar_ofInt tv v1 v2]
        have hChosenOk : SymValOkNet net roms st lowSt preW highSt postW
            (if tv != 0 then a1 else a2) (if tv != 0 then v1 else v2) := by
          by_cases htv : tv != 0 <;> simp [htv, h1, h2]
        exact evalSymChosenPost_sound hlowSh hHighSt hst allowPost tv hChosenOk
      | none =>
        dsimp only []
        apply symValOkNet_ite
        · intro hc
          have hSame : a1 = a2 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hc).2
          subst hSame
          exact SymValOkNet.qstar_same h1 h2
        · intro _
          apply symValOkNet_ite
          · intro hc2; cases hc2
          · intro _
            apply symValOkNet_ite
            · intro _
              cases a0 with
              | bits tbits hi0 =>
                cases hi0 with
                | zero =>
                  apply symValOkNet_ite
                  · intro hsz1; have htSz : tbits.size = 1 := beq_iff_eq.mp hsz1
                    have hCondOk : SymBitOk W (tbits.getD 0 SymBit.ofX) (v0.bit 0) := by
                      have h0lt : 0 < tbits.size := by omega
                      rw [array_getD_pos _ _ _ h0lt]; exact h0.1 0 h0lt
                    have hv0Hi : ∀ j, 1 ≤ j → v0.bit j = .zero := fun j hj =>
                      Bit4.eq_of_zero_le (h0.2 j (htSz ▸ hj))
                    have hBwFallback : (symIsBitlike a1 && symIsBitlike a2) = true →
                        SymValOkNet net roms st lowSt preW highSt postW
                          (symBitwiseOp st allowPost .qstar (.bits tbits .zero) a1 a2 capW)
                          (FourVec.qstar v0 v1 v2) := fun hb =>
                      symBitwiseOp_sound (v3 := v3) hst allowPost .qstar capW h0 h1 h2 ((Bool.and_eq_true _ _).mp hb)
                    cases a1 with
                    | ram16Wr ridx pl wad diB =>
                      cases a2 with
                      | ram16 r2 p2 isP2 =>
                        cases isP2 with
                        | true => exact True.intro
                        | false =>
                          apply symValOkNet_ite
                          · intro hc1; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc1
                            rcases hc1 with ⟨⟨⟨rfl, rfl⟩, hrLt⟩, hhz⟩
                            apply symValOkNet_ite
                            · intro hc2; simp only [Bool.and_eq_true] at hc2
                              exact qstar_ram16Wr_sound hwf hlowSh hHighSt hst hCondOk hv0Hi h1 h2 hrLt hhz hc2.1.1 hc2.1.2 hc2.2
                            · intro _; exact True.intro
                          · intro _; exact True.intro
                      | _ => exact True.intro
                    | sdpbWr sidx wrs =>
                      cases a2 with
                      | sdpbMem s2 isP2 =>
                        cases isP2 with
                        | true => exact True.intro
                        | false =>
                          apply symValOkNet_ite
                          · intro hc1; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc1
                            rcases hc1 with ⟨rfl, hsLt⟩
                            apply symValOkNet_ite
                            · intro hbwOr
                              apply symValOkNet_ite
                              · intro hc2; simp only [Bool.and_eq_true] at hc2
                                apply symValOkNet_ite
                                · intro hokMask
                                  exact qstar_sdpbWr_sound hwf hlowSh hHighSt hst hCondOk hv0Hi h1 h2 hsLt hbwOr hc2.1 hc2.2 hokMask
                                · intro _; exact True.intro
                              · intro _; exact True.intro
                            · intro _; exact True.intro
                          · intro _; exact True.intro
                      | _ => exact True.intro
                    | sdpx9bWr wrs =>
                      cases a2 with
                      | sdpx9bMem isP2 =>
                        cases isP2 with
                        | true => exact True.intro
                        | false =>
                          apply symValOkNet_ite_prop
                          · intro hsLt
                            apply symValOkNet_ite
                            · intro hCea
                              apply symValOkNet_ite
                              · intro hokMask
                                exact qstar_sdpx9bWr_sound hwf hlowSh hHighSt hst hCondOk hv0Hi h1 h2 hsLt hCea hokMask
                              · intro _; exact True.intro
                            · intro _; exact True.intro
                          · intro _; exact True.intro
                      | _ => exact True.intro
                    | promRdOk pidx =>
                      apply symValOkNet_ite_prop
                      · intro hpLt
                        apply symValOkNet_ite
                        · intro hc2; simp only [Bool.and_eq_true] at hc2
                          exact qstar_promRdOk_sound hwf hlowSh hPreW hHighSt hPostW hst hCondOk hv0Hi h1 h2 hpLt hc2.1.1 hc2.1.2 hc2.2
                        · intro _; exact True.intro
                      · intro _; exact True.intro
                    | sdpbRdOk sidx =>
                      apply symValOkNet_ite_prop
                      · intro hsLt
                        apply symValOkNet_ite
                        · intro hc2; simp only [Bool.and_eq_true] at hc2
                          exact qstar_sdpbRdOk_sound hwf hlowSh hPreW hHighSt hPostW hst hCondOk hv0Hi h1 h2 hsLt hc2.1.1 hc2.1.2 hc2.2
                        · intro _; exact True.intro
                      · intro _; exact True.intro
                    | sdpx9bRdOk =>
                      apply symValOkNet_ite_prop
                      · intro hsLt
                        apply symValOkNet_ite
                        · intro hc2; simp only [Bool.and_eq_true] at hc2
                          exact qstar_sdpx9bRdOk_sound hwf hlowSh hPreW hHighSt hPostW hst hCondOk hv0Hi h1 h2 hsLt hc2.1.1 hc2.1.2 hc2.2
                        · intro _; exact True.intro
                      · intro _; exact True.intro
                    | q _ | bits _ _ | signxBits _ _ | multAluOut _ _ _ =>
                      apply symValOkNet_ite
                      · exact hBwFallback
                      · intro _; exact True.intro
                    | x | promRom _ | ram16 _ _ _ | sdpbMem _ _ | sdpx9bMem _ | addr _
                    | memRd _ _ | memRdVec _ | multAluRaw45 _ _ | multAluSignBit _ _
                    | multAluSignX _ _ | multAluExt3 _ _ | multAluXdet _ _ =>
                      apply symValOkNet_ite
                      · exact hBwFallback
                      · intro _; exact True.intro
                  · intro _; exact True.intro
                | one | x | z => exact True.intro
              | x | q _ | signxBits _ _ | promRom _ | ram16 _ _ _ | sdpbMem _ _ | sdpx9bMem _
              | addr _ | memRd _ _ | memRdVec _ | promRdOk _ | sdpbRdOk _ | sdpx9bRdOk
              | ram16Wr _ _ _ _ | sdpbWr _ _ | sdpx9bWr _ | multAluRaw45 _ _ | multAluSignBit _ _
              | multAluSignX _ _ | multAluExt3 _ _ | multAluOut _ _ _ | multAluXdet _ _ => exact True.intro
            · intro hc3; cases hc3

private theorem evalDagSymAuxNet_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hwf : checkNetlistSvexWfNet net roms = true)
    (hlowSh : StateShape net lowSt) (hlowNoZ : StateNoZ lowSt)
    {currRst rx : Bool}
    (hPreW : preW = evalCombAll net lowSt (seedAll net lowSt (svcInputs currRst rx)))
    (hHighSt : highSt = stepSeqEdge net roms lowSt preW false)
    (hPostW : postW = evalCombAll net highSt (seedAll net highSt (svcInputs currRst rx)))
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    (nodes : Array SvexNode) (neededW : Array Nat)
    (symEnv : Std.HashMap String SymVal) (concreteEnv : SvexEnv) (allowPost : Bool)
    (hEnv : ∀ name : String,
      SymValOkNet net roms st lowSt preW highSt postW (symEnv.getD name .x) (concreteEnv name)) :
    ∀ (rem i : Nat) (symAcc : Array SymVal) (valAcc : Array FourVec),
      i + rem = nodes.size →
      symAcc.size = i → valAcc.size = i →
      (∀ j, SymValOkNet net roms st lowSt preW highSt postW (symAcc.getD j .x) (valAcc.getD j FourVec.x)) →
      let symOut := evalDagSymAuxNet net st nodes neededW symEnv allowPost i symAcc
      let valOut := evalDagAux nodes concreteEnv i valAcc
      symOut.size = nodes.size ∧ valOut.size = nodes.size ∧
      ∀ j, SymValOkNet net roms st lowSt preW highSt postW (symOut.getD j .x) (valOut.getD j FourVec.x) := by
  intro rem
  induction rem with
  | zero =>
    intro i symAcc valAcc hsum hsSz hvSz hInv
    have hge : ¬ (i < nodes.size) := by omega
    have hiEq : i = nodes.size := by omega
    unfold evalDagSymAuxNet evalDagAux
    simp only [hge, ↓reduceDIte]
    exact ⟨hsSz.trans hiEq, hvSz.trans hiEq, hInv⟩
  | succ r ih =>
    intro i symAcc valAcc hsum hsSz hvSz hInv
    have hlt : i < nodes.size := by omega
    unfold evalDagSymAuxNet evalDagAux
    simp only [hlt, ↓reduceDIte]
    let svI : SymVal :=
      if neededW.getD i 0 == 0 then .x
      else match nodes[i] with
        | .quote q => .q q
        | .var name => symEnv.getD name .x
        | .call op args =>
          let arg (j : Nat) : SymVal := match args[j]? with | some nid => symAcc.getD nid .x | none => .x
          evalSymCallNet net st allowPost op (arg 0) (arg 1) (arg 2) (arg 3) (neededW.getD i 100000)
    let fvI : FourVec := evalSvexNode concreteEnv valAcc nodes[i]
    have hStepOk : SymValOkNet net roms st lowSt preW highSt postW svI fvI := by
      dsimp only [svI, fvI]
      split
      · trivial
      · cases nodes[i] with
        | quote q => exact FourVec.le_refl q
        | var name => exact hEnv name
        | call op args =>
          have hArg : ∀ k : Nat, SymValOkNet net roms st lowSt preW highSt postW
              (match args[k]? with | some nid => symAcc.getD nid .x | none => .x)
              (match args[k]? with | some nid => valAcc.getD nid FourVec.x | none => FourVec.x) := fun k => by
            cases args[k]? with
            | none => trivial
            | some nid => exact hInv nid
          exact evalSymCallNet_sound hwf hlowSh hlowNoZ hPreW hHighSt hPostW hst allowPost op
            (neededW.getD i 100000) (hArg 0) (hArg 1) (hArg 2) (hArg 3)
    apply ih (i + 1) (symAcc.push svI) (valAcc.push fvI) (by omega) (by simp [hsSz]) (by simp [hvSz])
    intro j
    by_cases hji : j < i
    · have hjs : j < symAcc.size := hsSz ▸ hji
      have hjv : j < valAcc.size := hvSz ▸ hji
      rw [array_getD_pos _ _ _ (by simp; omega), Array.getElem_push_lt hjs,
          array_getD_pos _ _ _ (by simp; omega), Array.getElem_push_lt hjv]
      have hPrev := hInv j
      rwa [array_getD_pos _ _ _ hjs, array_getD_pos _ _ _ hjv] at hPrev
    · by_cases hjeq : j = i
      · subst hjeq
        have h1 : (symAcc.push svI).getD symAcc.size .x = svI := by
          rw [array_getD_pos _ _ _ (by simp), Array.getElem_push_eq]
        have h2 : (valAcc.push fvI).getD valAcc.size FourVec.x = fvI := by
          rw [array_getD_pos _ _ _ (by simp), Array.getElem_push_eq]
        rw [← hsSz, h1, hsSz, ← hvSz, h2]
        exact hStepOk
      · rw [array_getD_neg _ _ _ (by simp [hsSz]; omega)]
        trivial

/-- **Pure-Kernel Topological Symbolic SVEX DAG Soundness (`evalDagSymNet_sound`)**:
    For every node `nid` in `nodes`, `evalDagSymNet` produces a `SymVal` soundly bounding
    the exact ACL2 SVEX evaluation `(evalDag nodes concreteEnv).getD nid FourVec.x`! -/
theorem evalDagSymNet_sound {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hwf : checkNetlistSvexWfNet net roms = true)
    (hlowSh : StateShape net lowSt) (hlowNoZ : StateNoZ lowSt)
    {currRst rx : Bool}
    (hPreW : preW = evalCombAll net lowSt (seedAll net lowSt (svcInputs currRst rx)))
    (hHighSt : highSt = stepSeqEdge net roms lowSt preW false)
    (hPostW : postW = evalCombAll net highSt (seedAll net highSt (svcInputs currRst rx)))
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    (nodes : Array SvexNode) (neededW : Array Nat)
    (symEnv : Std.HashMap String SymVal) (concreteEnv : SvexEnv) (allowPost : Bool)
    (hEnv : ∀ name : String,
      SymValOkNet net roms st lowSt preW highSt postW (symEnv.getD name .x) (concreteEnv name)) :
    let symVals := evalDagSymNet net st nodes neededW symEnv allowPost
    let concreteVals := evalDag nodes concreteEnv
    symVals.size = nodes.size ∧ concreteVals.size = nodes.size ∧
    ∀ nid, SymValOkNet net roms st lowSt preW highSt postW
      (symVals.getD nid .x) (concreteVals.getD nid FourVec.x) :=
  evalDagSymAuxNet_sound hwf hlowSh hlowNoZ hPreW hHighSt hPostW hst nodes neededW
    symEnv concreteEnv allowPost hEnv nodes.size 0
    (Array.mkEmpty nodes.size) (Array.mkEmpty nodes.size) (Nat.zero_add _) rfl rfl
    (fun j => by rw [array_getD_neg _ _ _ (by simp)]; trivial)

end Stories260k.Proof.SvexVerifyBase
