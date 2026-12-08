/-
  Pure-Kernel Soundness of the Truth-Table Reduction Engine (`reduceVarsTT_sound`),
  Combinational Canonicalization (`SpaceTableOkNet`, `buildSpaceTableNet_ok`), and
  Unified Pre/Post + Sequential Transition Tables (`StepTablesOkNet`, `buildStepTablesNet_ok`).

  Every theorem in this file is proved in the pure Lean kernel (zero `sorry`, zero `native_decide`).
-/

import Stories260k.Proof.SvexVerifyBase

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

/-! ## 4. Truth-Table (`reduceVarsTT_sound`), `SpaceTableOk`, & `StepTablesOk` -/

theorem b4OfIdx_b4Idx (b : Bit4) : b4OfIdx (b4Idx b) = b := by
  cases b <;> rfl

theorem b4Idx_lt_4 (b : Bit4) : b4Idx b < 4 := by
  cases b <;> decide

theorem b4LeBool_iff (a b : Bit4) : b4LeBool a b = true ↔ a ≤ b := by
  unfold b4LeBool; cases a <;> cases b <;> decide

/-- Flat truth-table index for a `VarsKey` under valuation `W`. -/
def varsKeyIdx (vk : VarsKey) (W : Nat → Bit4) : Nat :=
  match vk.len with
  | 0 => 0
  | 1 => b4Idx (W vk.v0)
  | 2 => b4Idx (W vk.v0) * 4 + b4Idx (W vk.v1)
  | 3 => (b4Idx (W vk.v0) * 4 + b4Idx (W vk.v1)) * 4 + b4Idx (W vk.v2)
  | _ => ((b4Idx (W vk.v0) * 4 + b4Idx (W vk.v1)) * 4 + b4Idx (W vk.v2)) * 4 + b4Idx (W vk.v3)

theorem evalTT_eq_getD (tt : Array Bit4) (vk : VarsKey) (W : Nat → Bit4) :
    evalTT tt vk W = tt.getD (varsKeyIdx vk W) .x := rfl

theorem varsKeyIdx_lt (vk : VarsKey) (W : Nat → Bit4) :
    varsKeyIdx vk W < pow4 vk.len := by
  have h0 := b4Idx_lt_4 (W vk.v0)
  have h1 := b4Idx_lt_4 (W vk.v1)
  have h2 := b4Idx_lt_4 (W vk.v2)
  have h3 := b4Idx_lt_4 (W vk.v3)
  cases vk with | mk len v0 v1 v2 v3 =>
  dsimp only at h0 h1 h2 h3 ⊢
  match len with
  | 0 => simp [varsKeyIdx, pow4]
  | 1 => simp [varsKeyIdx, pow4]; omega
  | 2 => simp [varsKeyIdx, pow4]; omega
  | 3 => simp [varsKeyIdx, pow4]; omega
  | _ + 4 => simp [varsKeyIdx, pow4]; omega

theorem ttArgVal_varsKeyIdx (vk : VarsKey) (hk : vk.len ≤ 4) (W : Nat → Bit4) (j : Nat) (hj : j < vk.len) :
    ttArgVal vk.len (varsKeyIdx vk W) j = W (vk.get j) := by
  have h0 := b4Idx_lt_4 (W vk.v0)
  have h1 := b4Idx_lt_4 (W vk.v1)
  have h2 := b4Idx_lt_4 (W vk.v2)
  have h3 := b4Idx_lt_4 (W vk.v3)
  unfold ttArgVal varsKeyIdx VarsKey.get
  match hlen : vk.len with
  | 0 => omega
  | 1 =>
    match j with
    | 0 => simp [pow4, Nat.mod_eq_of_lt h0, b4OfIdx_b4Idx]
    | _ + 1 => omega
  | 2 =>
    match j with
    | 0 =>
      have : (b4Idx (W vk.v0) * 4 + b4Idx (W vk.v1)) / 4 % 4 = b4Idx (W vk.v0) := by omega
      simp [pow4, this, b4OfIdx_b4Idx]
    | 1 =>
      have : (b4Idx (W vk.v0) * 4 + b4Idx (W vk.v1)) % 4 = b4Idx (W vk.v1) := by omega
      simp [pow4, this, b4OfIdx_b4Idx]
    | _ + 2 => omega
  | 3 =>
    match j with
    | 0 =>
      have : ((b4Idx (W vk.v0) * 4 + b4Idx (W vk.v1)) * 4 + b4Idx (W vk.v2)) / 16 % 4 = b4Idx (W vk.v0) := by omega
      simp [pow4, this, b4OfIdx_b4Idx]
    | 1 =>
      have : ((b4Idx (W vk.v0) * 4 + b4Idx (W vk.v1)) * 4 + b4Idx (W vk.v2)) / 4 % 4 = b4Idx (W vk.v1) := by omega
      simp [pow4, this, b4OfIdx_b4Idx]
    | 2 =>
      have : ((b4Idx (W vk.v0) * 4 + b4Idx (W vk.v1)) * 4 + b4Idx (W vk.v2)) % 4 = b4Idx (W vk.v2) := by omega
      simp [pow4, this, b4OfIdx_b4Idx]
    | _ + 3 => omega
  | 4 =>
    match j with
    | 0 =>
      have : (((b4Idx (W vk.v0) * 4 + b4Idx (W vk.v1)) * 4 + b4Idx (W vk.v2)) * 4 + b4Idx (W vk.v3)) / 64 % 4 = b4Idx (W vk.v0) := by omega
      simp [pow4, this, b4OfIdx_b4Idx]
    | 1 =>
      have : (((b4Idx (W vk.v0) * 4 + b4Idx (W vk.v1)) * 4 + b4Idx (W vk.v2)) * 4 + b4Idx (W vk.v3)) / 16 % 4 = b4Idx (W vk.v1) := by omega
      simp [pow4, this, b4OfIdx_b4Idx]
    | 2 =>
      have : (((b4Idx (W vk.v0) * 4 + b4Idx (W vk.v1)) * 4 + b4Idx (W vk.v2)) * 4 + b4Idx (W vk.v3)) / 4 % 4 = b4Idx (W vk.v2) := by omega
      simp [pow4, this, b4OfIdx_b4Idx]
    | 3 =>
      have : (((b4Idx (W vk.v0) * 4 + b4Idx (W vk.v1)) * 4 + b4Idx (W vk.v2)) * 4 + b4Idx (W vk.v3)) % 4 = b4Idx (W vk.v3) := by omega
      simp [pow4, this, b4OfIdx_b4Idx]
    | _ + 4 => omega
  | _ + 5 => omega

theorem varsKey_ofSortedList_len {xs : List Nat} {vk : VarsKey}
    (h : VarsKey.ofSortedList xs = some vk) :
    ∃ hlen : vk.len = xs.length, vk.len ≤ 4 ∧
    (∀ j (hj : j < vk.len), vk.get j = xs[j]'(hlen ▸ hj)) := by
  unfold VarsKey.ofSortedList at h
  match xs with
  | [] => cases h; exact ⟨rfl, Nat.zero_le 4, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | [a] => cases h; exact ⟨rfl, show 1 ≤ 4 by decide, fun j hj => by match j with | 0 => rfl | _ + 1 => exfalso; dsimp only at hj; omega⟩
  | [a, b] => cases h; exact ⟨rfl, show 2 ≤ 4 by decide, fun j hj => by match j with | 0 => rfl | 1 => rfl | _ + 2 => exfalso; dsimp only at hj; omega⟩
  | [a, b, c] => cases h; exact ⟨rfl, show 3 ≤ 4 by decide, fun j hj => by match j with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => exfalso; dsimp only at hj; omega⟩
  | [a, b, c, d] => cases h; exact ⟨rfl, show 4 ≤ 4 by decide, fun j hj => by match j with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => exfalso; dsimp only at hj; omega⟩
  | _ :: _ :: _ :: _ :: _ :: _ => cases h

theorem varsKey_ofSortedList_nodup {xs : List Nat} {vk : VarsKey}
    (hnd : xs.Nodup) (h : VarsKey.ofSortedList xs = some vk) :
    ∀ i j, i < vk.len → j < vk.len → i ≠ j → vk.get i ≠ vk.get j := by
  rcases varsKey_ofSortedList_len h with ⟨hlen, _, hget⟩
  intro i j hi hj hne heq
  rw [hget i hi, hget j hj] at heq
  have hp := List.pairwise_iff_getElem.mp hnd
  by_cases hlt : i < j
  · exact hp i j (hlen ▸ hi) (hlen ▸ hj) hlt heq
  · exact hp j i (hlen ▸ hj) (hlen ▸ hi) (by omega) heq.symm

/-- If `ttVarUsed tt k j = false`, zeroing out digit `j` of any `idx < pow4 k` does not change `tt.getD idx .x`. -/
theorem ttVarUsed_false_eq (tt : Array Bit4) (k j : Nat) (_hk : k ≤ 4) (_hj : j < k)
    (h : ttVarUsed tt k j = false) (idx : Nat) (hidx : idx < pow4 k) :
    let stride := pow4 (k - 1 - j)
    let d := (idx / stride) % 4
    tt.getD idx .x = tt.getD (idx - d * stride) .x := by
  unfold ttVarUsed at h
  dsimp only at h ⊢
  let stride := pow4 (k - 1 - j)
  let n := pow4 k
  have hgo : ∀ m, ttVarUsed.go tt stride n m = false →
      ∀ b, m ≤ b → b < n → (b / stride) % 4 = 0 →
        tt.getD (b + stride) .x = tt.getD b .x ∧
        tt.getD (b + 2 * stride) .x = tt.getD b .x ∧
        tt.getD (b + 3 * stride) .x = tt.getD b .x := by
    intro m
    induction hd : n - m generalizing m with
    | zero => intro _ b hmb hbn; omega
    | succ d ih =>
      have hm : m < n := by omega
      intro hgf b hmb hbn hmod
      unfold ttVarUsed.go at hgf; simp only [hm, ↓reduceIte] at hgf
      by_cases hbm : b = m
      · subst hbm
        simp only [hmod, beq_self_eq_true, ↓reduceIte] at hgf
        split at hgf
        · cases hgf
        · rename_i hnot
          have h1 : (tt.getD (b + stride) .x != tt.getD b .x ||
                     tt.getD (b + 2 * stride) .x != tt.getD b .x ||
                     tt.getD (b + 3 * stride) .x != tt.getD b .x) = false := by
            cases hc : (tt.getD (b + stride) .x != tt.getD b .x ||
                        tt.getD (b + 2 * stride) .x != tt.getD b .x ||
                        tt.getD (b + 3 * stride) .x != tt.getD b .x)
            · rfl
            · exact absurd hc hnot
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1
          exact ⟨h1.1.1, h1.1.2, h1.2⟩
      · split at hgf
        · split at hgf
          · cases hgf
          · exact ih (m + 1) (by omega) hgf b (by omega) hbn hmod
        · exact ih (m + 1) (by omega) hgf b (by omega) hbn hmod
  have hstrPos : 0 < stride := by
    dsimp only [stride]; match k - 1 - j with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | _ + 4 => simp [pow4]
  let d := (idx / stride) % 4
  let base := idx - d * stride
  have hdLt : d < 4 := Nat.mod_lt _ (by omega)
  have hle : d * stride ≤ idx := by
    have h1 : d ≤ idx / stride := Nat.mod_le _ _
    exact Nat.le_trans (Nat.mul_le_mul_right stride h1) (Nat.div_mul_le_self idx stride)
  have hbaseLt : base < n := by omega
  have hbaseMod : (base / stride) % 4 = 0 := by
    have hdiv : base / stride = idx / stride - d := by
      show (idx - d * stride) / stride = idx / stride - d
      rw [Nat.mul_comm d stride, Nat.sub_mul_div]
    rw [hdiv]; omega
  have hbaseEq := hgo 0 h base (Nat.zero_le _) hbaseLt hbaseMod
  have hidxEq : idx = base + d * stride := by omega
  change tt.getD idx .x = tt.getD base .x
  rw [hidxEq]
  have hdCases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hdCases with hd0 | hd1 | hd2 | hd3
  · simp [hd0]
  · rw [hd1, Nat.one_mul]; exact hbaseEq.1
  · rw [hd2]; exact hbaseEq.2.1
  · rw [hd3]; exact hbaseEq.2.2

/-- **Pure-Kernel Truth-Table Variable Reduction Soundness (`reduceVarsTT_sound`)**:
    For ANY `vk` with `vk.len ≤ 4`, ANY `tt`, and ANY valuation `W`,
    eliminating irrelevant variables preserves `evalTT` EXACTLY! -/
theorem reduceVarsTT_sound (vk : VarsKey) (hk : vk.len ≤ 4) (tt : Array Bit4) (W : Nat → Bit4) :
    let (rvk, rtt) := reduceVarsTT vk tt
    rvk.len ≤ 4 ∧
    (∀ j, j < rvk.len → ∃ p < vk.len, rvk.get j = vk.get p) ∧
    evalTT rtt rvk W = evalTT tt vk W := by
  unfold reduceVarsTT
  dsimp only
  generalize hkp : (List.range vk.len).filter (fun j => ttVarUsed tt vk.len j) = keepPos
  split
  · exact ⟨hk, fun j hj => ⟨j, hj, rfl⟩, rfl⟩
  · have hlenLe : keepPos.length ≤ vk.len := by
      rw [← hkp]; simpa using List.length_filter_le (fun j => ttVarUsed tt vk.len j) (List.range vk.len)
    have hlenLe4 : keepPos.length ≤ 4 := Nat.le_trans hlenLe hk
    have hsome : ∃ rvk, VarsKey.ofSortedList (keepPos.map (vk.get ·)) = some rvk := by
      have hml : (keepPos.map (vk.get ·)).length ≤ 4 := by simpa using hlenLe4
      match hl : keepPos.map (vk.get ·) with
      | [] => exact ⟨_, rfl⟩
      | [a] => exact ⟨_, rfl⟩
      | [a, b] => exact ⟨_, rfl⟩
      | [a, b, c] => exact ⟨_, rfl⟩
      | [a, b, c, d] => exact ⟨_, rfl⟩
      | _ :: _ :: _ :: _ :: _ :: _ => simp [hl] at hml
    rcases hsome with ⟨rvk, hrvk⟩
    rw [hrvk]
    simp only [Option.getD_some]
    rcases varsKey_ofSortedList_len hrvk with ⟨hrLen, hrLe4, hrGet⟩
    have hrLen' : rvk.len = keepPos.length := by simpa using hrLen
    have hKeepLt : ∀ p ∈ keepPos, p < vk.len := fun p hp => by
      rw [← hkp] at hp; exact List.mem_range.mp (List.mem_filter.mp hp).1
    refine ⟨hrLe4, fun j hj => ?_, ?_⟩
    · have hj2 : j < keepPos.length := hrLen' ▸ hj
      refine ⟨keepPos[j], hKeepLt _ (List.getElem_mem hj2), ?_⟩
      rw [hrGet j hj]; simp
    · -- Prove `evalTT (projectTT tt vk.len keepPos) rvk W = evalTT tt vk W`
      have hidxLt : varsKeyIdx rvk W < pow4 keepPos.length := by
        rw [← hrLen']; exact varsKeyIdx_lt rvk W
      unfold evalTT projectTT
      change (Array.ofFn (n := pow4 keepPos.length) _).getD (varsKeyIdx rvk W) .x = tt.getD (varsKeyIdx vk W) .x
      rw [array_getD_pos _ _ _ (by simp [hidxLt]), Array.getElem_ofFn]
      -- Show `projectTT.buildIdx 0 keepPos 0 = ∑_{p ∈ keepPos} b4Idx(W (vk.get p)) * pow4(vk.len - 1 - p)`
      have hBuild : ∀ (pos : Nat) (ps : List Nat) (acc : Nat)
          (hlen : pos + ps.length = keepPos.length),
          (∀ t (ht : t < ps.length), ps[t] = keepPos[pos + t]'(by omega)) →
          projectTT.buildIdx vk.len keepPos.length (pow4 keepPos.length) ⟨varsKeyIdx rvk W, hidxLt⟩ pos ps acc =
            acc + ps.foldl (fun s oldJ => s + b4Idx (W (vk.get oldJ)) * pow4 (vk.len - 1 - oldJ)) 0 := by
        intro pos ps
        induction ps generalizing pos with
        | nil => intro acc _ _; simp [projectTT.buildIdx]
        | cons oldJ rest ih =>
          intro acc hlen hmatch
          unfold projectTT.buildIdx
          have hposLt : pos < rvk.len := by rw [hrLen']; simp at hlen; omega
          have hdig : (varsKeyIdx rvk W / pow4 (keepPos.length - 1 - pos)) % 4 = b4Idx (W (vk.get oldJ)) := by
            have h1 := ttArgVal_varsKeyIdx rvk hrLe4 W pos hposLt
            unfold ttArgVal at h1
            rw [hrLen'] at h1
            have hgetJ : rvk.get pos = vk.get oldJ := by
              rw [hrGet pos hposLt]
              have h0 := hmatch 0 (by simp)
              simp only [List.getElem_cons_zero, Nat.add_zero] at h0
              simp [h0]
            rw [hgetJ] at h1
            have hlt4 : (varsKeyIdx rvk W / pow4 (keepPos.length - 1 - pos)) % 4 < 4 := Nat.mod_lt _ (by omega)
            have hlt4b := b4Idx_lt_4 (W (vk.get oldJ))
            have hbw0 : W (vk.get oldJ) = b4OfIdx (b4Idx (W (vk.get oldJ))) := (b4OfIdx_b4Idx _).symm
            match hd1 : (varsKeyIdx rvk W / pow4 (keepPos.length - 1 - pos)) % 4,
                  hd2 : b4Idx (W (vk.get oldJ)) with
            | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
            | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
              rw [hd1] at h1; rw [hd2] at hbw0; rw [hbw0] at h1; exact absurd h1 (by decide)
            | _ + 4, _ => omega
            | _, _ + 4 => omega
          rw [hdig]
          rw [ih (pos + 1) _ (by simp only [List.length_cons] at hlen; omega) (fun t ht => by
            have := hmatch (t + 1) (by simp only [List.length_cons]; omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 t] using this)]
          have hfl : ∀ (ls : List Nat) (a : Nat),
              ls.foldl (fun s x => s + b4Idx (W (vk.get x)) * pow4 (vk.len - 1 - x)) a =
              a + ls.foldl (fun s x => s + b4Idx (W (vk.get x)) * pow4 (vk.len - 1 - x)) 0 := by
            intro ls; induction ls with
            | nil => intro a; simp
            | cons y ys ihy =>
              intro a; simp only [List.foldl_cons, Nat.zero_add]
              let c := b4Idx (W (vk.get y)) * pow4 (vk.len - 1 - y)
              change ys.foldl (fun s x => s + b4Idx (W (vk.get x)) * pow4 (vk.len - 1 - x)) (a + c) =
                a + ys.foldl (fun s x => s + b4Idx (W (vk.get x)) * pow4 (vk.len - 1 - x)) c
              rw [ihy (a + c), ihy c]; omega
          simp only [List.foldl_cons, Nat.zero_add]
          rw [hfl rest (b4Idx (W (vk.get oldJ)) * pow4 (vk.len - 1 - oldJ))]; omega
      rw [hBuild 0 keepPos 0 (by simp) (fun t _ => by simp)]
      simp only [Nat.zero_add]
      rw [← hkp]
      have hstepDrop : ∀ (j : Nat), j < vk.len → ttVarUsed tt vk.len j = false →
          ∀ idx, idx < pow4 vk.len →
            tt.getD (idx - ((idx / pow4 (vk.len - 1 - j)) % 4) * pow4 (vk.len - 1 - j)) .x = tt.getD idx .x :=
        fun j hj hfalse idx hlt => (ttVarUsed_false_eq tt vk.len j hk hj hfalse idx hlt).symm
      have hb0 := b4Idx_lt_4 (W vk.v0)
      have hb1 := b4Idx_lt_4 (W vk.v1)
      have hb2 := b4Idx_lt_4 (W vk.v2)
      have hb3 := b4Idx_lt_4 (W vk.v3)
      match hk0 : vk.len with
      | 0 =>
        simp [hk0, varsKeyIdx]
      | 1 =>
        have hRange : List.range 1 = [0] := rfl
        simp only [hRange, List.filter_cons, List.filter_nil]
        cases hu0 : ttVarUsed tt 1 0 with
        | true =>
          simp only [↓reduceIte, List.foldl_cons, List.foldl_nil, Nat.zero_add, VarsKey.get, pow4, Nat.mul_one]
          simp [varsKeyIdx, hk0]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_nil]
          have h0 := hstepDrop 0 (by omega) (hk0 ▸ hu0) (varsKeyIdx vk W) (hk0 ▸ varsKeyIdx_lt vk W)
          simpa [varsKeyIdx, hk0, pow4, Nat.mod_eq_of_lt hb0] using h0
      | 2 =>
        have hRange : List.range 2 = [0, 1] := rfl
        simp only [hRange, List.filter_cons, List.filter_nil]
        let d0 := b4Idx (W vk.v0)
        let d1 := b4Idx (W vk.v1)
        have hv2 : varsKeyIdx vk W = d0 * 4 + d1 := by simp [varsKeyIdx, hk0, d0, d1]
        rw [hv2]
        have hd0 := fun (hf : ttVarUsed tt 2 0 = false) (a b : Nat) (ha : a < 4) (hb : b < 4) => by
          have h := hstepDrop 0 (by omega) (hk0 ▸ hf) (a * 4 + b) (by rw [hk0]; simp [pow4]; omega)
          have hidx : a * 4 + b - (a * 4 + b) / pow4 (vk.len - 1 - 0) % 4 * pow4 (vk.len - 1 - 0) = b := by
            rw [hk0]; simp only [pow4]; omega
          rw [hidx] at h; exact h
        have hd1 := fun (hf : ttVarUsed tt 2 1 = false) (a b : Nat) (ha : a < 4) (hb : b < 4) => by
          have h := hstepDrop 1 (by omega) (hk0 ▸ hf) (a * 4 + b) (by rw [hk0]; simp [pow4]; omega)
          have hidx : a * 4 + b - (a * 4 + b) / pow4 (vk.len - 1 - 1) % 4 * pow4 (vk.len - 1 - 1) = a * 4 := by
            rw [hk0]; simp only [pow4]; omega
          rw [hidx] at h; exact h
        cases hu0 : ttVarUsed tt 2 0 <;> cases hu1 : ttVarUsed tt 2 1 <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil, Nat.zero_add,
                     VarsKey.get, pow4, Nat.mul_one, d0, d1]
        · have e1 := hd0 hu0 d0 d1 hb0 hb1
          have e2 := hd1 hu1 0 d1 (by omega) hb1
          simp only [Nat.zero_mul, Nat.zero_add] at e2
          exact e2.trans e1
        · exact hd0 hu0 d0 d1 hb0 hb1
        · exact hd1 hu1 d0 d1 hb0 hb1
      | 3 =>
        have hRange : List.range 3 = [0, 1, 2] := rfl
        simp only [hRange, List.filter_cons, List.filter_nil]
        let d0 := b4Idx (W vk.v0)
        let d1 := b4Idx (W vk.v1)
        let d2 := b4Idx (W vk.v2)
        have hv3 : varsKeyIdx vk W = (d0 * 4 + d1) * 4 + d2 := by simp [varsKeyIdx, hk0, d0, d1, d2]
        rw [hv3]
        have hd0 := fun (hf : ttVarUsed tt 3 0 = false) (a b c : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4) => by
          have h := hstepDrop 0 (by omega) (hk0 ▸ hf) ((a * 4 + b) * 4 + c) (by rw [hk0]; simp [pow4]; omega)
          have hidx : (a * 4 + b) * 4 + c - ((a * 4 + b) * 4 + c) / pow4 (vk.len - 1 - 0) % 4 * pow4 (vk.len - 1 - 0) = b * 4 + c := by
            rw [hk0]; simp only [pow4]; omega
          rw [hidx] at h; exact h
        have hd1 := fun (hf : ttVarUsed tt 3 1 = false) (a b c : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4) => by
          have h := hstepDrop 1 (by omega) (hk0 ▸ hf) ((a * 4 + b) * 4 + c) (by rw [hk0]; simp [pow4]; omega)
          have hidx : (a * 4 + b) * 4 + c - ((a * 4 + b) * 4 + c) / pow4 (vk.len - 1 - 1) % 4 * pow4 (vk.len - 1 - 1) = a * 16 + c := by
            rw [hk0]; simp only [pow4]; omega
          rw [hidx] at h; exact h
        have hd2 := fun (hf : ttVarUsed tt 3 2 = false) (a b c : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4) => by
          have h := hstepDrop 2 (by omega) (hk0 ▸ hf) ((a * 4 + b) * 4 + c) (by rw [hk0]; simp [pow4]; omega)
          have hidx : (a * 4 + b) * 4 + c - ((a * 4 + b) * 4 + c) / pow4 (vk.len - 1 - 2) % 4 * pow4 (vk.len - 1 - 2) = (a * 4 + b) * 4 := by
            rw [hk0]; simp only [pow4]; omega
          rw [hidx] at h; exact h
        cases hu0 : ttVarUsed tt 3 0 <;> cases hu1 : ttVarUsed tt 3 1 <;> cases hu2 : ttVarUsed tt 3 2 <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil, Nat.zero_add,
                     VarsKey.get, pow4, Nat.mul_one, d0, d1, d2]
        · have e1 := hd0 hu0 d0 d1 d2 hb0 hb1 hb2
          have e2 := hd1 hu1 0 d1 d2 (by omega) hb1 hb2
          have e3 := hd2 hu2 0 0 d2 (by omega) (by omega) hb2
          simp only [Nat.zero_mul, Nat.zero_add] at e2 e3
          exact e3.trans (e2.trans e1)
        · have e1 := hd0 hu0 d0 d1 d2 hb0 hb1 hb2
          have e2 := hd1 hu1 0 d1 d2 (by omega) hb1 hb2
          simp only [Nat.zero_mul, Nat.zero_add] at e2
          exact e2.trans e1
        · have e1 := hd0 hu0 d0 d1 d2 hb0 hb1 hb2
          have e2 := hd2 hu2 0 d1 d2 (by omega) hb1 hb2
          simp only [Nat.zero_mul, Nat.zero_add] at e2
          exact e2.trans e1
        · exact hd0 hu0 d0 d1 d2 hb0 hb1 hb2
        · have e1 := hd1 hu1 d0 d1 d2 hb0 hb1 hb2
          have e2 := hd2 hu2 d0 0 d2 hb0 (by omega) hb2
          have h1 : (d0 * 4 + 0) * 4 = d0 * 16 := by omega
          rw [h1] at e2; exact e2.trans e1
        · exact hd1 hu1 d0 d1 d2 hb0 hb1 hb2
        · have e := hd2 hu2 d0 d1 d2 hb0 hb1 hb2
          have h1 : d0 * 16 + d1 * 4 = (d0 * 4 + d1) * 4 := by omega
          rw [h1]; exact e
        · congr 1; omega
      | 4 =>
        have hRange : List.range 4 = [0, 1, 2, 3] := rfl
        simp only [hRange, List.filter_cons, List.filter_nil]
        let d0 := b4Idx (W vk.v0)
        let d1 := b4Idx (W vk.v1)
        let d2 := b4Idx (W vk.v2)
        let d3 := b4Idx (W vk.v3)
        have hv4 : varsKeyIdx vk W = ((d0 * 4 + d1) * 4 + d2) * 4 + d3 := by simp [varsKeyIdx, hk0, d0, d1, d2, d3]
        rw [hv4]
        have hd0 := fun (hf : ttVarUsed tt 4 0 = false) (a b c e : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4) (he : e < 4) => by
          have h := hstepDrop 0 (by omega) (hk0 ▸ hf) (((a * 4 + b) * 4 + c) * 4 + e) (by rw [hk0]; simp [pow4]; omega)
          have hidx : ((a * 4 + b) * 4 + c) * 4 + e - (((a * 4 + b) * 4 + c) * 4 + e) / pow4 (vk.len - 1 - 0) % 4 * pow4 (vk.len - 1 - 0) = ((0 * 4 + b) * 4 + c) * 4 + e := by
            rw [hk0]; simp only [pow4]; omega
          rw [hidx] at h; exact h
        have hd1 := fun (hf : ttVarUsed tt 4 1 = false) (a b c e : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4) (he : e < 4) => by
          have h := hstepDrop 1 (by omega) (hk0 ▸ hf) (((a * 4 + b) * 4 + c) * 4 + e) (by rw [hk0]; simp [pow4]; omega)
          have hidx : ((a * 4 + b) * 4 + c) * 4 + e - (((a * 4 + b) * 4 + c) * 4 + e) / pow4 (vk.len - 1 - 1) % 4 * pow4 (vk.len - 1 - 1) = ((a * 4 + 0) * 4 + c) * 4 + e := by
            rw [hk0]; simp only [pow4]; omega
          rw [hidx] at h; exact h
        have hd2 := fun (hf : ttVarUsed tt 4 2 = false) (a b c e : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4) (he : e < 4) => by
          have h := hstepDrop 2 (by omega) (hk0 ▸ hf) (((a * 4 + b) * 4 + c) * 4 + e) (by rw [hk0]; simp [pow4]; omega)
          have hidx : ((a * 4 + b) * 4 + c) * 4 + e - (((a * 4 + b) * 4 + c) * 4 + e) / pow4 (vk.len - 1 - 2) % 4 * pow4 (vk.len - 1 - 2) = ((a * 4 + b) * 4 + 0) * 4 + e := by
            rw [hk0]; simp only [pow4]; omega
          rw [hidx] at h; exact h
        have hd3 := fun (hf : ttVarUsed tt 4 3 = false) (a b c e : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4) (he : e < 4) => by
          have h := hstepDrop 3 (by omega) (hk0 ▸ hf) (((a * 4 + b) * 4 + c) * 4 + e) (by rw [hk0]; simp [pow4]; omega)
          have hidx : ((a * 4 + b) * 4 + c) * 4 + e - (((a * 4 + b) * 4 + c) * 4 + e) / pow4 (vk.len - 1 - 3) % 4 * pow4 (vk.len - 1 - 3) = ((a * 4 + b) * 4 + c) * 4 + 0 := by
            rw [hk0]; simp only [pow4]; omega
          rw [hidx] at h; exact h
        let f0 := if ttVarUsed tt 4 0 then d0 else 0
        let f1 := if ttVarUsed tt 4 1 then d1 else 0
        let f2 := if ttVarUsed tt 4 2 then d2 else 0
        let f3 := if ttVarUsed tt 4 3 then d3 else 0
        have hf0 : f0 < 4 := by dsimp only [f0]; split <;> omega
        have hf1 : f1 < 4 := by dsimp only [f1]; split <;> omega
        have hf2 : f2 < 4 := by dsimp only [f2]; split <;> omega
        have hf3 : f3 < 4 := by dsimp only [f3]; split <;> omega
        have hs0 : tt.getD (((f0 * 4 + d1) * 4 + d2) * 4 + d3) .x = tt.getD (((d0 * 4 + d1) * 4 + d2) * 4 + d3) .x := by
          dsimp only [f0]; cases h0 : ttVarUsed tt 4 0
          · exact hd0 h0 d0 d1 d2 d3 hb0 hb1 hb2 hb3
          · rfl
        have hs1 : tt.getD (((f0 * 4 + f1) * 4 + d2) * 4 + d3) .x = tt.getD (((f0 * 4 + d1) * 4 + d2) * 4 + d3) .x := by
          dsimp only [f1]; cases h1 : ttVarUsed tt 4 1
          · exact hd1 h1 f0 d1 d2 d3 hf0 hb1 hb2 hb3
          · rfl
        have hs2 : tt.getD (((f0 * 4 + f1) * 4 + f2) * 4 + d3) .x = tt.getD (((f0 * 4 + f1) * 4 + d2) * 4 + d3) .x := by
          dsimp only [f2]; cases h2 : ttVarUsed tt 4 2
          · exact hd2 h2 f0 f1 d2 d3 hf0 hf1 hb2 hb3
          · rfl
        have hs3 : tt.getD (((f0 * 4 + f1) * 4 + f2) * 4 + f3) .x = tt.getD (((f0 * 4 + f1) * 4 + f2) * 4 + d3) .x := by
          dsimp only [f3]; cases h3 : ttVarUsed tt 4 3
          · exact hd3 h3 f0 f1 f2 d3 hf0 hf1 hf2 hb3
          · rfl
        have hchain := hs3.trans (hs2.trans (hs1.trans hs0))
        rw [← hchain]; congr 1
        dsimp only [f0, f1, f2, f3]
        cases ttVarUsed tt 4 0 <;> cases ttVarUsed tt 4 1 <;> cases ttVarUsed tt 4 2 <;> cases ttVarUsed tt 4 3 <;>
          simp [VarsKey.get, pow4, d0, d1, d2, d3] <;> omega
      | _ + 5 => omega

theorem ttLeBool_sound (tt1 tt2 : Array Bit4) (vk : VarsKey) (W : Nat → Bit4)
    (hsz : tt1.size = pow4 vk.len) (h : ttLeBool tt1 tt2 = true) :
    evalTT tt1 vk W ≤ evalTT tt2 vk W := by
  unfold ttLeBool at h
  split at h
  · cases h
  · have hgo : ∀ i, ttLeBool.go tt1 tt2 i = true → ∀ j (hj : j < tt1.size), i ≤ j → tt1[j] ≤ tt2.getD j .x := by
      intro i
      induction hd : tt1.size - i generalizing i with
      | zero => intro _ j hj hij; omega
      | succ d ih =>
        have hi : i < tt1.size := by omega
        intro h1 j hj hij
        unfold ttLeBool.go at h1; simp only [hi, ↓reduceDIte] at h1
        split at h1
        · rename_i hle
          by_cases hji : j = i
          · subst hji; exact (b4LeBool_iff _ _).mp hle
          · exact ih (i + 1) (by omega) h1 j hj (by omega)
        · cases h1
    have hidxLt : varsKeyIdx vk W < tt1.size := hsz ▸ varsKeyIdx_lt vk W
    rw [evalTT_eq_getD, evalTT_eq_getD]
    have h1 := hgo 0 h (varsKeyIdx vk W) hidxLt (Nat.zero_le _)
    simpa [Array.getD, hidxLt] using h1

theorem evalTT_ttId4 (w : Nat) (W : Nat → Bit4) :
    evalTT ttId4 ⟨1, w, 0, 0, 0⟩ W = W w := by
  unfold evalTT ttId4
  cases W w <;> rfl

theorem evalTT_shift (tt : Array Bit4) (vk : VarsKey) (hk : vk.len ≤ 4) (off : Nat)
    (W1 W2 : Nat → Bit4) (hagree : ∀ j, j < vk.len → W2 (vk.get j + off) = W1 (vk.get j)) :
    evalTT tt (vk.shift off) W2 = evalTT tt vk W1 := by
  unfold evalTT VarsKey.shift
  match hlen : vk.len with
  | 0 => rfl
  | 1 =>
    have h0 := hagree 0 (by omega); simp only [VarsKey.get] at h0; simp [h0]
  | 2 =>
    have h0 := hagree 0 (by omega); have h1 := hagree 1 (by omega)
    simp only [VarsKey.get] at h0 h1; simp [h0, h1]
  | 3 =>
    have h0 := hagree 0 (by omega); have h1 := hagree 1 (by omega); have h2 := hagree 2 (by omega)
    simp only [VarsKey.get] at h0 h1 h2; simp [h0, h1, h2]
  | 4 =>
    have h0 := hagree 0 (by omega); have h1 := hagree 1 (by omega)
    have h2 := hagree 2 (by omega); have h3 := hagree 3 (by omega)
    simp only [VarsKey.get] at h0 h1 h2 h3; simp [h0, h1, h2, h3]
  | _ + 5 => omega

/-! ### `SpaceTableOk` & `StepTablesOk` Soundness -/

def evalResWire (W : Nat → Bit4) (off : Nat := 0) : ResWire → Bit4
  | .const b => b
  | .wire w  => W (w + off)

/-- Generic soundness invariant for a `SpaceTable` (`preTbl` or `postTbl`) over wire array `W`. -/
structure SpaceTableOkNet (net : Netlist) (tbl : SpaceTable) (W : Array Bit4) : Prop where
  hConstSz : tbl.constMap.size = net.numWires
  hCanonSz : tbl.canonMap.size = net.numWires
  hConst   : ∀ w c, tbl.constMap.getD w none = some c → W.getD w .x = c
  hCanonLt : ∀ w, w < net.numWires → tbl.canonMap.getD w w < net.numWires
  hCanonEq : ∀ w, W.getD w .x = W.getD (tbl.canonMap.getD w w) .x
  hTT      : ∀ vk tt outW, tbl.ttToWire.get? (vk, tt) = some outW →
    vk.len ≤ 4 ∧ tt.size = pow4 vk.len ∧ outW < net.numWires ∧
    (∀ j, j < vk.len → vk.get j < net.numWires) ∧
    W.getD outW .x = evalTT tt vk (fun u => W.getD u .x)
  hByVars  : ∀ vk lst, tbl.byVars.get? vk = some lst →
    vk.len ≤ 4 ∧
    (∀ j, j < vk.len → vk.get j < net.numWires) ∧
    ∀ p ∈ lst.toList, p.2.size = pow4 vk.len ∧ p.1 < net.numWires ∧
      W.getD p.1 .x = evalTT p.2 vk (fun u => W.getD u .x)

abbrev SpaceTableOk (tbl : SpaceTable) (W : Array Bit4) : Prop :=
  SpaceTableOkNet serviceNetlist tbl W

theorem spaceTable_resolve_eq {net : Netlist} {tbl : SpaceTable} {W : Array Bit4}
    (h : SpaceTableOkNet net tbl W) (w : Nat) :
    evalResWire (fun u => W.getD u .x) 0 (tbl.resolve w) = W.getD w .x := by
  unfold SpaceTable.resolve
  dsimp only
  have hc := h.hCanonEq w
  cases hcm : tbl.constMap.getD (tbl.canonMap.getD w w) none with
  | some c =>
    dsimp only [evalResWire]
    rw [hc, h.hConst _ c hcm]
  | none =>
    dsimp only [evalResWire]; rw [Nat.add_zero, ← hc]

theorem spaceTable_resolve_lt {net : Netlist} {tbl : SpaceTable} {W : Array Bit4}
    (h : SpaceTableOkNet net tbl W)
    {w cw : Nat} (hw : w < net.numWires) (hr : tbl.resolve w = .wire cw) :
    cw < net.numWires := by
  unfold SpaceTable.resolve at hr
  dsimp only at hr
  cases hcm : tbl.constMap.getD (tbl.canonMap.getD w w) none with
  | some c => rw [hcm] at hr; cases hr
  | none =>
    rw [hcm] at hr
    cases hr
    exact h.hCanonLt w hw

private theorem insertSorted_mem (x : Nat) (xs : List Nat) (y : Nat) :
    y ∈ registerGateOut.insertSorted x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [registerGateOut.insertSorted]
  | cons z zs ih =>
    unfold registerGateOut.insertSorted
    split
    · rename_i heq; have hEq : x = z := beq_iff_eq.mp heq; subst hEq
      simp only [List.mem_cons]; constructor
      · intro h; exact Or.inr h
      · rintro (rfl | h); exact Or.inl rfl; exact h
    · split
      · simp only [List.mem_cons]
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)

private theorem insertSorted_sorted_nodup (x : Nat) (xs : List Nat)
    (h : xs.Pairwise (· < ·)) : (registerGateOut.insertSorted x xs).Pairwise (· < ·) := by
  induction xs with
  | nil => exact List.pairwise_singleton _ _
  | cons z zs ih =>
    unfold registerGateOut.insertSorted
    rcases List.pairwise_cons.mp h with ⟨hz, hzs⟩
    split
    · exact h
    · split
      · rename_i hlt
        exact List.pairwise_cons.mpr ⟨fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hlt
          · exact Nat.lt_trans hlt (hz y hy'), h⟩
      · rename_i hne hnotlt
        have hzx : z < x := by
          have : x ≠ z := fun heq => hne (beq_iff_eq.mpr heq)
          omega
        exact List.pairwise_cons.mpr ⟨fun y hy => by
          rcases (insertSorted_mem x zs y).mp hy with rfl | hy'
          · exact hzx
          · exact hz y hy', ih hzs⟩

private theorem foldl_insertSorted_spec (xs : List Nat) :
    let ys := xs.foldl (fun acc w => registerGateOut.insertSorted w acc) []
    ys.Pairwise (· < ·) ∧ ∀ w, w ∈ ys ↔ w ∈ xs := by
  have hAux : ∀ (ls init : List Nat), init.Pairwise (· < ·) →
      let ys := ls.foldl (fun acc w => registerGateOut.insertSorted w acc) init
      ys.Pairwise (· < ·) ∧ ∀ w, w ∈ ys ↔ w ∈ ls ∨ w ∈ init := by
    intro ls
    induction ls with
    | nil => intro init hi; exact ⟨hi, fun w => by simp⟩
    | cons x rest ih =>
      intro init hi; simp only [List.foldl_cons]
      have h1 := ih (registerGateOut.insertSorted x init) (insertSorted_sorted_nodup x init hi)
      refine ⟨h1.1, fun w => ?_⟩
      rw [h1.2 w, insertSorted_mem x init w]; simp only [List.mem_cons]
      constructor
      · rintro (h | rfl | h); exact Or.inl (Or.inr h); exact Or.inl (Or.inl rfl); exact Or.inr h
      · rintro ((rfl | h) | h); exact Or.inr (Or.inl rfl); exact Or.inl h; exact Or.inr (Or.inr h)
  have h := hAux xs [] List.Pairwise.nil
  exact ⟨h.1, fun w => by simpa using h.2 w⟩

theorem lookupVarsKey_eq (vk : VarsKey) (hnd : ∀ i j, i < vk.len → j < vk.len → i ≠ j → vk.get i ≠ vk.get j)
    (hk : vk.len ≤ 4) (W : Nat → Bit4) (w : Nat) (hmem : ∃ j < vk.len, vk.get j = w) :
    (if vk.len ≥ 1 && vk.v0 == w then ttArgVal vk.len (varsKeyIdx vk W) 0
     else if vk.len ≥ 2 && vk.v1 == w then ttArgVal vk.len (varsKeyIdx vk W) 1
     else if vk.len ≥ 3 && vk.v2 == w then ttArgVal vk.len (varsKeyIdx vk W) 2
     else if vk.len ≥ 4 && vk.v3 == w then ttArgVal vk.len (varsKeyIdx vk W) 3
     else .x) = W w := by
  rcases hmem with ⟨j, hj, rfl⟩
  have h0 := fun h => ttArgVal_varsKeyIdx vk hk W 0 h
  have h1 := fun h => ttArgVal_varsKeyIdx vk hk W 1 h
  have h2 := fun h => ttArgVal_varsKeyIdx vk hk W 2 h
  have h3 := fun h => ttArgVal_varsKeyIdx vk hk W 3 h
  match j with
  | 0 =>
    have hge1 : vk.len ≥ 1 := by omega
    simp only [VarsKey.get, hge1, decide_true, beq_self_eq_true, Bool.and_true, ↓reduceIte]
    exact h0 hj
  | 1 =>
    have hge1 : vk.len ≥ 1 := by omega
    have hge2 : vk.len ≥ 2 := by omega
    have hne0 : (vk.v0 == vk.v1) = false := by
      cases hc : (vk.v0 == vk.v1); rfl
      exact absurd (beq_iff_eq.mp hc) (hnd 0 1 (by omega) hj (by omega))
    simp only [VarsKey.get, hge1, hge2, decide_true, hne0, beq_self_eq_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    exact h1 hj
  | 2 =>
    have hge1 : vk.len ≥ 1 := by omega
    have hge2 : vk.len ≥ 2 := by omega
    have hge3 : vk.len ≥ 3 := by omega
    have hne0 : (vk.v0 == vk.v2) = false := by
      cases hc : (vk.v0 == vk.v2); rfl
      exact absurd (beq_iff_eq.mp hc) (hnd 0 2 (by omega) hj (by omega))
    have hne1 : (vk.v1 == vk.v2) = false := by
      cases hc : (vk.v1 == vk.v2); rfl
      exact absurd (beq_iff_eq.mp hc) (hnd 1 2 (by omega) hj (by omega))
    simp only [VarsKey.get, hge1, hge2, hge3, decide_true, hne0, hne1, beq_self_eq_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    exact h2 hj
  | 3 =>
    have hge1 : vk.len ≥ 1 := by omega
    have hge2 : vk.len ≥ 2 := by omega
    have hge3 : vk.len ≥ 3 := by omega
    have hge4 : vk.len ≥ 4 := by omega
    have hne0 : (vk.v0 == vk.v3) = false := by
      cases hc : (vk.v0 == vk.v3); rfl
      exact absurd (beq_iff_eq.mp hc) (hnd 0 3 (by omega) hj (by omega))
    have hne1 : (vk.v1 == vk.v3) = false := by
      cases hc : (vk.v1 == vk.v3); rfl
      exact absurd (beq_iff_eq.mp hc) (hnd 1 3 (by omega) hj (by omega))
    have hne2 : (vk.v2 == vk.v3) = false := by
      cases hc : (vk.v2 == vk.v3); rfl
      exact absurd (beq_iff_eq.mp hc) (hnd 2 3 (by omega) hj (by omega))
    simp only [VarsKey.get, hge1, hge2, hge3, hge4, decide_true, hne0, hne1, hne2, beq_self_eq_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    exact h3 hj
  | _ + 4 => omega

private theorem array_set!_getD_eq {α : Type} [Inhabited α] (arr : Array α) (i j : Nat) (v d : α)
    (hi : i < arr.size) :
    (arr.set! i v).getD j d = if j = i then v else arr.getD j d := by
  by_cases hji : j = i
  · subst hji; simp [Array.getD, Array.set!, Array.setIfInBounds, hi]
  · by_cases hlt : j < arr.size
    · simp [hji, Array.getD, Array.set!, Array.setIfInBounds, hi, hlt, Array.getElem_set_ne hi hlt (Ne.symm hji)]
    · simp [hji, Array.getD, Array.set!, Array.setIfInBounds, hi, hlt]

theorem registerGateOut_ok {net : Netlist} {tbl : SpaceTable} {W : Array Bit4}
    (htbl : SpaceTableOkNet net tbl W)
    (outW : Nat) (rawIns : List Nat) (fn : List Bit4 → Bit4)
    (heq : W.getD outW .x = fn (rawIns.map fun u => W.getD u .x)) :
    SpaceTableOkNet net (registerGateOut tbl outW rawIns fn) W := by
  unfold registerGateOut
  dsimp only
  split
  · exact htbl
  · rename_i hNotGe
    have houtLt : outW < net.numWires := by rw [← htbl.hConstSz]; omega
    split
    · exact htbl
    · rename_i hLiveLt
      let liveVars := (rawIns.map tbl.resolve |>.filterMap fun r => match r with | .wire w => some w | .const _ => none).foldl
          (fun acc w => registerGateOut.insertSorted w acc) []
      have hLiveLt' : ∀ u ∈ liveVars, u < net.numWires := by
        have h1 : liveVars.all (· < tbl.constMap.size) = true := by
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hLiveLt
          exact hLiveLt
        intro u hu; rw [← htbl.hConstSz]; exact of_decide_eq_true (List.all_eq_true.mp h1 u hu)
      split
      · exact htbl
      · rename_i vk hvk
        have hSorted := foldl_insertSorted_spec (rawIns.map tbl.resolve |>.filterMap fun r => match r with | .wire w => some w | .const _ => none)
        have hndList : liveVars.Nodup :=
          hSorted.1.imp (fun h => Nat.ne_of_lt h)
        rcases varsKey_ofSortedList_len hvk with ⟨hvkLen, hvkLe4, hvkGet⟩
        have hvkNd := varsKey_ofSortedList_nodup hndList hvk
        have hvkInBounds : ∀ j, j < vk.len → vk.get j < net.numWires := by
          intro j hj; rw [hvkGet j hj]; exact hLiveLt' _ (List.getElem_mem _)
        let Wf : Nat → Bit4 := fun u => W.getD u .x
        let fullTT : Array Bit4 := Array.ofFn (n := pow4 vk.len) fun i =>
            fn ((rawIns.map tbl.resolve).map fun r => match r with
              | .const b => b
              | .wire w =>
                if vk.len ≥ 1 && vk.v0 == w then ttArgVal vk.len i.val 0
                else if vk.len ≥ 2 && vk.v1 == w then ttArgVal vk.len i.val 1
                else if vk.len ≥ 3 && vk.v2 == w then ttArgVal vk.len i.val 2
                else if vk.len ≥ 4 && vk.v3 == w then ttArgVal vk.len i.val 3
                else .x)
        -- Show `evalTT fullTT vk Wf = W.getD outW .x`
        have hFullEq : evalTT fullTT vk Wf = W.getD outW .x := by
          have hidxLt := varsKeyIdx_lt vk Wf
          rw [evalTT_eq_getD, array_getD_pos _ _ _ (by simp [fullTT, hidxLt])]
          dsimp only [fullTT]; rw [Array.getElem_ofFn, heq]
          congr 1
          rw [List.map_map]
          apply List.map_congr_left
          intro u hu
          dsimp only [Function.comp]
          have hres := spaceTable_resolve_eq htbl u
          cases hr : tbl.resolve u with
          | const b => rw [hr] at hres; exact hres
          | wire w =>
            rw [hr] at hres
            have hwMem : w ∈ liveVars := by
              rw [hSorted.2]; exact List.mem_filterMap.mpr ⟨.wire w, List.mem_map.mpr ⟨u, hu, hr⟩, rfl⟩
            rcases List.mem_iff_getElem.mp hwMem with ⟨j, hj, hwEq⟩
            have hjvk : j < vk.len := hvkLen.symm ▸ hj
            have hmemVk : ∃ j' < vk.len, vk.get j' = w := ⟨j, hjvk, (hvkGet j hjvk).trans hwEq⟩
            dsimp only
            exact (lookupVarsKey_eq vk hvkNd hvkLe4 Wf w hmemVk).trans (by
              change Wf w = W.getD u .x
              rw [← hres]; simp [evalResWire, Wf])
        have hRed := reduceVarsTT_sound vk hvkLe4 fullTT Wf
        have hRedSz : (reduceVarsTT vk fullTT).2.size = pow4 (reduceVarsTT vk fullTT).1.len := by
          unfold reduceVarsTT; dsimp only; split
          · simp [fullTT]
          · unfold projectTT
            let kp := (List.range vk.len).filter (fun j => ttVarUsed fullTT vk.len j)
            change (Array.ofFn (n := pow4 kp.length) _).size = pow4 ((VarsKey.ofSortedList (kp.map (vk.get ·))).getD VarsKey.empty).len
            rw [Array.size_ofFn]
            match hml : kp.map (vk.get ·) with
            | [] => have : kp.length = 0 := (by simpa using congrArg List.length hml); simp [VarsKey.ofSortedList, Option.getD, this]
            | [_] => have : kp.length = 1 := (by simpa using congrArg List.length hml); simp [VarsKey.ofSortedList, Option.getD, this]
            | [_, _] => have : kp.length = 2 := (by simpa using congrArg List.length hml); simp [VarsKey.ofSortedList, Option.getD, this]
            | [_, _, _] => have : kp.length = 3 := (by simpa using congrArg List.length hml); simp [VarsKey.ofSortedList, Option.getD, this]
            | [_, _, _, _] => have : kp.length = 4 := (by simpa using congrArg List.length hml); simp [VarsKey.ofSortedList, Option.getD, this]
            | _ :: _ :: _ :: _ :: _ :: _ =>
              have hkpLe : kp.length ≤ 4 := Nat.le_trans (by simpa [kp] using List.length_filter_le _ (List.range vk.len)) hvkLe4
              have := congrArg List.length hml; simp at this; omega
        change SpaceTableOkNet net (let (rvk, rtt) := reduceVarsTT vk fullTT; _) W
        cases hredEq : reduceVarsTT vk fullTT with
        | mk rvk rtt =>
        rw [hredEq] at hRed hRedSz
        dsimp only at hRed hRedSz ⊢
        have hRttEq : evalTT rtt rvk Wf = W.getD outW .x := hRed.2.2.trans hFullEq
        have hRvkLt : ∀ j, j < rvk.len → rvk.get j < net.numWires := by
          intro j hj; rcases hRed.2.1 j hj with ⟨p, hp, hpeq⟩
          rw [hpeq]; exact hvkInBounds p hp
        -- Now handle the 4 branches!
        split
        · -- rvk.len == 0 -> constMap.set! outW (some (rtt.getD 0 .x))
          rename_i hlen0
          have h0 : rvk.len = 0 := beq_iff_eq.mp hlen0
          have hcEq : W.getD outW .x = rtt.getD 0 .x := by
            rw [← hRttEq]; unfold evalTT; simp [h0]
          refine ⟨by simp [htbl.hConstSz], htbl.hCanonSz, fun w c hw => ?_, htbl.hCanonLt, htbl.hCanonEq, htbl.hTT, htbl.hByVars⟩
          rw [array_set!_getD_eq tbl.constMap outW w _ none (htbl.hConstSz ▸ houtLt)] at hw
          by_cases hwo : w = outW
          · subst hwo; simp only [↓reduceIte, Option.some.injEq] at hw; rw [← hw, hcEq]
          · simp only [hwo, ↓reduceIte] at hw; exact htbl.hConst w c hw
        · split
          · -- rvk.len == 1 && rtt == ttId4 -> canonMap.set! outW rvk.v0
            rename_i hId
            simp only [Bool.and_eq_true, beq_iff_eq] at hId
            have hv0Lt : rvk.v0 < net.numWires := by
              have := hRvkLt 0 (by omega); simpa [VarsKey.get] using this
            have hv0Eq : W.getD outW .x = W.getD rvk.v0 .x := by
              rw [← hRttEq, hId.2]
              have hr : evalTT ttId4 rvk Wf = Wf rvk.v0 := by
                unfold evalTT ttId4; simp only [hId.1]; cases Wf rvk.v0 <;> rfl
              exact hr
            refine ⟨htbl.hConstSz, by simp [htbl.hCanonSz], htbl.hConst, fun w hw => ?_, fun w => ?_, htbl.hTT, htbl.hByVars⟩
            · rw [array_set!_getD_eq tbl.canonMap outW w _ w (htbl.hCanonSz ▸ houtLt)]
              split
              · exact hv0Lt
              · exact htbl.hCanonLt w hw
            · rw [array_set!_getD_eq tbl.canonMap outW w _ w (htbl.hCanonSz ▸ houtLt)]
              split
              · rename_i heq; subst heq; exact hv0Eq
              · exact htbl.hCanonEq w
          · cases hget : tbl.ttToWire.get? (rvk, rtt) with
            | some existing =>
              have hex := htbl.hTT rvk rtt existing hget
              have hexEq : W.getD outW .x = W.getD existing .x := by rw [← hRttEq, ← hex.2.2.2.2]
              refine ⟨htbl.hConstSz, by simp [htbl.hCanonSz], htbl.hConst, fun w hw => ?_, fun w => ?_, htbl.hTT, htbl.hByVars⟩
              · rw [array_set!_getD_eq tbl.canonMap outW w _ w (htbl.hCanonSz ▸ houtLt)]
                split
                · exact hex.2.2.1
                · exact htbl.hCanonLt w hw
              · rw [array_set!_getD_eq tbl.canonMap outW w _ w (htbl.hCanonSz ▸ houtLt)]
                split
                · rename_i heq; subst heq; exact hexEq
                · exact htbl.hCanonEq w
            | none =>
              refine ⟨htbl.hConstSz, htbl.hCanonSz, htbl.hConst, htbl.hCanonLt, htbl.hCanonEq, ?_, ?_⟩
              · intro vk' tt' ow' hget'
                rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hget'
                by_cases heq : ((rvk, rtt) == (vk', tt'))
                · have hEq : (rvk, rtt) = (vk', tt') := beq_iff_eq.mp heq
                  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget'
                  rw [← hget']; exact ⟨hRed.1, hRedSz, houtLt, hRvkLt, hRttEq.symm⟩
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hget'
                  exact htbl.hTT vk' tt' ow' (by rwa [Std.HashMap.get?_eq_getElem?])
              · intro vk' lst' hget'
                rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hget'
                by_cases heq : (rvk == vk')
                · have hEq : rvk = vk' := beq_iff_eq.mp heq; subst hEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget'
                  rw [← hget']
                  refine ⟨hRed.1, hRvkLt, fun p hp => ?_⟩
                  rw [Array.toList_push, List.mem_append] at hp
                  rcases hp with hold | hnew
                  · cases hprev : tbl.byVars.get? rvk with
                    | none =>
                      simp [Std.HashMap.getD_eq_getD_getElem?] at hold
                      rw [Std.HashMap.get?_eq_getElem?] at hprev; rw [hprev] at hold; simp at hold
                    | some prevLst =>
                      have hp' : p ∈ prevLst.toList := by
                        rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hprev] at hold
                        exact hold
                      exact (htbl.hByVars rvk prevLst hprev).2.2 p hp'
                  · rcases List.mem_singleton.mp hnew with rfl
                    exact ⟨hRedSz, houtLt, hRttEq.symm⟩
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hget'
                  exact htbl.hByVars vk' lst' (by rwa [Std.HashMap.get?_eq_getElem?])

private theorem registerSimpleCombCell_ok {net : Netlist} (st : CircuitState) (W : Array Bit4)
    (acc : SpaceTable) (hacc : SpaceTableOkNet net acc W) (cell : CombCell)
    (hce : CombCellEq st W cell) :
    SpaceTableOkNet net (registerSimpleCombCell acc cell) W := by
  cases cell with
  | vcc out =>
    dsimp only [CombCellEq] at hce
    unfold registerSimpleCombCell; dsimp only
    by_cases hlt : out < net.numWires
    · refine ⟨by simp [hacc.hConstSz], hacc.hCanonSz, fun w c hw => ?_, hacc.hCanonLt, hacc.hCanonEq, hacc.hTT, hacc.hByVars⟩
      rw [array_set!_getD_eq acc.constMap out w _ none (hacc.hConstSz ▸ hlt)] at hw
      split at hw
      · rename_i heq; subst heq; simp only [Option.some.injEq] at hw; rw [← hw, hce]
      · exact hacc.hConst w c hw
    · have hset : acc.constMap.set! out (some .one) = acc.constMap := by
        simp [Array.set!, Array.setIfInBounds, hacc.hConstSz, hlt]
      rw [hset]; exact hacc
  | gnd out =>
    dsimp only [CombCellEq] at hce
    unfold registerSimpleCombCell; dsimp only
    by_cases hlt : out < net.numWires
    · refine ⟨by simp [hacc.hConstSz], hacc.hCanonSz, fun w c hw => ?_, hacc.hCanonLt, hacc.hCanonEq, hacc.hTT, hacc.hByVars⟩
      rw [array_set!_getD_eq acc.constMap out w _ none (hacc.hConstSz ▸ hlt)] at hw
      split at hw
      · rename_i heq; subst heq; simp only [Option.some.injEq] at hw; rw [← hw, hce]
      · exact hacc.hConst w c hw
    · have hset : acc.constMap.set! out (some .zero) = acc.constMap := by
        simp [Array.set!, Array.setIfInBounds, hacc.hConstSz, hlt]
      rw [hset]; exact hacc
  | inv out inp =>
    dsimp only [CombCellEq] at hce
    exact registerGateOut_ok hacc out [inp] (fun xs => (xs.getD 0 .x).not) hce
  | buf out inp =>
    dsimp only [CombCellEq] at hce
    unfold registerSimpleCombCell; dsimp only
    have hres := spaceTable_resolve_eq hacc inp
    cases hr : acc.resolve inp with
    | const c =>
      dsimp only
      rw [hr] at hres; dsimp only [evalResWire] at hres
      by_cases hlt : out < net.numWires
      · refine ⟨by simp [hacc.hConstSz], hacc.hCanonSz, fun w cv hw => ?_, hacc.hCanonLt, hacc.hCanonEq, hacc.hTT, hacc.hByVars⟩
        rw [array_set!_getD_eq acc.constMap out w _ none (hacc.hConstSz ▸ hlt)] at hw
        split at hw
        · rename_i heq; subst heq; simp only [Option.some.injEq] at hw; rw [← hw, hce, ← hres]
        · exact hacc.hConst w cv hw
      · have hset : acc.constMap.set! out (some c) = acc.constMap := by
          simp [Array.set!, Array.setIfInBounds, hacc.hConstSz, hlt]
        rw [hset]; exact hacc
    | wire cw =>
      dsimp only
      rw [hr] at hres; dsimp only [evalResWire] at hres; rw [Nat.add_zero] at hres
      split
      · rename_i hcwLt
        by_cases hlt : out < net.numWires
        · refine ⟨hacc.hConstSz, by simp [hacc.hCanonSz], hacc.hConst, fun w hw => ?_, fun w => ?_, hacc.hTT, hacc.hByVars⟩
          · rw [array_set!_getD_eq acc.canonMap out w _ w (hacc.hCanonSz ▸ hlt)]
            split
            · exact hacc.hCanonSz ▸ hcwLt
            · exact hacc.hCanonLt w hw
          · rw [array_set!_getD_eq acc.canonMap out w _ w (hacc.hCanonSz ▸ hlt)]
            split
            · rename_i heq; subst heq; exact hce.trans hres.symm
            · exact hacc.hCanonEq w
        · have hset : acc.canonMap.set! out cw = acc.canonMap := by
            simp [Array.set!, Array.setIfInBounds, hacc.hCanonSz, hlt]
          rw [hset]; exact hacc
      · exact hacc
  | lut2 _ _ _ _ | lut3 _ _ _ _ _ | lut4 _ _ _ _ _ _ | mux2 _ _ _ _ | alu _ _ _ _ _ _ _
  | mult12 _ _ _ | ram16Rd _ _ _ | mult27Rd _ _ | multAluRd _ _ => exact hacc

private theorem applyAsyncForcedDff_ok {net : Netlist} (W : Array Bit4) (acc : SpaceTable)
    (hacc : SpaceTableOkNet net acc W)
    (d : DffCell) (q : Bit4) (hqEq : W.getD d.q .x = q)
    (hci : match d.kind with | .dffce => q = .zero | .dffpe => q = .one | _ => True) :
    SpaceTableOkNet net (match d.kind with
      | .dffce => { acc with constMap := acc.constMap.set! d.q (some .zero) }
      | .dffpe => { acc with constMap := acc.constMap.set! d.q (some .one) }
      | _ => acc) W := by
  cases hk : d.kind with
  | dffre | dffse => exact hacc
  | dffce =>
    dsimp only
    rw [hk] at hci; have hq0 : W.getD d.q .x = .zero := hqEq.trans hci
    by_cases hlt : d.q < net.numWires
    · refine ⟨by simp [hacc.hConstSz], hacc.hCanonSz, fun w c hw => ?_, hacc.hCanonLt, hacc.hCanonEq, hacc.hTT, hacc.hByVars⟩
      rw [array_set!_getD_eq acc.constMap _ w _ none (hacc.hConstSz ▸ hlt)] at hw
      split at hw
      · rename_i heq; subst heq; simp only [Option.some.injEq] at hw; rw [← hw, hq0]
      · exact hacc.hConst w c hw
    · have hset : acc.constMap.set! d.q (some .zero) = acc.constMap := by
        simp [Array.set!, Array.setIfInBounds, hacc.hConstSz, hlt]
      rw [hset]; exact hacc
  | dffpe =>
    dsimp only
    rw [hk] at hci; have hq1 : W.getD d.q .x = .one := hqEq.trans hci
    by_cases hlt : d.q < net.numWires
    · refine ⟨by simp [hacc.hConstSz], hacc.hCanonSz, fun w c hw => ?_, hacc.hCanonLt, hacc.hCanonEq, hacc.hTT, hacc.hByVars⟩
      rw [array_set!_getD_eq acc.constMap _ w _ none (hacc.hConstSz ▸ hlt)] at hw
      split at hw
      · rename_i heq; subst heq; simp only [Option.some.injEq] at hw; rw [← hw, hq1]
      · exact hacc.hConst w c hw
    · have hset : acc.constMap.set! d.q (some .one) = acc.constMap := by
        simp [Array.set!, Array.setIfInBounds, hacc.hConstSz, hlt]
      rw [hset]; exact hacc

private theorem registerMainCombCell_ok {net : Netlist} (st : CircuitState) (W : Array Bit4)
    (acc : SpaceTable) (hacc : SpaceTableOkNet net acc W) (cell : CombCell)
    (hce : CombCellEq st W cell) :
    SpaceTableOkNet net (registerMainCombCell acc cell) W := by
  cases cell with
  | lut2 init out i0 i1 =>
    dsimp only [CombCellEq] at hce
    exact registerGateOut_ok hacc out [i0, i1] (fun xs => Bit4.lut2 init (xs.getD 0 .x) (xs.getD 1 .x)) hce
  | lut3 init out i0 i1 i2 =>
    dsimp only [CombCellEq] at hce
    exact registerGateOut_ok hacc out [i0, i1, i2] (fun xs => Bit4.lut3 init (xs.getD 0 .x) (xs.getD 1 .x) (xs.getD 2 .x)) hce
  | lut4 init out i0 i1 i2 i3 =>
    dsimp only [CombCellEq] at hce
    exact registerGateOut_ok hacc out [i0, i1, i2, i3] (fun xs => Bit4.lut4 init (xs.getD 0 .x) (xs.getD 1 .x) (xs.getD 2 .x) (xs.getD 3 .x)) hce
  | mux2 out i0 i1 s0 =>
    dsimp only [CombCellEq] at hce
    exact registerGateOut_ok hacc out [i0, i1, s0] (fun xs => Bit4.mux2 (xs.getD 0 .x) (xs.getD 1 .x) (xs.getD 2 .x)) hce
  | alu mode sm co i0 i1 i3 cin =>
    dsimp only [CombCellEq] at hce
    have ht1 := registerGateOut_ok hacc sm [i0, i1, i3, cin] (evalAluSum mode) hce.1
    exact registerGateOut_ok ht1 co [i0, i1, i3, cin] (evalAluCout mode) hce.2
  | vcc _ | gnd _ | buf _ _ | inv _ _ | mult12 _ _ _ | ram16Rd _ _ _ | mult27Rd _ _ | multAluRd _ _ => exact hacc

/-- Generic `.getD`-based seed-wire readout theorem (zero `GetElem` in return type!). -/
theorem evalCombAll_seedAll_wires_getD (net : Netlist)
    (hssa : checkCombSSA net.numWires net.combCells = true)
    (hdisj : checkSeedsDisjoint net #[0, 1, 2] = true)
    (hnw : 2 < net.numWires)
    (st : CircuitState) (hsh : StateShape net st) (rst rx : Bool) :
    let W := evalCombAll net st (seedAll net st (svcInputs rst rx))
    W.getD 0 .x = .zero ∧
    W.getD 1 .x = Bit4.ofBool rst ∧
    W.getD 2 .x = Bit4.ofBool rx ∧
    (∀ i (_hi : i < net.dffs.size), W.getD (net.dffs.getD i default).q .x = st.dffs.getD i .x) ∧
    (∀ i (_hi : i < net.proms.size) b (_hb : b < (net.proms.getD i default).dout.size),
      b < (net.proms.getD i default).bitWidth →
      W.getD ((net.proms.getD i default).dout.getD b 0) .x =
        (st.promBps.getD i (Bit4.allX (net.proms.getD i default).bitWidth)).getD b .x) ∧
    (∀ i (_hi : i < net.sdpbs.size) b (_hb : b < (net.sdpbs.getD i default).dout.size),
      b < (net.sdpbs.getD i default).bitWidth →
      W.getD ((net.sdpbs.getD i default).dout.getD b 0) .x =
        (st.sdpbs.getD i (sdpbAllX (net.sdpbs.getD i default).bitWidth)).bpReg.getD b .x) ∧
    (∀ i (_hi : i < net.sdpx9bs.size) b (_hb : b < (net.sdpx9bs.getD i default).dout.size),
      b < 9 →
      W.getD ((net.sdpx9bs.getD i default).dout.getD b 0) .x =
        (st.sdpx9bs.getD i sdpx9bAllX).bpReg.getD b .x) := by
  have h := evalCombAll_seedAll_wires_generic net hssa hdisj hnw st hsh rst rx
  dsimp only at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, fun i hi => ?_, fun i hi b hb hbw => ?_,
          fun i hi b hb hbw => ?_, fun i hi b hb hbw => ?_⟩
  · have hg : net.dffs.getD i default = net.dffs[i] := by simp [Array.getD, hi]
    rw [hg]; exact h.2.2.2.1 i hi
  · have hg : net.proms.getD i default = net.proms[i] := by simp [Array.getD, hi]
    rw [hg] at hb hbw ⊢
    have hgb : net.proms[i].dout.getD b 0 = net.proms[i].dout[b] := by simp [Array.getD, hb]
    rw [hgb]; exact h.2.2.2.2.1 i hi b hb hbw
  · have hg : net.sdpbs.getD i default = net.sdpbs[i] := by simp [Array.getD, hi]
    rw [hg] at hb hbw ⊢
    have hgb : net.sdpbs[i].dout.getD b 0 = net.sdpbs[i].dout[b] := by simp [Array.getD, hb]
    rw [hgb]; exact h.2.2.2.2.2.1 i hi b hb hbw
  · have hg : net.sdpx9bs.getD i default = net.sdpx9bs[i] := by simp [Array.getD, hi]
    rw [hg] at hb ⊢
    have hgb : net.sdpx9bs[i].dout.getD b 0 = net.sdpx9bs[i].dout[b] := by simp [Array.getD, hb]
    rw [hgb]; exact h.2.2.2.2.2.2 i hi b hb hbw

theorem buildSpaceTableNet_ok (net : Netlist) (rstWire : WireId) (hRstEq : rstWire = 1)
    (hssa : checkCombSSA net.numWires net.combCells = true)
    (hdisj : checkSeedsDisjoint net #[0, 1, 2] = true)
    (hnw : 2 < net.numWires)
    (st : CircuitState) (hsh : StateShape net st)
    (currRst rx asyncForced : Bool)
    (hAsync : asyncForced = true → AsyncResetConsistent net st) :
    let W := evalCombAll net st (seedAll net st (svcInputs currRst rx))
    SpaceTableOkNet net (buildSpaceTableNet net rstWire currRst asyncForced) W := by
  subst hRstEq
  have hSsa := evalCombAll_ssa net hssa st
    (seedAll net st (svcInputs currRst rx)) (seedAll_size net st _)
  dsimp only at hSsa
  have hSeeds := evalCombAll_seedAll_wires_generic net hssa hdisj hnw st hsh currRst rx
  dsimp only at hSeeds
  let W := evalCombAll net st (seedAll net st (svcInputs currRst rx))
  let initTbl : SpaceTable := {
      constMap := (Array.replicate net.numWires none).set! 1 (some (Bit4.ofBool currRst))
      canonMap := Array.ofFn (n := net.numWires) fun i => i.val
      ttToWire := Std.HashMap.emptyWithCapacity 8192
      byVars   := Std.HashMap.emptyWithCapacity 8192 }
  have hInit : SpaceTableOkNet net initTbl W := by
    refine ⟨by simp [initTbl], by simp [initTbl], fun w c hw => ?_, fun w hw => ?_, fun w => ?_,
            fun _ _ _ h => by simp [initTbl, Std.HashMap.get?_eq_getElem?] at h,
            fun _ _ h => by simp [initTbl, Std.HashMap.get?_eq_getElem?] at h⟩
    · rw [array_set!_getD_eq _ 1 w _ none (by rw [Array.size_replicate]; omega)] at hw
      by_cases h1 : w = 1
      · subst h1; simp only [↓reduceIte, Option.some.injEq] at hw; rw [← hw]; exact hSeeds.2.1
      · by_cases hwLt : w < net.numWires <;> simp [h1, Array.getD, hwLt] at hw
    · simp [initTbl, Array.getD, hw]
    · by_cases hwLt : w < net.numWires <;> simp [initTbl, Array.getD, hwLt]
  have hT1 : SpaceTableOkNet net (net.combCells.foldl registerSimpleCombCell initTbl) W :=
    array_foldl_inv net.combCells initTbl registerSimpleCombCell (fun t => SpaceTableOkNet net t W) hInit
      fun acc j hj hacc => registerSimpleCombCell_ok st W acc hacc net.combCells[j] (hSsa.2.2 j hj)
  have hT2 : SpaceTableOkNet net (if asyncForced then applyAsyncForcedDffsNet net (net.combCells.foldl registerSimpleCombCell initTbl) else net.combCells.foldl registerSimpleCombCell initTbl) W := by
    cases asyncForced with
    | false => exact hT1
    | true =>
      have hc := hAsync rfl
      exact array_foldl_inv net.dffs _ _ (fun t => SpaceTableOkNet net t W) hT1 fun acc i hi hacc => by
        have hci := hc i hi
        have hdGet : net.dffs.getD i default = net.dffs[i] := by simp [Array.getD, hi]
        rw [hdGet] at hci
        exact applyAsyncForcedDff_ok W acc hacc net.dffs[i] (st.dffs.getD i .x) (hSeeds.2.2.2.1 i hi) hci
  exact array_foldl_inv net.combCells _ registerMainCombCell (fun t => SpaceTableOkNet net t W) hT2
    fun acc j hj hacc => registerMainCombCell_ok st W acc hacc net.combCells[j] (hSsa.2.2 j hj)

/-! ### Unified Virtual-Wire Valuation `stepWireVal` & `StepTablesOk` -/

/-- Generic unified virtual-wire valuation over `net : Netlist`. -/
def stepWireValNet (net : Netlist) (lowSt : CircuitState) (preW : Array Bit4)
    (highSt : CircuitState) (postW : Array Bit4) (w : Nat) : Bit4 :=
  if w < net.numWires then preW.getD w .x
  else if DSP_A_OFF ≤ w ∧ w < DSP_A_OFF + 120 then
    let d := (w - DSP_A_OFF) / 40
    let k := (w - DSP_A_OFF) % 40
    (lowSt.dsps.getD d (dspAllX 27 36)).regA.getD k .x
  else if DSP_B_OFF ≤ w ∧ w < DSP_B_OFF + 120 then
    let d := (w - DSP_B_OFF) / 40
    let k := (w - DSP_B_OFF) % 40
    (lowSt.dsps.getD d (dspAllX 27 36)).regB.getD k .x
  else if POST_OFF ≤ w ∧ w < POST_OFF + net.numWires then
    postW.getD (w - POST_OFF) .x
  else if POST_OFF + DSP_A_OFF ≤ w ∧ w < POST_OFF + DSP_A_OFF + 120 then
    let d := (w - (POST_OFF + DSP_A_OFF)) / 40
    let k := (w - (POST_OFF + DSP_A_OFF)) % 40
    (highSt.dsps.getD d (dspAllX 27 36)).regA.getD k .x
  else if POST_OFF + DSP_B_OFF ≤ w ∧ w < POST_OFF + DSP_B_OFF + 120 then
    let d := (w - (POST_OFF + DSP_B_OFF)) / 40
    let k := (w - (POST_OFF + DSP_B_OFF)) % 40
    (highSt.dsps.getD d (dspAllX 27 36)).regB.getD k .x
  else .x

abbrev stepWireVal (lowSt : CircuitState) (preW : Array Bit4)
    (highSt : CircuitState) (postW : Array Bit4) (w : Nat) : Bit4 :=
  stepWireValNet serviceNetlist lowSt preW highSt postW w

theorem stepWireValNet_pre {net : Netlist} (lowSt : CircuitState) (preW : Array Bit4)
    (highSt : CircuitState) (postW : Array Bit4) {w : Nat} (hw : w < net.numWires) :
    stepWireValNet net lowSt preW highSt postW w = preW.getD w .x := by
  unfold stepWireValNet; simp [hw]

theorem stepWireValNet_post {net : Netlist} (hnwLe : net.numWires ≤ DSP_A_OFF)
    (lowSt : CircuitState) (preW : Array Bit4)
    (highSt : CircuitState) (postW : Array Bit4) {w : Nat} (hw : w < net.numWires) :
    stepWireValNet net lowSt preW highSt postW (POST_OFF + w) = postW.getD w .x := by
  unfold DSP_A_OFF at hnwLe
  unfold stepWireValNet POST_OFF DSP_A_OFF DSP_B_OFF
  have h1 : ¬ (20000 + w < net.numWires) := by omega
  have h2 : ¬ (17000 ≤ 20000 + w ∧ 20000 + w < 17000 + 120) := by omega
  have h3 : ¬ (17200 ≤ 20000 + w ∧ 20000 + w < 17200 + 120) := by omega
  have h4 : 20000 ≤ 20000 + w ∧ 20000 + w < 20000 + net.numWires := by omega
  simp [h1, h2, h3, h4]

theorem stepWireValNet_dspA {net : Netlist} (hnwLe : net.numWires ≤ DSP_A_OFF)
    (lowSt : CircuitState) (preW : Array Bit4)
    (highSt : CircuitState) (postW : Array Bit4) {d k : Nat} (hd : d < 3) (hk : k < 40) :
    stepWireValNet net lowSt preW highSt postW (dspAVar d k) =
      (lowSt.dsps.getD d (dspAllX 27 36)).regA.getD k .x := by
  unfold DSP_A_OFF at hnwLe
  unfold stepWireValNet dspAVar DSP_A_OFF
  have h1 : ¬ (17000 + d * 40 + k < net.numWires) := by omega
  have h2 : 17000 ≤ 17000 + d * 40 + k ∧ 17000 + d * 40 + k < 17000 + 120 := by omega
  have hdiv : (17000 + d * 40 + k - 17000) / 40 = d := by omega
  have hmod : (17000 + d * 40 + k - 17000) % 40 = k := by omega
  simp [h1, h2, hdiv, hmod]

theorem stepWireValNet_dspB {net : Netlist} (hnwLe : net.numWires ≤ DSP_A_OFF)
    (lowSt : CircuitState) (preW : Array Bit4)
    (highSt : CircuitState) (postW : Array Bit4) {d k : Nat} (hd : d < 3) (hk : k < 40) :
    stepWireValNet net lowSt preW highSt postW (dspBVar d k) =
      (lowSt.dsps.getD d (dspAllX 27 36)).regB.getD k .x := by
  unfold DSP_A_OFF at hnwLe
  unfold stepWireValNet dspBVar DSP_A_OFF DSP_B_OFF
  have h1 : ¬ (17200 + d * 40 + k < net.numWires) := by omega
  have h2 : ¬ (17000 ≤ 17200 + d * 40 + k ∧ 17200 + d * 40 + k < 17000 + 120) := by omega
  have h3 : 17200 ≤ 17200 + d * 40 + k ∧ 17200 + d * 40 + k < 17200 + 120 := by omega
  have hdiv : (17200 + d * 40 + k - 17200) / 40 = d := by omega
  have hmod : (17200 + d * 40 + k - 17200) % 40 = k := by omega
  simp [h1, h2, h3, hdiv, hmod]

theorem stepWireValNet_postDspA {net : Netlist} (hnwLe : net.numWires ≤ DSP_A_OFF)
    (lowSt : CircuitState) (preW : Array Bit4)
    (highSt : CircuitState) (postW : Array Bit4) {d k : Nat} (hd : d < 3) (hk : k < 40) :
    stepWireValNet net lowSt preW highSt postW (POST_OFF + dspAVar d k) =
      (highSt.dsps.getD d (dspAllX 27 36)).regA.getD k .x := by
  unfold DSP_A_OFF at hnwLe
  unfold stepWireValNet dspAVar POST_OFF DSP_A_OFF DSP_B_OFF
  have h1 : ¬ (20000 + (17000 + d * 40 + k) < net.numWires) := by omega
  have h2 : ¬ (17000 ≤ 20000 + (17000 + d * 40 + k) ∧ 20000 + (17000 + d * 40 + k) < 17000 + 120) := by omega
  have h3 : ¬ (17200 ≤ 20000 + (17000 + d * 40 + k) ∧ 20000 + (17000 + d * 40 + k) < 17200 + 120) := by omega
  have h4 : ¬ (17000 + d * 40 + k < net.numWires) := by omega
  have h5 : 20000 + 17000 ≤ 20000 + (17000 + d * 40 + k) ∧ 20000 + (17000 + d * 40 + k) < 20000 + 17000 + 120 := by omega
  have hdiv : (20000 + (17000 + d * 40 + k) - (20000 + 17000)) / 40 = d := by omega
  have hmod : (20000 + (17000 + d * 40 + k) - (20000 + 17000)) % 40 = k := by omega
  simp [h1, h2, h3, h4, h5, hdiv, hmod]

theorem stepWireValNet_postDspB {net : Netlist} (hnwLe : net.numWires ≤ DSP_A_OFF)
    (lowSt : CircuitState) (preW : Array Bit4)
    (highSt : CircuitState) (postW : Array Bit4) {d k : Nat} (hd : d < 3) (hk : k < 40) :
    stepWireValNet net lowSt preW highSt postW (POST_OFF + dspBVar d k) =
      (highSt.dsps.getD d (dspAllX 27 36)).regB.getD k .x := by
  unfold DSP_A_OFF at hnwLe
  unfold stepWireValNet dspBVar POST_OFF DSP_A_OFF DSP_B_OFF
  have h1 : ¬ (20000 + (17200 + d * 40 + k) < net.numWires) := by omega
  have h2 : ¬ (17000 ≤ 20000 + (17200 + d * 40 + k) ∧ 20000 + (17200 + d * 40 + k) < 17000 + 120) := by omega
  have h3 : ¬ (17200 ≤ 20000 + (17200 + d * 40 + k) ∧ 20000 + (17200 + d * 40 + k) < 17200 + 120) := by omega
  have h4 : ¬ (17200 + d * 40 + k < net.numWires) := by omega
  have h5 : ¬ (20000 + 17000 ≤ 20000 + (17200 + d * 40 + k) ∧ 20000 + (17200 + d * 40 + k) < 20000 + 17000 + 120) := by omega
  have h6 : 20000 + 17200 ≤ 20000 + (17200 + d * 40 + k) ∧ 20000 + (17200 + d * 40 + k) < 20000 + 17200 + 120 := by omega
  have hdiv : (20000 + (17200 + d * 40 + k) - (20000 + 17200)) / 40 = d := by omega
  have hmod : (20000 + (17200 + d * 40 + k) - (20000 + 17200)) % 40 = k := by omega
  simp [h1, h2, h3, h4, h5, h6, hdiv, hmod]

theorem stepWireValNet_noZ {net : Netlist} (lowSt : CircuitState) (hloZ : StateNoZ lowSt)
    (preW : Array Bit4) (hpreZ : ArrayNoZ preW)
    (highSt : CircuitState) (hhiZ : StateNoZ highSt)
    (postW : Array Bit4) (hpostZ : ArrayNoZ postW) (w : Nat) :
    stepWireValNet net lowSt preW highSt postW w ≠ .z := by
  unfold stepWireValNet
  split; exact hpreZ _
  split; exact (hloZ.2.2.2.2.2 _ 27 36).1 _
  split; exact (hloZ.2.2.2.2.2 _ 27 36).2 _
  split; exact hpostZ _
  split; exact (hhiZ.2.2.2.2.2 _ 27 36).1 _
  split; exact (hhiZ.2.2.2.2.2 _ 27 36).2 _
  decide

/-- Generic soundness invariant on `StepTables` with respect to `(net, lowSt, preW, highSt, postW)`
    (uses `.getD` throughout, zero `GetElem`!). -/
structure StepTablesOkNet (net : Netlist) (st : StepTables) (lowSt : CircuitState) (preW : Array Bit4)
    (highSt : CircuitState) (postW : Array Bit4) : Prop where
  hPreTbl  : SpaceTableOkNet net st.preTbl preW
  hPostTbl : SpaceTableOkNet net st.postTbl postW
  hAllByVars : ∀ vk lst, st.allByVars.get? vk = some lst →
    vk.len ≤ 4 ∧
    ∀ p ∈ lst.toList, p.2.size = pow4 vk.len ∧
      stepWireValNet net lowSt preW highSt postW p.1 ≤
        evalTT p.2 vk (stepWireValNet net lowSt preW highSt postW)
  hPreToPost : ∀ w lst, st.preToPost.get? w = some lst →
    ∀ pw ∈ lst.toList,
      stepWireValNet net lowSt preW highSt postW pw ≤ stepWireValNet net lowSt preW highSt postW w
  hDffNextConst : ∀ idx c, st.dffNextConst.get? idx = some c →
    idx < net.dffs.size ∧ highSt.dffs.getD idx .x = c
  hRam16Pre : ∀ e ∈ st.ram16RdPre.toList,
    e.1 < net.ram16s.size ∧ e.2.1 < 4 ∧ e.2.2.1.size = 4 ∧
    evalResWire (stepWireValNet net lowSt preW highSt postW) 0 e.2.2.2 =
      (ram16Read (lowSt.ram16s.getD e.1 (Bit4.allX 64))
        (e.2.2.1.map (evalResWire (stepWireValNet net lowSt preW highSt postW) 0))).getD e.2.1 .x
  hRam16Post : ∀ e ∈ st.ram16RdPost.toList,
    e.1 < net.ram16s.size ∧ e.2.1 < 4 ∧ e.2.2.1.size = 4 ∧
    evalResWire (stepWireValNet net lowSt preW highSt postW) POST_OFF e.2.2.2 =
      (ram16Read (highSt.ram16s.getD e.1 (Bit4.allX 64))
        (e.2.2.1.map (evalResWire (stepWireValNet net lowSt preW highSt postW) POST_OFF))).getD e.2.1 .x
  hMult12Pre : st.mult12PreOk = true →
    st.mult12PreA.size = 12 ∧ st.mult12PreDout.size = 24 ∧
    evalResWire (stepWireValNet net lowSt preW highSt postW) 0 (st.mult12PreA.getD 11 (.const .x)) = .zero ∧
    ∀ k < 24, evalResWire (stepWireValNet net lowSt preW highSt postW) 0 (st.mult12PreDout.getD k (.const .x)) =
      (signedMul4 12 12 24
        (st.mult12PreA.map (evalResWire (stepWireValNet net lowSt preW highSt postW) 0))
        (Bit4.natToBits 12 172)).getD k .x
  hMult12Post : st.mult12PostOk = true →
    st.mult12PostA.size = 12 ∧ st.mult12PostDout.size = 24 ∧
    evalResWire (stepWireValNet net lowSt preW highSt postW) POST_OFF (st.mult12PostA.getD 11 (.const .x)) = .zero ∧
    ∀ k < 24, evalResWire (stepWireValNet net lowSt preW highSt postW) POST_OFF (st.mult12PostDout.getD k (.const .x)) =
      (signedMul4 12 12 24
        (st.mult12PostA.map (evalResWire (stepWireValNet net lowSt preW highSt postW) POST_OFF))
        (Bit4.natToBits 12 172)).getD k .x
  hMult27Pre : ∀ didx douts, st.mult27Pre.get? didx = some douts →
    didx < net.dsps.size ∧ douts.size = 63 ∧
    (net.dsps.getD didx default).wa = 27 ∧ (net.dsps.getD didx default).wb = 36 ∧
    ∀ k < 63, evalResWire (stepWireValNet net lowSt preW highSt postW) 0 (douts.getD k (.const .x)) =
      (signedMul4 27 36 63
        (lowSt.dsps.getD didx (dspAllX 27 36)).regA
        (lowSt.dsps.getD didx (dspAllX 27 36)).regB).getD k .x
  hMult27Post : ∀ didx douts, st.mult27Post.get? didx = some douts →
    didx < net.dsps.size ∧ douts.size = 63 ∧
    (net.dsps.getD didx default).wa = 27 ∧ (net.dsps.getD didx default).wb = 36 ∧
    ∀ k < 63, evalResWire (stepWireValNet net lowSt preW highSt postW) POST_OFF (douts.getD k (.const .x)) =
      (signedMul4 27 36 63
        (highSt.dsps.getD didx (dspAllX 27 36)).regA
        (highSt.dsps.getD didx (dspAllX 27 36)).regB).getD k .x
  hMultAluPre : ∀ didx douts, st.multAluPre.get? didx = some douts →
    didx < net.dsps.size ∧ douts.size = 48 ∧
    (net.dsps.getD didx default).wa = 27 ∧ (net.dsps.getD didx default).wb = 18 ∧
    ∀ k < 48, evalResWire (stepWireValNet net lowSt preW highSt postW) 0 (douts.getD k (.const .x)) =
      (signedMul4 27 18 48
        (lowSt.dsps.getD didx (dspAllX 27 18)).regA
        (lowSt.dsps.getD didx (dspAllX 27 18)).regB).getD k .x
  hMultAluPost : ∀ didx douts, st.multAluPost.get? didx = some douts →
    didx < net.dsps.size ∧ douts.size = 48 ∧
    (net.dsps.getD didx default).wa = 27 ∧ (net.dsps.getD didx default).wb = 18 ∧
    ∀ k < 48, evalResWire (stepWireValNet net lowSt preW highSt postW) POST_OFF (douts.getD k (.const .x)) =
      (signedMul4 27 18 48
        (highSt.dsps.getD didx (dspAllX 27 18)).regA
        (highSt.dsps.getD didx (dspAllX 27 18)).regB).getD k .x

abbrev StepTablesOk (st : StepTables) (lowSt : CircuitState) (preW : Array Bit4)
    (highSt : CircuitState) (postW : Array Bit4) : Prop :=
  StepTablesOkNet serviceNetlist st lowSt preW highSt postW

theorem evalResWire_pre_eq {net : Netlist} {tbl : SpaceTable} {lowSt highSt : CircuitState}
    {preW postW : Array Bit4} (htbl : SpaceTableOkNet net tbl preW) {w : Nat} (hw : w < net.numWires) :
    evalResWire (stepWireValNet net lowSt preW highSt postW) 0 (tbl.resolve w) = preW.getD w .x := by
  have h1 := spaceTable_resolve_eq htbl w
  cases hr : tbl.resolve w with
  | const b => rw [hr] at h1; exact h1
  | wire cw =>
    have hlt := spaceTable_resolve_lt htbl hw hr
    rw [hr] at h1; dsimp only [evalResWire] at h1 ⊢
    rw [Nat.add_zero] at h1 ⊢
    rw [stepWireValNet_pre _ _ _ _ hlt, h1]

theorem evalResWire_post_eq {net : Netlist} (hnwLe : net.numWires ≤ DSP_A_OFF)
    {tbl : SpaceTable} {lowSt highSt : CircuitState}
    {preW postW : Array Bit4} (htbl : SpaceTableOkNet net tbl postW) {w : Nat} (hw : w < net.numWires) :
    evalResWire (stepWireValNet net lowSt preW highSt postW) POST_OFF (tbl.resolve w) = postW.getD w .x := by
  have h1 := spaceTable_resolve_eq htbl w
  cases hr : tbl.resolve w with
  | const b => rw [hr] at h1; exact h1
  | wire cw =>
    have hlt := spaceTable_resolve_lt htbl hw hr
    rw [hr] at h1; dsimp only [evalResWire] at h1 ⊢
    rw [Nat.add_zero] at h1
    rw [Nat.add_comm, stepWireValNet_post hnwLe _ _ _ _ hlt, h1]

private theorem registerSeqTransition_ok {net : Netlist} (W : Nat → Bit4) (highSt : CircuitState)
    (abv : Std.HashMap VarsKey (Array (Nat × Array Bit4)))
    (p2p : Std.HashMap Nat (Array Nat))
    (dc : Std.HashMap Nat Bit4)
    (dffIdxOpt : Option Nat) (postOutW : Option Nat)
    (resolved : List ResWire) (fn : List Bit4 → Bit4)
    (hAbv : ∀ vk lst, abv.get? vk = some lst →
      vk.len ≤ 4 ∧ ∀ p ∈ lst.toList, p.2.size = pow4 vk.len ∧ W p.1 ≤ evalTT p.2 vk W)
    (hP2p : ∀ w lst, p2p.get? w = some lst → ∀ pw ∈ lst.toList, W pw ≤ W w)
    (hDc : ∀ idx c, dc.get? idx = some c → idx < net.dffs.size ∧ highSt.dffs.getD idx .x = c)
    (hPostEq : ∀ pw, postOutW = some pw → W pw = fn (resolved.map (evalResWire W 0)))
    (hDffEq : ∀ idx, dffIdxOpt = some idx →
      idx < net.dffs.size ∧ highSt.dffs.getD idx .x = fn (resolved.map (evalResWire W 0))) :
    let res := registerSeqTransition abv p2p dc dffIdxOpt postOutW resolved fn
    (∀ vk lst, res.1.get? vk = some lst →
      vk.len ≤ 4 ∧ ∀ p ∈ lst.toList, p.2.size = pow4 vk.len ∧ W p.1 ≤ evalTT p.2 vk W) ∧
    (∀ w lst, res.2.1.get? w = some lst → ∀ pw ∈ lst.toList, W pw ≤ W w) ∧
    (∀ idx c, res.2.2.get? idx = some c → idx < net.dffs.size ∧ highSt.dffs.getD idx .x = c) := by
  unfold registerSeqTransition
  have hInsEq : ∀ (x : Nat) (xs : List Nat),
      registerSeqTransition.insertSorted x xs = registerGateOut.insertSorted x xs := by
    intro x xs; induction xs with
    | nil => rfl
    | cons y ys ih =>
      unfold registerSeqTransition.insertSorted registerGateOut.insertSorted
      split
      · rfl
      · split
        · rfl
        · exact congrArg (y :: ·) ih
  have hFoldEq : ∀ (ls : List Nat),
      ls.foldl (fun acc w => registerSeqTransition.insertSorted w acc) [] =
      ls.foldl (fun acc w => registerGateOut.insertSorted w acc) [] := by
    intro ls
    have hgo : ∀ (xs init : List Nat),
        xs.foldl (fun acc w => registerSeqTransition.insertSorted w acc) init =
        xs.foldl (fun acc w => registerGateOut.insertSorted w acc) init := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons a rest ih => intro init; simp only [List.foldl_cons, hInsEq]
    exact hgo ls []
  simp only [hFoldEq]
  split
  · exact ⟨hAbv, hP2p, hDc⟩
  · rename_i vk hvk
    have hSorted := foldl_insertSorted_spec (resolved.filterMap fun r => match r with | .wire w => some w | .const _ => none)
    have hndList := hSorted.1.imp (fun h => Nat.ne_of_lt h)
    rcases varsKey_ofSortedList_len hvk with ⟨hvkLen, hvkLe4, hvkGet⟩
    have hvkNd := varsKey_ofSortedList_nodup hndList hvk
    let fullTT : Array Bit4 := Array.ofFn (n := pow4 vk.len) fun i =>
        fn (resolved.map fun r => match r with
          | .const b => b
          | .wire w =>
            if vk.len ≥ 1 && vk.v0 == w then ttArgVal vk.len i.val 0
            else if vk.len ≥ 2 && vk.v1 == w then ttArgVal vk.len i.val 1
            else if vk.len ≥ 3 && vk.v2 == w then ttArgVal vk.len i.val 2
            else if vk.len ≥ 4 && vk.v3 == w then ttArgVal vk.len i.val 3
            else .x)
    have hFullEq : evalTT fullTT vk W = fn (resolved.map (evalResWire W 0)) := by
      have hidxLt := varsKeyIdx_lt vk W
      rw [evalTT_eq_getD, array_getD_pos _ _ _ (by simp [fullTT, hidxLt])]
      dsimp only [fullTT]; rw [Array.getElem_ofFn]
      congr 1; apply List.map_congr_left
      intro r hr
      cases r with
      | const b => rfl
      | wire w =>
        have hwMem : w ∈ (resolved.filterMap fun r => match r with | .wire w => some w | .const _ => none).foldl
            (fun acc w => registerGateOut.insertSorted w acc) [] := by
          rw [hSorted.2]; exact List.mem_filterMap.mpr ⟨.wire w, hr, rfl⟩
        rcases List.mem_iff_getElem.mp hwMem with ⟨j, hj, rfl⟩
        have hjvk : j < vk.len := hvkLen.symm ▸ hj
        have hmemVk : ∃ j' < vk.len, vk.get j' = _ := ⟨j, hjvk, hvkGet j hjvk⟩
        dsimp only
        simp only [evalResWire, Nat.add_zero]
        exact lookupVarsKey_eq vk hvkNd hvkLe4 W _ hmemVk
    have hRed := reduceVarsTT_sound vk hvkLe4 fullTT W
    have hRedSz : (reduceVarsTT vk fullTT).2.size = pow4 (reduceVarsTT vk fullTT).1.len := by
      unfold reduceVarsTT; dsimp only; split
      · simp [fullTT]
      · unfold projectTT
        let kp := (List.range vk.len).filter (fun j => ttVarUsed fullTT vk.len j)
        change (Array.ofFn (n := pow4 kp.length) _).size = pow4 ((VarsKey.ofSortedList (kp.map (vk.get ·))).getD VarsKey.empty).len
        rw [Array.size_ofFn]
        match hml : kp.map (vk.get ·) with
        | [] => have : kp.length = 0 := (by simpa using congrArg List.length hml); simp [VarsKey.ofSortedList, Option.getD, this]
        | [_] => have : kp.length = 1 := (by simpa using congrArg List.length hml); simp [VarsKey.ofSortedList, Option.getD, this]
        | [_, _] => have : kp.length = 2 := (by simpa using congrArg List.length hml); simp [VarsKey.ofSortedList, Option.getD, this]
        | [_, _, _] => have : kp.length = 3 := (by simpa using congrArg List.length hml); simp [VarsKey.ofSortedList, Option.getD, this]
        | [_, _, _, _] => have : kp.length = 4 := (by simpa using congrArg List.length hml); simp [VarsKey.ofSortedList, Option.getD, this]
        | _ :: _ :: _ :: _ :: _ :: _ =>
          have hkpLe : kp.length ≤ 4 := Nat.le_trans (by simpa [kp] using List.length_filter_le _ (List.range vk.len)) hvkLe4
          have := congrArg List.length hml; simp at this; omega
    cases hredEq : reduceVarsTT vk fullTT with
    | mk rvk rtt =>
    rw [hredEq] at hRed hRedSz
    dsimp only at hRed hRedSz ⊢
    have hRttEq : evalTT rtt rvk W = fn (resolved.map (evalResWire W 0)) := hRed.2.2.trans hFullEq
    split
    · rename_i hlen0
      have h0 : rvk.len = 0 := beq_iff_eq.mp hlen0
      have hcEq : fn (resolved.map (evalResWire W 0)) = rtt.getD 0 .x := by
        rw [← hRttEq]; unfold evalTT; simp [h0]
      refine ⟨hAbv, hP2p, ?_⟩
      cases hd : dffIdxOpt with
      | none => exact hDc
      | some idx0 =>
        intro idx c hget
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hget
        by_cases heq : idx0 == idx
        · have hEq : idx0 = idx := beq_iff_eq.mp heq; subst hEq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
          have hd0 := hDffEq idx0 hd
          exact ⟨hd0.1, hd0.2.trans (hcEq.trans hget)⟩
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hget
          exact hDc idx c (by rwa [Std.HashMap.get?_eq_getElem?])
    · split
      · rename_i hId
        simp only [Bool.and_eq_true, beq_iff_eq] at hId
        have hLe : evalTT rtt rvk W ≤ W rvk.v0 := by
          have h1 := ttLeBool_sound rtt ttId4 rvk W hRedSz hId.2
          have h2 : evalTT ttId4 rvk W = W rvk.v0 := by
            unfold evalTT ttId4; simp only [hId.1]; cases W rvk.v0 <;> rfl
          exact h2 ▸ h1
        refine ⟨hAbv, ?_, hDc⟩
        cases hp : postOutW with
        | none => exact hP2p
        | some pw0 =>
          intro w lst hget pw hmem
          rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hget
          by_cases heq : rvk.v0 == w
          · have hEq : rvk.v0 = w := beq_iff_eq.mp heq; subst hEq
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
            rw [← hget, Array.toList_push, List.mem_append] at hmem
            rcases hmem with hold | hnew
            · cases hprev : p2p.get? rvk.v0 with
              | none =>
                rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hprev] at hold; simp at hold
              | some plst =>
                rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hprev] at hold
                exact hP2p rvk.v0 plst hprev pw hold
            · rcases List.mem_singleton.mp hnew with rfl
              rw [hPostEq pw hp, ← hRttEq]; exact hLe
          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hget
            exact hP2p w lst (by rwa [Std.HashMap.get?_eq_getElem?]) pw hmem
      · refine ⟨?_, hP2p, hDc⟩
        cases hp : postOutW with
        | none => exact hAbv
        | some pw0 =>
          intro vk' lst hget
          rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hget
          by_cases heq : rvk == vk'
          · have hEq : rvk = vk' := beq_iff_eq.mp heq; subst hEq
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
            rw [← hget]
            refine ⟨hRed.1, fun p hmem => ?_⟩
            rw [Array.toList_push, List.mem_append] at hmem
            rcases hmem with hold | hnew
            · cases hprev : abv.get? rvk with
              | none =>
                rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hprev] at hold; simp at hold
              | some plst =>
                rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hprev] at hold
                exact (hAbv rvk plst hprev).2 p hold
            · rcases List.mem_singleton.mp hnew with rfl
              exact ⟨hRedSz, by rw [hPostEq pw0 hp, hRttEq]; exact Bit4.le_refl _⟩
          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hget
            exact hAbv vk' lst (by rwa [Std.HashMap.get?_eq_getElem?])

private theorem dffStepBit_eq_seq (k : DffKind) (q d ce ctrl : Bit4) :
    (match k with
     | .dffre => dffSyncNext false q d ce ctrl
     | .dffse => dffSyncNext true q d ce ctrl
     | .dffce => dffAsyncRise false q d ce ctrl
     | .dffpe => dffAsyncRise true q d ce ctrl) = dffStepBit k q d ce ctrl := by
  cases k <;> rfl

private theorem stepTablesRam16_ok {net : Netlist} (hnwLe : net.numWires ≤ DSP_A_OFF)
    (preTbl postTbl : SpaceTable)
    (lowSt highSt : CircuitState) (preW postW : Array Bit4)
    (hPreTbl : SpaceTableOkNet net preTbl preW) (hPostTbl : SpaceTableOkNet net postTbl postW)
    (acc : StepTables) (hacc : StepTablesOkNet net acc lowSt preW highSt postW)
    (ridx : Nat) (dout rad : Array WireId)
    (hPreEq : CombCellEq lowSt preW (.ram16Rd ridx dout rad))
    (hPostEq : CombCellEq highSt postW (.ram16Rd ridx dout rad)) :
    StepTablesOkNet net (stepTablesCombStep net preTbl postTbl acc (.ram16Rd ridx dout rad))
      lowSt preW highSt postW := by
  let W := stepWireValNet net lowSt preW highSt postW
  dsimp only [CombCellEq] at hPreEq hPostEq
  dsimp only [stepTablesCombStep]
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hrLt, hdSz⟩, hradSz⟩, hdBnd⟩, hradBnd⟩
    have hRadPreEq : (rad.map preTbl.resolve).map (evalResWire W 0) = getWires preW rad := by
      apply Array.ext
      · simp [getWires]
      · intro k h1 _
        have hk : k < rad.size := by simpa using h1
        simp only [Array.getElem_map, getWires]
        exact evalResWire_pre_eq hPreTbl (of_decide_eq_true (Array.all_eq_true.mp hradBnd k hk))
    have hRadPostEq : (rad.map postTbl.resolve).map (evalResWire W POST_OFF) = getWires postW rad := by
      apply Array.ext
      · simp [getWires]
      · intro k h1 _
        have hk : k < rad.size := by simpa using h1
        simp only [Array.getElem_map, getWires]
        exact evalResWire_post_eq hnwLe hPostTbl (of_decide_eq_true (Array.all_eq_true.mp hradBnd k hk))
    have hRPre : ∀ e ∈ (foldRange 4 acc.ram16RdPre fun arr pl =>
        arr.push (ridx, pl, rad.map preTbl.resolve, preTbl.resolve (dout.getD pl 0))).toList,
        e.1 < net.ram16s.size ∧ e.2.1 < 4 ∧ e.2.2.1.size = 4 ∧
        evalResWire W 0 e.2.2.2 = (ram16Read (lowSt.ram16s.getD e.1 (Bit4.allX 64)) (e.2.2.1.map (evalResWire W 0))).getD e.2.1 .x :=
      foldRange_inv 4 acc.ram16RdPre _
        (fun arr => ∀ e ∈ arr.toList,
          e.1 < net.ram16s.size ∧ e.2.1 < 4 ∧ e.2.2.1.size = 4 ∧
          evalResWire W 0 e.2.2.2 = (ram16Read (lowSt.ram16s.getD e.1 (Bit4.allX 64)) (e.2.2.1.map (evalResWire W 0))).getD e.2.1 .x)
        hacc.hRam16Pre fun arr pl hpl harr e he => by
        rw [Array.toList_push, List.mem_append] at he
        rcases he with hold | hnew
        · exact harr e hold
        · rcases List.mem_singleton.mp hnew with rfl
          have hplD : pl < dout.size := hdSz ▸ hpl
          have hresSz : (ram16Read (lowSt.ram16s.getD ridx (Bit4.allX 64)) (getWires preW rad)).size = 4 := by
            unfold ram16Read; cases Bit4.bitsToOptionNat _ <;> simp [Bit4.allX]
          have hdLt : dout.getD pl 0 < net.numWires := by
            rw [array_getD_pos _ _ _ hplD]
            exact of_decide_eq_true (Array.all_eq_true.mp hdBnd pl hplD)
          refine ⟨hrLt, hpl, by simp [hradSz], ?_⟩
          rw [evalResWire_pre_eq hPreTbl hdLt, hRadPreEq]
          exact hPreEq pl (by omega)
    have hRPost : ∀ e ∈ (foldRange 4 acc.ram16RdPost fun arr pl =>
        arr.push (ridx, pl, rad.map postTbl.resolve, postTbl.resolve (dout.getD pl 0))).toList,
        e.1 < net.ram16s.size ∧ e.2.1 < 4 ∧ e.2.2.1.size = 4 ∧
        evalResWire W POST_OFF e.2.2.2 = (ram16Read (highSt.ram16s.getD e.1 (Bit4.allX 64)) (e.2.2.1.map (evalResWire W POST_OFF))).getD e.2.1 .x :=
      foldRange_inv 4 acc.ram16RdPost _
        (fun arr => ∀ e ∈ arr.toList,
          e.1 < net.ram16s.size ∧ e.2.1 < 4 ∧ e.2.2.1.size = 4 ∧
          evalResWire W POST_OFF e.2.2.2 = (ram16Read (highSt.ram16s.getD e.1 (Bit4.allX 64)) (e.2.2.1.map (evalResWire W POST_OFF))).getD e.2.1 .x)
        hacc.hRam16Post fun arr pl hpl harr e he => by
        rw [Array.toList_push, List.mem_append] at he
        rcases he with hold | hnew
        · exact harr e hold
        · rcases List.mem_singleton.mp hnew with rfl
          have hplD : pl < dout.size := hdSz ▸ hpl
          have hresSz : (ram16Read (highSt.ram16s.getD ridx (Bit4.allX 64)) (getWires postW rad)).size = 4 := by
            unfold ram16Read; cases Bit4.bitsToOptionNat _ <;> simp [Bit4.allX]
          have hdLt : dout.getD pl 0 < net.numWires := by
            rw [array_getD_pos _ _ _ hplD]
            exact of_decide_eq_true (Array.all_eq_true.mp hdBnd pl hplD)
          refine ⟨hrLt, hpl, by simp [hradSz], ?_⟩
          rw [evalResWire_post_eq hnwLe hPostTbl hdLt, hRadPostEq]
          exact hPostEq pl (by omega)
    exact ⟨hacc.hPreTbl, hacc.hPostTbl, hacc.hAllByVars, hacc.hPreToPost, hacc.hDffNextConst,
           hRPre, hRPost, hacc.hMult12Pre, hacc.hMult12Post,
           hacc.hMult27Pre, hacc.hMult27Post, hacc.hMultAluPre, hacc.hMultAluPost⟩
  · exact hacc

private theorem stepTablesMult12Pre_ok {net : Netlist}
    (preTbl : SpaceTable) (lowSt highSt : CircuitState) (preW postW : Array Bit4)
    (hPreTbl : SpaceTableOkNet net preTbl preW)
    (acc : StepTables) (hacc : StepTablesOkNet net acc lowSt preW highSt postW)
    (dout a b : Array WireId) (hPreEq : CombCellEq lowSt preW (.mult12 dout a b)) :
    StepTablesOkNet net
      (if (dout.all (· < net.numWires) && a.all (· < net.numWires) && b.all (· < net.numWires)) &&
          checkMult12Pins preTbl a b dout then
        { acc with mult12PreOk := true, mult12PreA := a.map preTbl.resolve, mult12PreDout := dout.map preTbl.resolve }
       else acc)
      lowSt preW highSt postW := by
  let W := stepWireValNet net lowSt preW highSt postW
  dsimp only [CombCellEq] at hPreEq
  split
  · rename_i hok
    simp only [checkMult12Pins, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨hdBnd, haBnd⟩, _⟩, ⟨⟨⟨⟨haSz, hbSz⟩, hdSz⟩, ha11⟩, hb172⟩⟩
    have hAEq : (a.map preTbl.resolve).map (evalResWire W 0) = getWires preW a := by
      apply Array.ext
      · simp [getWires]
      · intro k h1 _
        have hk : k < a.size := by simpa using h1
        simp only [Array.getElem_map, getWires]
        exact evalResWire_pre_eq hPreTbl (of_decide_eq_true (Array.all_eq_true.mp haBnd k hk))
    have hBEq : getWires preW b = Bit4.natToBits 12 172 := by
      apply Array.ext
      · simp [getWires, Bit4.natToBits, hbSz]
      · intro k h1 _
        have hk : k < 12 := by simpa [getWires, hbSz] using h1
        have hkb : k < b.size := hbSz ▸ hk
        simp only [getWires, Array.getElem_map, Bit4.natToBits, Array.getElem_ofFn]
        have hk1 := List.all_eq_true.mp hb172 k (List.mem_range.mpr hk)
        have hres := spaceTable_resolve_eq hPreTbl (b.getD k 0)
        rw [beq_iff_eq.mp hk1] at hres
        have hget : b.getD k 0 = b[k] := by simp [Array.getD, hkb]
        rw [hget] at hres; exact hres.symm
    have hA11 : evalResWire W 0 ((a.map preTbl.resolve).getD 11 (.const .x)) = .zero := by
      have h11 : 11 < a.size := by omega
      rw [array_getD_pos _ _ _ (by simp [h11]), Array.getElem_map]
      have hget : a.getD 11 0 = a[11] := by simp [Array.getD, h11]
      rw [hget] at ha11; rw [ha11]; rfl
    refine ⟨hacc.hPreTbl, hacc.hPostTbl, hacc.hAllByVars, hacc.hPreToPost, hacc.hDffNextConst,
            hacc.hRam16Pre, hacc.hRam16Post,
            fun _ => ⟨by simp [haSz], by simp [hdSz], hA11, fun k hk => ?_⟩,
            hacc.hMult12Post, hacc.hMult27Pre, hacc.hMult27Post, hacc.hMultAluPre, hacc.hMultAluPost⟩
    have hkd : k < dout.size := hdSz ▸ hk
    rw [array_getD_pos _ _ _ (by simp [hkd]), Array.getElem_map]
    have hdLt := of_decide_eq_true (Array.all_eq_true.mp hdBnd k hkd)
    rw [evalResWire_pre_eq hPreTbl hdLt, hAEq, ← hBEq]
    have hget : dout.getD k 0 = dout[k] := by simp [Array.getD, hkd]
    rw [← hget]
    exact hPreEq k (by rw [signedMul4_size, hdSz]; omega)
  · exact hacc

private theorem stepTablesMult12Post_ok {net : Netlist} (hnwLe : net.numWires ≤ DSP_A_OFF)
    (postTbl : SpaceTable) (lowSt highSt : CircuitState) (preW postW : Array Bit4)
    (hPostTbl : SpaceTableOkNet net postTbl postW)
    (acc1 : StepTables) (hacc1 : StepTablesOkNet net acc1 lowSt preW highSt postW)
    (dout a b : Array WireId) (hPostEq : CombCellEq highSt postW (.mult12 dout a b)) :
    StepTablesOkNet net
      (if (dout.all (· < net.numWires) && a.all (· < net.numWires) && b.all (· < net.numWires)) &&
          checkMult12Pins postTbl a b dout then
        { acc1 with mult12PostOk := true, mult12PostA := a.map postTbl.resolve, mult12PostDout := dout.map postTbl.resolve }
       else acc1)
      lowSt preW highSt postW := by
  let W := stepWireValNet net lowSt preW highSt postW
  dsimp only [CombCellEq] at hPostEq
  split
  · rename_i hok
    simp only [checkMult12Pins, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨hdBnd, haBnd⟩, _⟩, ⟨⟨⟨⟨haSz, hbSz⟩, hdSz⟩, ha11⟩, hb172⟩⟩
    have hAEq : (a.map postTbl.resolve).map (evalResWire W POST_OFF) = getWires postW a := by
      apply Array.ext
      · simp [getWires]
      · intro k h1 _
        have hk : k < a.size := by simpa using h1
        simp only [Array.getElem_map, getWires]
        exact evalResWire_post_eq hnwLe hPostTbl (of_decide_eq_true (Array.all_eq_true.mp haBnd k hk))
    have hBEq : getWires postW b = Bit4.natToBits 12 172 := by
      apply Array.ext
      · simp [getWires, Bit4.natToBits, hbSz]
      · intro k h1 _
        have hk : k < 12 := by simpa [getWires, hbSz] using h1
        have hkb : k < b.size := hbSz ▸ hk
        simp only [getWires, Array.getElem_map, Bit4.natToBits, Array.getElem_ofFn]
        have hk1 := List.all_eq_true.mp hb172 k (List.mem_range.mpr hk)
        have hres := spaceTable_resolve_eq hPostTbl (b.getD k 0)
        rw [beq_iff_eq.mp hk1] at hres
        have hget : b.getD k 0 = b[k] := by simp [Array.getD, hkb]
        rw [hget] at hres; exact hres.symm
    have hA11 : evalResWire W POST_OFF ((a.map postTbl.resolve).getD 11 (.const .x)) = .zero := by
      have h11 : 11 < a.size := by omega
      rw [array_getD_pos _ _ _ (by simp [h11]), Array.getElem_map]
      have hget : a.getD 11 0 = a[11] := by simp [Array.getD, h11]
      rw [hget] at ha11; rw [ha11]; rfl
    refine ⟨hacc1.hPreTbl, hacc1.hPostTbl, hacc1.hAllByVars, hacc1.hPreToPost, hacc1.hDffNextConst,
            hacc1.hRam16Pre, hacc1.hRam16Post, hacc1.hMult12Pre,
            fun _ => ⟨by simp [haSz], by simp [hdSz], hA11, fun k hk => ?_⟩,
            hacc1.hMult27Pre, hacc1.hMult27Post, hacc1.hMultAluPre, hacc1.hMultAluPost⟩
    have hkd : k < dout.size := hdSz ▸ hk
    rw [array_getD_pos _ _ _ (by simp [hkd]), Array.getElem_map]
    have hdLt := of_decide_eq_true (Array.all_eq_true.mp hdBnd k hkd)
    rw [evalResWire_post_eq hnwLe hPostTbl hdLt, hAEq, ← hBEq]
    have hget : dout.getD k 0 = dout[k] := by simp [Array.getD, hkd]
    rw [← hget]
    exact hPostEq k (by rw [signedMul4_size, hdSz]; omega)
  · exact hacc1

private theorem stepTablesMult27_ok {net : Netlist} (hnwLe : net.numWires ≤ DSP_A_OFF)
    (preTbl postTbl : SpaceTable)
    (lowSt highSt : CircuitState) (preW postW : Array Bit4)
    (hPreTbl : SpaceTableOkNet net preTbl preW) (hPostTbl : SpaceTableOkNet net postTbl postW)
    (acc : StepTables) (hacc : StepTablesOkNet net acc lowSt preW highSt postW)
    (didx : Nat) (dout : Array WireId)
    (hPreEq : CombCellEq lowSt preW (.mult27Rd didx dout))
    (hPostEq : CombCellEq highSt postW (.mult27Rd didx dout)) :
    StepTablesOkNet net (stepTablesCombStep net preTbl postTbl acc (.mult27Rd didx dout))
      lowSt preW highSt postW := by
  dsimp only [CombCellEq] at hPreEq hPostEq
  dsimp only [stepTablesCombStep]
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hdLt, hdSz⟩, hdBnd⟩, hwa⟩, hwb⟩
    refine ⟨hacc.hPreTbl, hacc.hPostTbl, hacc.hAllByVars, hacc.hPreToPost, hacc.hDffNextConst,
            hacc.hRam16Pre, hacc.hRam16Post, hacc.hMult12Pre, hacc.hMult12Post,
            fun di ds hget => ?_, fun di ds hget => ?_, hacc.hMultAluPre, hacc.hMultAluPost⟩
    · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hget
      by_cases heq : didx == di
      · have hEq : didx = di := beq_iff_eq.mp heq; subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget; rw [← hget]
        refine ⟨hdLt, by simp [hdSz], hwa, hwb, fun k hk => ?_⟩
        have hkd : k < dout.size := hdSz ▸ hk
        rw [array_getD_pos _ _ _ (by simp [hkd]), Array.getElem_map]
        rw [evalResWire_pre_eq hPreTbl (of_decide_eq_true (Array.all_eq_true.mp hdBnd k hkd))]
        have hgetK : dout.getD k 0 = dout[k] := by simp [Array.getD, hkd]
        rw [← hgetK]; exact hPreEq k (by rw [signedMul4_size, hdSz]; omega)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hget
        exact hacc.hMult27Pre di ds (by rwa [Std.HashMap.get?_eq_getElem?])
    · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hget
      by_cases heq : didx == di
      · have hEq : didx = di := beq_iff_eq.mp heq; subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget; rw [← hget]
        refine ⟨hdLt, by simp [hdSz], hwa, hwb, fun k hk => ?_⟩
        have hkd : k < dout.size := hdSz ▸ hk
        rw [array_getD_pos _ _ _ (by simp [hkd]), Array.getElem_map]
        rw [evalResWire_post_eq hnwLe hPostTbl (of_decide_eq_true (Array.all_eq_true.mp hdBnd k hkd))]
        have hgetK : dout.getD k 0 = dout[k] := by simp [Array.getD, hkd]
        rw [← hgetK]; exact hPostEq k (by rw [signedMul4_size, hdSz]; omega)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hget
        exact hacc.hMult27Post di ds (by rwa [Std.HashMap.get?_eq_getElem?])
  · exact hacc

private theorem stepTablesMultAlu_ok {net : Netlist} (hnwLe : net.numWires ≤ DSP_A_OFF)
    (preTbl postTbl : SpaceTable)
    (lowSt highSt : CircuitState) (preW postW : Array Bit4)
    (hPreTbl : SpaceTableOkNet net preTbl preW) (hPostTbl : SpaceTableOkNet net postTbl postW)
    (acc : StepTables) (hacc : StepTablesOkNet net acc lowSt preW highSt postW)
    (didx : Nat) (dout : Array WireId)
    (hPreEq : CombCellEq lowSt preW (.multAluRd didx dout))
    (hPostEq : CombCellEq highSt postW (.multAluRd didx dout)) :
    StepTablesOkNet net (stepTablesCombStep net preTbl postTbl acc (.multAluRd didx dout))
      lowSt preW highSt postW := by
  dsimp only [CombCellEq] at hPreEq hPostEq
  dsimp only [stepTablesCombStep]
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hdLt, hdSz⟩, hdBnd⟩, hwa⟩, hwb⟩
    refine ⟨hacc.hPreTbl, hacc.hPostTbl, hacc.hAllByVars, hacc.hPreToPost, hacc.hDffNextConst,
            hacc.hRam16Pre, hacc.hRam16Post, hacc.hMult12Pre, hacc.hMult12Post,
            hacc.hMult27Pre, hacc.hMult27Post, fun di ds hget => ?_, fun di ds hget => ?_⟩
    · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hget
      by_cases heq : didx == di
      · have hEq : didx = di := beq_iff_eq.mp heq; subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget; rw [← hget]
        refine ⟨hdLt, by simp [hdSz], hwa, hwb, fun k hk => ?_⟩
        have hkd : k < dout.size := hdSz ▸ hk
        rw [array_getD_pos _ _ _ (by simp [hkd]), Array.getElem_map]
        rw [evalResWire_pre_eq hPreTbl (of_decide_eq_true (Array.all_eq_true.mp hdBnd k hkd))]
        have hgetK : dout.getD k 0 = dout[k] := by simp [Array.getD, hkd]
        rw [← hgetK]; exact hPreEq k (by rw [signedMul4_size, hdSz]; omega)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hget
        exact hacc.hMultAluPre di ds (by rwa [Std.HashMap.get?_eq_getElem?])
    · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hget
      by_cases heq : didx == di
      · have hEq : didx = di := beq_iff_eq.mp heq; subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget; rw [← hget]
        refine ⟨hdLt, by simp [hdSz], hwa, hwb, fun k hk => ?_⟩
        have hkd : k < dout.size := hdSz ▸ hk
        rw [array_getD_pos _ _ _ (by simp [hkd]), Array.getElem_map]
        rw [evalResWire_post_eq hnwLe hPostTbl (of_decide_eq_true (Array.all_eq_true.mp hdBnd k hkd))]
        have hgetK : dout.getD k 0 = dout[k] := by simp [Array.getD, hkd]
        rw [← hgetK]; exact hPostEq k (by rw [signedMul4_size, hdSz]; omega)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hget
        exact hacc.hMultAluPost di ds (by rwa [Std.HashMap.get?_eq_getElem?])
  · exact hacc

private theorem stepTablesCombCell_ok {net : Netlist} (hnwLe : net.numWires ≤ DSP_A_OFF)
    (preTbl postTbl : SpaceTable)
    (lowSt highSt : CircuitState) (preW postW : Array Bit4)
    (hPreTbl : SpaceTableOkNet net preTbl preW) (hPostTbl : SpaceTableOkNet net postTbl postW)
    (acc : StepTables) (hacc : StepTablesOkNet net acc lowSt preW highSt postW)
    (cell : CombCell) (hPreEq : CombCellEq lowSt preW cell) (hPostEq : CombCellEq highSt postW cell) :
    StepTablesOkNet net (stepTablesCombStep net preTbl postTbl acc cell) lowSt preW highSt postW := by
  cases cell with
  | ram16Rd ridx dout rad =>
    exact stepTablesRam16_ok hnwLe preTbl postTbl lowSt highSt preW postW hPreTbl hPostTbl acc hacc ridx dout rad hPreEq hPostEq
  | mult12 dout a b =>
    unfold stepTablesCombStep
    exact stepTablesMult12Post_ok hnwLe postTbl lowSt highSt preW postW hPostTbl _
      (stepTablesMult12Pre_ok preTbl lowSt highSt preW postW hPreTbl acc hacc dout a b hPreEq)
      dout a b hPostEq
  | mult27Rd didx dout =>
    exact stepTablesMult27_ok hnwLe preTbl postTbl lowSt highSt preW postW hPreTbl hPostTbl acc hacc didx dout hPreEq hPostEq
  | multAluRd didx dout =>
    exact stepTablesMultAlu_ok hnwLe preTbl postTbl lowSt highSt preW postW hPreTbl hPostTbl acc hacc didx dout hPreEq hPostEq
  | vcc _ | gnd _ | buf _ _ | inv _ _ | lut2 _ _ _ _ | lut3 _ _ _ _ _ | lut4 _ _ _ _ _ _ | mux2 _ _ _ _ | alu _ _ _ _ _ _ _ =>
    exact hacc

private theorem dspNext_regA_bit (cell : DspCell) (s : DspRegState) (preW : Array Bit4)
    (hrst0 : preW.getD cell.rst .x = .zero) (k : Nat) (hk : k < cell.a.size) :
    (dspNext cell.wa cell.wb s (preW.getD cell.ce .x) (preW.getD cell.rst .x)
      (getWires preW cell.a) (getWires preW cell.b)).regA.getD k .x =
    dspBitNextFn (s.regA.getD k .x) (preW.getD cell.a[k] .x) (preW.getD cell.ce .x) := by
  unfold dspNext; rw [hrst0]
  cases preW.getD cell.ce .x with
  | zero => rfl
  | one => simp [getWires, Array.getD, hk, dspBitNextFn]
  | x => simp [dspAllX, Bit4.allX, Array.getD, dspBitNextFn]
  | z => simp [dspAllX, Bit4.allX, Array.getD, dspBitNextFn]

private theorem dspNext_regB_bit (cell : DspCell) (s : DspRegState) (preW : Array Bit4)
    (hrst0 : preW.getD cell.rst .x = .zero) (k : Nat) (hk : k < cell.b.size) :
    (dspNext cell.wa cell.wb s (preW.getD cell.ce .x) (preW.getD cell.rst .x)
      (getWires preW cell.a) (getWires preW cell.b)).regB.getD k .x =
    dspBitNextFn (s.regB.getD k .x) (preW.getD cell.b[k] .x) (preW.getD cell.ce .x) := by
  unfold dspNext; rw [hrst0]
  cases preW.getD cell.ce .x with
  | zero => rfl
  | one => simp [getWires, Array.getD, hk, dspBitNextFn]
  | x => simp [dspAllX, Bit4.allX, Array.getD, dspBitNextFn]
  | z => simp [dspAllX, Bit4.allX, Array.getD, dspBitNextFn]

private theorem prom_hold_wires (net : Netlist) (roms : Array (Array Nat))
    (hwf : checkNetlistSvexWfNet net roms = true)
    (hssa : checkCombSSA net.numWires net.combCells = true)
    (hdisj : checkSeedsDisjoint net #[0, 1, 2] = true)
    (hdspWf : NetlistDspWellFormed net) (hnw : 2 < net.numWires)
    (lowSt : CircuitState) (hlowSh : StateShape net lowSt) (currRst rx : Bool) :
    let preW := evalCombAll net lowSt (seedAll net lowSt (svcInputs currRst rx))
    let highSt := stepSeqEdge net roms lowSt preW false
    let postW := evalCombAll net highSt (seedAll net highSt (svcInputs currRst rx))
    ∀ i (hi : i < net.proms.size),
      preW.getD net.proms[i].ce .x = .zero → preW.getD net.proms[i].rst .x = .zero →
      ∀ w ∈ net.proms[i].dout.toList, postW.getD w .x = preW.getD w .x := by
  intro preW highSt postW i hi hce0 hrst0 w hw
  have hhighSh : StateShape net highSt := stepSeqEdge_shape net hdspWf roms hlowSh preW
  have hPre := (evalCombAll_seedAll_wires_generic net hssa hdisj hnw lowSt hlowSh currRst rx).2.2.2.2.1 i hi
  have hPost := (evalCombAll_seedAll_wires_generic net hssa hdisj hnw highSt hhighSh currRst rx).2.2.2.2.1 i hi
  have hPromWf := netlist_prom_wf hwf i hi
  dsimp only at hPromWf
  have hpGet : net.proms.getD i default = net.proms[i] := by simp [Array.getD, hi]
  rw [hpGet] at hPromWf
  rcases List.mem_iff_getElem.mp hw with ⟨b, hb, rfl⟩
  have hb' : b < net.proms[i].dout.size := by simpa using hb
  have hbw : b < net.proms[i].bitWidth := hPromWf.2.2.1 ▸ hb'
  simp only [Array.getElem_toList]
  rw [hPost b hb' hbw, hPre b hb' hbw]
  dsimp only [highSt]; unfold stepSeqEdge
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [array_getD_pos (Array.ofFn _) i _ (by simp [hi]), Array.getElem_ofFn]
  have hpi : net.proms[(⟨i, hi⟩ : Fin net.proms.size)]! = net.proms[i] := getElem!_pos net.proms i hi
  rw [hpi]; unfold promNext; rw [hrst0, hce0]

private theorem sdpb_hold_wires (net : Netlist) (roms : Array (Array Nat))
    (hwf : checkNetlistSvexWfNet net roms = true)
    (hssa : checkCombSSA net.numWires net.combCells = true)
    (hdisj : checkSeedsDisjoint net #[0, 1, 2] = true)
    (hdspWf : NetlistDspWellFormed net) (hnw : 2 < net.numWires)
    (lowSt : CircuitState) (hlowSh : StateShape net lowSt) (currRst rx : Bool) :
    let preW := evalCombAll net lowSt (seedAll net lowSt (svcInputs currRst rx))
    let highSt := stepSeqEdge net roms lowSt preW false
    let postW := evalCombAll net highSt (seedAll net highSt (svcInputs currRst rx))
    ∀ i (hi : i < net.sdpbs.size),
      preW.getD net.sdpbs[i].ceb .x = .zero → preW.getD net.sdpbs[i].rst .x = .zero →
      ∀ w ∈ net.sdpbs[i].dout.toList, postW.getD w .x = preW.getD w .x := by
  intro preW highSt postW i hi hce0 hrst0 w hw
  have hhighSh : StateShape net highSt := stepSeqEdge_shape net hdspWf roms hlowSh preW
  have hPre := (evalCombAll_seedAll_wires_generic net hssa hdisj hnw lowSt hlowSh currRst rx).2.2.2.2.2.1 i hi
  have hPost := (evalCombAll_seedAll_wires_generic net hssa hdisj hnw highSt hhighSh currRst rx).2.2.2.2.2.1 i hi
  have hSdpbWf := netlist_sdpb_wf hwf i hi
  dsimp only at hSdpbWf
  have hsGet : net.sdpbs.getD i default = net.sdpbs[i] := by simp [Array.getD, hi]
  rw [hsGet] at hSdpbWf
  rcases List.mem_iff_getElem.mp hw with ⟨b, hb, rfl⟩
  have hb' : b < net.sdpbs[i].dout.size := by simpa using hb
  have hbw : b < net.sdpbs[i].bitWidth := hSdpbWf.2.2.2.2.1 ▸ hb'
  simp only [Array.getElem_toList]
  rw [hPost b hb' hbw, hPre b hb' hbw]
  dsimp only [highSt]; unfold stepSeqEdge
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [array_getD_pos (Array.ofFn _) i _ (by simp [hi]), Array.getElem_ofFn]
  have hsi : net.sdpbs[(⟨i, hi⟩ : Fin net.sdpbs.size)]! = net.sdpbs[i] := getElem!_pos net.sdpbs i hi
  rw [hsi]; unfold sdpbNext; rw [hrst0, hce0]

private theorem sdpx_hold_wires (net : Netlist) (roms : Array (Array Nat))
    (hwf : checkNetlistSvexWfNet net roms = true)
    (hssa : checkCombSSA net.numWires net.combCells = true)
    (hdisj : checkSeedsDisjoint net #[0, 1, 2] = true)
    (hdspWf : NetlistDspWellFormed net) (hnw : 2 < net.numWires)
    (lowSt : CircuitState) (hlowSh : StateShape net lowSt) (currRst rx : Bool) :
    let preW := evalCombAll net lowSt (seedAll net lowSt (svcInputs currRst rx))
    let highSt := stepSeqEdge net roms lowSt preW false
    let postW := evalCombAll net highSt (seedAll net highSt (svcInputs currRst rx))
    ∀ i (hi : i < net.sdpx9bs.size),
      preW.getD net.sdpx9bs[i].ceb .x = .zero → preW.getD net.sdpx9bs[i].rst .x = .zero →
      ∀ w ∈ net.sdpx9bs[i].dout.toList, postW.getD w .x = preW.getD w .x := by
  intro preW highSt postW i hi hce0 hrst0 w hw
  have hhighSh : StateShape net highSt := stepSeqEdge_shape net hdspWf roms hlowSh preW
  have hPre := (evalCombAll_seedAll_wires_generic net hssa hdisj hnw lowSt hlowSh currRst rx).2.2.2.2.2.2 i hi
  have hPost := (evalCombAll_seedAll_wires_generic net hssa hdisj hnw highSt hhighSh currRst rx).2.2.2.2.2.2 i hi
  have hSdpxWf := (netlist_sdpx9b_wf hwf).2 i hi
  dsimp only at hSdpxWf
  have hxGet : net.sdpx9bs.getD i default = net.sdpx9bs[i] := by simp [Array.getD, hi]
  rw [hxGet] at hSdpxWf
  rcases List.mem_iff_getElem.mp hw with ⟨b, hb, rfl⟩
  have hb' : b < net.sdpx9bs[i].dout.size := by simpa using hb
  have hbw : b < 9 := hSdpxWf.2.2.2.1 ▸ hb'
  simp only [Array.getElem_toList]
  rw [hPost b hb' hbw, hPre b hb' hbw]
  dsimp only [highSt]; unfold stepSeqEdge
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [array_getD_pos (Array.ofFn _) i _ (by simp [hi]), Array.getElem_ofFn]
  have hxi : net.sdpx9bs[(⟨i, hi⟩ : Fin net.sdpx9bs.size)]! = net.sdpx9bs[i] := getElem!_pos net.sdpx9bs i hi
  rw [hxi]; unfold sdpx9bNext; rw [hrst0, hce0]

private theorem buildStepTablesFromNet_ok (net : Netlist) (roms : Array (Array Nat))
    (hwf : checkNetlistSvexWfNet net roms = true)
    (hasync : checkAsyncCtrlSingleInv net 1 278 33 = true)
    (hnwLe : net.numWires ≤ DSP_A_OFF)
    (preTbl postTbl : SpaceTable)
    (lowSt highSt : CircuitState) (preW postW : Array Bit4)
    (hlowSh : StateShape net lowSt)
    (hhighSh : StateShape net highSt)
    (hPreTbl : SpaceTableOkNet net preTbl preW)
    (hPostTbl : SpaceTableOkNet net postTbl postW)
    (hPreEqCells : ∀ j (hj : j < net.combCells.size), CombCellEq lowSt preW net.combCells[j])
    (hPostEqCells : ∀ j (hj : j < net.combCells.size), CombCellEq highSt postW net.combCells[j])
    (hPreDffQ : ∀ idx (hidx : idx < net.dffs.size), preW.getD net.dffs[idx].q .x = lowSt.dffs.getD idx .x)
    (hPostDffQ : ∀ idx (hidx : idx < net.dffs.size), postW.getD net.dffs[idx].q .x = highSt.dffs.getD idx .x)
    (hPromHold : ∀ i (hi : i < net.proms.size),
      preW.getD net.proms[i].ce .x = .zero → preW.getD net.proms[i].rst .x = .zero →
      ∀ w ∈ net.proms[i].dout.toList, postW.getD w .x = preW.getD w .x)
    (hSdpbHold : ∀ i (hi : i < net.sdpbs.size),
      preW.getD net.sdpbs[i].ceb .x = .zero → preW.getD net.sdpbs[i].rst .x = .zero →
      ∀ w ∈ net.sdpbs[i].dout.toList, postW.getD w .x = preW.getD w .x)
    (hSdpxHold : ∀ i (hi : i < net.sdpx9bs.size),
      preW.getD net.sdpx9bs[i].ceb .x = .zero → preW.getD net.sdpx9bs[i].rst .x = .zero →
      ∀ w ∈ net.sdpx9bs[i].dout.toList, postW.getD w .x = preW.getD w .x)
    (hHighEq : highSt = stepSeqEdge net roms lowSt preW false) :
    StepTablesOkNet net (buildStepTablesFromNet net preTbl postTbl) lowSt preW highSt postW := by
  let W := stepWireValNet net lowSt preW highSt postW
  have hAsyncCtrl := hasync
  unfold checkAsyncCtrlSingleInv at hAsyncCtrl
  simp only [Bool.and_eq_true] at hAsyncCtrl
  -- Step 0: `allByVars0` from `preTbl.byVars` + shifted `postTbl.byVars`
  have hAbvPre : ∀ vk lst, preTbl.byVars.get? vk = some lst →
      vk.len ≤ 4 ∧ ∀ p ∈ lst.toList, p.2.size = pow4 vk.len ∧ W p.1 ≤ evalTT p.2 vk W := by
    intro vk lst hget
    rcases hPreTbl.hByVars vk lst hget with ⟨hlen, hvkLt, hall⟩
    refine ⟨hlen, fun p hp => ?_⟩
    rcases hall p hp with ⟨hsz, hpLt, hpEq⟩
    have hTT : evalTT p.2 vk (fun u => preW.getD u .x) = evalTT p.2 vk W := by
      unfold evalTT
      dsimp only [W]
      match hl : vk.len with
      | 0 => rfl
      | 1 =>
        have h0 := hvkLt 0 (by omega); simp only [VarsKey.get] at h0
        rw [stepWireValNet_pre lowSt preW highSt postW h0]; rfl
      | 2 =>
        have h0 := hvkLt 0 (by omega); have h1 := hvkLt 1 (by omega)
        simp only [VarsKey.get] at h0 h1
        rw [stepWireValNet_pre lowSt preW highSt postW h0,
            stepWireValNet_pre lowSt preW highSt postW h1]; rfl
      | 3 =>
        have h0 := hvkLt 0 (by omega); have h1 := hvkLt 1 (by omega); have h2 := hvkLt 2 (by omega)
        simp only [VarsKey.get] at h0 h1 h2
        rw [stepWireValNet_pre lowSt preW highSt postW h0,
            stepWireValNet_pre lowSt preW highSt postW h1,
            stepWireValNet_pre lowSt preW highSt postW h2]; rfl
      | 4 =>
        have h0 := hvkLt 0 (by omega); have h1 := hvkLt 1 (by omega)
        have h2 := hvkLt 2 (by omega); have h3 := hvkLt 3 (by omega)
        simp only [VarsKey.get] at h0 h1 h2 h3
        rw [stepWireValNet_pre lowSt preW highSt postW h0,
            stepWireValNet_pre lowSt preW highSt postW h1,
            stepWireValNet_pre lowSt preW highSt postW h2,
            stepWireValNet_pre lowSt preW highSt postW h3]
      | _ + 5 => omega
    dsimp only [W] at hTT ⊢
    rw [stepWireValNet_pre _ _ _ _ hpLt, hpEq, hTT]; exact ⟨hsz, Bit4.le_refl _⟩
  unfold buildStepTablesFromNet
  generalize h0Eq : postTbl.byVars.toList.foldl _ preTbl.byVars = allByVars0
  dsimp only []
  have hAbv0 : ∀ vk lst, allByVars0.get? vk = some lst →
      vk.len ≤ 4 ∧ ∀ p ∈ lst.toList, p.2.size = pow4 vk.len ∧ W p.1 ≤ evalTT p.2 vk W := by
    rw [← h0Eq]
    exact list_foldl_inv postTbl.byVars.toList preTbl.byVars _
      (fun m => ∀ vk lst, m.get? vk = some lst → vk.len ≤ 4 ∧ ∀ p ∈ lst.toList, p.2.size = pow4 vk.len ∧ W p.1 ≤ evalTT p.2 vk W)
      hAbvPre fun acc kv hmem hacc => by
      rcases kv with ⟨vk0, lst0⟩
      dsimp only
      have hget0 : postTbl.byVars.get? vk0 = some lst0 := hashMap_mem_toList_get? postTbl.byVars vk0 lst0 hmem
      rcases hPostTbl.hByVars vk0 lst0 hget0 with ⟨hlen0, hvk0Lt, hall0⟩
      have hShiftLen : (vk0.shift POST_OFF).len = vk0.len := by
        unfold VarsKey.shift; match hl0 : vk0.len with | 0 | 1 | 2 | 3 | 4 => rfl | _ + 5 => omega
      intro vk lst hget
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hget
      by_cases heq : vk0.shift POST_OFF == vk
      · have hEq : vk0.shift POST_OFF = vk := beq_iff_eq.mp heq; subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
        rw [← hget]
        refine ⟨hShiftLen ▸ hlen0, fun p hp => ?_⟩
        rw [Array.toList_append, List.mem_append] at hp
        rcases hp with hold | hnew
        · cases hprev : acc.get? (vk0.shift POST_OFF) with
          | none =>
            rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hprev] at hold; simp at hold
          | some plst =>
            rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hprev] at hold
            exact (hacc _ plst hprev).2 p hold
        · rw [Array.toList_map, List.mem_map] at hnew
          rcases hnew with ⟨⟨w, tt⟩, hwmem, rfl⟩
          rcases hall0 (w, tt) hwmem with ⟨hsz, hwLt, hwEq⟩
          dsimp only at hsz hwLt hwEq ⊢
          have hTT : evalTT tt (vk0.shift POST_OFF) W = evalTT tt vk0 (fun u => postW.getD u .x) :=
            evalTT_shift tt vk0 hlen0 POST_OFF (fun u => postW.getD u .x) W fun j hj => by
              rw [Nat.add_comm]; exact stepWireValNet_post hnwLe _ _ _ _ (hvk0Lt j hj)
          refine ⟨hShiftLen.symm ▸ hsz, ?_⟩
          dsimp only [W] at hTT ⊢
          rw [stepWireValNet_post hnwLe _ _ _ _ hwLt, hwEq, ← hTT]; exact Bit4.le_refl _
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hget
        exact hacc vk lst (by rwa [Std.HashMap.get?_eq_getElem?])
  -- Step 1: DFF transitions
  let inv3 : (Std.HashMap VarsKey (Array (Nat × Array Bit4)) × Std.HashMap Nat (Array Nat) × Std.HashMap Nat Bit4) → Prop :=
    fun res =>
      (∀ vk lst, res.1.get? vk = some lst →
        vk.len ≤ 4 ∧ ∀ p ∈ lst.toList, p.2.size = pow4 vk.len ∧ W p.1 ≤ evalTT p.2 vk W) ∧
      (∀ w lst, res.2.1.get? w = some lst → ∀ pw ∈ lst.toList, W pw ≤ W w) ∧
      (∀ idx c, res.2.2.get? idx = some c → idx < net.dffs.size ∧ highSt.dffs.getD idx .x = c)
  have hInit3 : inv3 (allByVars0,
      (Std.HashMap.emptyWithCapacity 2048 : Std.HashMap Nat (Array Nat)),
      (Std.HashMap.emptyWithCapacity 1024 : Std.HashMap Nat Bit4)) :=
    ⟨hAbv0,
     fun _ _ h => by simp [Std.HashMap.get?_eq_getElem?] at h,
     fun _ _ h => by simp [Std.HashMap.get?_eq_getElem?] at h⟩
  generalize h1Eq : foldRange net.dffs.size
    (allByVars0,
     (Std.HashMap.emptyWithCapacity 2048 : Std.HashMap Nat (Array Nat)),
     (Std.HashMap.emptyWithCapacity 1024 : Std.HashMap Nat Bit4)) _ = st1
  rcases st1 with ⟨abv1, p2p1, dc1⟩
  dsimp only []
  have hSt1 : inv3 (abv1, p2p1, dc1) := by
    rw [← h1Eq]
    apply foldRange_inv net.dffs.size
      (allByVars0,
       (Std.HashMap.emptyWithCapacity 2048 : Std.HashMap Nat (Array Nat)),
       (Std.HashMap.emptyWithCapacity 1024 : Std.HashMap Nat Bit4)) _ inv3 hInit3
    intro ⟨abv, p2p, dc⟩ idx hidx hacc
    dsimp only
    have hdGet : net.dffs.getD idx default = net.dffs[idx] := by simp [Array.getD, hidx]
    have hbnd := netlist_dff_in_bounds hwf idx hidx
    dsimp only at hbnd; rw [hdGet] at hbnd
    rcases hbnd with ⟨hqLt, hdLt, hceLt, hctrlLt⟩
    have hNegF : net.dffs[idx].negEdge = false := by
      have h1 := Array.all_eq_true.mp hAsyncCtrl.2 idx hidx
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; exact h1.1
    have hStepVal : highSt.dffs.getD idx .x =
        dffStepBit net.dffs[idx].kind
          (preW.getD net.dffs[idx].q .x)
          (preW.getD net.dffs[idx].d .x)
          (preW.getD net.dffs[idx].ce .x)
          (preW.getD net.dffs[idx].ctrl .x) := by
      rw [hHighEq]; unfold stepSeqEdge
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [array_getD_pos (Array.ofFn _) idx _ (by simp [hidx]), Array.getElem_ofFn]
      have hdi : net.dffs[(⟨idx, hidx⟩ : Fin net.dffs.size)]! = net.dffs[idx] := getElem!_pos net.dffs idx hidx
      dsimp only; rw [hdi, hNegF]
      simp only [beq_self_eq_true, ↓reduceIte, hPreDffQ idx hidx]
      exact dffStepBit_eq_seq _ _ _ _ _
    have hInsEq : dffStepBit (net.dffs.getD idx default).kind
          ([preTbl.resolve (net.dffs.getD idx default).q,
            preTbl.resolve (net.dffs.getD idx default).d,
            preTbl.resolve (net.dffs.getD idx default).ce,
            preTbl.resolve (net.dffs.getD idx default).ctrl].map (evalResWire W 0) |>.getD 0 .x)
          ([preTbl.resolve (net.dffs.getD idx default).q,
            preTbl.resolve (net.dffs.getD idx default).d,
            preTbl.resolve (net.dffs.getD idx default).ce,
            preTbl.resolve (net.dffs.getD idx default).ctrl].map (evalResWire W 0) |>.getD 1 .x)
          ([preTbl.resolve (net.dffs.getD idx default).q,
            preTbl.resolve (net.dffs.getD idx default).d,
            preTbl.resolve (net.dffs.getD idx default).ce,
            preTbl.resolve (net.dffs.getD idx default).ctrl].map (evalResWire W 0) |>.getD 2 .x)
          ([preTbl.resolve (net.dffs.getD idx default).q,
            preTbl.resolve (net.dffs.getD idx default).d,
            preTbl.resolve (net.dffs.getD idx default).ce,
            preTbl.resolve (net.dffs.getD idx default).ctrl].map (evalResWire W 0) |>.getD 3 .x) =
        highSt.dffs.getD idx .x := by
      dsimp only [W]
      simp only [hdGet, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
                 evalResWire_pre_eq hPreTbl hqLt, evalResWire_pre_eq hPreTbl hdLt,
                 evalResWire_pre_eq hPreTbl hceLt, evalResWire_pre_eq hPreTbl hctrlLt, hStepVal]
    apply registerSeqTransition_ok W highSt abv p2p dc (some idx) _ _ _ hacc.1 hacc.2.1 hacc.2.2
    · intro pw hpw
      change (match postTbl.resolve (net.dffs.getD idx default).q with
        | .wire w => some (POST_OFF + w) | .const _ => none) = some pw at hpw
      cases hr : postTbl.resolve (net.dffs.getD idx default).q with
      | const _ => rw [hr] at hpw; cases hpw
      | wire cw =>
        rw [hr] at hpw; simp only [Option.some.injEq] at hpw; subst hpw
        rw [hdGet] at hr
        have hEq1 := evalResWire_post_eq hnwLe hPostTbl hqLt (lowSt := lowSt) (preW := preW) (highSt := highSt)
        rw [hr] at hEq1; dsimp only [evalResWire] at hEq1
        rw [Nat.add_comm] at hEq1
        dsimp only [W]
        rw [hEq1, hPostDffQ idx hidx, ← hInsEq]
    · intro idx0 hidx0
      simp only [Option.some.injEq] at hidx0; subst hidx0
      exact ⟨hidx, hInsEq.symm⟩
  -- Step 2: BRAM hold-on-CE=0 transitions
  have hAddHold : ∀ (dout : Array WireId) (p2p : Std.HashMap Nat (Array Nat)),
      (∀ w lst, p2p.get? w = some lst → ∀ pw ∈ lst.toList, W pw ≤ W w) →
      (∀ w ∈ dout.toList, postW.getD w .x = preW.getD w .x) →
      ∀ w lst, (addHoldWiresNet net preTbl postTbl dout p2p).get? w = some lst → ∀ pw ∈ lst.toList, W pw ≤ W w := by
    intro dout p2p hp2p heq
    exact array_foldl_inv dout p2p _
      (fun m => ∀ w lst, m.get? w = some lst → ∀ pw ∈ lst.toList, W pw ≤ W w)
      hp2p fun acc j hj hacc => by
      split
      · rename_i hlt
        cases hr1 : preTbl.resolve dout[j] with
        | const _ => exact hacc
        | wire rw =>
          cases hr2 : postTbl.resolve dout[j] with
          | const _ => exact hacc
          | wire rp =>
            have hrwEq := evalResWire_pre_eq hPreTbl hlt (lowSt := lowSt) (highSt := highSt) (postW := postW)
            rw [hr1] at hrwEq; dsimp only [evalResWire] at hrwEq; rw [Nat.add_zero] at hrwEq
            have hrpEq := evalResWire_post_eq hnwLe hPostTbl hlt (lowSt := lowSt) (preW := preW) (highSt := highSt)
            rw [hr2] at hrpEq; dsimp only [evalResWire] at hrpEq; rw [Nat.add_comm] at hrpEq
            have hSame : W (POST_OFF + rp) = W rw :=
              hrpEq.trans ((heq dout[j] (Array.mem_toList_iff.mpr (Array.getElem_mem hj))).trans hrwEq.symm)
            intro w lst hget pw hmem
            rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hget
            by_cases hweq : rw == w
            · have hEq : rw = w := beq_iff_eq.mp hweq; subst hEq
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
              rw [← hget, Array.toList_push, List.mem_append] at hmem
              rcases hmem with hold | hnew
              · cases hprev : acc.get? rw with
                | none => rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hprev] at hold; simp at hold
                | some plst =>
                  rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hprev] at hold
                  exact hacc rw plst hprev pw hold
              · rcases List.mem_singleton.mp hnew with rfl; rw [hSame]; exact Bit4.le_refl _
            · simp only [hweq, Bool.false_eq_true, ↓reduceIte] at hget
              exact hacc w lst (by rwa [Std.HashMap.get?_eq_getElem?]) pw hmem
      · exact hacc
  generalize hp2Eq : net.proms.foldl
    (fun acc pr =>
      if preTbl.resolve pr.ce == .const .zero && preTbl.resolve pr.rst == .const .zero then
        addHoldWiresNet net preTbl postTbl pr.dout acc
      else acc) p2p1 = p2p2
  have hP2p2 : ∀ w lst, p2p2.get? w = some lst → ∀ pw ∈ lst.toList, W pw ≤ W w := by
    rw [← hp2Eq]
    apply array_foldl_inv net.proms p2p1 _
      (fun m => ∀ w lst, m.get? w = some lst → ∀ pw ∈ lst.toList, W pw ≤ W w)
      hSt1.2.1
    intro acc i hi hacc
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hce0 : preW.getD net.proms[i].ce .x = .zero := by
        have h1 := spaceTable_resolve_eq hPreTbl net.proms[i].ce; rw [hcond.1] at h1; exact h1.symm
      have hrst0 : preW.getD net.proms[i].rst .x = .zero := by
        have h1 := spaceTable_resolve_eq hPreTbl net.proms[i].rst; rw [hcond.2] at h1; exact h1.symm
      exact hAddHold _ acc hacc (hPromHold i hi hce0 hrst0)
    · exact hacc
  generalize hp3Eq : net.sdpbs.foldl
    (fun acc sp =>
      if preTbl.resolve sp.ceb == .const .zero && preTbl.resolve sp.rst == .const .zero then
        addHoldWiresNet net preTbl postTbl sp.dout acc
      else acc) p2p2 = p2p3
  have hP2p3 : ∀ w lst, p2p3.get? w = some lst → ∀ pw ∈ lst.toList, W pw ≤ W w := by
    rw [← hp3Eq]
    apply array_foldl_inv net.sdpbs p2p2 _
      (fun m => ∀ w lst, m.get? w = some lst → ∀ pw ∈ lst.toList, W pw ≤ W w)
      hP2p2
    intro acc i hi hacc
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hce0 : preW.getD net.sdpbs[i].ceb .x = .zero := by
        have h1 := spaceTable_resolve_eq hPreTbl net.sdpbs[i].ceb; rw [hcond.1] at h1; exact h1.symm
      have hrst0 : preW.getD net.sdpbs[i].rst .x = .zero := by
        have h1 := spaceTable_resolve_eq hPreTbl net.sdpbs[i].rst; rw [hcond.2] at h1; exact h1.symm
      exact hAddHold _ acc hacc (hSdpbHold i hi hce0 hrst0)
    · exact hacc
  generalize hp4Eq : net.sdpx9bs.foldl
    (fun acc sp =>
      if preTbl.resolve sp.ceb == .const .zero && preTbl.resolve sp.rst == .const .zero then
        addHoldWiresNet net preTbl postTbl sp.dout acc
      else acc) p2p3 = p2p4
  have hP2p4 : ∀ w lst, p2p4.get? w = some lst → ∀ pw ∈ lst.toList, W pw ≤ W w := by
    rw [← hp4Eq]
    apply array_foldl_inv net.sdpx9bs p2p3 _
      (fun m => ∀ w lst, m.get? w = some lst → ∀ pw ∈ lst.toList, W pw ≤ W w)
      hP2p3
    intro acc i hi hacc
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hce0 : preW.getD net.sdpx9bs[i].ceb .x = .zero := by
        have h1 := spaceTable_resolve_eq hPreTbl net.sdpx9bs[i].ceb; rw [hcond.1] at h1; exact h1.symm
      have hrst0 : preW.getD net.sdpx9bs[i].rst .x = .zero := by
        have h1 := spaceTable_resolve_eq hPreTbl net.sdpx9bs[i].rst; rw [hcond.2] at h1; exact h1.symm
      exact hAddHold _ acc hacc (hSdpxHold i hi hce0 hrst0)
    · exact hacc
  -- Step 3: DSP regA/regB transitions
  generalize h3Eq : foldRange net.dsps.size (abv1, p2p4, dc1) _ = st3Final
  rcases st3Final with ⟨allByVars, preToPost, dffNextConst⟩
  dsimp only []
  have hSt3 : inv3 (allByVars, preToPost, dffNextConst) := by
    rw [← h3Eq]
    apply foldRange_inv net.dsps.size (abv1, p2p4, dc1) _ inv3 ⟨hSt1.1, hP2p4, hSt1.2.2⟩
    intro st3 didx hdidx hacc
    have hddGet : net.dsps.getD didx default = net.dsps[didx] := by simp [Array.getD, hdidx]
    have hDspWf := (netlist_dsp_svex_wf hwf).2 didx hdidx
    dsimp only at hDspWf; rw [hddGet] at hDspWf
    have hd3 : didx < 3 := (netlist_dsp_svex_wf hwf).1 ▸ hdidx
    have hceLt := hDspWf.2.2.2.2.2.2.1
    have haBnd := hDspWf.2.2.2.2.2.2.2.2.1
    have hbBnd := hDspWf.2.2.2.2.2.2.2.2.2
    simp only [hddGet]
    split
    · rename_i hrstEq
      have hrst0 : preW.getD net.dsps[didx].rst .x = .zero := by
        have h1 := spaceTable_resolve_eq hPreTbl net.dsps[didx].rst
        rw [beq_iff_eq.mp hrstEq] at h1; exact h1.symm
      have hdLow : lowSt.dsps.getD didx (dspAllX 27 36) = lowSt.dsps.getD didx (dspAllX net.dsps[didx].wa net.dsps[didx].wb) := by
        have hlt : didx < lowSt.dsps.size := hlowSh.2.2.2.2.2.2.2.2.2.1.symm ▸ hdidx
        simp [Array.getD, hlt]
      have hdHigh : highSt.dsps.getD didx (dspAllX 27 36) = highSt.dsps.getD didx (dspAllX net.dsps[didx].wa net.dsps[didx].wb) := by
        have hlt : didx < highSt.dsps.size := hhighSh.2.2.2.2.2.2.2.2.2.1.symm ▸ hdidx
        simp [Array.getD, hlt]
      generalize hStAEq : foldRange net.dsps[didx].a.size st3 _ = stA
      have hStA : inv3 stA := by
        rw [← hStAEq]
        exact foldRange_inv net.dsps[didx].a.size st3 _ inv3 hacc fun ⟨abv, p2p, dc⟩ k hkA haccA => by
          have hk40 : k < 40 := by omega
          have hakLt : net.dsps[didx].a[k] < net.numWires :=
            of_decide_eq_true (Array.all_eq_true.mp haBnd k hkA)
          apply registerSeqTransition_ok W highSt abv p2p dc none _ _ _ haccA.1 haccA.2.1 haccA.2.2
          · intro pw hpw
            simp only [Option.some.injEq] at hpw; subst hpw
            have hakGet : net.dsps[didx].a.getD k 0 = net.dsps[didx].a[k] := by
              simp [Array.getD, hkA]
            dsimp only [W]
            simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, hakGet]
            rw [evalResWire_pre_eq hPreTbl hakLt, evalResWire_pre_eq hPreTbl hceLt]
            dsimp only [evalResWire]; rw [Nat.add_zero]
            rw [stepWireValNet_postDspA hnwLe _ _ _ _ hd3 hk40, stepWireValNet_dspA hnwLe _ _ _ _ hd3 hk40, hdLow, hdHigh, hHighEq]
            unfold stepSeqEdge; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [array_getD_pos (Array.ofFn _) didx _ (by simp [hdidx]), Array.getElem_ofFn]
            have hdi : net.dsps[(⟨didx, hdidx⟩ : Fin net.dsps.size)]! = net.dsps[didx] := getElem!_pos net.dsps didx hdidx
            dsimp only; rw [hdi]
            exact dspNext_regA_bit net.dsps[didx] _ preW hrst0 k hkA
          · intro _ h; cases h
      exact foldRange_inv net.dsps[didx].b.size stA _ inv3 hStA fun ⟨abv, p2p, dc⟩ k hkB haccB => by
        have hk40 : k < 40 := by omega
        have hbkLt : net.dsps[didx].b[k] < net.numWires :=
          of_decide_eq_true (Array.all_eq_true.mp hbBnd k hkB)
        apply registerSeqTransition_ok W highSt abv p2p dc none _ _ _ haccB.1 haccB.2.1 haccB.2.2
        · intro pw hpw
          simp only [Option.some.injEq] at hpw; subst hpw
          have hbkGet : net.dsps[didx].b.getD k 0 = net.dsps[didx].b[k] := by
            simp [Array.getD, hkB]
          dsimp only [W]
          simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, hbkGet]
          rw [evalResWire_pre_eq hPreTbl hbkLt, evalResWire_pre_eq hPreTbl hceLt]
          dsimp only [evalResWire]; rw [Nat.add_zero]
          rw [stepWireValNet_postDspB hnwLe _ _ _ _ hd3 hk40, stepWireValNet_dspB hnwLe _ _ _ _ hd3 hk40, hdLow, hdHigh, hHighEq]
          unfold stepSeqEdge; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [array_getD_pos (Array.ofFn _) didx _ (by simp [hdidx]), Array.getElem_ofFn]
          have hdi : net.dsps[(⟨didx, hdidx⟩ : Fin net.dsps.size)]! = net.dsps[didx] := getElem!_pos net.dsps didx hdidx
          dsimp only; rw [hdi]
          exact dspNext_regB_bit net.dsps[didx] _ preW hrst0 k hkB
        · intro _ h; cases h
    · exact hacc
  -- Step 4: RAM16 / MULT12 / MULT27 / MULTALU indexing over `net.combCells`
  let initTbl : StepTables := {
    preTbl, postTbl, allByVars, preToPost, dffNextConst,
    ram16RdPre := #[], ram16RdPost := #[],
    mult12PreOk := false, mult12PreA := #[], mult12PreDout := #[],
    mult12PostOk := false, mult12PostA := #[], mult12PostDout := #[],
    mult27Pre := Std.HashMap.emptyWithCapacity 8, mult27Post := Std.HashMap.emptyWithCapacity 8,
    multAluPre := Std.HashMap.emptyWithCapacity 8, multAluPost := Std.HashMap.emptyWithCapacity 8
  }
  have hInitTbl : StepTablesOkNet net initTbl lowSt preW highSt postW :=
    ⟨hPreTbl, hPostTbl, hSt3.1, hSt3.2.1, hSt3.2.2,
     fun _ h => by simp [initTbl] at h,
     fun _ h => by simp [initTbl] at h,
     fun h => False.elim (Bool.noConfusion h),
     fun h => False.elim (Bool.noConfusion h),
     fun _ _ h => by simp [initTbl, Std.HashMap.get?_eq_getElem?] at h,
     fun _ _ h => by simp [initTbl, Std.HashMap.get?_eq_getElem?] at h,
     fun _ _ h => by simp [initTbl, Std.HashMap.get?_eq_getElem?] at h,
     fun _ _ h => by simp [initTbl, Std.HashMap.get?_eq_getElem?] at h⟩
  exact array_foldl_inv net.combCells initTbl (stepTablesCombStep net preTbl postTbl)
    (fun t => StepTablesOkNet net t lowSt preW highSt postW) hInitTbl
    fun acc j hj hacc =>
      stepTablesCombCell_ok hnwLe preTbl postTbl lowSt highSt preW postW hPreTbl hPostTbl
        acc hacc net.combCells[j] (hPreEqCells j hj) (hPostEqCells j hj)

/-- Generic `StepTables` soundness over opaque `(net, roms)` (never unfolds `serviceNetlist` or `serviceRoms`!). -/
theorem buildStepTablesNet_ok (net : Netlist) (roms : Array (Array Nat))
    (hwf : checkNetlistSvexWfNet net roms = true)
    (lowSt : CircuitState) (hlowSh : StateShape net lowSt)
    (prevN6 currRst rx : Bool)
    (hPreAsync : (!currRst || prevN6) = true → AsyncResetConsistent net lowSt)
    (hPostAsync : (!currRst) = true → AsyncResetConsistent net
      (stepSeqEdge net roms lowSt
        (evalCombAll net lowSt (seedAll net lowSt (svcInputs currRst rx))) false)) :
    let preW := evalCombAll net lowSt (seedAll net lowSt (svcInputs currRst rx))
    let highSt := stepSeqEdge net roms lowSt preW false
    let postW := evalCombAll net highSt (seedAll net highSt (svcInputs currRst rx))
    StepTablesOkNet net (buildStepTablesNet net prevN6 currRst) lowSt preW highSt postW := by
  rcases netlist_cone_wf net roms hwf with ⟨hssa, hdisj, hasync, hdspWf, hnw, hnwLe⟩
  let preW := evalCombAll net lowSt (seedAll net lowSt (svcInputs currRst rx))
  let highSt := stepSeqEdge net roms lowSt preW false
  let postW := evalCombAll net highSt (seedAll net highSt (svcInputs currRst rx))
  have hhighSh : StateShape net highSt :=
    stepSeqEdge_shape net hdspWf roms hlowSh preW
  have hPreTbl : SpaceTableOkNet net (buildSpaceTableNet net 1 currRst (!currRst || prevN6)) preW :=
    buildSpaceTableNet_ok net 1 rfl hssa hdisj hnw lowSt hlowSh currRst rx (!currRst || prevN6) hPreAsync
  have hPostTbl : SpaceTableOkNet net (buildSpaceTableNet net 1 currRst (!currRst)) postW :=
    buildSpaceTableNet_ok net 1 rfl hssa hdisj hnw highSt hhighSh currRst rx (!currRst) hPostAsync
  have hPreSsa := evalCombAll_ssa net hssa lowSt
    (seedAll net lowSt (svcInputs currRst rx)) (seedAll_size net lowSt _)
  have hPostSsa := evalCombAll_ssa net hssa highSt
    (seedAll net highSt (svcInputs currRst rx)) (seedAll_size net highSt _)
  have hPreSeeds := evalCombAll_seedAll_wires_generic net hssa hdisj hnw lowSt hlowSh currRst rx
  have hPostSeeds := evalCombAll_seedAll_wires_generic net hssa hdisj hnw highSt hhighSh currRst rx
  exact buildStepTablesFromNet_ok net roms hwf hasync hnwLe
    (buildSpaceTableNet net 1 currRst (!currRst || prevN6))
    (buildSpaceTableNet net 1 currRst (!currRst))
    lowSt highSt preW postW hlowSh hhighSh hPreTbl hPostTbl
    hPreSsa.2.2 hPostSsa.2.2
    hPreSeeds.2.2.2.1 hPostSeeds.2.2.2.1
    (prom_hold_wires net roms hwf hssa hdisj hdspWf hnw lowSt hlowSh currRst rx)
    (sdpb_hold_wires net roms hwf hssa hdisj hdspWf hnw lowSt hlowSh currRst rx)
    (sdpx_hold_wires net roms hwf hssa hdisj hdspWf hnw lowSt hlowSh currRst rx)
    rfl


end Stories260k.Proof.SvexVerifyBase
