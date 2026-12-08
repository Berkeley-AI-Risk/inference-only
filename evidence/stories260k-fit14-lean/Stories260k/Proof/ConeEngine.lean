/-
  Verified O(K) SSA Cone Extraction & Dual-Rail 3-State `bv_decide` Engine
  for the flattened 16,102-wire `stories260k_service` netlist.

  Architecture:
  1. Pure-kernel SSA Fixed-Point Theorem (`evalCombAll_ssa`):
     Because `serviceNetlist.combCells` (5,240 cells) is strictly topological SSA
     (zero duplicate writes, zero read-before-write violations, disjoint from all
     2,695 seeded input/DFF/memory wires), EVERY combinational cell `c` satisfies
     its local gate equation directly on the final wire array `W := evalCombAll ...`,
     and EVERY seeded wire preserves its exact seeded value in `W`.
  2. Pure-kernel Post-Reset Async-Bypass Theorem (`evalObservedRise_rstHigh`):
     Because every `DFFCE`/`DFFPE` in `serviceNetlist` has `ctrl = wire 278 = INV(wire 1)`,
     whenever `service_rst_n = true` (wire 1 = `.one`), `applyAsyncPass` is the exact
     identity on BOTH the pre-edge and post-edge passes!
  3. Exact 2-state and 3-state Dual-Rail `(val, known)` gate primitives + pure-kernel
     soundness lemmas (`bLut4_eq`, `dLut4_le`, `bAlu_eq`, `dAlu_le`, ...).
  4. O(K) `MetaM` tactic `unroll_cone` (zero `simp`, zero `if i == out`, zero new axioms):
     Walks any verified `K`-cell cone in `O(K)` time using a `Std.HashMap WireId`,
     emitting flat `let` bindings + O(K) kernel proof terms directly ready for `bv_decide`!
-/

import Lean
import Std.Tactic.BVDecide
import Stories260k.Bit4
import Stories260k.Primitives
import Stories260k.Netlist
import Stories260k.Generated.ServiceNetlist
import Stories260k.Proof.Monotonicity

namespace Stories260k.Proof.ConeEngine

open Stories260k
open Stories260k.Primitives
open Stories260k.Netlist
open Stories260k.Generated.Service
open Stories260k.Proof.Monotonicity

/-! ## Part 1: Combinational Cell I/O & Pure-Kernel SSA Fixed-Point Theorem -/

def combCellOutputs : CombCell → List WireId
  | .vcc out | .gnd out | .buf out _ | .inv out _
  | .lut2 _ out _ _ | .lut3 _ out _ _ _ | .lut4 _ out _ _ _ _
  | .mux2 out _ _ _ => [out]
  | .alu _ s co _ _ _ _ => [s, co]
  | .mult12 dout _ _ | .ram16Rd _ dout _ | .mult27Rd _ dout | .multAluRd _ dout => dout.toList

def combCellInputs : CombCell → List WireId
  | .vcc _ | .gnd _ | .mult27Rd _ _ | .multAluRd _ _ => []
  | .buf _ i | .inv _ i => [i]
  | .lut2 _ _ i0 i1 => [i0, i1]
  | .lut3 _ _ i0 i1 i2 => [i0, i1, i2]
  | .lut4 _ _ i0 i1 i2 i3 => [i0, i1, i2, i3]
  | .mux2 _ i0 i1 s0 => [i0, i1, s0]
  | .alu _ _ _ i0 i1 i3 cin => [i0, i1, i3, cin]
  | .mult12 _ a b => a.toList ++ b.toList
  | .ram16Rd _ _ rad => rad.toList

/-- Exact fixed-point equation satisfied by a single `CombCell` on a wire array `W`. -/
def CombCellEq (st : CircuitState) (W : Array Bit4) : CombCell → Prop
  | .vcc out => W.getD out .x = .one
  | .gnd out => W.getD out .x = .zero
  | .buf out inp => W.getD out .x = W.getD inp .x
  | .inv out inp => W.getD out .x = (W.getD inp .x).not
  | .lut2 init out i0 i1 => W.getD out .x = Bit4.lut2 init (W.getD i0 .x) (W.getD i1 .x)
  | .lut3 init out i0 i1 i2 =>
      W.getD out .x = Bit4.lut3 init (W.getD i0 .x) (W.getD i1 .x) (W.getD i2 .x)
  | .lut4 init out i0 i1 i2 i3 =>
      W.getD out .x = Bit4.lut4 init (W.getD i0 .x) (W.getD i1 .x) (W.getD i2 .x) (W.getD i3 .x)
  | .mux2 out i0 i1 s0 =>
      W.getD out .x = Bit4.mux2 (W.getD i0 .x) (W.getD i1 .x) (W.getD s0 .x)
  | .alu mode s co i0 i1 i3 cin =>
      let res := evalAlu mode (W.getD i0 .x) (W.getD i1 .x) (W.getD i3 .x) (W.getD cin .x)
      W.getD s .x = res.1 ∧ W.getD co .x = res.2
  | .mult12 dout a b =>
      let res := signedMul4 12 12 24 (getWires W a) (getWires W b)
      ∀ k, k < min dout.size res.size → W.getD (dout.getD k 0) .x = res.getD k .x
  | .ram16Rd ridx dout rad =>
      let res := ram16Read (st.ram16s.getD ridx (Bit4.allX 64)) (getWires W rad)
      ∀ k, k < min dout.size res.size → W.getD (dout.getD k 0) .x = res.getD k .x
  | .mult27Rd didx dout =>
      let dsp := st.dsps.getD didx (dspAllX 27 36)
      let res := signedMul4 27 36 63 dsp.regA dsp.regB
      ∀ k, k < min dout.size res.size → W.getD (dout.getD k 0) .x = res.getD k .x
  | .multAluRd didx dout =>
      let dsp := st.dsps.getD didx (dspAllX 27 18)
      let res := signedMul4 27 18 48 dsp.regA dsp.regB
      ∀ k, k < min dout.size res.size → W.getD (dout.getD k 0) .x = res.getD k .x

/-- Boolean equality on `CombCell` (avoids needing `DecidableEq` on `Netlist.lean`). -/
def combCellBeq : CombCell → CombCell → Bool
  | .vcc o1, .vcc o2 => o1 == o2
  | .gnd o1, .gnd o2 => o1 == o2
  | .buf o1 i1, .buf o2 i2 => o1 == o2 && i1 == i2
  | .inv o1 i1, .inv o2 i2 => o1 == o2 && i1 == i2
  | .lut2 m1 o1 a1 b1, .lut2 m2 o2 a2 b2 => m1 == m2 && o1 == o2 && a1 == a2 && b1 == b2
  | .lut3 m1 o1 a1 b1 c1, .lut3 m2 o2 a2 b2 c2 =>
      m1 == m2 && o1 == o2 && a1 == a2 && b1 == b2 && c1 == c2
  | .lut4 m1 o1 a1 b1 c1 d1, .lut4 m2 o2 a2 b2 c2 d2 =>
      m1 == m2 && o1 == o2 && a1 == a2 && b1 == b2 && c1 == c2 && d1 == d2
  | .mux2 o1 a1 b1 s1, .mux2 o2 a2 b2 s2 => o1 == o2 && a1 == a2 && b1 == b2 && s1 == s2
  | .alu m1 s1 c1 a1 b1 x1 ci1, .alu m2 s2 c2 a2 b2 x2 ci2 =>
      m1 == m2 && s1 == s2 && c1 == c2 && a1 == a2 && b1 == b2 && x1 == x2 && ci1 == ci2
  | .mult12 d1 a1 b1, .mult12 d2 a2 b2 => d1 == d2 && a1 == a2 && b1 == b2
  | .ram16Rd r1 d1 a1, .ram16Rd r2 d2 a2 => r1 == r2 && d1 == d2 && a1 == a2
  | .mult27Rd i1 d1, .mult27Rd i2 d2 => i1 == i2 && d1 == d2
  | .multAluRd i1 d1, .multAluRd i2 d2 => i1 == i2 && d1 == d2
  | _, _ => false

theorem combCellBeq_eq {c1 c2 : CombCell} (h : combCellBeq c1 c2 = true) : c1 = c2 := by
  cases c1 <;> cases c2 <;> simp only [combCellBeq, Bool.and_eq_true, beq_iff_eq] at h <;>
    try exact absurd h (by decide)
  · rw [h]
  · rw [h]
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl
  · rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
  · rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
  · rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl
  · rcases h with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
  · rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
  · rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl

/-- Static O(N) checker verifying:
    1. Every cell's output wires are `< numWires`, distinct within the cell, and never
       written by any earlier cell (SSA).
    2. Every cell's input wires are NOT written by any LATER cell (topological order). -/
def checkCombSSA (numWires : Nat) (cells : Array CombCell) : Bool :=
  -- Pass 1: mark all comb-driven outputs and check no duplicate writes and all < numWires
  let initAll : Option (Array Bool) :=
    cells.foldlM (init := Array.replicate numWires false) fun seen c =>
      (combCellOutputs c).foldlM (init := seen) fun acc w =>
        if w < acc.size && !acc.getD w false then some (acc.set! w true) else none
  match initAll with
  | none => false
  | some allDriven =>
    -- Pass 2: verify every cell's inputs that are in `allDriven` were already written earlier
    let res : Option (Array Bool) :=
      cells.foldlM (init := Array.replicate numWires false) fun written c =>
        let insOk := (combCellInputs c).all fun inp =>
          !allDriven.getD inp false || written.getD inp false
        if !insOk then none
        else
          some ((combCellOutputs c).foldl (fun acc w => acc.set! w true) written)
    res.isSome

/-- Static O(N) checker verifying that a wire `w` is NOT written by any cell in `cells`. -/
def combDrivenMask (numWires : Nat) (cells : Array CombCell) : Array Bool :=
  cells.foldl (init := Array.replicate numWires false) fun acc c =>
    (combCellOutputs c).foldl (fun a w => a.set! w true) acc

private theorem getD_set!_self {α : Type} [Inhabited α] (a : Array α) (i : Nat) (v d : α)
    (hi : i < a.size) : (a.set! i v).getD i d = v := by
  simp [Array.getD, Array.set!, Array.setIfInBounds, hi]

private theorem getD_set!_ne {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v d : α)
    (hne : j ≠ i) : (a.set! i v).getD j d = a.getD j d := by
  by_cases hi : i < a.size
  · by_cases hj : j < a.size
    · simp [Array.getD, Array.set!, Array.setIfInBounds, hi, hj, Array.getElem_set_ne hi hj (Ne.symm hne)]
    · simp [Array.getD, Array.set!, Array.setIfInBounds, hi, hj]
  · simp [Array.getD, Array.set!, Array.setIfInBounds, hi]

private theorem setWiresAux_size (wires : Array Bit4) (ids : Array WireId) (vals : Array Bit4)
    (i rem : Nat) : (setWiresAux wires ids vals i rem).size = wires.size := by
  induction rem generalizing wires i with
  | zero => rfl
  | succ rem ih =>
    simp only [setWiresAux]
    rw [ih]
    split <;> simp

private theorem setWiresAux_getD_other (wires : Array Bit4) (ids : Array WireId) (vals : Array Bit4)
    (i rem w : Nat) (hnot : ∀ k (hks : k < ids.size), i ≤ k → k < i + rem → ids[k] ≠ w) :
    (setWiresAux wires ids vals i rem).getD w .x = wires.getD w .x := by
  induction rem generalizing wires i with
  | zero => rfl
  | succ rem ih =>
    simp only [setWiresAux]
    rw [ih _ (i + 1) (fun k hks hk1 hk2 => hnot k hks (by omega) (by omega))]
    split
    · rename_i hlt
      by_cases hi : i < ids.size
      · have hne : ids.getD i wires.size ≠ w := by
          simp only [Array.getD, hi, ↓reduceDIte]
          exact hnot i hi (Nat.le_refl _) (by omega)
        exact getD_set!_ne wires _ w _ Bit4.x (Ne.symm hne)
      · have hge : ¬ (ids.getD i wires.size < wires.size) := by
          simp [Array.getD, hi]
        exact absurd hlt hge
    · rfl

private theorem setWiresAux_getD_mem (wires : Array Bit4) (ids : Array WireId) (vals : Array Bit4)
    (i rem k : Nat)
    (hk1 : i ≤ k) (hk2 : k < i + rem) (hks : k < ids.size)
    (hlt : ids[k] < wires.size)
    (hnodup : ∀ j (hjs : j < ids.size), k < j → j < i + rem → ids[j] ≠ ids[k]) :
    (setWiresAux wires ids vals i rem).getD ids[k] .x = vals.getD k .x := by
  induction rem generalizing wires i with
  | zero => omega
  | succ rem ih =>
    simp only [setWiresAux]
    by_cases hki : k = i
    · subst hki
      rw [setWiresAux_getD_other _ ids vals (k + 1) rem ids[k] (fun j hjs hj1 hj2 => hnodup j hjs (by omega) (by omega))]
      have hid : ids.getD k wires.size = ids[k] := by simp [Array.getD, hks]
      rw [hid]
      simp only [hlt, ↓reduceIte]
      exact getD_set!_self wires ids[k] _ Bit4.x hlt
    · have hlt' : ids[k] < (if ids.getD i wires.size < wires.size then wires.set! (ids.getD i wires.size) (vals.getD i .x) else wires).size := by
        split <;> simp [hlt]
      exact ih _ (i + 1) (by omega) (by omega) hlt' (fun j hjs hj1 hj2 => hnodup j hjs hj1 (by omega))

private theorem evalCombCell_size (st : CircuitState) (wires : Array Bit4) (c : CombCell) :
    (evalCombCell st wires c).size = wires.size := by
  cases c <;> simp only [evalCombCell, setWires, setWiresAux_size]
  all_goals repeat (split <;> simp)

private theorem evalCombCell_getD_not_mem (st : CircuitState) (wires : Array Bit4) (c : CombCell)
    {w : WireId} (hnot : w ∉ combCellOutputs c) :
    (evalCombCell st wires c).getD w .x = wires.getD w .x := by
  cases c with
  | vcc out | gnd out | buf out _ | inv out _
  | lut2 _ out _ _ | lut3 _ out _ _ _ | lut4 _ out _ _ _ _ | mux2 out _ _ _ =>
    have hne : w ≠ out := by simpa [combCellOutputs] using hnot
    simp only [evalCombCell]
    split
    · exact getD_set!_ne wires out w _ Bit4.x hne
    · rfl
  | alu mode s co i0 i1 i3 cin =>
    have hnes : w ≠ s := by simp [combCellOutputs] at hnot; exact hnot.1
    have hnec : w ≠ co := by simp [combCellOutputs] at hnot; exact hnot.2
    simp only [evalCombCell]
    split
    · split
      · rw [getD_set!_ne _ co w _ Bit4.x hnec, getD_set!_ne wires s w _ Bit4.x hnes]
      · exact getD_set!_ne wires s w _ Bit4.x hnes
    · split
      · exact getD_set!_ne wires co w _ Bit4.x hnec
      · rfl
  | mult12 dout a b | ram16Rd _ dout _ | mult27Rd _ dout | multAluRd _ dout =>
    simp only [evalCombCell, setWires]
    apply setWiresAux_getD_other
    intro k hks _ _ heq
    apply hnot
    simp only [combCellOutputs]
    rw [← heq]
    exact Array.mem_toList_iff.mpr (Array.getElem_mem hks)

private theorem evalCombCell_satisfies_eq (st : CircuitState) (wires : Array Bit4) (c : CombCell)
    (houtsLt : ∀ o ∈ combCellOutputs c, o < wires.size)
    (houtsNodup : (combCellOutputs c).Nodup)
    (hdisj : ∀ inp ∈ combCellInputs c, inp ∉ combCellOutputs c) :
    CombCellEq st (evalCombCell st wires c) c := by
  have hinEq : ∀ inp ∈ combCellInputs c, (evalCombCell st wires c).getD inp .x = wires.getD inp .x :=
    fun inp hinp => evalCombCell_getD_not_mem st wires c (hdisj inp hinp)
  cases c with
  | vcc out =>
    have ho : out < wires.size := houtsLt out (by simp [combCellOutputs])
    simp only [CombCellEq, evalCombCell, ho, ↓reduceIte]
    exact getD_set!_self wires out .one .x ho
  | gnd out =>
    have ho : out < wires.size := houtsLt out (by simp [combCellOutputs])
    simp only [CombCellEq, evalCombCell, ho, ↓reduceIte]
    exact getD_set!_self wires out .zero .x ho
  | buf out inp =>
    have ho : out < wires.size := houtsLt out (by simp [combCellOutputs])
    have hi := hinEq inp (by simp [combCellInputs])
    simp only [CombCellEq]; rw [hi]
    simp only [evalCombCell, ho, ↓reduceIte]
    exact getD_set!_self wires out _ .x ho
  | inv out inp =>
    have ho : out < wires.size := houtsLt out (by simp [combCellOutputs])
    have hi := hinEq inp (by simp [combCellInputs])
    simp only [CombCellEq]; rw [hi]
    simp only [evalCombCell, ho, ↓reduceIte]
    exact getD_set!_self wires out _ .x ho
  | lut2 init out i0 i1 =>
    have ho : out < wires.size := houtsLt out (by simp [combCellOutputs])
    have h0 := hinEq i0 (by simp [combCellInputs])
    have h1 := hinEq i1 (by simp [combCellInputs])
    simp only [CombCellEq]; rw [h0, h1]
    simp only [evalCombCell, ho, ↓reduceIte]
    exact getD_set!_self wires out _ .x ho
  | lut3 init out i0 i1 i2 =>
    have ho : out < wires.size := houtsLt out (by simp [combCellOutputs])
    have h0 := hinEq i0 (by simp [combCellInputs])
    have h1 := hinEq i1 (by simp [combCellInputs])
    have h2 := hinEq i2 (by simp [combCellInputs])
    simp only [CombCellEq]; rw [h0, h1, h2]
    simp only [evalCombCell, ho, ↓reduceIte]
    exact getD_set!_self wires out _ .x ho
  | lut4 init out i0 i1 i2 i3 =>
    have ho : out < wires.size := houtsLt out (by simp [combCellOutputs])
    have h0 := hinEq i0 (by simp [combCellInputs])
    have h1 := hinEq i1 (by simp [combCellInputs])
    have h2 := hinEq i2 (by simp [combCellInputs])
    have h3 := hinEq i3 (by simp [combCellInputs])
    simp only [CombCellEq]; rw [h0, h1, h2, h3]
    simp only [evalCombCell, ho, ↓reduceIte]
    exact getD_set!_self wires out _ .x ho
  | mux2 out i0 i1 s0 =>
    have ho : out < wires.size := houtsLt out (by simp [combCellOutputs])
    have h0 := hinEq i0 (by simp [combCellInputs])
    have h1 := hinEq i1 (by simp [combCellInputs])
    have h2 := hinEq s0 (by simp [combCellInputs])
    simp only [CombCellEq]; rw [h0, h1, h2]
    simp only [evalCombCell, ho, ↓reduceIte]
    exact getD_set!_self wires out _ .x ho
  | alu mode s co i0 i1 i3 cin =>
    have hs : s < wires.size := houtsLt s (by simp [combCellOutputs])
    have hc : co < wires.size := houtsLt co (by simp [combCellOutputs])
    have hsc : s ≠ co := by simp [combCellOutputs] at houtsNodup; exact houtsNodup
    have h0 := hinEq i0 (by simp [combCellInputs])
    have h1 := hinEq i1 (by simp [combCellInputs])
    have h3 := hinEq i3 (by simp [combCellInputs])
    have hci := hinEq cin (by simp [combCellInputs])
    simp only [CombCellEq]; rw [h0, h1, h3, hci]
    simp only [evalCombCell, hs, ↓reduceIte, Array.size_set!, hc]
    constructor
    · rw [getD_set!_ne _ co s _ Bit4.x hsc]
      exact getD_set!_self wires s _ Bit4.x hs
    · exact getD_set!_self (wires.set! s _) co _ Bit4.x (by simp [hc])
  | mult12 dout a b =>
    have hgetEq : ∀ arr : Array WireId, (∀ x ∈ arr.toList, x ∈ combCellInputs (.mult12 dout a b)) →
        getWires (evalCombCell st wires (.mult12 dout a b)) arr = getWires wires arr := by
      intro arr harr
      apply Array.ext
      · simp [getWires]
      · intro k h1 _
        have hk : k < arr.size := by simpa [getWires] using h1
        simp only [getWires, Array.getElem_map]
        exact hinEq arr[k] (harr arr[k] (Array.mem_toList_iff.mpr (Array.getElem_mem hk)))
    have ha := hgetEq a (fun x hx => by simp [combCellInputs, hx])
    have hb := hgetEq b (fun x hx => by simp [combCellInputs, hx])
    simp only [CombCellEq]; rw [ha, hb]
    intro k hk
    have hks : k < dout.size := Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
    have hdk : dout.getD k 0 = dout[k] := by simp [Array.getD, hks]
    rw [hdk]
    have hlt : dout[k] < wires.size := houtsLt dout[k] (by simp [combCellOutputs, Array.mem_toList_iff.mpr (Array.getElem_mem hks)])
    have hnodup : ∀ j (hjs : j < dout.size), k < j → j < 0 + min dout.size (signedMul4 12 12 24 (getWires wires a) (getWires wires b)).size →
        dout[j] ≠ dout[k] := by
      intro j hjs hkj _ heq
      have hnd := List.pairwise_iff_getElem.mp houtsNodup
      have hne := hnd k j (by simpa [combCellOutputs] using hks) (by simpa [combCellOutputs] using hjs) hkj
      simp [combCellOutputs] at hne
      exact hne heq.symm
    exact setWiresAux_getD_mem wires dout _ 0 _ k (Nat.zero_le _) (by omega) hks hlt hnodup
  | ram16Rd ridx dout rad =>
    have hrad : getWires (evalCombCell st wires (.ram16Rd ridx dout rad)) rad = getWires wires rad := by
      apply Array.ext
      · simp [getWires]
      · intro k h1 _
        have hk : k < rad.size := by simpa [getWires] using h1
        simp only [getWires, Array.getElem_map]
        exact hinEq rad[k] (by simp [combCellInputs, Array.mem_toList_iff.mpr (Array.getElem_mem hk)])
    simp only [CombCellEq]; rw [hrad]
    intro k hk
    have hks : k < dout.size := Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
    have hdk : dout.getD k 0 = dout[k] := by simp [Array.getD, hks]
    rw [hdk]
    have hlt : dout[k] < wires.size := houtsLt dout[k] (by simp [combCellOutputs, Array.mem_toList_iff.mpr (Array.getElem_mem hks)])
    have hnodup : ∀ j (hjs : j < dout.size), k < j → j < 0 + min dout.size (ram16Read (st.ram16s.getD ridx (Bit4.allX 64)) (getWires wires rad)).size →
        dout[j] ≠ dout[k] := by
      intro j hjs hkj _ heq
      have hnd := List.pairwise_iff_getElem.mp houtsNodup
      have hne := hnd k j (by simpa [combCellOutputs] using hks) (by simpa [combCellOutputs] using hjs) hkj
      simp [combCellOutputs] at hne; exact hne heq.symm
    exact setWiresAux_getD_mem wires dout _ 0 _ k (Nat.zero_le _) (by omega) hks hlt hnodup
  | mult27Rd didx dout =>
    simp only [CombCellEq]
    intro k hk
    have hks : k < dout.size := Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
    have hdk : dout.getD k 0 = dout[k] := by simp [Array.getD, hks]
    rw [hdk]
    have hlt : dout[k] < wires.size := houtsLt dout[k] (by simp [combCellOutputs, Array.mem_toList_iff.mpr (Array.getElem_mem hks)])
    let dsp := st.dsps.getD didx (dspAllX 27 36)
    have hnodup : ∀ j (hjs : j < dout.size), k < j → j < 0 + min dout.size (signedMul4 27 36 63 dsp.regA dsp.regB).size → dout[j] ≠ dout[k] := by
      intro j hjs hkj _ heq
      have hnd := List.pairwise_iff_getElem.mp houtsNodup
      have hne := hnd k j (by simpa [combCellOutputs] using hks) (by simpa [combCellOutputs] using hjs) hkj
      simp [combCellOutputs] at hne; exact hne heq.symm
    exact setWiresAux_getD_mem wires dout _ 0 _ k (Nat.zero_le _) (by omega) hks hlt hnodup
  | multAluRd didx dout =>
    simp only [CombCellEq]
    intro k hk
    have hks : k < dout.size := Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
    have hdk : dout.getD k 0 = dout[k] := by simp [Array.getD, hks]
    rw [hdk]
    have hlt : dout[k] < wires.size := houtsLt dout[k] (by simp [combCellOutputs, Array.mem_toList_iff.mpr (Array.getElem_mem hks)])
    let dsp := st.dsps.getD didx (dspAllX 27 18)
    have hnodup : ∀ j (hjs : j < dout.size), k < j → j < 0 + min dout.size (signedMul4 27 18 48 dsp.regA dsp.regB).size → dout[j] ≠ dout[k] := by
      intro j hjs hkj _ heq
      have hnd := List.pairwise_iff_getElem.mp houtsNodup
      have hne := hnd k j (by simpa [combCellOutputs] using hks) (by simpa [combCellOutputs] using hjs) hkj
      simp [combCellOutputs] at hne; exact hne heq.symm
    exact setWiresAux_getD_mem wires dout _ 0 _ k (Nat.zero_le _) (by omega) hks hlt hnodup

private theorem combCellEq_congr (st : CircuitState) {W1 W2 : Array Bit4} (c : CombCell)
    (hOut : ∀ o ∈ combCellOutputs c, W1.getD o .x = W2.getD o .x)
    (hIn  : ∀ i ∈ combCellInputs c, W1.getD i .x = W2.getD i .x)
    (heq : CombCellEq st W1 c) : CombCellEq st W2 c := by
  have hget : ∀ arr : Array WireId, (∀ x ∈ arr.toList, x ∈ combCellInputs c) →
      getWires W1 arr = getWires W2 arr := by
    intro arr harr
    apply Array.ext
    · simp [getWires]
    · intro k h1 _
      have hk : k < arr.size := by simpa [getWires] using h1
      simp only [getWires, Array.getElem_map]
      exact hIn arr[k] (harr arr[k] (Array.mem_toList_iff.mpr (Array.getElem_mem hk)))
  cases c with
  | vcc out | gnd out =>
    simp only [CombCellEq] at heq ⊢
    rw [← hOut out (by simp [combCellOutputs])]; exact heq
  | buf out inp | inv out inp =>
    simp only [CombCellEq] at heq ⊢
    rw [← hOut out (by simp [combCellOutputs]), ← hIn inp (by simp [combCellInputs])]; exact heq
  | lut2 init out i0 i1 =>
    simp only [CombCellEq] at heq ⊢
    rw [← hOut out (by simp [combCellOutputs]),
        ← hIn i0 (by simp [combCellInputs]), ← hIn i1 (by simp [combCellInputs])]; exact heq
  | lut3 init out i0 i1 i2 =>
    simp only [CombCellEq] at heq ⊢
    rw [← hOut out (by simp [combCellOutputs]),
        ← hIn i0 (by simp [combCellInputs]), ← hIn i1 (by simp [combCellInputs]),
        ← hIn i2 (by simp [combCellInputs])]; exact heq
  | lut4 init out i0 i1 i2 i3 =>
    simp only [CombCellEq] at heq ⊢
    rw [← hOut out (by simp [combCellOutputs]),
        ← hIn i0 (by simp [combCellInputs]), ← hIn i1 (by simp [combCellInputs]),
        ← hIn i2 (by simp [combCellInputs]), ← hIn i3 (by simp [combCellInputs])]; exact heq
  | mux2 out i0 i1 s0 =>
    simp only [CombCellEq] at heq ⊢
    rw [← hOut out (by simp [combCellOutputs]),
        ← hIn i0 (by simp [combCellInputs]), ← hIn i1 (by simp [combCellInputs]),
        ← hIn s0 (by simp [combCellInputs])]; exact heq
  | alu mode s co i0 i1 i3 cin =>
    simp only [CombCellEq] at heq ⊢
    rw [← hOut s (by simp [combCellOutputs]), ← hOut co (by simp [combCellOutputs]),
        ← hIn i0 (by simp [combCellInputs]), ← hIn i1 (by simp [combCellInputs]),
        ← hIn i3 (by simp [combCellInputs]), ← hIn cin (by simp [combCellInputs])]; exact heq
  | mult12 dout a b =>
    simp only [CombCellEq] at heq ⊢
    rw [← hget a (fun x hx => by simp [combCellInputs, hx]),
        ← hget b (fun x hx => by simp [combCellInputs, hx])]
    intro k hk
    have hks : k < dout.size := Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
    have hdk : dout.getD k 0 = dout[k] := by simp [Array.getD, hks]
    rw [hdk, ← hOut dout[k] (by simp [combCellOutputs, Array.mem_toList_iff.mpr (Array.getElem_mem hks)]), ← hdk]
    exact heq k hk
  | ram16Rd ridx dout rad =>
    simp only [CombCellEq] at heq ⊢
    rw [← hget rad (fun x hx => by simp [combCellInputs, hx])]
    intro k hk
    have hks : k < dout.size := Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
    have hdk : dout.getD k 0 = dout[k] := by simp [Array.getD, hks]
    rw [hdk, ← hOut dout[k] (by simp [combCellOutputs, Array.mem_toList_iff.mpr (Array.getElem_mem hks)]), ← hdk]
    exact heq k hk
  | mult27Rd didx dout | multAluRd didx dout =>
    simp only [CombCellEq] at heq ⊢
    intro k hk
    have hks : k < dout.size := Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
    have hdk : dout.getD k 0 = dout[k] := by simp [Array.getD, hks]
    rw [hdk, ← hOut dout[k] (by simp [combCellOutputs, Array.mem_toList_iff.mpr (Array.getElem_mem hks)]), ← hdk]
    exact heq k hk

private theorem foldlM_markOutputs (outs : List WireId) (m m' : Array Bool)
    (hf : outs.foldlM (fun acc w => if w < acc.size && !acc.getD w false then some (acc.set! w true) else none) m = some m') :
    m'.size = m.size ∧
    outs.Nodup ∧
    (∀ o ∈ outs, o < m.size ∧ m.getD o false = false) ∧
    (∀ w, m'.getD w false = (m.getD w false || outs.contains w)) := by
  induction outs generalizing m with
  | nil =>
    simp only [List.foldlM_nil, pure, Option.some.injEq] at hf
    subst hf
    exact ⟨rfl, List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil, fun w => by simp⟩
  | cons o os ih =>
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
    rcases hf with ⟨m1, hm1, hrest⟩
    split at hm1
    · rename_i hcond
      simp only [Option.some.injEq] at hm1; subst hm1
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨hoLt, hoFalse⟩
      rcases ih (m.set! o true) hrest with ⟨hsz, hnd, hall, hget⟩
      have hnotmem : o ∉ os := by
        intro hmem
        have := (hall o hmem).2
        rw [getD_set!_self m o true false hoLt] at this
        cases this
      refine ⟨by simpa using hsz, List.nodup_cons.mpr ⟨hnotmem, hnd⟩, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hoLt, hoFalse⟩
        · have h1 := hall x hx'
          have hne : x ≠ o := fun h => hnotmem (h ▸ hx')
          refine ⟨by simpa using h1.1, ?_⟩
          rw [getD_set!_ne m o x true false hne] at h1
          exact h1.2
      · intro w
        rw [hget w]
        by_cases hwo : w = o
        · subst hwo
          rw [getD_set!_self m w true false hoLt]
          simp
        · rw [getD_set!_ne m o w true false hwo]
          simp [hwo]
    · cases hm1

private theorem foldl_markTrue_getD (outs : List WireId) (m : Array Bool)
    (houts : ∀ o ∈ outs, o < m.size) :
    (outs.foldl (fun acc w => acc.set! w true) m).size = m.size ∧
    ∀ w, (outs.foldl (fun acc w => acc.set! w true) m).getD w false = (m.getD w false || outs.contains w) := by
  induction outs generalizing m with
  | nil => exact ⟨rfl, fun w => by simp⟩
  | cons o os ih =>
    simp only [List.foldl_cons]
    have ho : o < m.size := houts o (by simp)
    have hrest := ih (m.set! o true) (fun x hx => by simpa using houts x (by simp [hx]))
    refine ⟨by simpa using hrest.1, fun w => ?_⟩
    rw [hrest.2 w]
    by_cases hwo : w = o
    · subst hwo; rw [getD_set!_self m w true false ho]; simp
    · rw [getD_set!_ne m o w true false hwo]
      simp [hwo]

private theorem evalCombList_not_mem (st : CircuitState) (cs : List CombCell)
    (wires : Array Bit4) {w : WireId} (hnot : ∀ c ∈ cs, w ∉ combCellOutputs c) :
    (cs.foldl (evalCombCell st) wires).getD w .x = wires.getD w .x := by
  induction cs generalizing wires with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun c' hc' => hnot c' (by simp [hc']))]
    exact evalCombCell_getD_not_mem st wires c (hnot c (by simp))

private theorem evalCombList_size (st : CircuitState) (cs : List CombCell) (wires : Array Bit4) :
    (cs.foldl (evalCombCell st) wires).size = wires.size := by
  induction cs generalizing wires with
  | nil => rfl
  | cons c rest ih => simp only [List.foldl_cons]; rw [ih, evalCombCell_size]

/-- **Pure-Kernel SSA Fixed-Point Theorem**:
    For ANY `net : Netlist` passing `checkCombSSA net.numWires net.combCells = true`,
    for EVERY state `st` and initial wire array `wires0` of size `net.numWires`, let
    `W := evalCombAll net st wires0`. Then:
    1. `W.size = net.numWires`,
    2. For EVERY wire `w` NOT written by `net.combCells`, `W.getD w .x = wires0.getD w .x`,
    3. For EVERY cell `c ∈ net.combCells`, `CombCellEq st W c` holds directly on `W`! -/
theorem evalCombAll_ssa (net : Netlist)
    (hssa : checkCombSSA net.numWires net.combCells = true)
    (st : CircuitState) (wires0 : Array Bit4) (hwsz : wires0.size = net.numWires) :
    let W := evalCombAll net st wires0
    W.size = net.numWires ∧
    (∀ w, (combDrivenMask net.numWires net.combCells).getD w false = false →
      W.getD w .x = wires0.getD w .x) ∧
    (∀ j (hj : j < net.combCells.size), CombCellEq st W net.combCells[j]) := by
  unfold checkCombSSA at hssa
  dsimp only at hssa
  split at hssa
  · cases hssa
  · rename_i allDriven hPass1
    have hPass1L : net.combCells.toList.foldlM (fun seen c =>
        (combCellOutputs c).foldlM (fun acc w =>
          if w < acc.size && !acc.getD w false then some (acc.set! w true) else none) seen)
        (Array.replicate net.numWires false) = some allDriven := by
      simpa [Array.foldlM_toList] using hPass1
    -- Extract per-cell invariants from Pass 1
    have hP1Aux : ∀ (cs : List CombCell) (m m' : Array Bool),
        cs.foldlM (fun seen c =>
          (combCellOutputs c).foldlM (fun acc w =>
            if w < acc.size && !acc.getD w false then some (acc.set! w true) else none) seen) m = some m' →
        m'.size = m.size ∧
        (∀ w, m'.getD w false = (m.getD w false || cs.any (fun c => (combCellOutputs c).contains w))) ∧
        (∀ c ∈ cs, (combCellOutputs c).Nodup ∧ ∀ o ∈ combCellOutputs c, o < m.size ∧ m.getD o false = false) ∧
        (∀ i j (hi : i < cs.length) (hj : j < cs.length), i < j →
          ∀ o ∈ combCellOutputs cs[i], o ∉ combCellOutputs cs[j]) := by
      intro cs
      induction cs with
      | nil =>
        intro m m' hf
        simp only [List.foldlM_nil, pure, Option.some.injEq] at hf; subst hf
        exact ⟨rfl, fun _ => by simp, fun _ h => absurd h List.not_mem_nil, fun _ _ hi => by simp at hi⟩
      | cons c rest ih =>
        intro m m' hf
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
        rcases hf with ⟨m1, hm1, hrest⟩
        rcases foldlM_markOutputs (combCellOutputs c) m m1 hm1 with ⟨hsz1, hnd1, hall1, hget1⟩
        rcases ih m1 m' hrest with ⟨hsz2, hget2, hall2, hdisj2⟩
        refine ⟨hsz2.trans hsz1, ?_, ?_, ?_⟩
        · intro w
          rw [hget2 w, hget1 w, List.any_cons, Bool.or_assoc]
        · intro c' hc'
          rcases List.mem_cons.mp hc' with rfl | hc''
          · exact ⟨hnd1, hall1⟩
          · rcases hall2 c' hc'' with ⟨hnd', hall'⟩
            refine ⟨hnd', fun o ho => ?_⟩
            have h1 := hall' o ho
            rw [hget1 o] at h1
            have hmf : m.getD o false = false := (Bool.or_eq_false_iff.mp h1.2).1
            exact ⟨hsz1 ▸ h1.1, hmf⟩
        · intro i j hi hj hij o ho
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j' =>
              have hj' : j' < rest.length := by simpa using hj
              simp only [List.getElem_cons_zero] at ho
              simp only [List.getElem_cons_succ]
              intro ho2
              have h1 := (hall2 rest[j'] (List.getElem_mem hj')).2 o ho2
              rw [hget1 o] at h1
              have hcont : (combCellOutputs c).contains o = true := List.elem_eq_true_of_mem ho
              rw [hcont, Bool.or_true] at h1
              exact Bool.noConfusion h1.2
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              exact hdisj2 i' j' (by simpa using hi) (by simpa using hj) (by omega) o ho
    rcases hP1Aux net.combCells.toList (Array.replicate net.numWires false) allDriven hPass1L with
      ⟨hAdSz, hAdGet, hP1Cells, hP1Disj⟩
    have hAdSz' : allDriven.size = net.numWires := by simpa using hAdSz
    have hAdIff : ∀ w, allDriven.getD w false = true ↔ ∃ c ∈ net.combCells.toList, w ∈ combCellOutputs c := by
      intro w
      rw [hAdGet w]
      have hrep : (Array.replicate net.numWires false).getD w false = false := by
        by_cases hw : w < net.numWires <;> simp [Array.getD, hw]
      rw [hrep, Bool.false_or, List.any_eq_true]
      constructor
      · rintro ⟨c, hc, hcont⟩; exact ⟨c, hc, List.mem_of_elem_eq_true hcont⟩
      · rintro ⟨c, hc, hmem⟩; exact ⟨c, hc, List.elem_eq_true_of_mem hmem⟩
    -- Extract Pass 2 (topological order: no cell reads an output of itself or any later cell)
    have hPass2Some : ∃ wrFinal, net.combCells.toList.foldlM (fun written c =>
        let insOk := (combCellInputs c).all fun inp => !allDriven.getD inp false || written.getD inp false
        if !insOk then none else some ((combCellOutputs c).foldl (fun acc w => acc.set! w true) written))
        (Array.replicate net.numWires false) = some wrFinal := by
      rcases Option.isSome_iff_exists.mp hssa with ⟨x, hx⟩
      exact ⟨x, by simpa [Array.foldlM_toList] using hx⟩
    rcases hPass2Some with ⟨wrFinal, hPass2L⟩
    have hP2Aux : ∀ (cs : List CombCell) (wr wr' : Array Bool),
        wr.size = net.numWires →
        (∀ c ∈ cs, ∀ o ∈ combCellOutputs c, o < net.numWires) →
        cs.foldlM (fun written c =>
          let insOk := (combCellInputs c).all fun inp => !allDriven.getD inp false || written.getD inp false
          if !insOk then none else some ((combCellOutputs c).foldl (fun acc w => acc.set! w true) written)) wr = some wr' →
        ∀ i (hi : i < cs.length) (inp : WireId), inp ∈ combCellInputs cs[i] →
          allDriven.getD inp false = true →
          wr.getD inp false = true ∨ ∃ (k : Nat) (hk : k < i), inp ∈ combCellOutputs (cs[k]'(by omega)) := by
      intro cs
      induction cs with
      | nil => intro _ _ _ _ _ i hi; simp at hi
      | cons c rest ih =>
        intro wr wr' hwrSz houtsLt hf i hi inp hinp hdrv
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
        rcases hf with ⟨wr1, hwr1, hrest⟩
        split at hwr1
        · cases hwr1
        · rename_i hInsOk
          have hInsOk' : ((combCellInputs c).all fun inp => !allDriven.getD inp false || wr.getD inp false) = true := by
            cases h : ((combCellInputs c).all fun inp => !allDriven.getD inp false || wr.getD inp false)
            · exact absurd (by rw [h]; rfl) hInsOk
            · rfl
          simp only [List.all_eq_true, Bool.or_eq_true] at hInsOk'
          simp only [Option.some.injEq] at hwr1; subst hwr1
          have hmark := foldl_markTrue_getD (combCellOutputs c) wr (fun o ho => hwrSz ▸ houtsLt c (by simp) o ho)
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero] at hinp
            rcases hInsOk' inp hinp with hnotDrv | hwr
            · simp [hdrv] at hnotDrv
            · exact Or.inl hwr
          | succ i' =>
            simp only [List.getElem_cons_succ] at hinp
            have hrec := ih _ wr' (hmark.1.trans hwrSz) (fun c' hc' => houtsLt c' (by simp [hc']))
              hrest i' (by simpa using hi) inp hinp hdrv
            rcases hrec with hwr1' | ⟨k, hk, hmem⟩
            · rw [hmark.2 inp] at hwr1'
              rcases Bool.or_eq_true_iff.mp hwr1' with hwr0 | hcont
              · exact Or.inl hwr0
              · exact Or.inr ⟨0, Nat.zero_lt_succ _, List.mem_of_elem_eq_true hcont⟩
            · exact Or.inr ⟨k + 1, Nat.succ_lt_succ hk, hmem⟩
    have hTopo : ∀ i j (hi : i < net.combCells.size) (hj : j < net.combCells.size), i ≤ j →
        ∀ inp ∈ combCellInputs net.combCells[i], inp ∉ combCellOutputs net.combCells[j] := by
      intro i j hi hj hij inp hinp hmem
      have hdrv : allDriven.getD inp false = true :=
        (hAdIff inp).mpr ⟨net.combCells[j], Array.mem_toList_iff.mpr (Array.getElem_mem hj), hmem⟩
      have hrec := hP2Aux net.combCells.toList (Array.replicate net.numWires false) wrFinal
        (by simp) (fun c hc o ho => by simpa using ((hP1Cells c hc).2 o ho).1)
        hPass2L i (by simpa using hi) inp (by simpa using hinp) hdrv
      rcases hrec with hrep | ⟨k, hk, hmemK⟩
      · by_cases hw : inp < net.numWires <;> simp [Array.getD, hw] at hrep
      · exact hP1Disj k j (by simp; omega) (by simpa using hj) (by omega) inp hmemK (by simpa using hmem)
    -- Now prove the 3 conclusions!
    dsimp only [evalCombAll]
    rw [← Array.foldl_toList]
    have hWsz : (net.combCells.toList.foldl (evalCombCell st) wires0).size = net.numWires := by
      rw [evalCombList_size, hwsz]
    refine ⟨hWsz, ?_, ?_⟩
    · -- Non-comb-driven wires keep their `wires0` value
      intro w hmask
      have hMaskEq : ∀ (cs : List CombCell) (m : Array Bool),
          m.size = net.numWires →
          (∀ c ∈ cs, ∀ o ∈ combCellOutputs c, o < net.numWires) →
          (cs.foldl (fun acc c => (combCellOutputs c).foldl (fun a w => a.set! w true) acc) m).getD w false =
            (m.getD w false || cs.any (fun c => (combCellOutputs c).contains w)) := by
        intro cs
        induction cs with
        | nil => intro m _ _; simp
        | cons c rest ih =>
          intro m hmsz hlt
          simp only [List.foldl_cons, List.any_cons]
          have hm1 := foldl_markTrue_getD (combCellOutputs c) m (fun o ho => hmsz ▸ hlt c (by simp) o ho)
          rw [ih _ (hm1.1.trans hmsz) (fun c' hc' => hlt c' (by simp [hc'])), hm1.2 w, Bool.or_assoc]
      unfold combDrivenMask at hmask
      rw [← Array.foldl_toList, hMaskEq net.combCells.toList _ (by simp)
          (fun c hc o ho => by simpa using ((hP1Cells c hc).2 o ho).1)] at hmask
      have hnone : ∀ c ∈ net.combCells.toList, w ∉ combCellOutputs c := by
        intro c hc hmem
        have hcont : (combCellOutputs c).contains w = true := List.elem_eq_true_of_mem hmem
        have hany : net.combCells.toList.any (fun c => (combCellOutputs c).contains w) = true :=
          List.any_eq_true.mpr ⟨c, hc, hcont⟩
        rw [hany, Bool.or_true] at hmask
        exact Bool.noConfusion hmask
      exact evalCombList_not_mem st net.combCells.toList wires0 hnone
    · -- Every cell `j` satisfies `CombCellEq` on the final wire array `W`
      intro j hj
      let cs := net.combCells.toList
      have hjL : j < cs.length := by simpa [cs] using hj
      have hsplit : cs = cs.take j ++ cs[j] :: cs.drop (j + 1) := by
        have h1 := List.take_append_drop j cs
        have h2 := List.drop_eq_getElem_cons hjL
        rw [h2] at h1
        exact h1.symm
      change CombCellEq st (cs.foldl (evalCombCell st) wires0) cs[j]
      have hfold : cs.foldl (evalCombCell st) wires0 =
          (cs.drop (j + 1)).foldl (evalCombCell st)
            (evalCombCell st ((cs.take j).foldl (evalCombCell st) wires0) cs[j]) := by
        conv => lhs; rw [hsplit]
        rw [List.foldl_append, List.foldl_cons]
      rw [hfold]
      let wBefore := (cs.take j).foldl (evalCombCell st) wires0
      let wAt := evalCombCell st wBefore cs[j]
      have hBeforeSz : wBefore.size = net.numWires := by
        dsimp only [wBefore]; rw [evalCombList_size, hwsz]
      have hcMem : cs[j] ∈ cs := List.getElem_mem hjL
      have hAtEq : CombCellEq st wAt cs[j] := by
        apply evalCombCell_satisfies_eq st wBefore cs[j]
        · intro o ho; rw [hBeforeSz]; simpa using (hP1Cells cs[j] hcMem).2 o ho |>.1
        · exact (hP1Cells cs[j] hcMem).1
        · intro inp hinp
          exact hTopo j j hj hj (Nat.le_refl _) inp (by simpa [cs] using hinp)
      have hLaterNotOut : ∀ o ∈ combCellOutputs cs[j], ∀ c' ∈ cs.drop (j + 1), o ∉ combCellOutputs c' := by
        intro o ho c' hc'
        rcases List.mem_iff_getElem.mp hc' with ⟨k, hk, rfl⟩
        have hidx : j + 1 + k < cs.length := by simp at hk; omega
        rw [List.getElem_drop]
        exact hP1Disj j (j + 1 + k) hjL hidx (by omega) o ho
      have hLaterNotIn : ∀ inp ∈ combCellInputs cs[j], ∀ c' ∈ cs.drop (j + 1), inp ∉ combCellOutputs c' := by
        intro inp hinp c' hc'
        rcases List.mem_iff_getElem.mp hc' with ⟨k, hk, rfl⟩
        have hidx : j + 1 + k < cs.length := by simp at hk; omega
        rw [List.getElem_drop]
        exact hTopo j (j + 1 + k) hj (by simpa [cs] using hidx) (by omega) inp (by simpa [cs] using hinp)
      have hFinal := combCellEq_congr st cs[j]
        (fun o ho => (evalCombList_not_mem st (cs.drop (j + 1)) wAt (hLaterNotOut o ho)).symm)
        (fun inp hinp => (evalCombList_not_mem st (cs.drop (j + 1)) wAt (hLaterNotIn inp hinp)).symm)
        hAtEq
      simpa [cs, wAt, wBefore] using hFinal

/-! ## Part 2: Seeded Wires Preservation & Post-Reset Async-Bypass Theorem -/

/-- All seeded wire IDs of a netlist (inputs + DFF Q + pROM DO + SDPB DO + SDPX9B DO). -/
def allSeededWires (net : Netlist) (inIds : Array WireId) : Array WireId :=
  let a1 := inIds
  let a2 := a1 ++ net.dffs.map (·.q)
  let a3 := net.proms.foldl (fun acc p => acc ++ p.dout) a2
  let a4 := net.sdpbs.foldl (fun acc s => acc ++ s.dout) a3
  net.sdpx9bs.foldl (fun acc s => acc ++ s.dout) a4

/-- Check that every seeded wire is `< numWires`, pairwise disjoint, and disjoint from `combDrivenMask`. -/
def checkSeedsDisjoint (net : Netlist) (inIds : Array WireId) : Bool :=
  let combMask := combDrivenMask net.numWires net.combCells
  let res := (allSeededWires net inIds).foldlM (init := combMask) fun seen w =>
    if w < seen.size && !seen.getD w false then some (seen.set! w true) else none
  res.isSome

/-- Check that all DFFs are positive-edge and every async `DFFCE`/`DFFPE` uses `ctrl = asyncCtrlWire`,
    which is driven by `.inv asyncCtrlWire rstWire` at `combCells[invIdx]`. -/
def checkAsyncCtrlSingleInv (net : Netlist) (rstWire asyncCtrlWire invIdx : Nat) : Bool :=
  (invIdx < net.combCells.size) &&
  combCellBeq (net.combCells.getD invIdx (.gnd 0)) (.inv asyncCtrlWire rstWire) &&
  net.dffs.all fun d =>
    !d.negEdge && (if d.kind == .dffce || d.kind == .dffpe then d.ctrl == asyncCtrlWire else true)

theorem serviceNetlist_ssa : checkCombSSA serviceNetlist.numWires serviceNetlist.combCells = true := by
  native_decide

theorem serviceNetlist_seeds_disjoint : checkSeedsDisjoint serviceNetlist #[0, 1, 2] = true := by
  native_decide

theorem serviceNetlist_async_ctrl : checkAsyncCtrlSingleInv serviceNetlist 1 278 33 = true := by
  native_decide

private theorem seedInputs_size (w : Array Bit4) (ins : Array (WireId × Bit4)) :
    (seedInputs w ins).size = w.size := by
  unfold seedInputs; rw [← Array.foldl_toList]
  generalize ins.toList = ls
  induction ls generalizing w with
  | nil => rfl
  | cons p ps ih => simp only [List.foldl_cons]; rw [ih]; split <;> simp

private theorem seedDffsAux_size (net : Netlist) (st : CircuitState) (w : Array Bit4) (i rem : Nat) :
    (seedDffsAux net st w i rem).size = w.size := by
  induction rem generalizing w i with
  | zero => rfl
  | succ rem ih => simp only [seedDffsAux]; rw [ih]; split <;> simp

private theorem seedPromsAux_size (net : Netlist) (st : CircuitState) (w : Array Bit4) (i rem : Nat) :
    (seedPromsAux net st w i rem).size = w.size := by
  induction rem generalizing w i with
  | zero => rfl
  | succ rem ih => simp only [seedPromsAux]; rw [ih, setWires, setWiresAux_size]

private theorem seedSdpbsAux_size (net : Netlist) (st : CircuitState) (w : Array Bit4) (i rem : Nat) :
    (seedSdpbsAux net st w i rem).size = w.size := by
  induction rem generalizing w i with
  | zero => rfl
  | succ rem ih => simp only [seedSdpbsAux]; rw [ih, setWires, setWiresAux_size]

private theorem seedSdpx9bsAux_size (net : Netlist) (st : CircuitState) (w : Array Bit4) (i rem : Nat) :
    (seedSdpx9bsAux net st w i rem).size = w.size := by
  induction rem generalizing w i with
  | zero => rfl
  | succ rem ih => simp only [seedSdpx9bsAux]; rw [ih, setWires, setWiresAux_size]

private theorem seedDffsAux_getD_other (net : Netlist) (st : CircuitState) (w : Array Bit4) (i rem wid : Nat)
    (hrem : i + rem ≤ net.dffs.size)
    (hnot : ∀ k (hks : k < net.dffs.size), i ≤ k → k < i + rem → net.dffs[k].q ≠ wid) :
    (seedDffsAux net st w i rem).getD wid .x = w.getD wid .x := by
  induction rem generalizing w i with
  | zero => rfl
  | succ rem ih =>
    simp only [seedDffsAux]
    rw [ih _ (i + 1) (by omega) (fun k hks hk1 hk2 => hnot k hks (by omega) (by omega))]
    have hi : i < net.dffs.size := by omega
    have hq : (net.dffs.getD i default).q = net.dffs[i].q := by simp [Array.getD, hi]
    rw [hq]
    split
    · exact getD_set!_ne w _ wid _ Bit4.x (Ne.symm (hnot i hi (Nat.le_refl _) (by omega)))
    · rfl

private theorem seedPromsAux_getD_other (net : Netlist) (st : CircuitState) (w : Array Bit4) (i rem wid : Nat)
    (hrem : i + rem ≤ net.proms.size)
    (hnot : ∀ k (hks : k < net.proms.size), i ≤ k → k < i + rem → wid ∉ net.proms[k].dout.toList) :
    (seedPromsAux net st w i rem).getD wid .x = w.getD wid .x := by
  induction rem generalizing w i with
  | zero => rfl
  | succ rem ih =>
    simp only [seedPromsAux]
    rw [ih _ (i + 1) (by omega) (fun k hks hk1 hk2 => hnot k hks (by omega) (by omega))]
    have hi : i < net.proms.size := by omega
    unfold setWires
    apply setWiresAux_getD_other
    intro b hbs _ _ heq
    apply hnot i hi (Nat.le_refl _) (by omega)
    simp only [Array.getD, hi, ↓reduceDIte] at hbs heq
    rw [← heq]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hbs)

private theorem seedSdpbsAux_getD_other (net : Netlist) (st : CircuitState) (w : Array Bit4) (i rem wid : Nat)
    (hrem : i + rem ≤ net.sdpbs.size)
    (hnot : ∀ k (hks : k < net.sdpbs.size), i ≤ k → k < i + rem → wid ∉ net.sdpbs[k].dout.toList) :
    (seedSdpbsAux net st w i rem).getD wid .x = w.getD wid .x := by
  induction rem generalizing w i with
  | zero => rfl
  | succ rem ih =>
    simp only [seedSdpbsAux]
    rw [ih _ (i + 1) (by omega) (fun k hks hk1 hk2 => hnot k hks (by omega) (by omega))]
    have hi : i < net.sdpbs.size := by omega
    unfold setWires
    apply setWiresAux_getD_other
    intro b hbs _ _ heq
    apply hnot i hi (Nat.le_refl _) (by omega)
    simp only [Array.getD, hi, ↓reduceDIte] at hbs heq
    rw [← heq]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hbs)

private theorem seedSdpx9bsAux_getD_other (net : Netlist) (st : CircuitState) (w : Array Bit4) (i rem wid : Nat)
    (hrem : i + rem ≤ net.sdpx9bs.size)
    (hnot : ∀ k (hks : k < net.sdpx9bs.size), i ≤ k → k < i + rem → wid ∉ net.sdpx9bs[k].dout.toList) :
    (seedSdpx9bsAux net st w i rem).getD wid .x = w.getD wid .x := by
  induction rem generalizing w i with
  | zero => rfl
  | succ rem ih =>
    simp only [seedSdpx9bsAux]
    rw [ih _ (i + 1) (by omega) (fun k hks hk1 hk2 => hnot k hks (by omega) (by omega))]
    have hi : i < net.sdpx9bs.size := by omega
    unfold setWires
    apply setWiresAux_getD_other
    intro b hbs _ _ heq
    apply hnot i hi (Nat.le_refl _) (by omega)
    simp only [Array.getD, hi, ↓reduceDIte] at hbs heq
    rw [← heq]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hbs)

/-- Primary input assignments for `stories260k_service`: `(clk=0, service_rst_n=rst, uart_rx=rx)`. -/
@[inline] def svcInputs (rst rx : Bool) : Array (WireId × Bit4) :=
  #[(0, .zero), (1, Bit4.ofBool rst), (2, Bit4.ofBool rx)]

/-- Seed all primary inputs and sequential outputs into an all-X wire array (matches `evalCombWithInputs`). -/
def seedAll (net : Netlist) (st : CircuitState) (inputs : Array (WireId × Bit4)) : Array Bit4 :=
  seedSdpx9bsAux net st
    (seedSdpbsAux net st
      (seedPromsAux net st
        (seedDffs net st
          (seedInputs (Bit4.allX net.numWires) inputs))
        0 net.proms.size)
      0 net.sdpbs.size)
    0 net.sdpx9bs.size

theorem seedAll_size (net : Netlist) (st : CircuitState) (inputs : Array (WireId × Bit4)) :
    (seedAll net st inputs).size = net.numWires := by
  unfold seedAll seedDffs
  rw [seedSdpx9bsAux_size, seedSdpbsAux_size, seedPromsAux_size, seedDffsAux_size, seedInputs_size]
  simp [Bit4.allX]

/-- Generic post-reset async bypass theorem (proved for ANY `net : Netlist` so `serviceNetlist`
    is never unfolded during typechecking). -/
theorem evalCombWithInputs_rstHigh_generic (net : Netlist)
    (hssa : checkCombSSA net.numWires net.combCells = true)
    (hdisj : checkSeedsDisjoint net #[0, 1, 2] = true)
    (hasync : checkAsyncCtrlSingleInv net 1 278 33 = true)
    (hnw : 2 < net.numWires)
    (st : CircuitState) (hsh : StateShape net st) (rx : Bool) :
    evalCombWithInputs net st (svcInputs true rx) =
    (st, evalCombAll net st (seedAll net st (svcInputs true rx))) := by
  unfold checkSeedsDisjoint at hdisj
  rcases Option.isSome_iff_exists.mp hdisj with ⟨mEnd, hmEnd⟩
  have hL : (allSeededWires net #[0, 1, 2]).toList.foldlM
      (fun seen w => if w < seen.size && !seen.getD w false then some (seen.set! w true) else none)
      (combDrivenMask net.numWires net.combCells) = some mEnd := by
    simpa [Array.foldlM_toList] using hmEnd
  rcases foldlM_markOutputs _ _ _ hL with ⟨_, hnd, hall, _⟩
  have hfa_app : ∀ {α : Type} (xs : List α) (f : α → Array WireId) (init : Array WireId),
      (xs.foldl (fun acc a => acc ++ f a) init).toList =
      init.toList ++ (xs.foldl (fun acc a => acc ++ f a) #[]).toList := by
    intro α xs f
    induction xs with
    | nil => intro init; simp
    | cons x rest ih =>
      intro init; simp only [List.foldl_cons]
      rw [ih (init ++ f x), ih (#[] ++ f x)]; simp [List.append_assoc]
  have hndAll : #[0, 1, 2].toList ++ (net.dffs.map (·.q)).toList ++
      (net.proms.foldl (fun acc p => acc ++ p.dout) #[]).toList ++
      (net.sdpbs.foldl (fun acc s => acc ++ s.dout) #[]).toList ++
      (net.sdpx9bs.foldl (fun acc s => acc ++ s.dout) #[]).toList =
      (allSeededWires net #[0, 1, 2]).toList := by
    unfold allSeededWires
    rw [← Array.foldl_toList, hfa_app, ← Array.foldl_toList, hfa_app, ← Array.foldl_toList, hfa_app]
    simp [List.append_assoc]
  rw [← hndAll] at hnd
  have hnotDffs : ∀ k (hk : k < net.dffs.size), 0 ≤ k → k < 0 + net.dffs.size → net.dffs[k].q ≠ 1 := by
    intro k hk _ _ heq
    have h1 : 1 ∈ (#[0, 1, 2] : Array WireId).toList := by simp
    have h2 : 1 ∈ (net.dffs.map (·.q)).toList := by
      rw [← heq]; exact Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨net.dffs[k], Array.getElem_mem hk, rfl⟩)
    have hnd' : (#[0, 1, 2].toList ++ (net.dffs.map DffCell.q).toList).Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd).1).1).1
    exact (List.nodup_append.mp hnd').2.2 1 h1 1 h2 rfl
  have hP1Seed1 : (seedDffs net st (seedInputs (Bit4.allX net.numWires) (svcInputs true rx))).getD 1 .x = .one := by
    unfold seedDffs
    rw [seedDffsAux_getD_other net st _ 0 net.dffs.size 1 (by omega) hnotDffs]
    have hnw0 : 0 < net.numWires := by omega
    have hnw1 : 1 < net.numWires := by omega
    unfold svcInputs seedInputs
    rw [← Array.foldl_toList]
    change (([(0, Bit4.zero), (1, Bit4.ofBool true), (2, Bit4.ofBool rx)]).foldl
      (fun acc p => if p.1 < acc.size then acc.set! p.1 p.2 else acc) (Bit4.allX net.numWires)).getD 1 .x = .one
    simp only [List.foldl_cons, List.foldl_nil, Bit4.allX, Array.size_replicate,
               hnw0, hnw1, hnw, ↓reduceIte, Array.size_set!, Bit4.ofBool]
    rw [getD_set!_ne _ 2 1 _ Bit4.x (by omega)]
    rw [getD_set!_self]
    rw [Array.size_set!, Array.size_replicate]
    exact hnw1
  have h1NotComb : (combDrivenMask net.numWires net.combCells).getD 1 false = false := by
    have hmem1 : 1 ∈ (allSeededWires net #[0, 1, 2]).toList := by
      rw [← hndAll]; simp
    exact (hall 1 hmem1).2
  have hP1Sz : (seedDffs net st (seedInputs (Bit4.allX net.numWires) (svcInputs true rx))).size = net.numWires := by
    unfold seedDffs; rw [seedDffsAux_size, seedInputs_size]; simp [Bit4.allX]
  have hSsa := evalCombAll_ssa net hssa st _ hP1Sz
  have hW1 : (evalCombAll net st (seedDffs net st (seedInputs (Bit4.allX net.numWires) (svcInputs true rx)))).getD 1 .x = .one := by
    rw [hSsa.2.1 1 h1NotComb, hP1Seed1]
  unfold checkAsyncCtrlSingleInv at hasync
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hasync
  rcases hasync with ⟨⟨h33Lt, h33Eq⟩, hDffCtrl⟩
  have hCell33 : net.combCells[33] = .inv 278 1 := by
    have hget : net.combCells.getD 33 (.gnd 0) = net.combCells[33] := by simp [Array.getD, h33Lt]
    rw [hget] at h33Eq
    exact combCellBeq_eq h33Eq
  have hW278 : (evalCombAll net st (seedDffs net st (seedInputs (Bit4.allX net.numWires) (svcInputs true rx)))).getD 278 .x = .zero := by
    have hEq33 := hSsa.2.2 33 h33Lt
    rw [hCell33] at hEq33
    simp only [CombCellEq, hW1] at hEq33
    exact hEq33
  have hAsyncId : applyAsyncPass net st
      (evalCombAll net st (seedDffs net st (seedInputs (Bit4.allX net.numWires) (svcInputs true rx)))) = st := by
    unfold applyAsyncPass
    cases st with
    | mk dffs ram16s promBps sdpbs sdpx9bs dsps =>
      dsimp only
      congr 1
      have hdffSz : dffs.size = net.dffs.size := hsh.1
      apply Array.ext
      · simp [hdffSz]
      · intro i h1 _
        have hi : i < net.dffs.size := by simpa using h1
        have hiD : i < dffs.size := hdffSz ▸ hi
        simp only [Array.getElem_ofFn]
        have hdi : net.dffs[(⟨i, hi⟩ : Fin net.dffs.size)]! = net.dffs[i] := getElem!_pos net.dffs i hi
        rw [hdi]
        have hq : dffs.getD i .x = dffs[i] := by simp [Array.getD, hiD]
        rw [hq]
        have hd := Array.all_eq_true.mp hDffCtrl i hi
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd
        cases hk : net.dffs[i].kind with
        | dffre | dffse => rfl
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
  unfold evalCombWithInputs seedAll
  dsimp only
  rw [hAsyncId]

theorem evalCombWithInputs_rstHigh_service (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rx : Bool) :
    evalCombWithInputs serviceNetlist st (svcInputs true rx) =
    (st, evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) :=
  evalCombWithInputs_rstHigh_generic serviceNetlist serviceNetlist_ssa serviceNetlist_seeds_disjoint
    serviceNetlist_async_ctrl (by decide) st hsh rx

/-- **Post-Reset `evalObservedRise` Simplification Theorem** on the full 16,102-wire `serviceNetlist`:
    Whenever `service_rst_n = true` and `StateShape serviceNetlist st`, `evalObservedRise` reduces
    to ONE pre-edge `evalCombAll`, ONE `stepSeqEdge`, and ONE post-edge `evalCombAll` (with ZERO
    async clear/preset passes)! -/
theorem evalObservedRise_rstHigh_service (serviceRoms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx : Bool)
    (hStepSh : StateShape serviceNetlist
      (stepSeqEdge serviceNetlist serviceRoms st
        (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) false)) :
    evalObservedRise serviceNetlist serviceRoms st (svcInputs true rx) =
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let st1 := stepSeqEdge serviceNetlist serviceRoms st preW false
    let postW := evalCombAll serviceNetlist st1 (seedAll serviceNetlist st1 (svcInputs true rx))
    (st1, preW, postW) := by
  unfold evalObservedRise
  dsimp only
  rw [evalCombWithInputs_rstHigh_service st hsh rx]
  dsimp only
  rw [evalCombWithInputs_rstHigh_service _ hStepSh rx]

private theorem list_nodup_getElem_ne {α : Type} {ls : List α} (hnd : ls.Nodup)
    {i j : Nat} (hi : i < ls.length) (hj : j < ls.length) (hij : i < j) : ls[i] ≠ ls[j] := by
  induction ls generalizing i j with
  | nil => simp at hi
  | cons x rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnotMem, hndRest⟩
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        intro heq; apply hnotMem; rw [heq]; exact List.getElem_mem (by simpa using hj)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih hndRest (by simpa using hi) (by simpa using hj) (by omega)

private theorem setWiresAux_getD_self (w : Array Bit4) (outs : Array WireId) (vals : Array Bit4)
    (i rem b : Nat) (hb1 : i ≤ b) (hb2 : b < i + rem) (hbLt : b < outs.size)
    (houtLt : outs[b] < w.size)
    (huniq : ∀ b' (hb' : b' < outs.size), b < b' → b' < i + rem → outs[b'] ≠ outs[b]) :
    (setWiresAux w outs vals i rem).getD outs[b] .x = vals.getD b .x := by
  induction rem generalizing w i with
  | zero => omega
  | succ rem ih =>
    simp only [setWiresAux]
    by_cases heq : i = b
    · subst heq
      rw [setWiresAux_getD_other _ outs vals (i + 1) rem outs[i] (fun b' hb' h1 h2 => huniq b' hb' (by omega) (by omega))]
      have hget : outs.getD i w.size = outs[i] := by simp [Array.getD, hbLt]
      rw [hget]
      simp only [houtLt, ↓reduceIte]
      exact getD_set!_self w outs[i] (vals.getD i .x) Bit4.x houtLt
    · have hsz : (if outs.getD i w.size < w.size then w.set! (outs.getD i w.size) (vals.getD i .x) else w).size = w.size := by
        split <;> simp
      exact ih _ (i + 1) (by omega) (by omega) (by rw [hsz]; exact houtLt) (fun b' hb' h1 h2 => huniq b' hb' h1 (by omega))

private theorem seedDffsAux_getD_self (net : Netlist) (st : CircuitState) (w : Array Bit4)
    (i rem k : Nat) (hrem : i + rem ≤ net.dffs.size) (hk1 : i ≤ k) (hk2 : k < i + rem)
    (hqLt : (net.dffs[k]'(by omega)).q < w.size)
    (huniq : ∀ k' (hk' : k' < net.dffs.size), k < k' → k' < i + rem → net.dffs[k'].q ≠ (net.dffs[k]'(by omega)).q) :
    (seedDffsAux net st w i rem).getD (net.dffs[k]'(by omega)).q .x = st.dffs.getD k .x := by
  induction rem generalizing w i with
  | zero => omega
  | succ rem ih =>
    simp only [seedDffsAux]
    by_cases heq : i = k
    · subst heq
      rw [seedDffsAux_getD_other net st _ (i + 1) rem _ (by omega)
        (fun k' hk' h1 h2 => huniq k' hk' (by omega) (by omega))]
      have hget : (net.dffs.getD i default).q = (net.dffs[i]'(by omega)).q := by
        have hi : i < net.dffs.size := by omega
        simp [Array.getD, hi]
      rw [hget]
      simp only [hqLt, ↓reduceIte]
      exact getD_set!_self w _ (st.dffs.getD i .x) Bit4.x hqLt
    · have hsz : (if (net.dffs.getD i default).q < w.size then w.set! (net.dffs.getD i default).q (st.dffs.getD i .x) else w).size = w.size := by
        split <;> simp
      exact ih _ (i + 1) (by omega) (by omega) (by omega) (hsz ▸ hqLt) (fun k' hk' h1 h2 => huniq k' hk' h1 (by omega))

private theorem seedPromsAux_getD_self (net : Netlist) (st : CircuitState) (w : Array Bit4)
    (i rem k b : Nat) (hrem : i + rem ≤ net.proms.size) (hk1 : i ≤ k) (hk2 : k < i + rem)
    (hb : b < (net.proms[k]'(by omega)).dout.size)
    (hbV : b < (st.promBps.getD k (Bit4.allX (net.proms[k]'(by omega)).bitWidth)).size)
    (houtLt : (net.proms[k]'(by omega)).dout[b] < w.size)
    (huniqB : ∀ b' (hb' : b' < (net.proms[k]'(by omega)).dout.size), b < b' →
      (net.proms[k]'(by omega)).dout[b'] ≠ (net.proms[k]'(by omega)).dout[b])
    (huniqK : ∀ k' (hk' : k' < net.proms.size), k < k' → k' < i + rem →
      (net.proms[k]'(by omega)).dout[b] ∉ net.proms[k'].dout.toList) :
    (seedPromsAux net st w i rem).getD (net.proms[k]'(by omega)).dout[b] .x =
      (st.promBps.getD k (Bit4.allX (net.proms[k]'(by omega)).bitWidth)).getD b .x := by
  induction rem generalizing w i with
  | zero => omega
  | succ rem ih =>
    simp only [seedPromsAux]
    by_cases heq : i = k
    · subst heq
      rw [seedPromsAux_getD_other net st _ (i + 1) rem _ (by omega)
        (fun k' hk' h1 h2 => huniqK k' hk' (by omega) (by omega))]
      have hi : i < net.proms.size := by omega
      have hp : net.proms.getD i default = net.proms[i] := by simp [Array.getD, hi]
      rw [hp]; unfold setWires
      exact setWiresAux_getD_self w net.proms[i].dout _ 0
        (min net.proms[i].dout.size (st.promBps.getD i (Bit4.allX net.proms[i].bitWidth)).size) b
        (Nat.zero_le _) (by omega) hb houtLt (fun b' hb' h1 _ => huniqB b' hb' h1)
    · have hsz : (setWires w (net.proms.getD i default).dout (st.promBps.getD i (Bit4.allX (net.proms.getD i default).bitWidth))).size = w.size := by
        unfold setWires; exact setWiresAux_size _ _ _ _ _
      exact ih _ (i + 1) (by omega) (by omega) (by omega) hb hbV (by rw [hsz]; exact houtLt) huniqB (fun k' hk' h1 h2 => huniqK k' hk' h1 (by omega))

private theorem seedSdpbsAux_getD_self (net : Netlist) (st : CircuitState) (w : Array Bit4)
    (i rem k b : Nat) (hrem : i + rem ≤ net.sdpbs.size) (hk1 : i ≤ k) (hk2 : k < i + rem)
    (hb : b < (net.sdpbs[k]'(by omega)).dout.size)
    (hbV : b < (st.sdpbs.getD k (sdpbAllX (net.sdpbs[k]'(by omega)).bitWidth)).bpReg.size)
    (houtLt : (net.sdpbs[k]'(by omega)).dout[b] < w.size)
    (huniqB : ∀ b' (hb' : b' < (net.sdpbs[k]'(by omega)).dout.size), b < b' →
      (net.sdpbs[k]'(by omega)).dout[b'] ≠ (net.sdpbs[k]'(by omega)).dout[b])
    (huniqK : ∀ k' (hk' : k' < net.sdpbs.size), k < k' → k' < i + rem →
      (net.sdpbs[k]'(by omega)).dout[b] ∉ net.sdpbs[k'].dout.toList) :
    (seedSdpbsAux net st w i rem).getD (net.sdpbs[k]'(by omega)).dout[b] .x =
      (st.sdpbs.getD k (sdpbAllX (net.sdpbs[k]'(by omega)).bitWidth)).bpReg.getD b .x := by
  induction rem generalizing w i with
  | zero => omega
  | succ rem ih =>
    simp only [seedSdpbsAux]
    by_cases heq : i = k
    · subst heq
      rw [seedSdpbsAux_getD_other net st _ (i + 1) rem _ (by omega)
        (fun k' hk' h1 h2 => huniqK k' hk' (by omega) (by omega))]
      have hi : i < net.sdpbs.size := by omega
      have hs : net.sdpbs.getD i default = net.sdpbs[i] := by simp [Array.getD, hi]
      rw [hs]; unfold setWires
      exact setWiresAux_getD_self w net.sdpbs[i].dout _ 0
        (min net.sdpbs[i].dout.size (st.sdpbs.getD i (sdpbAllX net.sdpbs[i].bitWidth)).bpReg.size) b
        (Nat.zero_le _) (by omega) hb houtLt (fun b' hb' h1 _ => huniqB b' hb' h1)
    · have hsz : (setWires w (net.sdpbs.getD i default).dout (st.sdpbs.getD i (sdpbAllX (net.sdpbs.getD i default).bitWidth)).bpReg).size = w.size := by
        unfold setWires; exact setWiresAux_size _ _ _ _ _
      exact ih _ (i + 1) (by omega) (by omega) (by omega) hb hbV (by rw [hsz]; exact houtLt) huniqB (fun k' hk' h1 h2 => huniqK k' hk' h1 (by omega))

private theorem seedSdpx9bsAux_getD_self (net : Netlist) (st : CircuitState) (w : Array Bit4)
    (i rem k b : Nat) (hrem : i + rem ≤ net.sdpx9bs.size) (hk1 : i ≤ k) (hk2 : k < i + rem)
    (hb : b < (net.sdpx9bs[k]'(by omega)).dout.size)
    (hbV : b < (st.sdpx9bs.getD k sdpx9bAllX).bpReg.size)
    (houtLt : (net.sdpx9bs[k]'(by omega)).dout[b] < w.size)
    (huniqB : ∀ b' (hb' : b' < (net.sdpx9bs[k]'(by omega)).dout.size), b < b' →
      (net.sdpx9bs[k]'(by omega)).dout[b'] ≠ (net.sdpx9bs[k]'(by omega)).dout[b])
    (huniqK : ∀ k' (hk' : k' < net.sdpx9bs.size), k < k' → k' < i + rem →
      (net.sdpx9bs[k]'(by omega)).dout[b] ∉ net.sdpx9bs[k'].dout.toList) :
    (seedSdpx9bsAux net st w i rem).getD (net.sdpx9bs[k]'(by omega)).dout[b] .x =
      (st.sdpx9bs.getD k sdpx9bAllX).bpReg.getD b .x := by
  induction rem generalizing w i with
  | zero => omega
  | succ rem ih =>
    simp only [seedSdpx9bsAux]
    by_cases heq : i = k
    · subst heq
      rw [seedSdpx9bsAux_getD_other net st _ (i + 1) rem _ (by omega)
        (fun k' hk' h1 h2 => huniqK k' hk' (by omega) (by omega))]
      have hi : i < net.sdpx9bs.size := by omega
      have hs : net.sdpx9bs.getD i default = net.sdpx9bs[i] := by simp [Array.getD, hi]
      rw [hs]; unfold setWires
      exact setWiresAux_getD_self w net.sdpx9bs[i].dout _ 0
        (min net.sdpx9bs[i].dout.size (st.sdpx9bs.getD i sdpx9bAllX).bpReg.size) b
        (Nat.zero_le _) (by omega) hb houtLt (fun b' hb' h1 _ => huniqB b' hb' h1)
    · have hsz : (setWires w (net.sdpx9bs.getD i default).dout (st.sdpx9bs.getD i sdpx9bAllX).bpReg).size = w.size := by
        unfold setWires; exact setWiresAux_size _ _ _ _ _
      exact ih _ (i + 1) (by omega) (by omega) (by omega) hb (by rw [hsz]; exact houtLt) huniqB (fun k' hk' h1 h2 => huniqK k' hk' h1 (by omega))

private theorem foldl_append_mem {α β : Type} (xs : List α) (f : α → Array β) (a : α) (ha : a ∈ xs)
    {y : β} (hy : y ∈ (f a).toList) :
    y ∈ (xs.foldl (fun acc x => acc ++ f x) #[]).toList := by
  have hfa : ∀ (ls : List α) (init : Array β),
      (ls.foldl (fun acc x => acc ++ f x) init).toList =
      init.toList ++ (ls.foldl (fun acc x => acc ++ f x) #[]).toList := by
    intro ls
    induction ls with
    | nil => intro init; simp
    | cons x rest ih =>
      intro init; simp only [List.foldl_cons]
      rw [ih (init ++ f x), ih (#[] ++ f x)]; simp [List.append_assoc]
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [hfa rest (#[] ++ f x)]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact List.mem_append_left _ (by simpa using hy)
    · exact List.mem_append_right _ (ih hmem)

private theorem foldl_append_nodup_get {α β : Type} (xs : Array α) (f : α → Array β)
    (hnd : (xs.foldl (fun acc x => acc ++ f x) #[]).toList.Nodup) :
    (∀ i (hi : i < xs.size), (f xs[i]).toList.Nodup) ∧
    (∀ i j (hi : i < xs.size) (hj : j < xs.size), i < j →
      ∀ y, y ∈ (f xs[i]).toList → y ∉ (f xs[j]).toList) := by
  have hfa : ∀ (ls : List α) (init : Array β),
      (ls.foldl (fun acc x => acc ++ f x) init).toList =
      init.toList ++ (ls.foldl (fun acc x => acc ++ f x) #[]).toList := by
    intro ls
    induction ls with
    | nil => intro init; simp
    | cons x rest ih =>
      intro init; simp only [List.foldl_cons]
      rw [ih (init ++ f x), ih (#[] ++ f x)]; simp [List.append_assoc]
  have hAux : ∀ (ls : List α), (ls.foldl (fun acc x => acc ++ f x) #[]).toList.Nodup →
      (∀ i (hi : i < ls.length), (f ls[i]).toList.Nodup) ∧
      (∀ i j (hi : i < ls.length) (hj : j < ls.length), i < j →
        ∀ y, y ∈ (f ls[i]).toList → y ∉ (f ls[j]).toList) := by
    intro ls
    induction ls with
    | nil => intro _; exact ⟨fun _ hi => by simp at hi, fun _ _ hi => by simp at hi⟩
    | cons x rest ih =>
      intro h
      simp only [List.foldl_cons] at h
      rw [hfa rest (#[] ++ f x)] at h
      simp only [Array.empty_append] at h
      rcases List.nodup_append.mp h with ⟨hndX, hndRest, hdisj⟩
      rcases ih hndRest with ⟨ih1, ih2⟩
      refine ⟨?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simpa using hndX
        | succ i' => exact ih1 i' (by simpa using hi)
      · intro i j hi hj hij y hy
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.getElem_cons_zero] at hy
            simp only [List.getElem_cons_succ]
            intro hy2
            have hj' : j' < rest.length := by simpa using hj
            have hmem := foldl_append_mem rest f rest[j'] (List.getElem_mem hj') hy2
            exact hdisj y hy y hmem rfl
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            exact ih2 i' j' (by simpa using hi) (by simpa using hj) (by omega) y hy
  rw [← Array.foldl_toList] at hnd
  simpa using hAux xs.toList hnd

/-- **Generic Seed-Wire Readout Theorem**: for ANY netlist passing `checkCombSSA` and
    `checkSeedsDisjoint`, EVERY primary input, DFF Q, pROM DO, SDPB DO, and SDPX9B DO wire
    retains its exact seeded value in `W := evalCombAll net st (seedAll net st (svcInputs rst rx))`. -/
theorem evalCombAll_seedAll_wires_generic (net : Netlist)
    (hssa : checkCombSSA net.numWires net.combCells = true)
    (hdisj : checkSeedsDisjoint net #[0, 1, 2] = true)
    (hnw : 2 < net.numWires)
    (st : CircuitState) (hsh : StateShape net st) (rst rx : Bool) :
    let W := evalCombAll net st (seedAll net st (svcInputs rst rx))
    W.getD 0 .x = .zero ∧
    W.getD 1 .x = Bit4.ofBool rst ∧
    W.getD 2 .x = Bit4.ofBool rx ∧
    (∀ i (hi : i < net.dffs.size), W.getD net.dffs[i].q .x = st.dffs.getD i .x) ∧
    (∀ i (hi : i < net.proms.size) b (hb : b < net.proms[i].dout.size),
      b < net.proms[i].bitWidth →
      W.getD net.proms[i].dout[b] .x = (st.promBps.getD i (Bit4.allX net.proms[i].bitWidth)).getD b .x) ∧
    (∀ i (hi : i < net.sdpbs.size) b (hb : b < net.sdpbs[i].dout.size),
      b < net.sdpbs[i].bitWidth →
      W.getD net.sdpbs[i].dout[b] .x = (st.sdpbs.getD i (sdpbAllX net.sdpbs[i].bitWidth)).bpReg.getD b .x) ∧
    (∀ i (hi : i < net.sdpx9bs.size) b (hb : b < net.sdpx9bs[i].dout.size),
      b < 9 →
      W.getD net.sdpx9bs[i].dout[b] .x = (st.sdpx9bs.getD i sdpx9bAllX).bpReg.getD b .x) := by
  unfold checkSeedsDisjoint at hdisj
  rcases Option.isSome_iff_exists.mp hdisj with ⟨mEnd, hmEnd⟩
  have hL : (allSeededWires net #[0, 1, 2]).toList.foldlM
      (fun seen w => if w < seen.size && !seen.getD w false then some (seen.set! w true) else none)
      (combDrivenMask net.numWires net.combCells) = some mEnd := by
    simpa [Array.foldlM_toList] using hmEnd
  rcases foldlM_markOutputs _ _ _ hL with ⟨_, hnd, hall, _⟩
  have hfa_app : ∀ {α : Type} (xs : List α) (f : α → Array WireId) (init : Array WireId),
      (xs.foldl (fun acc a => acc ++ f a) init).toList =
      init.toList ++ (xs.foldl (fun acc a => acc ++ f a) #[]).toList := by
    intro α xs f
    induction xs with
    | nil => intro init; simp
    | cons x rest ih =>
      intro init; simp only [List.foldl_cons]
      rw [ih (init ++ f x), ih (#[] ++ f x)]; simp [List.append_assoc]
  let L0 := (#[0, 1, 2] : Array WireId).toList
  let L1 := (net.dffs.map DffCell.q).toList
  let L2 := (net.proms.foldl (fun acc p => acc ++ p.dout) #[]).toList
  let L3 := (net.sdpbs.foldl (fun acc s => acc ++ s.dout) #[]).toList
  let L4 := (net.sdpx9bs.foldl (fun acc s => acc ++ s.dout) #[]).toList
  have hndAll : L0 ++ L1 ++ L2 ++ L3 ++ L4 = (allSeededWires net #[0, 1, 2]).toList := by
    unfold allSeededWires
    simp only [L0, L1, L2, L3, L4]
    rw [← Array.foldl_toList, hfa_app, ← Array.foldl_toList, hfa_app, ← Array.foldl_toList, hfa_app]
    simp [List.append_assoc]
  rw [← hndAll] at hnd
  rcases List.nodup_append.mp hnd with ⟨hnd0123, hnd4, hdisj_0123_4⟩
  rcases List.nodup_append.mp hnd0123 with ⟨hnd012, hnd3, hdisj_012_3⟩
  rcases List.nodup_append.mp hnd012 with ⟨hnd01, hnd2, hdisj_01_2⟩
  rcases List.nodup_append.mp hnd01 with ⟨_, hnd1, hdisj_0_1⟩
  have hMaskSz : (combDrivenMask net.numWires net.combCells).size = net.numWires := by
    unfold combDrivenMask; rw [← Array.foldl_toList]
    have haux : ∀ (cs : List CombCell) (m : Array Bool),
        (cs.foldl (fun acc c => (combCellOutputs c).foldl (fun a w => a.set! w true) acc) m).size = m.size := by
      intro cs; induction cs with
      | nil => intro _; rfl
      | cons c rest ih =>
        intro m; simp only [List.foldl_cons]; rw [ih]
        have h2 : ∀ (os : List WireId) (a : Array Bool), (os.foldl (fun a w => a.set! w true) a).size = a.size := by
          intro os; induction os with
          | nil => intro _; rfl
          | cons o os ih2 => intro a; simp only [List.foldl_cons]; rw [ih2]; simp
        exact h2 _ _
    rw [haux]; simp
  have hSsa := evalCombAll_ssa net hssa st (seedAll net st (svcInputs rst rx)) (seedAll_size net st _)
  have hNotComb : ∀ w, w ∈ L0 ++ L1 ++ L2 ++ L3 ++ L4 →
      w < net.numWires ∧ (combDrivenMask net.numWires net.combCells).getD w false = false := by
    intro w hw
    have h1 := hall w (hndAll ▸ hw)
    exact ⟨hMaskSz ▸ h1.1, h1.2⟩
  -- Helper: wires in L0..Lk are disjoint from later lists
  have hNotIn4 : ∀ w, w ∈ L0 ++ L1 ++ L2 ++ L3 → ∀ k (hk : k < net.sdpx9bs.size), w ∉ net.sdpx9bs[k].dout.toList := by
    intro w hw k hk hmem
    have h4 : w ∈ L4 := by
      dsimp only [L4]; rw [← Array.foldl_toList]
      exact foldl_append_mem net.sdpx9bs.toList (·.dout) net.sdpx9bs[k] (Array.mem_toList_iff.mpr (Array.getElem_mem hk)) hmem
    exact hdisj_0123_4 w hw w h4 rfl
  have hNotIn3 : ∀ w, w ∈ L0 ++ L1 ++ L2 → ∀ k (hk : k < net.sdpbs.size), w ∉ net.sdpbs[k].dout.toList := by
    intro w hw k hk hmem
    have h3 : w ∈ L3 := by
      dsimp only [L3]; rw [← Array.foldl_toList]
      exact foldl_append_mem net.sdpbs.toList (·.dout) net.sdpbs[k] (Array.mem_toList_iff.mpr (Array.getElem_mem hk)) hmem
    exact hdisj_012_3 w hw w h3 rfl
  have hNotIn2 : ∀ w, w ∈ L0 ++ L1 → ∀ k (hk : k < net.proms.size), w ∉ net.proms[k].dout.toList := by
    intro w hw k hk hmem
    have h2 : w ∈ L2 := by
      dsimp only [L2]; rw [← Array.foldl_toList]
      exact foldl_append_mem net.proms.toList (·.dout) net.proms[k] (Array.mem_toList_iff.mpr (Array.getElem_mem hk)) hmem
    exact hdisj_01_2 w hw w h2 rfl
  have hNotIn1 : ∀ w, w ∈ L0 → ∀ k (hk : k < net.dffs.size), net.dffs[k].q ≠ w := by
    intro w hw k hk heq
    have h1 : w ∈ L1 := by
      dsimp only [L1]; rw [← heq]
      exact Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨net.dffs[k], Array.getElem_mem hk, rfl⟩)
    exact hdisj_0_1 w hw w h1 rfl
  have hSeedIn : ∀ w ∈ L0, (evalCombAll net st (seedAll net st (svcInputs rst rx))).getD w .x =
      (seedInputs (Bit4.allX net.numWires) (svcInputs rst rx)).getD w .x := by
    intro w hw
    have hwAll : w ∈ L0 ++ L1 ++ L2 ++ L3 ++ L4 := by simp [hw]
    rw [hSsa.2.1 w (hNotComb w hwAll).2]
    unfold seedAll seedDffs
    rw [seedSdpx9bsAux_getD_other net st _ 0 net.sdpx9bs.size w (by omega) (fun k hk _ _ => hNotIn4 w (by simp [hw]) k hk)]
    rw [seedSdpbsAux_getD_other net st _ 0 net.sdpbs.size w (by omega) (fun k hk _ _ => hNotIn3 w (by simp [hw]) k hk)]
    rw [seedPromsAux_getD_other net st _ 0 net.proms.size w (by omega) (fun k hk _ _ => hNotIn2 w (by simp [hw]) k hk)]
    rw [seedDffsAux_getD_other net st _ 0 net.dffs.size w (by omega) (fun k hk _ _ => hNotIn1 w hw k hk)]
  have hnw0 : 0 < net.numWires := by omega
  have hnw1 : 1 < net.numWires := by omega
  have hInStep : seedInputs (Bit4.allX net.numWires) (svcInputs rst rx) =
      (((Bit4.allX net.numWires).set! 0 .zero).set! 1 (Bit4.ofBool rst)).set! 2 (Bit4.ofBool rx) := by
    unfold svcInputs seedInputs; rw [← Array.foldl_toList]
    change ([(0, Bit4.zero), (1, Bit4.ofBool rst), (2, Bit4.ofBool rx)]).foldl
      (fun acc p => if p.1 < acc.size then acc.set! p.1 p.2 else acc) (Bit4.allX net.numWires) = _
    simp only [List.foldl_cons, List.foldl_nil, Bit4.allX, Array.size_replicate,
               hnw0, hnw1, hnw, ↓reduceIte, Array.size_set!]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSeedIn 0 (by simp [L0]), hInStep]
    rw [getD_set!_ne _ 2 0 _ _ (by omega), getD_set!_ne _ 1 0 _ _ (by omega), getD_set!_self]
    simp [Bit4.allX, hnw0]
  · rw [hSeedIn 1 (by simp [L0]), hInStep]
    rw [getD_set!_ne _ 2 1 _ _ (by omega), getD_set!_self]
    simp [Bit4.allX, hnw1]
  · rw [hSeedIn 2 (by simp [L0]), hInStep]
    rw [getD_set!_self]
    simp [Bit4.allX, hnw]
  · -- DFF Q
    intro i hi
    have hw1 : net.dffs[i].q ∈ L1 :=
      Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨net.dffs[i], Array.getElem_mem hi, rfl⟩)
    have hwAll : net.dffs[i].q ∈ L0 ++ L1 ++ L2 ++ L3 ++ L4 := by simp [hw1]
    have hlt := (hNotComb _ hwAll).1
    rw [hSsa.2.1 _ (hNotComb _ hwAll).2]
    unfold seedAll seedDffs
    rw [seedSdpx9bsAux_getD_other net st _ 0 net.sdpx9bs.size _ (by omega) (fun k hk _ _ => hNotIn4 _ (by simp [hw1]) k hk)]
    rw [seedSdpbsAux_getD_other net st _ 0 net.sdpbs.size _ (by omega) (fun k hk _ _ => hNotIn3 _ (by simp [hw1]) k hk)]
    rw [seedPromsAux_getD_other net st _ 0 net.proms.size _ (by omega) (fun k hk _ _ => hNotIn2 _ (by simp [hw1]) k hk)]
    refine seedDffsAux_getD_self net st _ 0 net.dffs.size i (by omega) (by omega) (by omega)
      (by rw [seedInputs_size]; simpa [Bit4.allX] using hlt) ?_
    intro k' hk' hlt' _ heq
    have hlen : L1.length = net.dffs.size := by simp [L1]
    have hne := list_nodup_getElem_ne hnd1 (i := i) (j := k') (by omega) (by omega) hlt'
    apply hne
    simpa [L1] using heq.symm
  · -- pROM DO
    intro i hi b hb hbw
    have hw2 : net.proms[i].dout[b] ∈ L2 := by
      dsimp only [L2]; rw [← Array.foldl_toList]
      exact foldl_append_mem net.proms.toList (·.dout) net.proms[i]
        (Array.mem_toList_iff.mpr (Array.getElem_mem hi)) (Array.mem_toList_iff.mpr (Array.getElem_mem hb))
    have hwAll : net.proms[i].dout[b] ∈ L0 ++ L1 ++ L2 ++ L3 ++ L4 := by simp [hw2]
    have hlt := (hNotComb _ hwAll).1
    rw [hSsa.2.1 _ (hNotComb _ hwAll).2]
    unfold seedAll
    rw [seedSdpx9bsAux_getD_other net st _ 0 net.sdpx9bs.size _ (by omega) (fun k hk _ _ => hNotIn4 _ (by simp [hw2]) k hk)]
    rw [seedSdpbsAux_getD_other net st _ 0 net.sdpbs.size _ (by omega) (fun k hk _ _ => hNotIn3 _ (by simp [hw2]) k hk)]
    rcases foldl_append_nodup_get net.proms (·.dout) hnd2 with ⟨hndB, hdisjK⟩
    have hbV : b < (st.promBps.getD i (Bit4.allX net.proms[i].bitWidth)).size := by
      have hszP := hsh.2.2.2.1
      have hiP : i < st.promBps.size := hszP ▸ hi
      have hbwP := hsh.2.2.2.2.1 i hiP hi
      simp only [Array.getD, hiP, ↓reduceDIte]
      have : (st.promBps.getInternal i hiP).size = net.proms[i].bitWidth := hbwP
      omega
    refine seedPromsAux_getD_self net st _ 0 net.proms.size i b (by omega) (by omega) (by omega) hb hbV
      (by unfold seedDffs; rw [seedDffsAux_size, seedInputs_size]; simpa [Bit4.allX] using hlt) ?_ ?_
    · intro b' hb' hlt' heq
      have hne := list_nodup_getElem_ne (hndB i hi) (i := b) (j := b') (by simpa using hb) (by simpa using hb') hlt'
      exact hne (by simpa using heq.symm)
    · intro k' hk' hlt' _
      exact hdisjK i k' hi hk' hlt' _ (Array.mem_toList_iff.mpr (Array.getElem_mem hb))
  · -- SDPB DO
    intro i hi b hb hbw
    have hw3 : net.sdpbs[i].dout[b] ∈ L3 := by
      dsimp only [L3]; rw [← Array.foldl_toList]
      exact foldl_append_mem net.sdpbs.toList (·.dout) net.sdpbs[i]
        (Array.mem_toList_iff.mpr (Array.getElem_mem hi)) (Array.mem_toList_iff.mpr (Array.getElem_mem hb))
    have hwAll : net.sdpbs[i].dout[b] ∈ L0 ++ L1 ++ L2 ++ L3 ++ L4 := by simp [hw3]
    have hlt := (hNotComb _ hwAll).1
    rw [hSsa.2.1 _ (hNotComb _ hwAll).2]
    unfold seedAll
    rw [seedSdpx9bsAux_getD_other net st _ 0 net.sdpx9bs.size _ (by omega) (fun k hk _ _ => hNotIn4 _ (by simp [hw3]) k hk)]
    rcases foldl_append_nodup_get net.sdpbs (·.dout) hnd3 with ⟨hndB, hdisjK⟩
    have hbV : b < (st.sdpbs.getD i (sdpbAllX net.sdpbs[i].bitWidth)).bpReg.size := by
      have hszS := hsh.2.2.2.2.2.1
      have hiS : i < st.sdpbs.size := hszS ▸ hi
      have hbwS := (hsh.2.2.2.2.2.2.1 i hiS hi).2
      simp only [Array.getD, hiS, ↓reduceDIte]
      have : (st.sdpbs.getInternal i hiS).bpReg.size = net.sdpbs[i].bitWidth := hbwS
      omega
    refine seedSdpbsAux_getD_self net st _ 0 net.sdpbs.size i b (by omega) (by omega) (by omega) hb hbV
      (by unfold seedDffs; rw [seedPromsAux_size, seedDffsAux_size, seedInputs_size]; simpa [Bit4.allX] using hlt) ?_ ?_
    · intro b' hb' hlt' heq
      have hne := list_nodup_getElem_ne (hndB i hi) (i := b) (j := b') (by simpa using hb) (by simpa using hb') hlt'
      exact hne (by simpa using heq.symm)
    · intro k' hk' hlt' _
      exact hdisjK i k' hi hk' hlt' _ (Array.mem_toList_iff.mpr (Array.getElem_mem hb))
  · -- SDPX9B DO
    intro i hi b hb hbw
    have hw4 : net.sdpx9bs[i].dout[b] ∈ L4 := by
      dsimp only [L4]; rw [← Array.foldl_toList]
      exact foldl_append_mem net.sdpx9bs.toList (·.dout) net.sdpx9bs[i]
        (Array.mem_toList_iff.mpr (Array.getElem_mem hi)) (Array.mem_toList_iff.mpr (Array.getElem_mem hb))
    have hwAll : net.sdpx9bs[i].dout[b] ∈ L0 ++ L1 ++ L2 ++ L3 ++ L4 := by simp [hw4]
    have hlt := (hNotComb _ hwAll).1
    rw [hSsa.2.1 _ (hNotComb _ hwAll).2]
    unfold seedAll
    rcases foldl_append_nodup_get net.sdpx9bs (·.dout) hnd4 with ⟨hndB, hdisjK⟩
    have hbV : b < (st.sdpx9bs.getD i sdpx9bAllX).bpReg.size := by
      have hszX := hsh.2.2.2.2.2.2.2.1
      have hiX : i < st.sdpx9bs.size := hszX ▸ hi
      have hbwX := (hsh.2.2.2.2.2.2.2.2.1 i hiX).2
      simp only [Array.getD, hiX, ↓reduceDIte]
      have : (st.sdpx9bs.getInternal i hiX).bpReg.size = 9 := hbwX
      omega
    refine seedSdpx9bsAux_getD_self net st _ 0 net.sdpx9bs.size i b (by omega) (by omega) (by omega) hb hbV
      (by unfold seedDffs; rw [seedSdpbsAux_size, seedPromsAux_size, seedDffsAux_size, seedInputs_size]; simpa [Bit4.allX] using hlt) ?_ ?_
    · intro b' hb' hlt' heq
      have hne := list_nodup_getElem_ne (hndB i hi) (i := b) (j := b') (by simpa using hb) (by simpa using hb') hlt'
      exact hne (by simpa using heq.symm)
    · intro k' hk' hlt' _
      exact hdisjK i k' hi hk' hlt' _ (Array.mem_toList_iff.mpr (Array.getElem_mem hb))

/-- Specialized seed-wire readout for `serviceNetlist` (never unfolds `serviceNetlist`!). -/
theorem service_seed_wires (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool) :
    let W := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))
    W.getD 0 .x = .zero ∧
    W.getD 1 .x = Bit4.ofBool rst ∧
    W.getD 2 .x = Bit4.ofBool rx ∧
    (∀ i (hi : i < serviceNetlist.dffs.size), W.getD serviceNetlist.dffs[i].q .x = st.dffs.getD i .x) ∧
    (∀ i (hi : i < serviceNetlist.proms.size) b (hb : b < serviceNetlist.proms[i].dout.size),
      b < serviceNetlist.proms[i].bitWidth →
      W.getD serviceNetlist.proms[i].dout[b] .x = (st.promBps.getD i (Bit4.allX serviceNetlist.proms[i].bitWidth)).getD b .x) ∧
    (∀ i (hi : i < serviceNetlist.sdpbs.size) b (hb : b < serviceNetlist.sdpbs[i].dout.size),
      b < serviceNetlist.sdpbs[i].bitWidth →
      W.getD serviceNetlist.sdpbs[i].dout[b] .x = (st.sdpbs.getD i (sdpbAllX serviceNetlist.sdpbs[i].bitWidth)).bpReg.getD b .x) ∧
    (∀ i (hi : i < serviceNetlist.sdpx9bs.size) b (hb : b < serviceNetlist.sdpx9bs[i].dout.size),
      b < 9 →
      W.getD serviceNetlist.sdpx9bs[i].dout[b] .x = (st.sdpx9bs.getD i sdpx9bAllX).bpReg.getD b .x) :=
  evalCombAll_seedAll_wires_generic serviceNetlist serviceNetlist_ssa serviceNetlist_seeds_disjoint
    (by decide) st hsh rst rx

/-- Readout of a single DFF's next state on a rising edge (`edgeNeg = false`). -/
theorem stepSeqEdge_dff_getD (net : Netlist) (roms : Array (Array Nat))
    (st : CircuitState) (preW : Array Bit4) (i : Nat) (hi : i < net.dffs.size)
    (hpos : net.dffs[i].negEdge = false) :
    (stepSeqEdge net roms st preW false).dffs.getD i .x =
      let dff := net.dffs[i]
      let q := st.dffs.getD i .x
      let d := preW.getD dff.d .x
      let ce := preW.getD dff.ce .x
      let ctrl := preW.getD dff.ctrl .x
      match dff.kind with
      | .dffre => dffSyncNext false q d ce ctrl
      | .dffse => dffSyncNext true  q d ce ctrl
      | .dffce => dffAsyncRise false q d ce ctrl
      | .dffpe => dffAsyncRise true  q d ce ctrl := by
  unfold stepSeqEdge
  simp only [Bool.false_eq_true, ↓reduceIte, Array.getD, Array.size_ofFn, hi, ↓reduceDIte]
  have hElem : (Array.ofFn (n := net.dffs.size) fun j =>
      let dff := net.dffs[j]!
      let q := st.dffs.getD j.val .x
      let d := preW.getD dff.d .x
      let ce := preW.getD dff.ce .x
      let ctrl := preW.getD dff.ctrl .x
      if dff.negEdge == false then
        match dff.kind with
        | .dffre => dffSyncNext false q d ce ctrl
        | .dffse => dffSyncNext true  q d ce ctrl
        | .dffce => dffAsyncRise false q d ce ctrl
        | .dffpe => dffAsyncRise true  q d ce ctrl
      else
        match dff.kind with
        | .dffce => dffAsyncPhase false q ctrl
        | .dffpe => dffAsyncPhase true  q ctrl
        | _      => q)[i]'(by simp [hi]) =
      (let dff := net.dffs[i]
       let q := st.dffs.getD i .x
       let d := preW.getD dff.d .x
       let ce := preW.getD dff.ce .x
       let ctrl := preW.getD dff.ctrl .x
       match dff.kind with
       | .dffre => dffSyncNext false q d ce ctrl
       | .dffse => dffSyncNext true  q d ce ctrl
       | .dffce => dffAsyncRise false q d ce ctrl
       | .dffpe => dffAsyncRise true  q d ce ctrl) := by
    rw [Array.getElem_ofFn]
    have hdi : net.dffs[(⟨i, hi⟩ : Fin net.dffs.size)]! = net.dffs[i] := getElem!_pos net.dffs i hi
    simp only [hdi, hpos]
    rfl
  exact hElem

/-- Concrete 2-state DFF next-state equations (`Bool` form for `bv_decide`). -/
theorem dffSyncNext_ofBool (isSet q d ce ctrl : Bool) :
    dffSyncNext isSet (Bit4.ofBool q) (Bit4.ofBool d) (Bit4.ofBool ce) (Bit4.ofBool ctrl) =
    Bit4.ofBool (if ctrl then isSet else if ce then d else q) := by
  cases isSet <;> cases q <;> cases d <;> cases ce <;> cases ctrl <;> rfl

theorem dffAsyncRise_ofBool (isPreset q d ce ctrl : Bool) :
    dffAsyncRise isPreset (Bit4.ofBool q) (Bit4.ofBool d) (Bit4.ofBool ce) (Bit4.ofBool ctrl) =
    Bit4.ofBool (if ctrl then isPreset else if ce then d else q) := by
  cases isPreset <;> cases q <;> cases d <;> cases ce <;> cases ctrl <;> rfl

/-- Compact DFF pin specification (omitting `name` and `initVal`, which do not affect simulation). -/
structure DffPinSpec where
  idx : Nat
  kind : DffKind
  q : WireId
  d : WireId
  ce : WireId
  ctrl : WireId
  deriving DecidableEq, Repr, Inhabited

def checkDffSpecs (net : Netlist) (specs : Array DffPinSpec) : Bool :=
  specs.all fun sp =>
    if h : sp.idx < net.dffs.size then
      let c := net.dffs[sp.idx]
      decide (c.kind = sp.kind) && c.q == sp.q && c.d == sp.d && c.ce == sp.ce &&
      c.ctrl == sp.ctrl && !c.negEdge
    else false

theorem checkDffSpecs_sound (net : Netlist) (specs : Array DffPinSpec)
    (hchk : checkDffSpecs net specs = true) (j : Nat) (hj : j < specs.size) :
    let sp := specs[j]
    ∃ (hi : sp.idx < net.dffs.size),
      net.dffs[sp.idx].kind = sp.kind ∧
      net.dffs[sp.idx].q = sp.q ∧
      net.dffs[sp.idx].d = sp.d ∧
      net.dffs[sp.idx].ce = sp.ce ∧
      net.dffs[sp.idx].ctrl = sp.ctrl ∧
      net.dffs[sp.idx].negEdge = false := by
  unfold checkDffSpecs at hchk
  have h := Array.all_eq_true.mp hchk j hj
  dsimp only at h ⊢
  split at h
  · rename_i hi
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨⟨⟨hk, hq⟩, hd⟩, hce⟩, hctrl⟩, hneg⟩
    exact ⟨hi, hk, hq, hd, hce, hctrl, hneg⟩
  · cases h

/-- Directly obtain `W.getD sp.q .x = st.dffs.getD sp.idx .x` from a verified `checkDffSpecs`. -/
theorem dffSpec_q_wire (specs : Array DffPinSpec) (hchk : checkDffSpecs serviceNetlist specs = true)
    (j : Nat) (hj : j < specs.size) (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool) :
    (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD specs[j].q .x =
      st.dffs.getD specs[j].idx .x := by
  rcases checkDffSpecs_sound serviceNetlist specs hchk j hj with ⟨hi, _, hq, _, _, _, _⟩
  have hw := (service_seed_wires st hsh rst rx).2.2.2.1 specs[j].idx hi
  rw [hq] at hw
  exact hw

/-- Directly obtain `(stepSeqEdge ...).dffs.getD sp.idx .x` in terms of `sp.kind/d/ce/ctrl` from `checkDffSpecs`. -/
theorem dffSpec_next (specs : Array DffPinSpec) (hchk : checkDffSpecs serviceNetlist specs = true)
    (j : Nat) (hj : j < specs.size) (roms : Array (Array Nat))
    (st : CircuitState) (preW : Array Bit4) :
    let sp := specs[j]
    (stepSeqEdge serviceNetlist roms st preW false).dffs.getD sp.idx .x =
      let q := st.dffs.getD sp.idx .x
      let d := preW.getD sp.d .x
      let ce := preW.getD sp.ce .x
      let ctrl := preW.getD sp.ctrl .x
      match sp.kind with
      | .dffre => dffSyncNext false q d ce ctrl
      | .dffse => dffSyncNext true  q d ce ctrl
      | .dffce => dffAsyncRise false q d ce ctrl
      | .dffpe => dffAsyncRise true  q d ce ctrl := by
  rcases checkDffSpecs_sound serviceNetlist specs hchk j hj with ⟨hi, hk, _, hd, hce, hctrl, hneg⟩
  have hn := stepSeqEdge_dff_getD serviceNetlist roms st preW specs[j].idx hi hneg
  dsimp only at hn ⊢
  rw [hk, hd, hce, hctrl] at hn
  exact hn

/-- Pack an array of DFF indices as a 2-state `BitVec n` (LSB-first). -/
def dffBitsEq (st : CircuitState) (idxs : Array Nat) {n : Nat} (bv : BitVec n) : Prop :=
  ∀ (k : Nat) (_hk : k < n), st.dffs.getD (idxs.getD k 0) .x = Bit4.ofBool (bv.getLsbD k)

theorem dffBitsEq_get (st : CircuitState) (idxs : Array Nat) {n : Nat} (bv : BitVec n)
    (h : dffBitsEq st idxs bv) (k : Nat) (hk : k < n) :
    st.dffs.getD (idxs.getD k 0) .x = Bit4.ofBool (bv.getLsbD k) := h k hk

theorem dffSpec_q_wire_of_eq (specs : Array DffPinSpec) (hchk : checkDffSpecs serviceNetlist specs = true)
    (j : Nat) (hj : j < specs.size) (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    {v : Bool} (hq : st.dffs.getD specs[j].idx .x = Bit4.ofBool v) :
    (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD specs[j].q .x =
      Bit4.ofBool v :=
  (dffSpec_q_wire specs hchk j hj st hsh rst rx).trans hq

theorem dffSpec_next_ofBool_dffre (specs : Array DffPinSpec) (hchk : checkDffSpecs serviceNetlist specs = true)
    (j : Nat) (hj : j < specs.size) (hk : specs[j].kind = .dffre) (roms : Array (Array Nat))
    (st : CircuitState) (preW : Array Bit4) {vq vd vce vctrl : Bool}
    (hq : st.dffs.getD specs[j].idx .x = Bit4.ofBool vq)
    (hd : preW.getD specs[j].d .x = Bit4.ofBool vd)
    (hce : preW.getD specs[j].ce .x = Bit4.ofBool vce)
    (hctrl : preW.getD specs[j].ctrl .x = Bit4.ofBool vctrl) :
    (stepSeqEdge serviceNetlist roms st preW false).dffs.getD specs[j].idx .x =
      Bit4.ofBool (if vctrl then false else if vce then vd else vq) := by
  have hn := dffSpec_next specs hchk j hj roms st preW
  dsimp only at hn
  rw [hk, hq, hd, hce, hctrl] at hn
  exact hn.trans (dffSyncNext_ofBool false vq vd vce vctrl)

theorem dffSpec_next_ofBool_dffse (specs : Array DffPinSpec) (hchk : checkDffSpecs serviceNetlist specs = true)
    (j : Nat) (hj : j < specs.size) (hk : specs[j].kind = .dffse) (roms : Array (Array Nat))
    (st : CircuitState) (preW : Array Bit4) {vq vd vce vctrl : Bool}
    (hq : st.dffs.getD specs[j].idx .x = Bit4.ofBool vq)
    (hd : preW.getD specs[j].d .x = Bit4.ofBool vd)
    (hce : preW.getD specs[j].ce .x = Bit4.ofBool vce)
    (hctrl : preW.getD specs[j].ctrl .x = Bit4.ofBool vctrl) :
    (stepSeqEdge serviceNetlist roms st preW false).dffs.getD specs[j].idx .x =
      Bit4.ofBool (if vctrl then true else if vce then vd else vq) := by
  have hn := dffSpec_next specs hchk j hj roms st preW
  dsimp only at hn
  rw [hk, hq, hd, hce, hctrl] at hn
  exact hn.trans (dffSyncNext_ofBool true vq vd vce vctrl)

theorem dffSpec_next_ofBool_dffce (specs : Array DffPinSpec) (hchk : checkDffSpecs serviceNetlist specs = true)
    (j : Nat) (hj : j < specs.size) (hk : specs[j].kind = .dffce) (roms : Array (Array Nat))
    (st : CircuitState) (preW : Array Bit4) {vq vd vce vctrl : Bool}
    (hq : st.dffs.getD specs[j].idx .x = Bit4.ofBool vq)
    (hd : preW.getD specs[j].d .x = Bit4.ofBool vd)
    (hce : preW.getD specs[j].ce .x = Bit4.ofBool vce)
    (hctrl : preW.getD specs[j].ctrl .x = Bit4.ofBool vctrl) :
    (stepSeqEdge serviceNetlist roms st preW false).dffs.getD specs[j].idx .x =
      Bit4.ofBool (if vctrl then false else if vce then vd else vq) := by
  have hn := dffSpec_next specs hchk j hj roms st preW
  dsimp only at hn
  rw [hk, hq, hd, hce, hctrl] at hn
  exact hn.trans (dffAsyncRise_ofBool false vq vd vce vctrl)

theorem dffSpec_next_ofBool_dffpe (specs : Array DffPinSpec) (hchk : checkDffSpecs serviceNetlist specs = true)
    (j : Nat) (hj : j < specs.size) (hk : specs[j].kind = .dffpe) (roms : Array (Array Nat))
    (st : CircuitState) (preW : Array Bit4) {vq vd vce vctrl : Bool}
    (hq : st.dffs.getD specs[j].idx .x = Bit4.ofBool vq)
    (hd : preW.getD specs[j].d .x = Bit4.ofBool vd)
    (hce : preW.getD specs[j].ce .x = Bit4.ofBool vce)
    (hctrl : preW.getD specs[j].ctrl .x = Bit4.ofBool vctrl) :
    (stepSeqEdge serviceNetlist roms st preW false).dffs.getD specs[j].idx .x =
      Bit4.ofBool (if vctrl then true else if vce then vd else vq) := by
  have hn := dffSpec_next specs hchk j hj roms st preW
  dsimp only at hn
  rw [hk, hq, hd, hce, hctrl] at hn
  exact hn.trans (dffAsyncRise_ofBool true vq vd vce vctrl)

/-! ## Part 3: Verified Cone Membership + 2-State & 3-State Dual-Rail Gate Lemmas -/

/-- Check that `cells[j] == net.combCells[indices[j]]` for every `j`. -/
def checkConeCells (net : Netlist) (indices : Array Nat) (cells : Array CombCell) : Bool :=
  indices.size == cells.size &&
  (Array.ofFn (n := cells.size) fun j =>
    let idx := indices.getD j.val net.combCells.size
    idx < net.combCells.size && combCellBeq (net.combCells.getD idx (.gnd 0)) cells[j]).all id

theorem checkConeCells_sound (net : Netlist) (indices : Array Nat) (cells : Array CombCell)
    (hssa : checkCombSSA net.numWires net.combCells = true)
    (hchk : checkConeCells net indices cells = true)
    (st : CircuitState) (wires0 : Array Bit4) (hwsz : wires0.size = net.numWires) :
    let W := evalCombAll net st wires0
    ∀ j (hj : j < cells.size), CombCellEq st W cells[j] := by
  have hSsa := (evalCombAll_ssa net hssa st wires0 hwsz).2.2
  unfold checkConeCells at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  dsimp only
  intro j hj
  have hAll := Array.all_eq_true.mp hchk.2 j (by simpa using hj)
  simp only [Array.getElem_ofFn, id_eq, Bool.and_eq_true, decide_eq_true_eq, Fin.getElem_fin] at hAll
  have hget : net.combCells.getD (indices.getD j net.combCells.size) (.gnd 0) =
      net.combCells[indices.getD j net.combCells.size]'(hAll.1) := by
    simp only [Array.getD, hAll.1, ↓reduceDIte]; rfl
  rw [hget] at hAll
  have hEq := combCellBeq_eq hAll.2
  rw [← hEq]
  exact hSsa (indices.getD j net.combCells.size) hAll.1

/-! ### 2-State Pure `Bool` Gate Lemmas (1 Bool per wire — fastest for binary cones) -/

abbrev bLut2 (b0 b1 b2 b3 i0 i1 : Bool) : Bool :=
  if i1 then (if i0 then b3 else b2) else (if i0 then b1 else b0)

abbrev bLut3 (b0 b1 b2 b3 b4 b5 b6 b7 i0 i1 i2 : Bool) : Bool :=
  if i2 then (if i1 then (if i0 then b7 else b6) else (if i0 then b5 else b4))
  else (if i1 then (if i0 then b3 else b2) else (if i0 then b1 else b0))

abbrev bLut4 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 i0 i1 i2 i3 : Bool) : Bool :=
  if i3 then
    (if i2 then (if i1 then (if i0 then b15 else b14) else (if i0 then b13 else b12))
     else (if i1 then (if i0 then b11 else b10) else (if i0 then b9 else b8)))
  else
    (if i2 then (if i1 then (if i0 then b7 else b6) else (if i0 then b5 else b4))
     else (if i1 then (if i0 then b3 else b2) else (if i0 then b1 else b0)))

abbrev bAluSum (mode : Nat) (i0 i1 i3 cin : Bool) : Bool :=
  let s := match mode with
    | 0 => Bool.xor i0 i1
    | 1 => Bool.xor i0 (!i1)
    | 2 => if i3 then Bool.xor i0 i1 else Bool.xor i0 (!i1)
    | _ => Bool.xor i0 (!i1)
  Bool.xor s cin

abbrev bAluCout (mode : Nat) (i0 i1 i3 cin : Bool) : Bool :=
  let s := match mode with
    | 0 => Bool.xor i0 i1
    | 1 => Bool.xor i0 (!i1)
    | 2 => if i3 then Bool.xor i0 i1 else Bool.xor i0 (!i1)
    | _ => Bool.xor i0 (!i1)
  let c := match mode with | 3 => true | _ => i0
  if s then cin else c

private theorem bMux2_ofBool (a b s : Bool) :
    Bit4.mux2 (Bit4.ofBool a) (Bit4.ofBool b) (Bit4.ofBool s) = Bit4.ofBool (if s then b else a) := by
  cases a <;> cases b <;> cases s <;> rfl

theorem bVcc_step {W : Array Bit4} {o : WireId} (h : W.getD o .x = .one) :
    W.getD o .x = Bit4.ofBool true := h

theorem bGnd_step {W : Array Bit4} {o : WireId} (h : W.getD o .x = .zero) :
    W.getD o .x = Bit4.ofBool false := h

theorem bBuf_step {W : Array Bit4} {o i : WireId} {v : Bool}
    (hc : W.getD o .x = W.getD i .x) (hi : W.getD i .x = Bit4.ofBool v) :
    W.getD o .x = Bit4.ofBool v := hc.trans hi

theorem bInv_step {W : Array Bit4} {o i : WireId} {v : Bool}
    (hc : W.getD o .x = (W.getD i .x).not) (hi : W.getD i .x = Bit4.ofBool v) :
    W.getD o .x = Bit4.ofBool (!v) := by rw [hc, hi]; cases v <;> rfl

theorem bMux2_step {W : Array Bit4} {o i0 i1 s : WireId} {v0 v1 vs : Bool}
    (hc : W.getD o .x = Bit4.mux2 (W.getD i0 .x) (W.getD i1 .x) (W.getD s .x))
    (h0 : W.getD i0 .x = Bit4.ofBool v0) (h1 : W.getD i1 .x = Bit4.ofBool v1)
    (hs : W.getD s .x = Bit4.ofBool vs) :
    W.getD o .x = Bit4.ofBool (if vs then v1 else v0) := by
  rw [hc, h0, h1, hs, bMux2_ofBool]

theorem bLut2_step {W : Array Bit4} {init : Nat} {o i0 i1 : WireId} {v0 v1 : Bool}
    (hc : W.getD o .x = Bit4.lut2 init (W.getD i0 .x) (W.getD i1 .x))
    (h0 : W.getD i0 .x = Bit4.ofBool v0) (h1 : W.getD i1 .x = Bit4.ofBool v1) :
    W.getD o .x = Bit4.ofBool (bLut2 (init.testBit 0) (init.testBit 1) (init.testBit 2) (init.testBit 3) v0 v1) := by
  rw [hc, h0, h1]; unfold Bit4.lut2 bLut2; simp only [bMux2_ofBool]

theorem bLut3_step {W : Array Bit4} {init : Nat} {o i0 i1 i2 : WireId} {v0 v1 v2 : Bool}
    (hc : W.getD o .x = Bit4.lut3 init (W.getD i0 .x) (W.getD i1 .x) (W.getD i2 .x))
    (h0 : W.getD i0 .x = Bit4.ofBool v0) (h1 : W.getD i1 .x = Bit4.ofBool v1)
    (h2 : W.getD i2 .x = Bit4.ofBool v2) :
    W.getD o .x = Bit4.ofBool (bLut3
      (init.testBit 0) (init.testBit 1) (init.testBit 2) (init.testBit 3)
      (init.testBit 4) (init.testBit 5) (init.testBit 6) (init.testBit 7) v0 v1 v2) := by
  rw [hc, h0, h1, h2]; unfold Bit4.lut3 bLut3; simp only [bMux2_ofBool]

theorem bLut4_step {W : Array Bit4} {init : Nat} {o i0 i1 i2 i3 : WireId} {v0 v1 v2 v3 : Bool}
    (hc : W.getD o .x = Bit4.lut4 init (W.getD i0 .x) (W.getD i1 .x) (W.getD i2 .x) (W.getD i3 .x))
    (h0 : W.getD i0 .x = Bit4.ofBool v0) (h1 : W.getD i1 .x = Bit4.ofBool v1)
    (h2 : W.getD i2 .x = Bit4.ofBool v2) (h3 : W.getD i3 .x = Bit4.ofBool v3) :
    W.getD o .x = Bit4.ofBool (bLut4
      (init.testBit 0) (init.testBit 1) (init.testBit 2) (init.testBit 3)
      (init.testBit 4) (init.testBit 5) (init.testBit 6) (init.testBit 7)
      (init.testBit 8) (init.testBit 9) (init.testBit 10) (init.testBit 11)
      (init.testBit 12) (init.testBit 13) (init.testBit 14) (init.testBit 15) v0 v1 v2 v3) := by
  rw [hc, h0, h1, h2, h3]; unfold Bit4.lut4 bLut4; simp only [bMux2_ofBool]

theorem bAlu_step {W : Array Bit4} {mode : Nat} (hm : mode < 4)
    {s co i0 i1 i3 cin : WireId} {v0 v1 v3 vcin : Bool}
    (hc : W.getD s .x = (evalAlu mode (W.getD i0 .x) (W.getD i1 .x) (W.getD i3 .x) (W.getD cin .x)).1 ∧
          W.getD co .x = (evalAlu mode (W.getD i0 .x) (W.getD i1 .x) (W.getD i3 .x) (W.getD cin .x)).2)
    (h0 : W.getD i0 .x = Bit4.ofBool v0) (h1 : W.getD i1 .x = Bit4.ofBool v1)
    (h3 : W.getD i3 .x = Bit4.ofBool v3) (hci : W.getD cin .x = Bit4.ofBool vcin) :
    W.getD s .x = Bit4.ofBool (bAluSum mode v0 v1 v3 vcin) ∧
    W.getD co .x = Bit4.ofBool (bAluCout mode v0 v1 v3 vcin) := by
  rw [hc.1, hc.2, h0, h1, h3, hci]
  have : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    (cases v0 <;> cases v1 <;> cases v3 <;> cases vcin <;> exact ⟨rfl, rfl⟩)

/-! ### 3-State Dual-Rail `(val, known)` Gate Lemmas (Exact 3-State X-Propagation for `bv_decide`!) -/

/-- Dual-rail 3-state decoding: `(v, true) ↦ Bit4.ofBool v`, `(_, false) ↦ .x`. -/
@[inline] def ofDual (v k : Bool) : Bit4 := if k then Bit4.ofBool v else .x

theorem ofDual_of_eq {b : Bit4} {v : Bool} (h : b = Bit4.ofBool v) : ofDual v true ≤ b := by
  rw [h]; exact Bit4.le_refl _

theorem ofDual_x (v : Bool) (b : Bit4) : ofDual v false ≤ b := Bit4.x_le b

theorem eq_of_ofDual_le {v : Bool} {b : Bit4} (h : ofDual v true ≤ b) : b = Bit4.ofBool v := by
  cases v
  · exact Bit4.eq_of_zero_le h
  · exact Bit4.eq_of_one_le h

theorem dffSpec_q_wire_of_dual (specs : Array DffPinSpec) (hchk : checkDffSpecs serviceNetlist specs = true)
    (j : Nat) (hj : j < specs.size) (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    {v k : Bool} (hq : ofDual v k ≤ st.dffs.getD specs[j].idx .x) :
    ofDual v k ≤ (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD specs[j].q .x :=
  (dffSpec_q_wire specs hchk j hj st hsh rst rx).symm ▸ hq

abbrev dMux2V (v0 _k0 v1 _k1 vs ks : Bool) : Bool :=
  if ks then (if vs then v1 else v0) else v0

abbrev dMux2K (v0 k0 v1 k1 vs ks : Bool) : Bool :=
  if ks then (if vs then k1 else k0) else (k0 && k1 && (v0 == v1))

theorem dMux2_ofDual (v0 k0 v1 k1 vs ks : Bool) :
    ofDual (dMux2V v0 k0 v1 k1 vs ks) (dMux2K v0 k0 v1 k1 vs ks) =
    Bit4.mux2 (ofDual v0 k0) (ofDual v1 k1) (ofDual vs ks) := by
  cases v0 <;> cases k0 <;> cases v1 <;> cases k1 <;> cases vs <;> cases ks <;> rfl

theorem dMux2_le {a b s : Bit4} {v0 k0 v1 k1 vs ks : Bool}
    (ha : ofDual v0 k0 ≤ a) (hb : ofDual v1 k1 ≤ b) (hs : ofDual vs ks ≤ s) :
    ofDual (dMux2V v0 k0 v1 k1 vs ks) (dMux2K v0 k0 v1 k1 vs ks) ≤ Bit4.mux2 a b s := by
  rw [dMux2_ofDual]; exact Bit4.mux2_mono ha hb hs

theorem dNot_le {a : Bit4} {v k : Bool} (ha : ofDual v k ≤ a) :
    ofDual (!v) k ≤ a.not := by
  have h1 : ofDual (!v) k = (ofDual v k).not := by cases v <;> cases k <;> rfl
  rw [h1]; exact Bit4.not_mono ha

theorem dXor_le {a b : Bit4} {va ka vb kb : Bool}
    (ha : ofDual va ka ≤ a) (hb : ofDual vb kb ≤ b) :
    ofDual (Bool.xor va vb) (ka && kb) ≤ Bit4.xor a b := by
  have h1 : ofDual (Bool.xor va vb) (ka && kb) = Bit4.xor (ofDual va ka) (ofDual vb kb) := by
    cases va <;> cases ka <;> cases vb <;> cases kb <;> rfl
  rw [h1]; exact Bit4.xor_mono ha hb

theorem dIte4_le {s t e : Bit4} {vs ks vt kt ve ke : Bool}
    (hs : ofDual vs ks ≤ s) (ht : ofDual vt kt ≤ t) (he : ofDual ve ke ≤ e) :
    ofDual (if vs then vt else ve) (ks && (if vs then kt else ke)) ≤ Bit4.ite4 s t e := by
  have h1 : ofDual (if vs then vt else ve) (ks && (if vs then kt else ke)) ≤
      Bit4.ite4 (ofDual vs ks) (ofDual vt kt) (ofDual ve ke) := by
    cases vs <;> cases ks <;> cases vt <;> cases kt <;> cases ve <;> cases ke <;> decide
  exact Bit4.le_trans h1 (Bit4.ite4_mono hs ht he)

abbrev dLut2 (b0 b1 b2 b3 v0 k0 v1 k1 : Bool) : Bool × Bool :=
  let m0v := dMux2V b0 true b1 true v0 k0
  let m0k := dMux2K b0 true b1 true v0 k0
  let m1v := dMux2V b2 true b3 true v0 k0
  let m1k := dMux2K b2 true b3 true v0 k0
  (dMux2V m0v m0k m1v m1k v1 k1, dMux2K m0v m0k m1v m1k v1 k1)

theorem dLut2_le (init : Nat) {a0 a1 : Bit4} {v0 k0 v1 k1 : Bool}
    (h0 : ofDual v0 k0 ≤ a0) (h1 : ofDual v1 k1 ≤ a1) :
    let r := dLut2 (init.testBit 0) (init.testBit 1) (init.testBit 2) (init.testBit 3) v0 k0 v1 k1
    ofDual r.1 r.2 ≤ Bit4.lut2 init a0 a1 := by
  unfold dLut2 Bit4.lut2
  exact dMux2_le (dMux2_le (Bit4.le_refl _) (Bit4.le_refl _) h0)
                 (dMux2_le (Bit4.le_refl _) (Bit4.le_refl _) h0) h1

abbrev dLut3 (b0 b1 b2 b3 b4 b5 b6 b7 v0 k0 v1 k1 v2 k2 : Bool) : Bool × Bool :=
  let p0 := dLut2 b0 b1 b2 b3 v0 k0 v1 k1
  let p1 := dLut2 b4 b5 b6 b7 v0 k0 v1 k1
  (dMux2V p0.1 p0.2 p1.1 p1.2 v2 k2, dMux2K p0.1 p0.2 p1.1 p1.2 v2 k2)

theorem dLut3_le (init : Nat) {a0 a1 a2 : Bit4} {v0 k0 v1 k1 v2 k2 : Bool}
    (h0 : ofDual v0 k0 ≤ a0) (h1 : ofDual v1 k1 ≤ a1) (h2 : ofDual v2 k2 ≤ a2) :
    let r := dLut3 (init.testBit 0) (init.testBit 1) (init.testBit 2) (init.testBit 3)
                   (init.testBit 4) (init.testBit 5) (init.testBit 6) (init.testBit 7)
                   v0 k0 v1 k1 v2 k2
    ofDual r.1 r.2 ≤ Bit4.lut3 init a0 a1 a2 := by
  unfold dLut3 dLut2 Bit4.lut3
  exact dMux2_le
    (dMux2_le (dMux2_le (Bit4.le_refl _) (Bit4.le_refl _) h0)
              (dMux2_le (Bit4.le_refl _) (Bit4.le_refl _) h0) h1)
    (dMux2_le (dMux2_le (Bit4.le_refl _) (Bit4.le_refl _) h0)
              (dMux2_le (Bit4.le_refl _) (Bit4.le_refl _) h0) h1) h2

abbrev dLut4 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    v0 k0 v1 k1 v2 k2 v3 k3 : Bool) : Bool × Bool :=
  let t0 := dLut3 b0 b1 b2 b3 b4 b5 b6 b7 v0 k0 v1 k1 v2 k2
  let t1 := dLut3 b8 b9 b10 b11 b12 b13 b14 b15 v0 k0 v1 k1 v2 k2
  (dMux2V t0.1 t0.2 t1.1 t1.2 v3 k3, dMux2K t0.1 t0.2 t1.1 t1.2 v3 k3)

theorem dLut4_le (init : Nat) {a0 a1 a2 a3 : Bit4} {v0 k0 v1 k1 v2 k2 v3 k3 : Bool}
    (h0 : ofDual v0 k0 ≤ a0) (h1 : ofDual v1 k1 ≤ a1)
    (h2 : ofDual v2 k2 ≤ a2) (h3 : ofDual v3 k3 ≤ a3) :
    let r := dLut4
      (init.testBit 0) (init.testBit 1) (init.testBit 2) (init.testBit 3)
      (init.testBit 4) (init.testBit 5) (init.testBit 6) (init.testBit 7)
      (init.testBit 8) (init.testBit 9) (init.testBit 10) (init.testBit 11)
      (init.testBit 12) (init.testBit 13) (init.testBit 14) (init.testBit 15)
      v0 k0 v1 k1 v2 k2 v3 k3
    ofDual r.1 r.2 ≤ Bit4.lut4 init a0 a1 a2 a3 := by
  unfold dLut4 dLut3 dLut2 Bit4.lut4
  exact dMux2_le
    (dMux2_le
      (dMux2_le (dMux2_le (Bit4.le_refl _) (Bit4.le_refl _) h0)
                (dMux2_le (Bit4.le_refl _) (Bit4.le_refl _) h0) h1)
      (dMux2_le (dMux2_le (Bit4.le_refl _) (Bit4.le_refl _) h0)
                (dMux2_le (Bit4.le_refl _) (Bit4.le_refl _) h0) h1) h2)
    (dMux2_le
      (dMux2_le (dMux2_le (Bit4.le_refl _) (Bit4.le_refl _) h0)
                (dMux2_le (Bit4.le_refl _) (Bit4.le_refl _) h0) h1)
      (dMux2_le (dMux2_le (Bit4.le_refl _) (Bit4.le_refl _) h0)
                (dMux2_le (Bit4.le_refl _) (Bit4.le_refl _) h0) h1) h2) h3

abbrev dAlu (mode : Nat) (v0 k0 v1 k1 v3 k3 vc kc : Bool) : Bool × Bool × Bool × Bool :=
  let (sv, sk, cv, ck) :=
    match mode with
    | 0 => (Bool.xor v0 v1, k0 && k1, v0, k0)
    | 1 => (Bool.xor v0 (!v1), k0 && k1, v0, k0)
    | 2 =>
      let xv := if v3 then Bool.xor v0 v1 else Bool.xor v0 (!v1)
      let xk := k3 && (k0 && k1)
      (xv, xk, v0, k0)
    | _ => (Bool.xor v0 (!v1), k0 && k1, true, true)
  let sumV := Bool.xor sv vc
  let sumK := sk && kc
  let coutV := if sv then vc else cv
  let coutK := sk && (if sv then kc else ck)
  (sumV, sumK, coutV, coutK)

theorem dAlu_le (mode : Nat) (hm : mode < 4)
    {a0 a1 a3 ac : Bit4} {v0 k0 v1 k1 v3 k3 vc kc : Bool}
    (h0 : ofDual v0 k0 ≤ a0) (h1 : ofDual v1 k1 ≤ a1)
    (h3 : ofDual v3 k3 ≤ a3) (hc : ofDual vc kc ≤ ac) :
    let r := dAlu mode v0 k0 v1 k1 v3 k3 vc kc
    ofDual r.1 r.2.1 ≤ (evalAlu mode a0 a1 a3 ac).1 ∧
    ofDual r.2.2.1 r.2.2.2 ≤ (evalAlu mode a0 a1 a3 ac).2 := by
  have : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · unfold dAlu evalAlu
    have hs := dXor_le h0 h1
    exact ⟨dXor_le hs hc, dIte4_le hs hc h0⟩
  · unfold dAlu evalAlu
    have hs := dXor_le h0 (dNot_le h1)
    exact ⟨dXor_le hs hc, dIte4_le hs hc h0⟩
  · unfold dAlu evalAlu
    have hs : ofDual (if v3 then Bool.xor v0 v1 else Bool.xor v0 (!v1)) (k3 && (k0 && k1)) ≤
        Bit4.ite4 a3 (Bit4.xor a0 a1) (Bit4.xor a0 a1.not) := by
      have hite := dIte4_le h3 (dXor_le h0 h1) (dXor_le h0 (dNot_le h1))
      simpa [ite_self] using hite
    exact ⟨dXor_le hs hc, dIte4_le hs hc h0⟩
  · unfold dAlu evalAlu
    have hs := dXor_le h0 (dNot_le h1)
    exact ⟨dXor_le hs hc, dIte4_le hs hc (ofDual_of_eq (v := true) rfl)⟩

/-! ### Dual-Rail `CombCellEq` Step Lemmas (Full 3-State + Known-Fast-Path) -/

theorem dVcc_step {W : Array Bit4} {o : WireId} (hc : W.getD o .x = .one) :
    ofDual true true ≤ W.getD o .x := ofDual_of_eq hc

theorem dGnd_step {W : Array Bit4} {o : WireId} (hc : W.getD o .x = .zero) :
    ofDual false true ≤ W.getD o .x := ofDual_of_eq hc

theorem dBuf_step {W : Array Bit4} {o i : WireId} {v k : Bool}
    (hc : W.getD o .x = W.getD i .x) (hi : ofDual v k ≤ W.getD i .x) :
    ofDual v k ≤ W.getD o .x := hc.symm ▸ hi

theorem dInv_step {W : Array Bit4} {o i : WireId} {v k : Bool}
    (hc : W.getD o .x = (W.getD i .x).not) (hi : ofDual v k ≤ W.getD i .x) :
    ofDual (!v) k ≤ W.getD o .x := hc.symm ▸ dNot_le hi

theorem dMux2_step {W : Array Bit4} {o i0 i1 s : WireId} {v0 k0 v1 k1 vs ks : Bool}
    (hc : W.getD o .x = Bit4.mux2 (W.getD i0 .x) (W.getD i1 .x) (W.getD s .x))
    (h0 : ofDual v0 k0 ≤ W.getD i0 .x) (h1 : ofDual v1 k1 ≤ W.getD i1 .x)
    (hs : ofDual vs ks ≤ W.getD s .x) :
    ofDual (dMux2V v0 k0 v1 k1 vs ks) (dMux2K v0 k0 v1 k1 vs ks) ≤ W.getD o .x :=
  hc.symm ▸ dMux2_le h0 h1 hs

theorem dMux2_step_known {W : Array Bit4} {o i0 i1 s : WireId} {v0 v1 vs : Bool}
    (hc : W.getD o .x = Bit4.mux2 (W.getD i0 .x) (W.getD i1 .x) (W.getD s .x))
    (h0 : ofDual v0 true ≤ W.getD i0 .x) (h1 : ofDual v1 true ≤ W.getD i1 .x)
    (hs : ofDual vs true ≤ W.getD s .x) :
    ofDual (if vs then v1 else v0) true ≤ W.getD o .x :=
  ofDual_of_eq (bMux2_step hc (eq_of_ofDual_le h0) (eq_of_ofDual_le h1) (eq_of_ofDual_le hs))

theorem dLut2_step {W : Array Bit4} {init : Nat} {o i0 i1 : WireId} {v0 k0 v1 k1 : Bool}
    (hc : W.getD o .x = Bit4.lut2 init (W.getD i0 .x) (W.getD i1 .x))
    (h0 : ofDual v0 k0 ≤ W.getD i0 .x) (h1 : ofDual v1 k1 ≤ W.getD i1 .x) :
    let r := dLut2 (init.testBit 0) (init.testBit 1) (init.testBit 2) (init.testBit 3) v0 k0 v1 k1
    ofDual r.1 r.2 ≤ W.getD o .x :=
  hc.symm ▸ dLut2_le init h0 h1

theorem dLut2_step_known {W : Array Bit4} {init : Nat} {o i0 i1 : WireId} {v0 v1 : Bool}
    (hc : W.getD o .x = Bit4.lut2 init (W.getD i0 .x) (W.getD i1 .x))
    (h0 : ofDual v0 true ≤ W.getD i0 .x) (h1 : ofDual v1 true ≤ W.getD i1 .x) :
    ofDual (bLut2 (init.testBit 0) (init.testBit 1) (init.testBit 2) (init.testBit 3) v0 v1) true ≤ W.getD o .x :=
  ofDual_of_eq (bLut2_step hc (eq_of_ofDual_le h0) (eq_of_ofDual_le h1))

theorem dLut3_step {W : Array Bit4} {init : Nat} {o i0 i1 i2 : WireId} {v0 k0 v1 k1 v2 k2 : Bool}
    (hc : W.getD o .x = Bit4.lut3 init (W.getD i0 .x) (W.getD i1 .x) (W.getD i2 .x))
    (h0 : ofDual v0 k0 ≤ W.getD i0 .x) (h1 : ofDual v1 k1 ≤ W.getD i1 .x)
    (h2 : ofDual v2 k2 ≤ W.getD i2 .x) :
    let r := dLut3 (init.testBit 0) (init.testBit 1) (init.testBit 2) (init.testBit 3)
                   (init.testBit 4) (init.testBit 5) (init.testBit 6) (init.testBit 7)
                   v0 k0 v1 k1 v2 k2
    ofDual r.1 r.2 ≤ W.getD o .x :=
  hc.symm ▸ dLut3_le init h0 h1 h2

theorem dLut3_step_known {W : Array Bit4} {init : Nat} {o i0 i1 i2 : WireId} {v0 v1 v2 : Bool}
    (hc : W.getD o .x = Bit4.lut3 init (W.getD i0 .x) (W.getD i1 .x) (W.getD i2 .x))
    (h0 : ofDual v0 true ≤ W.getD i0 .x) (h1 : ofDual v1 true ≤ W.getD i1 .x)
    (h2 : ofDual v2 true ≤ W.getD i2 .x) :
    ofDual (bLut3 (init.testBit 0) (init.testBit 1) (init.testBit 2) (init.testBit 3)
                  (init.testBit 4) (init.testBit 5) (init.testBit 6) (init.testBit 7)
                  v0 v1 v2) true ≤ W.getD o .x :=
  ofDual_of_eq (bLut3_step hc (eq_of_ofDual_le h0) (eq_of_ofDual_le h1) (eq_of_ofDual_le h2))

theorem dLut4_step {W : Array Bit4} {init : Nat} {o i0 i1 i2 i3 : WireId}
    {v0 k0 v1 k1 v2 k2 v3 k3 : Bool}
    (hc : W.getD o .x = Bit4.lut4 init (W.getD i0 .x) (W.getD i1 .x) (W.getD i2 .x) (W.getD i3 .x))
    (h0 : ofDual v0 k0 ≤ W.getD i0 .x) (h1 : ofDual v1 k1 ≤ W.getD i1 .x)
    (h2 : ofDual v2 k2 ≤ W.getD i2 .x) (h3 : ofDual v3 k3 ≤ W.getD i3 .x) :
    let r := dLut4
      (init.testBit 0) (init.testBit 1) (init.testBit 2) (init.testBit 3)
      (init.testBit 4) (init.testBit 5) (init.testBit 6) (init.testBit 7)
      (init.testBit 8) (init.testBit 9) (init.testBit 10) (init.testBit 11)
      (init.testBit 12) (init.testBit 13) (init.testBit 14) (init.testBit 15)
      v0 k0 v1 k1 v2 k2 v3 k3
    ofDual r.1 r.2 ≤ W.getD o .x :=
  hc.symm ▸ dLut4_le init h0 h1 h2 h3

theorem dLut4_step_known {W : Array Bit4} {init : Nat} {o i0 i1 i2 i3 : WireId}
    {v0 v1 v2 v3 : Bool}
    (hc : W.getD o .x = Bit4.lut4 init (W.getD i0 .x) (W.getD i1 .x) (W.getD i2 .x) (W.getD i3 .x))
    (h0 : ofDual v0 true ≤ W.getD i0 .x) (h1 : ofDual v1 true ≤ W.getD i1 .x)
    (h2 : ofDual v2 true ≤ W.getD i2 .x) (h3 : ofDual v3 true ≤ W.getD i3 .x) :
    ofDual (bLut4
      (init.testBit 0) (init.testBit 1) (init.testBit 2) (init.testBit 3)
      (init.testBit 4) (init.testBit 5) (init.testBit 6) (init.testBit 7)
      (init.testBit 8) (init.testBit 9) (init.testBit 10) (init.testBit 11)
      (init.testBit 12) (init.testBit 13) (init.testBit 14) (init.testBit 15)
      v0 v1 v2 v3) true ≤ W.getD o .x :=
  ofDual_of_eq (bLut4_step hc (eq_of_ofDual_le h0) (eq_of_ofDual_le h1) (eq_of_ofDual_le h2) (eq_of_ofDual_le h3))

theorem dAlu_step {W : Array Bit4} {mode : Nat} (hm : mode < 4)
    {s co i0 i1 i3 cin : WireId} {v0 k0 v1 k1 v3 k3 vc kc : Bool}
    (hc : W.getD s .x = (evalAlu mode (W.getD i0 .x) (W.getD i1 .x) (W.getD i3 .x) (W.getD cin .x)).1 ∧
          W.getD co .x = (evalAlu mode (W.getD i0 .x) (W.getD i1 .x) (W.getD i3 .x) (W.getD cin .x)).2)
    (h0 : ofDual v0 k0 ≤ W.getD i0 .x) (h1 : ofDual v1 k1 ≤ W.getD i1 .x)
    (h3 : ofDual v3 k3 ≤ W.getD i3 .x) (hci : ofDual vc kc ≤ W.getD cin .x) :
    let r := dAlu mode v0 k0 v1 k1 v3 k3 vc kc
    ofDual r.1 r.2.1 ≤ W.getD s .x ∧ ofDual r.2.2.1 r.2.2.2 ≤ W.getD co .x := by
  have h := dAlu_le mode hm h0 h1 h3 hci
  exact ⟨hc.1.symm ▸ h.1, hc.2.symm ▸ h.2⟩

theorem dAlu_step_known {W : Array Bit4} {mode : Nat} (hm : mode < 4)
    {s co i0 i1 i3 cin : WireId} {v0 v1 v3 vc : Bool}
    (hc : W.getD s .x = (evalAlu mode (W.getD i0 .x) (W.getD i1 .x) (W.getD i3 .x) (W.getD cin .x)).1 ∧
          W.getD co .x = (evalAlu mode (W.getD i0 .x) (W.getD i1 .x) (W.getD i3 .x) (W.getD cin .x)).2)
    (h0 : ofDual v0 true ≤ W.getD i0 .x) (h1 : ofDual v1 true ≤ W.getD i1 .x)
    (h3 : ofDual v3 true ≤ W.getD i3 .x) (hci : ofDual vc true ≤ W.getD cin .x) :
    ofDual (bAluSum mode v0 v1 v3 vc) true ≤ W.getD s .x ∧
    ofDual (bAluCout mode v0 v1 v3 vc) true ≤ W.getD co .x := by
  have h := bAlu_step hm hc (eq_of_ofDual_le h0) (eq_of_ofDual_le h1) (eq_of_ofDual_le h3) (eq_of_ofDual_le hci)
  exact ⟨ofDual_of_eq h.1, ofDual_of_eq h.2⟩

/-! ### Wire-Vector Packing, 3-State DFF Step & Reset Helpers -/

/-- Pack an array of wire IDs as a 2-state `BitVec n` (LSB-first). -/
def wireBitsEq (W : Array Bit4) (wids : Array Nat) {n : Nat} (bv : BitVec n) : Prop :=
  ∀ (k : Nat) (_hk : k < n), W.getD (wids.getD k 0) .x = Bit4.ofBool (bv.getLsbD k)

theorem wireBitsEq_get (W : Array Bit4) (wids : Array Nat) {n : Nat} (bv : BitVec n)
    (h : wireBitsEq W wids bv) (k : Nat) (hk : k < n) (wid : Nat) (hwid : wids.getD k 0 = wid) :
    W.getD wid .x = Bit4.ofBool (bv.getLsbD k) := by
  rw [← hwid]; exact h k hk

/-- Pack an array of wire IDs as a 3-state dual-rail `BitVec n` with shared known flag `known`. -/
def wireBitsDual (W : Array Bit4) (wids : Array Nat) {n : Nat} (bv : BitVec n) (known : Bool) : Prop :=
  ∀ (k : Nat) (_hk : k < n), ofDual (bv.getLsbD k) known ≤ W.getD (wids.getD k 0) .x

theorem wireBitsDual_get (W : Array Bit4) (wids : Array Nat) {n : Nat} (bv : BitVec n) (known : Bool)
    (h : wireBitsDual W wids bv known) (k : Nat) (hk : k < n) (wid : Nat) (hwid : wids.getD k 0 = wid) :
    ofDual (bv.getLsbD k) known ≤ W.getD wid .x := by
  rw [← hwid]; exact h k hk

theorem wireBitsDual_of_eq {W : Array Bit4} {wids : Array Nat} {n : Nat} {bv : BitVec n}
    (h : wireBitsEq W wids bv) : wireBitsDual W wids bv true := fun k hk => ofDual_of_eq (h k hk)

theorem wireBitsDual_false (W : Array Bit4) (wids : Array Nat) {n : Nat} (bv : BitVec n) :
    wireBitsDual W wids bv false := fun _ _ => ofDual_x _ _

/-- Pack an array of DFF indices as a 3-state dual-rail `BitVec n` with shared known flag `known`. -/
def dffBitsDual (st : CircuitState) (idxs : Array Nat) {n : Nat} (bv : BitVec n) (known : Bool) : Prop :=
  ∀ (k : Nat) (_hk : k < n), ofDual (bv.getLsbD k) known ≤ st.dffs.getD (idxs.getD k 0) .x

theorem dffBitsDual_get (st : CircuitState) (idxs : Array Nat) {n : Nat} (bv : BitVec n) (known : Bool)
    (h : dffBitsDual st idxs bv known) (k : Nat) (hk : k < n) :
    ofDual (bv.getLsbD k) known ≤ st.dffs.getD (idxs.getD k 0) .x := h k hk

theorem dffBitsDual_of_eq {st : CircuitState} {idxs : Array Nat} {n : Nat} {bv : BitVec n}
    (h : dffBitsEq st idxs bv) : dffBitsDual st idxs bv true := fun k hk => ofDual_of_eq (h k hk)

theorem dffBitsDual_false (st : CircuitState) (idxs : Array Nat) {n : Nat} (bv : BitVec n) :
    dffBitsDual st idxs bv false := fun _ _ => ofDual_x _ _

theorem dffBitsEq_of_dual_true {st : CircuitState} {idxs : Array Nat} {n : Nat} {bv : BitVec n}
    (h : dffBitsDual st idxs bv true) : dffBitsEq st idxs bv := fun k hk => eq_of_ofDual_le (h k hk)

def dffBitsDualCheck (st : CircuitState) (idxs : Array Nat) {n : Nat} (bv : BitVec n) (known : Bool) : Nat → Prop
  | 0 => True
  | k + 1 => ofDual (bv.getLsbD k) known ≤ st.dffs.getD (idxs.getD k 0) .x ∧ dffBitsDualCheck st idxs bv known k

theorem dffBitsDual_of_check (st : CircuitState) (idxs : Array Nat) {n : Nat} (bv : BitVec n) (known : Bool)
    (h : dffBitsDualCheck st idxs bv known n) : dffBitsDual st idxs bv known := by
  intro k hk
  suffices ∀ m, k < m → dffBitsDualCheck st idxs bv known m →
      ofDual (bv.getLsbD k) known ≤ st.dffs.getD (idxs.getD k 0) .x from this n hk h
  intro m
  induction m with
  | zero => intro hlt; omega
  | succ m ih =>
    intro hlt hm
    by_cases hkm : k = m
    · subst hkm; exact hm.1
    · exact ih (by omega) hm.2

theorem dual_of_eq_bool {a : Bit4} {v target tk : Bool}
    (h : a = Bit4.ofBool v) (hb : ((!tk) || (v == target)) = true) :
    ofDual target tk ≤ a := by
  cases tk
  · exact ofDual_x _ _
  · simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hb; subst hb; exact ofDual_of_eq h

theorem dual_of_dual_bool {a : Bit4} {v k target tk : Bool}
    (h : ofDual v k ≤ a) (hb : ((!tk) || (k && (v == target))) = true) :
    ofDual target tk ≤ a := by
  cases tk
  · exact ofDual_x _ _
  · simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hb
    rcases hb with ⟨hk, hv⟩; subst hk; subst hv; exact h

/-- Linear-size recursive conjunction checker for `dffBitsEq` / `wireBitsEq`. -/
def dffBitsCheck (st : CircuitState) (idxs : Array Nat) {n : Nat} (bv : BitVec n) : Nat → Prop
  | 0 => True
  | k + 1 => st.dffs.getD (idxs.getD k 0) .x = Bit4.ofBool (bv.getLsbD k) ∧ dffBitsCheck st idxs bv k

theorem dffBitsEq_of_check (st : CircuitState) (idxs : Array Nat) {n : Nat} (bv : BitVec n)
    (h : dffBitsCheck st idxs bv n) : dffBitsEq st idxs bv := by
  intro k hk
  suffices ∀ m, k < m → dffBitsCheck st idxs bv m →
      st.dffs.getD (idxs.getD k 0) .x = Bit4.ofBool (bv.getLsbD k) from this n hk h
  intro m
  induction m with
  | zero => intro hlt; omega
  | succ m ih =>
    intro hlt hm
    by_cases hkm : k = m
    · subst hkm; exact hm.1
    · exact ih (by omega) hm.2

def wireBitsCheck (W : Array Bit4) (wids : Array Nat) {n : Nat} (bv : BitVec n) : Nat → Prop
  | 0 => True
  | k + 1 => W.getD (wids.getD k 0) .x = Bit4.ofBool (bv.getLsbD k) ∧ wireBitsCheck W wids bv k

theorem wireBitsEq_of_check (W : Array Bit4) (wids : Array Nat) {n : Nat} (bv : BitVec n)
    (h : wireBitsCheck W wids bv n) : wireBitsEq W wids bv := by
  intro k hk
  suffices ∀ m, k < m → wireBitsCheck W wids bv m →
      W.getD (wids.getD k 0) .x = Bit4.ofBool (bv.getLsbD k) from this n hk h
  intro m
  induction m with
  | zero => intro hlt; omega
  | succ m ih =>
    intro hlt hm
    by_cases hkm : k = m
    · subst hkm; exact hm.1
    · exact ih (by omega) hm.2

theorem eq_ofBool_of_eq {a : Bit4} {v target : Bool}
    (h : a = Bit4.ofBool v) (hv : v = target) : a = Bit4.ofBool target :=
  hv ▸ h

theorem eq_ofBool_of_dual {a : Bit4} {v k target : Bool}
    (h : ofDual v k ≤ a) (hk : k = true) (hv : v = target) : a = Bit4.ofBool target := by
  subst hk; subst hv; exact eq_of_ofDual_le h

/-- Exact 3-state dual-rail DFF next-state transition (matches `dffSyncNext` / `dffAsyncRise`). -/
abbrev dDffNextV (isSet vq vd vce vctrl : Bool) : Bool :=
  if vctrl then isSet else if vce then vd else vq

abbrev dDffNextK (isSet vq kq vd kd vce kce vctrl kctrl : Bool) : Bool :=
  if kctrl then
    if vctrl then true
    else if kce then (if vce then kd else kq)
    else (kd && kq && (vd == vq))
  else
    if kce then (if vce then kd && (vd == isSet) else kq && (vq == isSet))
    else (kd && kq && (vd == isSet) && (vq == isSet))

theorem dffSyncNext_ofDual (isSet vq kq vd kd vce kce vctrl kctrl : Bool) :
    ofDual (dDffNextV isSet vq vd vce vctrl) (dDffNextK isSet vq kq vd kd vce kce vctrl kctrl) ≤
    dffSyncNext isSet (ofDual vq kq) (ofDual vd kd) (ofDual vce kce) (ofDual vctrl kctrl) := by
  cases isSet <;> cases vq <;> cases kq <;> cases vd <;> cases kd <;>
    cases vce <;> cases kce <;> cases vctrl <;> cases kctrl <;> decide

theorem dffSyncNext_dual_le (isSet : Bool) {q d ce ctrl : Bit4}
    {vq kq vd kd vce kce vctrl kctrl : Bool}
    (hq : ofDual vq kq ≤ q) (hd : ofDual vd kd ≤ d)
    (hce : ofDual vce kce ≤ ce) (hctrl : ofDual vctrl kctrl ≤ ctrl) :
    ofDual (dDffNextV isSet vq vd vce vctrl) (dDffNextK isSet vq kq vd kd vce kce vctrl kctrl) ≤
    dffSyncNext isSet q d ce ctrl :=
  Bit4.le_trans (dffSyncNext_ofDual isSet vq kq vd kd vce kce vctrl kctrl)
    (dffSyncNext_mono isSet hq hd hce hctrl)

theorem dffSpec_next_dual_dffre (specs : Array DffPinSpec) (hchk : checkDffSpecs serviceNetlist specs = true)
    (j : Nat) (hj : j < specs.size) (hk : specs[j].kind = .dffre) (roms : Array (Array Nat))
    (st : CircuitState) (preW : Array Bit4) {vq kq vd kd vce kce vctrl kctrl : Bool}
    (hq : ofDual vq kq ≤ st.dffs.getD specs[j].idx .x)
    (hd : ofDual vd kd ≤ preW.getD specs[j].d .x)
    (hce : ofDual vce kce ≤ preW.getD specs[j].ce .x)
    (hctrl : ofDual vctrl kctrl ≤ preW.getD specs[j].ctrl .x) :
    ofDual (dDffNextV false vq vd vce vctrl) (dDffNextK false vq kq vd kd vce kce vctrl kctrl) ≤
      (stepSeqEdge serviceNetlist roms st preW false).dffs.getD specs[j].idx .x := by
  have hn := dffSpec_next specs hchk j hj roms st preW
  dsimp only at hn; rw [hk] at hn; rw [hn]
  exact dffSyncNext_dual_le false hq hd hce hctrl

theorem dffSpec_next_dual_dffse (specs : Array DffPinSpec) (hchk : checkDffSpecs serviceNetlist specs = true)
    (j : Nat) (hj : j < specs.size) (hk : specs[j].kind = .dffse) (roms : Array (Array Nat))
    (st : CircuitState) (preW : Array Bit4) {vq kq vd kd vce kce vctrl kctrl : Bool}
    (hq : ofDual vq kq ≤ st.dffs.getD specs[j].idx .x)
    (hd : ofDual vd kd ≤ preW.getD specs[j].d .x)
    (hce : ofDual vce kce ≤ preW.getD specs[j].ce .x)
    (hctrl : ofDual vctrl kctrl ≤ preW.getD specs[j].ctrl .x) :
    ofDual (dDffNextV true vq vd vce vctrl) (dDffNextK true vq kq vd kd vce kce vctrl kctrl) ≤
      (stepSeqEdge serviceNetlist roms st preW false).dffs.getD specs[j].idx .x := by
  have hn := dffSpec_next specs hchk j hj roms st preW
  dsimp only at hn; rw [hk] at hn; rw [hn]
  exact dffSyncNext_dual_le true hq hd hce hctrl

theorem dffSpec_next_dual_dffce (specs : Array DffPinSpec) (hchk : checkDffSpecs serviceNetlist specs = true)
    (j : Nat) (hj : j < specs.size) (hk : specs[j].kind = .dffce) (roms : Array (Array Nat))
    (st : CircuitState) (preW : Array Bit4) {vq kq vd kd vce kce vctrl kctrl : Bool}
    (hq : ofDual vq kq ≤ st.dffs.getD specs[j].idx .x)
    (hd : ofDual vd kd ≤ preW.getD specs[j].d .x)
    (hce : ofDual vce kce ≤ preW.getD specs[j].ce .x)
    (hctrl : ofDual vctrl kctrl ≤ preW.getD specs[j].ctrl .x) :
    ofDual (dDffNextV false vq vd vce vctrl) (dDffNextK false vq kq vd kd vce kce vctrl kctrl) ≤
      (stepSeqEdge serviceNetlist roms st preW false).dffs.getD specs[j].idx .x := by
  have hn := dffSpec_next specs hchk j hj roms st preW
  dsimp only at hn; rw [hk] at hn; rw [hn]
  exact dffSyncNext_dual_le false hq hd hce hctrl

theorem dffSpec_next_dual_dffpe (specs : Array DffPinSpec) (hchk : checkDffSpecs serviceNetlist specs = true)
    (j : Nat) (hj : j < specs.size) (hk : specs[j].kind = .dffpe) (roms : Array (Array Nat))
    (st : CircuitState) (preW : Array Bit4) {vq kq vd kd vce kce vctrl kctrl : Bool}
    (hq : ofDual vq kq ≤ st.dffs.getD specs[j].idx .x)
    (hd : ofDual vd kd ≤ preW.getD specs[j].d .x)
    (hce : ofDual vce kce ≤ preW.getD specs[j].ce .x)
    (hctrl : ofDual vctrl kctrl ≤ preW.getD specs[j].ctrl .x) :
    ofDual (dDffNextV true vq vd vce vctrl) (dDffNextK true vq kq vd kd vce kce vctrl kctrl) ≤
      (stepSeqEdge serviceNetlist roms st preW false).dffs.getD specs[j].idx .x := by
  have hn := dffSpec_next specs hchk j hj roms st preW
  dsimp only at hn; rw [hk] at hn; rw [hn]
  exact dffSyncNext_dual_le true hq hd hce hctrl

/-- Bulk reset helper: when `ctrl` wire is `.one`, every `dffce`/`dffre` in `specs` resets to `.zero`
    regardless of arbitrary 4-state values on `q`, `d`, `ce`. -/
def checkAllDffCtrlZero (specs : Array DffPinSpec) (ctrlW : WireId) : Bool :=
  specs.all fun sp =>
    (decide (sp.kind = .dffce) || decide (sp.kind = .dffre)) && sp.ctrl == ctrlW

theorem dffSpecs_reset_all_zero (specs : Array DffPinSpec) (ctrlW : WireId)
    (hchk : checkDffSpecs serviceNetlist specs = true)
    (hctrlAll : checkAllDffCtrlZero specs ctrlW = true)
    (roms : Array (Array Nat)) (st : CircuitState) (preW : Array Bit4)
    (hctrlOne : preW.getD ctrlW .x = .one) :
    ∀ j (hj : j < specs.size),
      (stepSeqEdge serviceNetlist roms st preW false).dffs.getD specs[j].idx .x = Bit4.ofBool false := by
  intro j hj
  have ha := Array.all_eq_true.mp hctrlAll j hj
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
  have hn := dffSpec_next specs hchk j hj roms st preW
  dsimp only at hn
  rw [ha.2, hctrlOne] at hn
  rcases ha.1 with hk | hk <;> (rw [hk] at hn; exact hn)

theorem dffBitsEq_zero_of_reset (st1 : CircuitState) (specs : Array DffPinSpec) (idxs : Array Nat) {n : Nat}
    (hall : ∀ j (hj : j < specs.size), st1.dffs.getD specs[j].idx .x = Bit4.ofBool false)
    (hcov : (Array.ofFn (n := n) fun k => specs.any (fun sp => sp.idx == idxs.getD k.val 0)).all id = true) :
    dffBitsEq st1 idxs (0 : BitVec n) := by
  intro k hk
  have h1 := Array.all_eq_true.mp hcov k (by simp [hk])
  simp only [Array.getElem_ofFn, id_eq] at h1
  rw [Array.any_eq_true] at h1
  rcases h1 with ⟨j, hj, hjeq⟩
  simp only [beq_iff_eq] at hjeq
  have hz := hall j hj
  rw [hjeq] at hz
  simpa [BitVec.getLsbD_zero] using hz

theorem dff_zero_of_reset (st1 : CircuitState) (specs : Array DffPinSpec) (idx : Nat)
    (hall : ∀ j (hj : j < specs.size), st1.dffs.getD specs[j].idx .x = Bit4.ofBool false)
    (hmem : specs.any (fun sp => sp.idx == idx) = true) :
    st1.dffs.getD idx .x = Bit4.ofBool false := by
  rw [Array.any_eq_true] at hmem
  rcases hmem with ⟨j, hj, hjeq⟩
  simp only [beq_iff_eq] at hjeq
  rw [← hjeq]
  exact hall j hj

/-! ## Part 4: O(K) `MetaM` Tactic `unroll_cone_2state` (Zero `simp`, Kernel-Checked!) -/

section MetaTactic

open Lean Meta Elab Tactic

/-- Extract a concrete `Nat` literal from an `Expr` (handling `OfNat.ofNat`, `Nat.zero`, `Nat.succ`). -/
private def getNatLit? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnf e
  if let some n := e.rawNatLit? then return some n
  return none

/-- Build `Bool` literal `Expr`. -/
private def mkBoolLit (b : Bool) : Expr :=
  mkConst (if b then ``Bool.true else ``Bool.false)

/-- Scan local context for hypotheses of the form
    `Array.getD W wid Bit4.x = Bit4.ofBool valExpr`, returning `(wid ↦ (valExpr, hypFVar))`. -/
private def collectLeafWires (wExpr : Expr) : TacticM (Std.HashMap Nat (Expr × Expr)) := do
  let mut map : Std.HashMap Nat (Expr × Expr) := {}
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let some (_, lhs, rhs) := ty.eq? | continue
    -- Check rhs is `Bit4.ofBool v`
    if !rhs.isAppOfArity ``Bit4.ofBool 1 then continue
    let valExpr := rhs.appArg!
    -- Check lhs is `Array.getD W wid Bit4.x`
    if !lhs.isAppOfArity ``Array.getD 4 then continue
    let args := lhs.getAppArgs
    if !(← withTransparency .reducible (isDefEq args[1]! wExpr)) then continue
    let some wid ← getNatLit? args[2]! | continue
    map := map.insert wid (valExpr, ldecl.toExpr)
  return map

/-- Build a pure `Bool` term (no `Nat.testBit`!) for `bLut2`/`bLut3`/`bLut4` with concrete `init`. -/
private def mkLut2Bool (init : Nat) (i0 i1 : Expr) : Expr :=
  mkAppN (mkConst ``bLut2) #[
    mkBoolLit (init.testBit 0), mkBoolLit (init.testBit 1),
    mkBoolLit (init.testBit 2), mkBoolLit (init.testBit 3), i0, i1]

private def mkLut3Bool (init : Nat) (i0 i1 i2 : Expr) : Expr :=
  mkAppN (mkConst ``bLut3) #[
    mkBoolLit (init.testBit 0), mkBoolLit (init.testBit 1),
    mkBoolLit (init.testBit 2), mkBoolLit (init.testBit 3),
    mkBoolLit (init.testBit 4), mkBoolLit (init.testBit 5),
    mkBoolLit (init.testBit 6), mkBoolLit (init.testBit 7), i0, i1, i2]

private def mkLut4Bool (init : Nat) (i0 i1 i2 i3 : Expr) : Expr :=
  mkAppN (mkConst ``bLut4) #[
    mkBoolLit (init.testBit 0), mkBoolLit (init.testBit 1),
    mkBoolLit (init.testBit 2), mkBoolLit (init.testBit 3),
    mkBoolLit (init.testBit 4), mkBoolLit (init.testBit 5),
    mkBoolLit (init.testBit 6), mkBoolLit (init.testBit 7),
    mkBoolLit (init.testBit 8), mkBoolLit (init.testBit 9),
    mkBoolLit (init.testBit 10), mkBoolLit (init.testBit 11),
    mkBoolLit (init.testBit 12), mkBoolLit (init.testBit 13),
    mkBoolLit (init.testBit 14), mkBoolLit (init.testBit 15), i0, i1, i2, i3]

/-- O(K) kernel-checked 2-state cone unroller:
    `unroll_cone_2state hCells` takes `hCells : ∀ j (hj : j < cells.size), CombCellEq st W cells[j]`
    where `cells` is a concrete array of `CombCell`s, and for every cell `j = 0 .. K-1` in `cells`:
    - introduces `let v_<out> : Bool := <pure Bool gate expr>`,
    - introduces `have hw_<out> : W.getD <out> .x = Bit4.ofBool v_<out> := ...` in O(1) per cell!
    After running `unroll_cone_2state`, every cone output wire `o` has `hw_<o>` in scope and every
    gate is a single shared `let`-bound `Bool` ready for `bv_decide`! -/
elab "unroll_cone_2state " hCellsId:ident : tactic => withMainContext do
  let hCellsExpr ← elabTerm hCellsId none
  let hCellsTy ← instantiateMVars (← inferType hCellsExpr)
  -- hCellsTy : ∀ j (hj : j < cells.size), CombCellEq st W cells[j]
  let (_stExpr, wExpr, cellsExpr) ← forallTelescopeReducing hCellsTy fun _ body => do
    let body ← instantiateMVars body
    if !body.isAppOfArity ``CombCellEq 3 then
      throwError "unroll_cone_2state: expected `∀ j hj, CombCellEq st W cells[j]`, got {body}"
    let args := body.getAppArgs
    let getElemApp := args[2]!
    -- cells[j] is `GetElem.getElem cells j hj`
    let gargs := getElemApp.getAppArgs
    if gargs.size < 8 then
      throwError "unroll_cone_2state: expected `cells[j]`, got {getElemApp}"
    return (args[0]!, args[1]!, gargs[5]!)
  -- Evaluate `cellsExpr` to a concrete `Array CombCell` using `evalExpr`
  let cells : Array CombCell ← unsafe evalExpr (Array CombCell) (mkApp (mkConst ``Array [0]) (mkConst ``CombCell)) cellsExpr
  let k := cells.size
  let mut wireMap ← collectLeafWires wExpr
  let mut mvarId ← getMainGoal
  let boolTy := mkConst ``Bool
  let bit4Ty := mkConst ``Bit4
  let bit4X := mkConst ``Bit4.x
  let mkGetD (wid : Nat) : Expr :=
    mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, wExpr, mkNatLit wid, bit4X]
  let mkWireEqTy (wid : Nat) (vExpr : Expr) : Expr :=
    mkAppN (mkConst ``Eq [1]) #[bit4Ty, mkGetD wid, mkApp (mkConst ``Bit4.ofBool) vExpr]
  let mkCellHyp (j : Nat) : MetaM Expr := do
    -- hCells j (by decide : j < cells.size)
    let jLit := mkNatLit j
    let ltTy := mkAppN (mkConst ``LT.lt [0]) #[mkConst ``Nat, mkConst ``instLTNat, jLit,
      mkAppN (mkConst ``Array.size [0]) #[mkConst ``CombCell, cellsExpr]]
    let ltPf ← mkDecideProof ltTy
    return mkApp2 hCellsExpr jLit ltPf
  let lookup (map : Std.HashMap Nat (Expr × Expr)) (wid : Nat) : TacticM (Expr × Expr) := do
    match map[wid]? with
    | some p => return p
    | none => throwError "unroll_cone_2state: missing leaf hypothesis for wire {wid}"
  for j in [:k] do
    let cell := cells[j]!
    let hc ← mvarId.withContext (mkCellHyp j)
    match cell with
    | .vcc out =>
      let vExpr := mkBoolLit true
      let hPf := mkAppN (mkConst ``bVcc_step) #[wExpr, mkNatLit out, hc]
      let hTy := mkWireEqTy out vExpr
      let (fvar, m') ← mvarId.assert (Name.mkSimple s!"hw_{out}") hTy hPf >>= fun m => m.intro1P
      mvarId := m'
      wireMap := wireMap.insert out (vExpr, mkFVar fvar)
    | .gnd out =>
      let vExpr := mkBoolLit false
      let hPf := mkAppN (mkConst ``bGnd_step) #[wExpr, mkNatLit out, hc]
      let hTy := mkWireEqTy out vExpr
      let (fvar, m') ← mvarId.assert (Name.mkSimple s!"hw_{out}") hTy hPf >>= fun m => m.intro1P
      mvarId := m'
      wireMap := wireMap.insert out (vExpr, mkFVar fvar)
    | .buf out inp =>
      let (vi, hi) ← lookup wireMap inp
      let hPf := mkAppN (mkConst ``bBuf_step) #[wExpr, mkNatLit out, mkNatLit inp, vi, hc, hi]
      let hTy := mkWireEqTy out vi
      let (fvar, m') ← mvarId.assert (Name.mkSimple s!"hw_{out}") hTy hPf >>= fun m => m.intro1P
      mvarId := m'
      wireMap := wireMap.insert out (vi, mkFVar fvar)
    | .inv out inp =>
      let (vi, hi) ← lookup wireMap inp
      let rhs := mkApp (mkConst ``Bool.not) vi
      let (vf, m1) ← mvarId.define (Name.mkSimple s!"v_{out}") boolTy rhs >>= fun m => m.intro1P
      let vExpr := mkFVar vf
      let hPf := mkAppN (mkConst ``bInv_step) #[wExpr, mkNatLit out, mkNatLit inp, vi, hc, hi]
      let hTy := mkWireEqTy out vExpr
      let (hf, m2) ← m1.assert (Name.mkSimple s!"hw_{out}") hTy hPf >>= fun m => m.intro1P
      mvarId := m2
      wireMap := wireMap.insert out (vExpr, mkFVar hf)
    | .mux2 out i0 i1 s0 =>
      let (v0, h0) ← lookup wireMap i0
      let (v1, h1) ← lookup wireMap i1
      let (vs, hs) ← lookup wireMap s0
      let rhs := mkAppN (mkConst ``cond [0]) #[boolTy, vs, v1, v0]
      let rhsIte := mkAppN (mkConst ``ite [1]) #[boolTy, mkApp3 (mkConst ``Eq [1]) boolTy vs (mkBoolLit true),
        mkApp2 (mkConst ``instDecidableEqBool) vs (mkBoolLit true), v1, v0]
      let _ := rhs
      let (vf, m1) ← mvarId.define (Name.mkSimple s!"v_{out}") boolTy rhsIte >>= fun m => m.intro1P
      let vExpr := mkFVar vf
      let hPf := mkAppN (mkConst ``bMux2_step) #[wExpr, mkNatLit out, mkNatLit i0, mkNatLit i1, mkNatLit s0,
        v0, v1, vs, hc, h0, h1, hs]
      let hTy := mkWireEqTy out vExpr
      let (hf, m2) ← m1.assert (Name.mkSimple s!"hw_{out}") hTy hPf >>= fun m => m.intro1P
      mvarId := m2
      wireMap := wireMap.insert out (vExpr, mkFVar hf)
    | .lut2 init out i0 i1 =>
      let (v0, h0) ← lookup wireMap i0
      let (v1, h1) ← lookup wireMap i1
      let rhs := mkLut2Bool init v0 v1
      let (vf, m1) ← mvarId.define (Name.mkSimple s!"v_{out}") boolTy rhs >>= fun m => m.intro1P
      let vExpr := mkFVar vf
      let hPf := mkAppN (mkConst ``bLut2_step) #[wExpr, mkNatLit init, mkNatLit out, mkNatLit i0, mkNatLit i1,
        v0, v1, hc, h0, h1]
      let hTy := mkWireEqTy out vExpr
      let (hf, m2) ← m1.assert (Name.mkSimple s!"hw_{out}") hTy hPf >>= fun m => m.intro1P
      mvarId := m2
      wireMap := wireMap.insert out (vExpr, mkFVar hf)
    | .lut3 init out i0 i1 i2 =>
      let (v0, h0) ← lookup wireMap i0
      let (v1, h1) ← lookup wireMap i1
      let (v2, h2) ← lookup wireMap i2
      let rhs := mkLut3Bool init v0 v1 v2
      let (vf, m1) ← mvarId.define (Name.mkSimple s!"v_{out}") boolTy rhs >>= fun m => m.intro1P
      let vExpr := mkFVar vf
      let hPf := mkAppN (mkConst ``bLut3_step) #[wExpr, mkNatLit init, mkNatLit out,
        mkNatLit i0, mkNatLit i1, mkNatLit i2, v0, v1, v2, hc, h0, h1, h2]
      let hTy := mkWireEqTy out vExpr
      let (hf, m2) ← m1.assert (Name.mkSimple s!"hw_{out}") hTy hPf >>= fun m => m.intro1P
      mvarId := m2
      wireMap := wireMap.insert out (vExpr, mkFVar hf)
    | .lut4 init out i0 i1 i2 i3 =>
      let (v0, h0) ← lookup wireMap i0
      let (v1, h1) ← lookup wireMap i1
      let (v2, h2) ← lookup wireMap i2
      let (v3, h3) ← lookup wireMap i3
      let rhs := mkLut4Bool init v0 v1 v2 v3
      let (vf, m1) ← mvarId.define (Name.mkSimple s!"v_{out}") boolTy rhs >>= fun m => m.intro1P
      let vExpr := mkFVar vf
      let hPf := mkAppN (mkConst ``bLut4_step) #[wExpr, mkNatLit init, mkNatLit out,
        mkNatLit i0, mkNatLit i1, mkNatLit i2, mkNatLit i3, v0, v1, v2, v3, hc, h0, h1, h2, h3]
      let hTy := mkWireEqTy out vExpr
      let (hf, m2) ← m1.assert (Name.mkSimple s!"hw_{out}") hTy hPf >>= fun m => m.intro1P
      mvarId := m2
      wireMap := wireMap.insert out (vExpr, mkFVar hf)
    | .alu mode s co i0 i1 i3 cin =>
      let (v0, h0) ← lookup wireMap i0
      let (v1, h1) ← lookup wireMap i1
      let (v3, h3) ← lookup wireMap i3
      let (vci, hci) ← lookup wireMap cin
      let mLit := mkNatLit mode
      let hmPf ← mvarId.withContext do
        mkDecideProof (mkAppN (mkConst ``LT.lt [0]) #[mkConst ``Nat, mkConst ``instLTNat, mLit, mkNatLit 4])
      let rhsS := mkAppN (mkConst ``bAluSum) #[mLit, v0, v1, v3, vci]
      let rhsC := mkAppN (mkConst ``bAluCout) #[mLit, v0, v1, v3, vci]
      let (vfs, m1) ← mvarId.define (Name.mkSimple s!"v_{s}") boolTy rhsS >>= fun m => m.intro1P
      let (vfc, m2) ← m1.define (Name.mkSimple s!"v_{co}") boolTy rhsC >>= fun m => m.intro1P
      let vsExpr := mkFVar vfs
      let vcExpr := mkFVar vfc
      let hPair := mkAppN (mkConst ``bAlu_step) #[wExpr, mLit, hmPf,
        mkNatLit s, mkNatLit co, mkNatLit i0, mkNatLit i1, mkNatLit i3, mkNatLit cin,
        v0, v1, v3, vci, hc, h0, h1, h3, hci]
      let hS := mkAppN (mkConst ``And.left) #[mkWireEqTy s vsExpr, mkWireEqTy co vcExpr, hPair]
      let hC := mkAppN (mkConst ``And.right) #[mkWireEqTy s vsExpr, mkWireEqTy co vcExpr, hPair]
      let (hfs, m3) ← m2.assert (Name.mkSimple s!"hw_{s}") (mkWireEqTy s vsExpr) hS >>= fun m => m.intro1P
      let (hfc, m4) ← m3.assert (Name.mkSimple s!"hw_{co}") (mkWireEqTy co vcExpr) hC >>= fun m => m.intro1P
      mvarId := m4
      wireMap := wireMap.insert s (vsExpr, mkFVar hfs)
      wireMap := wireMap.insert co (vcExpr, mkFVar hfc)
    | _ =>
      throwError "unroll_cone_2state: unsupported cell at index {j} (handle RAM/DSP separately)"
  replaceMainGoal [mvarId]

/-- Collect both 2-state (`W.getD wid .x = Bit4.ofBool v`) and 3-state (`ofDual v k ≤ W.getD wid .x`)
    leaf hypotheses for `unroll_cone_3state`. Returns `(wid ↦ (vExpr, kExpr, proofExpr))`. -/
private def collectDualLeafWires (wExpr : Expr) : TacticM (Std.HashMap Nat (Expr × Expr × Expr)) := do
  let mut map : Std.HashMap Nat (Expr × Expr × Expr) := {}
  let lctx ← getLCtx
  let trueLit := mkBoolLit true
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    -- Case 1: `W.getD wid .x = Bit4.ofBool v`
    if let some (_, lhs, rhs) := ty.eq? then
      if rhs.isAppOfArity ``Bit4.ofBool 1 && lhs.isAppOfArity ``Array.getD 4 then
        let args := lhs.getAppArgs
        if (← withTransparency .reducible (isDefEq args[1]! wExpr)) then
          if let some wid ← getNatLit? args[2]! then
            let valExpr := rhs.appArg!
            let pf := mkAppN (mkConst ``ofDual_of_eq) #[lhs, valExpr, ldecl.toExpr]
            map := map.insert wid (valExpr, trueLit, pf)
    -- Case 2: `LE.le (ofDual v k) (W.getD wid .x)` (i.e. `ofDual v k ≤ W.getD wid .x`)
    if ty.isAppOfArity ``LE.le 4 then
      let args := ty.getAppArgs
      let lhs := args[2]!
      let rhs := args[3]!
      if lhs.isAppOfArity ``ofDual 2 && rhs.isAppOfArity ``Array.getD 4 then
        let rargs := rhs.getAppArgs
        if (← withTransparency .reducible (isDefEq rargs[1]! wExpr)) then
          if let some wid ← getNatLit? rargs[2]! then
            let largs := lhs.getAppArgs
            map := map.insert wid (largs[0]!, largs[1]!, ldecl.toExpr)
  return map

private def isTrueLit (e : Expr) : Bool :=
  e.isConstOf ``Bool.true

private def mkDLut2 (init : Nat) (v0 k0 v1 k1 : Expr) : Expr :=
  mkAppN (mkConst ``dLut2) #[
    mkBoolLit (init.testBit 0), mkBoolLit (init.testBit 1),
    mkBoolLit (init.testBit 2), mkBoolLit (init.testBit 3), v0, k0, v1, k1]

private def mkDLut3 (init : Nat) (v0 k0 v1 k1 v2 k2 : Expr) : Expr :=
  mkAppN (mkConst ``dLut3) #[
    mkBoolLit (init.testBit 0), mkBoolLit (init.testBit 1),
    mkBoolLit (init.testBit 2), mkBoolLit (init.testBit 3),
    mkBoolLit (init.testBit 4), mkBoolLit (init.testBit 5),
    mkBoolLit (init.testBit 6), mkBoolLit (init.testBit 7), v0, k0, v1, k1, v2, k2]

private def mkDLut4 (init : Nat) (v0 k0 v1 k1 v2 k2 v3 k3 : Expr) : Expr :=
  mkAppN (mkConst ``dLut4) #[
    mkBoolLit (init.testBit 0), mkBoolLit (init.testBit 1),
    mkBoolLit (init.testBit 2), mkBoolLit (init.testBit 3),
    mkBoolLit (init.testBit 4), mkBoolLit (init.testBit 5),
    mkBoolLit (init.testBit 6), mkBoolLit (init.testBit 7),
    mkBoolLit (init.testBit 8), mkBoolLit (init.testBit 9),
    mkBoolLit (init.testBit 10), mkBoolLit (init.testBit 11),
    mkBoolLit (init.testBit 12), mkBoolLit (init.testBit 13),
    mkBoolLit (init.testBit 14), mkBoolLit (init.testBit 15), v0, k0, v1, k1, v2, k2, v3, k3]

/-- O(K) kernel-checked 3-state dual-rail `(val, known)` cone unroller:
    `unroll_cone_3state hCells` takes `hCells : ∀ j (hj : j < cells.size), CombCellEq st W cells[j]`.
    - Known leaves (`W.getD wid .x = Bit4.ofBool v` or `ofDual v true ≤ W.getD wid .x`) use
      a 1-Bool fast path whenever all gate inputs are known!
    - Dual-rail leaves (`ofDual v k ≤ W.getD wid .x`) propagate exact 3-state `(v, k)`.
    - Any unmentioned leaf wire automatically binds to cold unknown `(false, false)` via `ofDual_x`! -/
elab "unroll_cone_3state " hCellsId:ident : tactic => withMainContext do
  let hCellsExpr ← elabTerm hCellsId none
  let hCellsTy ← instantiateMVars (← inferType hCellsExpr)
  let (_stExpr, wExpr, cellsExpr) ← forallTelescopeReducing hCellsTy fun _ body => do
    let body ← instantiateMVars body
    if !body.isAppOfArity ``CombCellEq 3 then
      throwError "unroll_cone_3state: expected `∀ j hj, CombCellEq st W cells[j]`, got {body}"
    let args := body.getAppArgs
    let getElemApp := args[2]!
    let gargs := getElemApp.getAppArgs
    if gargs.size < 8 then
      throwError "unroll_cone_3state: expected `cells[j]`, got {getElemApp}"
    return (args[0]!, args[1]!, gargs[5]!)
  let cells : Array CombCell ← unsafe evalExpr (Array CombCell) (mkApp (mkConst ``Array [0]) (mkConst ``CombCell)) cellsExpr
  let k := cells.size
  let mut wireMap ← collectDualLeafWires wExpr
  let mut mvarId ← getMainGoal
  let boolTy := mkConst ``Bool
  let bit4Ty := mkConst ``Bit4
  let bit4X := mkConst ``Bit4.x
  let trueLit := mkBoolLit true
  let falseLit := mkBoolLit false
  let mkGetD (wid : Nat) : Expr :=
    mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, wExpr, mkNatLit wid, bit4X]
  let mkDualLeTy (wid : Nat) (vExpr kExpr : Expr) : Expr :=
    mkAppN (mkConst ``LE.le [0]) #[bit4Ty, mkConst ``Bit4.instLE,
      mkApp2 (mkConst ``ofDual) vExpr kExpr, mkGetD wid]
  let mkCellHyp (j : Nat) : MetaM Expr := do
    let jLit := mkNatLit j
    let ltTy := mkAppN (mkConst ``LT.lt [0]) #[mkConst ``Nat, mkConst ``instLTNat, jLit,
      mkAppN (mkConst ``Array.size [0]) #[mkConst ``CombCell, cellsExpr]]
    let ltPf ← mkDecideProof ltTy
    return mkApp2 hCellsExpr jLit ltPf
  let lookup (map : Std.HashMap Nat (Expr × Expr × Expr)) (wid : Nat) : Expr × Expr × Expr :=
    match map[wid]? with
    | some p => p
    | none => (falseLit, falseLit, mkApp2 (mkConst ``ofDual_x) falseLit (mkGetD wid))
  for j in [:k] do
    let cell := cells[j]!
    let hc ← mvarId.withContext (mkCellHyp j)
    match cell with
    | .vcc out =>
      let hPf := mkAppN (mkConst ``dVcc_step) #[wExpr, mkNatLit out, hc]
      let (hf, m') ← mvarId.assert (Name.mkSimple s!"hd_{out}") (mkDualLeTy out trueLit trueLit) hPf >>= fun m => m.intro1P
      mvarId := m'
      wireMap := wireMap.insert out (trueLit, trueLit, mkFVar hf)
    | .gnd out =>
      let hPf := mkAppN (mkConst ``dGnd_step) #[wExpr, mkNatLit out, hc]
      let (hf, m') ← mvarId.assert (Name.mkSimple s!"hd_{out}") (mkDualLeTy out falseLit trueLit) hPf >>= fun m => m.intro1P
      mvarId := m'
      wireMap := wireMap.insert out (falseLit, trueLit, mkFVar hf)
    | .buf out inp =>
      let (vi, ki, hi) := lookup wireMap inp
      let hPf := mkAppN (mkConst ``dBuf_step) #[wExpr, mkNatLit out, mkNatLit inp, vi, ki, hc, hi]
      let (hf, m') ← mvarId.assert (Name.mkSimple s!"hd_{out}") (mkDualLeTy out vi ki) hPf >>= fun m => m.intro1P
      mvarId := m'
      wireMap := wireMap.insert out (vi, ki, mkFVar hf)
    | .inv out inp =>
      let (vi, ki, hi) := lookup wireMap inp
      let rhs := mkApp (mkConst ``Bool.not) vi
      let (vf, m1) ← mvarId.define (Name.mkSimple s!"dv_{out}") boolTy rhs >>= fun m => m.intro1P
      let vExpr := mkFVar vf
      let hPf := mkAppN (mkConst ``dInv_step) #[wExpr, mkNatLit out, mkNatLit inp, vi, ki, hc, hi]
      let (hf, m2) ← m1.assert (Name.mkSimple s!"hd_{out}") (mkDualLeTy out vExpr ki) hPf >>= fun m => m.intro1P
      mvarId := m2
      wireMap := wireMap.insert out (vExpr, ki, mkFVar hf)
    | .mux2 out i0 i1 s0 =>
      let (v0, k0, h0) := lookup wireMap i0
      let (v1, k1, h1) := lookup wireMap i1
      let (vs, ks, hs) := lookup wireMap s0
      if isTrueLit k0 && isTrueLit k1 && isTrueLit ks then
        let rhsIte := mkAppN (mkConst ``ite [1]) #[boolTy, mkApp3 (mkConst ``Eq [1]) boolTy vs trueLit,
          mkApp2 (mkConst ``instDecidableEqBool) vs trueLit, v1, v0]
        let (vf, m1) ← mvarId.define (Name.mkSimple s!"dv_{out}") boolTy rhsIte >>= fun m => m.intro1P
        let vExpr := mkFVar vf
        let hPf := mkAppN (mkConst ``dMux2_step_known) #[wExpr, mkNatLit out, mkNatLit i0, mkNatLit i1, mkNatLit s0,
          v0, v1, vs, hc, h0, h1, hs]
        let (hf, m2) ← m1.assert (Name.mkSimple s!"hd_{out}") (mkDualLeTy out vExpr trueLit) hPf >>= fun m => m.intro1P
        mvarId := m2
        wireMap := wireMap.insert out (vExpr, trueLit, mkFVar hf)
      else
        let rhsV := mkAppN (mkConst ``dMux2V) #[v0, k0, v1, k1, vs, ks]
        let rhsK := mkAppN (mkConst ``dMux2K) #[v0, k0, v1, k1, vs, ks]
        let (vf, m1) ← mvarId.define (Name.mkSimple s!"dv_{out}") boolTy rhsV >>= fun m => m.intro1P
        let (kf, m2) ← m1.define (Name.mkSimple s!"dk_{out}") boolTy rhsK >>= fun m => m.intro1P
        let vExpr := mkFVar vf
        let kExpr := mkFVar kf
        let hPf := mkAppN (mkConst ``dMux2_step) #[wExpr, mkNatLit out, mkNatLit i0, mkNatLit i1, mkNatLit s0,
          v0, k0, v1, k1, vs, ks, hc, h0, h1, hs]
        let (hf, m3) ← m2.assert (Name.mkSimple s!"hd_{out}") (mkDualLeTy out vExpr kExpr) hPf >>= fun m => m.intro1P
        mvarId := m3
        wireMap := wireMap.insert out (vExpr, kExpr, mkFVar hf)
    | .lut2 init out i0 i1 =>
      let (v0, k0, h0) := lookup wireMap i0
      let (v1, k1, h1) := lookup wireMap i1
      if isTrueLit k0 && isTrueLit k1 then
        let rhs := mkLut2Bool init v0 v1
        let (vf, m1) ← mvarId.define (Name.mkSimple s!"dv_{out}") boolTy rhs >>= fun m => m.intro1P
        let vExpr := mkFVar vf
        let hPf := mkAppN (mkConst ``dLut2_step_known) #[wExpr, mkNatLit init, mkNatLit out,
          mkNatLit i0, mkNatLit i1, v0, v1, hc, h0, h1]
        let (hf, m2) ← m1.assert (Name.mkSimple s!"hd_{out}") (mkDualLeTy out vExpr trueLit) hPf >>= fun m => m.intro1P
        mvarId := m2
        wireMap := wireMap.insert out (vExpr, trueLit, mkFVar hf)
      else
        let pair := mkDLut2 init v0 k0 v1 k1
        let rhsV := mkAppN (mkConst ``Prod.fst [0, 0]) #[boolTy, boolTy, pair]
        let rhsK := mkAppN (mkConst ``Prod.snd [0, 0]) #[boolTy, boolTy, pair]
        let (vf, m1) ← mvarId.define (Name.mkSimple s!"dv_{out}") boolTy rhsV >>= fun m => m.intro1P
        let (kf, m2) ← m1.define (Name.mkSimple s!"dk_{out}") boolTy rhsK >>= fun m => m.intro1P
        let vExpr := mkFVar vf
        let kExpr := mkFVar kf
        let hPf := mkAppN (mkConst ``dLut2_step) #[wExpr, mkNatLit init, mkNatLit out,
          mkNatLit i0, mkNatLit i1, v0, k0, v1, k1, hc, h0, h1]
        let (hf, m3) ← m2.assert (Name.mkSimple s!"hd_{out}") (mkDualLeTy out vExpr kExpr) hPf >>= fun m => m.intro1P
        mvarId := m3
        wireMap := wireMap.insert out (vExpr, kExpr, mkFVar hf)
    | .lut3 init out i0 i1 i2 =>
      let (v0, k0, h0) := lookup wireMap i0
      let (v1, k1, h1) := lookup wireMap i1
      let (v2, k2, h2) := lookup wireMap i2
      if isTrueLit k0 && isTrueLit k1 && isTrueLit k2 then
        let rhs := mkLut3Bool init v0 v1 v2
        let (vf, m1) ← mvarId.define (Name.mkSimple s!"dv_{out}") boolTy rhs >>= fun m => m.intro1P
        let vExpr := mkFVar vf
        let hPf := mkAppN (mkConst ``dLut3_step_known) #[wExpr, mkNatLit init, mkNatLit out,
          mkNatLit i0, mkNatLit i1, mkNatLit i2, v0, v1, v2, hc, h0, h1, h2]
        let (hf, m2) ← m1.assert (Name.mkSimple s!"hd_{out}") (mkDualLeTy out vExpr trueLit) hPf >>= fun m => m.intro1P
        mvarId := m2
        wireMap := wireMap.insert out (vExpr, trueLit, mkFVar hf)
      else
        let pair := mkDLut3 init v0 k0 v1 k1 v2 k2
        let rhsV := mkAppN (mkConst ``Prod.fst [0, 0]) #[boolTy, boolTy, pair]
        let rhsK := mkAppN (mkConst ``Prod.snd [0, 0]) #[boolTy, boolTy, pair]
        let (vf, m1) ← mvarId.define (Name.mkSimple s!"dv_{out}") boolTy rhsV >>= fun m => m.intro1P
        let (kf, m2) ← m1.define (Name.mkSimple s!"dk_{out}") boolTy rhsK >>= fun m => m.intro1P
        let vExpr := mkFVar vf
        let kExpr := mkFVar kf
        let hPf := mkAppN (mkConst ``dLut3_step) #[wExpr, mkNatLit init, mkNatLit out,
          mkNatLit i0, mkNatLit i1, mkNatLit i2, v0, k0, v1, k1, v2, k2, hc, h0, h1, h2]
        let (hf, m3) ← m2.assert (Name.mkSimple s!"hd_{out}") (mkDualLeTy out vExpr kExpr) hPf >>= fun m => m.intro1P
        mvarId := m3
        wireMap := wireMap.insert out (vExpr, kExpr, mkFVar hf)
    | .lut4 init out i0 i1 i2 i3 =>
      let (v0, k0, h0) := lookup wireMap i0
      let (v1, k1, h1) := lookup wireMap i1
      let (v2, k2, h2) := lookup wireMap i2
      let (v3, k3, h3) := lookup wireMap i3
      if isTrueLit k0 && isTrueLit k1 && isTrueLit k2 && isTrueLit k3 then
        let rhs := mkLut4Bool init v0 v1 v2 v3
        let (vf, m1) ← mvarId.define (Name.mkSimple s!"dv_{out}") boolTy rhs >>= fun m => m.intro1P
        let vExpr := mkFVar vf
        let hPf := mkAppN (mkConst ``dLut4_step_known) #[wExpr, mkNatLit init, mkNatLit out,
          mkNatLit i0, mkNatLit i1, mkNatLit i2, mkNatLit i3, v0, v1, v2, v3, hc, h0, h1, h2, h3]
        let (hf, m2) ← m1.assert (Name.mkSimple s!"hd_{out}") (mkDualLeTy out vExpr trueLit) hPf >>= fun m => m.intro1P
        mvarId := m2
        wireMap := wireMap.insert out (vExpr, trueLit, mkFVar hf)
      else
        let pair := mkDLut4 init v0 k0 v1 k1 v2 k2 v3 k3
        let rhsV := mkAppN (mkConst ``Prod.fst [0, 0]) #[boolTy, boolTy, pair]
        let rhsK := mkAppN (mkConst ``Prod.snd [0, 0]) #[boolTy, boolTy, pair]
        let (vf, m1) ← mvarId.define (Name.mkSimple s!"dv_{out}") boolTy rhsV >>= fun m => m.intro1P
        let (kf, m2) ← m1.define (Name.mkSimple s!"dk_{out}") boolTy rhsK >>= fun m => m.intro1P
        let vExpr := mkFVar vf
        let kExpr := mkFVar kf
        let hPf := mkAppN (mkConst ``dLut4_step) #[wExpr, mkNatLit init, mkNatLit out,
          mkNatLit i0, mkNatLit i1, mkNatLit i2, mkNatLit i3, v0, k0, v1, k1, v2, k2, v3, k3, hc, h0, h1, h2, h3]
        let (hf, m3) ← m2.assert (Name.mkSimple s!"hd_{out}") (mkDualLeTy out vExpr kExpr) hPf >>= fun m => m.intro1P
        mvarId := m3
        wireMap := wireMap.insert out (vExpr, kExpr, mkFVar hf)
    | .alu mode s co i0 i1 i3 cin =>
      let (v0, k0, h0) := lookup wireMap i0
      let (v1, k1, h1) := lookup wireMap i1
      let (v3, k3, h3) := lookup wireMap i3
      let (vc, kc, hci) := lookup wireMap cin
      let mLit := mkNatLit mode
      let hmPf ← mvarId.withContext do
        mkDecideProof (mkAppN (mkConst ``LT.lt [0]) #[mkConst ``Nat, mkConst ``instLTNat, mLit, mkNatLit 4])
      if isTrueLit k0 && isTrueLit k1 && isTrueLit k3 && isTrueLit kc then
        let rhsS := mkAppN (mkConst ``bAluSum) #[mLit, v0, v1, v3, vc]
        let rhsC := mkAppN (mkConst ``bAluCout) #[mLit, v0, v1, v3, vc]
        let (vfs, m1) ← mvarId.define (Name.mkSimple s!"dv_{s}") boolTy rhsS >>= fun m => m.intro1P
        let (vfc, m2) ← m1.define (Name.mkSimple s!"dv_{co}") boolTy rhsC >>= fun m => m.intro1P
        let vsExpr := mkFVar vfs
        let vcExpr := mkFVar vfc
        let hPair := mkAppN (mkConst ``dAlu_step_known) #[wExpr, mLit, hmPf,
          mkNatLit s, mkNatLit co, mkNatLit i0, mkNatLit i1, mkNatLit i3, mkNatLit cin,
          v0, v1, v3, vc, hc, h0, h1, h3, hci]
        let tyS := mkDualLeTy s vsExpr trueLit
        let tyC := mkDualLeTy co vcExpr trueLit
        let hS := mkAppN (mkConst ``And.left) #[tyS, tyC, hPair]
        let hC := mkAppN (mkConst ``And.right) #[tyS, tyC, hPair]
        let (hfs, m3) ← m2.assert (Name.mkSimple s!"hd_{s}") tyS hS >>= fun m => m.intro1P
        let (hfc, m4) ← m3.assert (Name.mkSimple s!"hd_{co}") tyC hC >>= fun m => m.intro1P
        mvarId := m4
        wireMap := wireMap.insert s (vsExpr, trueLit, mkFVar hfs)
        wireMap := wireMap.insert co (vcExpr, trueLit, mkFVar hfc)
      else
        let tup := mkAppN (mkConst ``dAlu) #[mLit, v0, k0, v1, k1, v3, k3, vc, kc]
        let p2Ty := mkApp2 (mkConst ``Prod [0, 0]) boolTy boolTy
        let p3Ty := mkApp2 (mkConst ``Prod [0, 0]) boolTy p2Ty
        let sv := mkAppN (mkConst ``Prod.fst [0, 0]) #[boolTy, p3Ty, tup]
        let r1 := mkAppN (mkConst ``Prod.snd [0, 0]) #[boolTy, p3Ty, tup]
        let sk := mkAppN (mkConst ``Prod.fst [0, 0]) #[boolTy, p2Ty, r1]
        let r2 := mkAppN (mkConst ``Prod.snd [0, 0]) #[boolTy, p2Ty, r1]
        let cv := mkAppN (mkConst ``Prod.fst [0, 0]) #[boolTy, boolTy, r2]
        let ck := mkAppN (mkConst ``Prod.snd [0, 0]) #[boolTy, boolTy, r2]
        let (vfsv, m1) ← mvarId.define (Name.mkSimple s!"dv_{s}") boolTy sv >>= fun m => m.intro1P
        let (vfsk, m2) ← m1.define (Name.mkSimple s!"dk_{s}") boolTy sk >>= fun m => m.intro1P
        let (vfcv, m3) ← m2.define (Name.mkSimple s!"dv_{co}") boolTy cv >>= fun m => m.intro1P
        let (vfck, m4) ← m3.define (Name.mkSimple s!"dk_{co}") boolTy ck >>= fun m => m.intro1P
        let svE := mkFVar vfsv; let skE := mkFVar vfsk
        let cvE := mkFVar vfcv; let ckE := mkFVar vfck
        let hPair := mkAppN (mkConst ``dAlu_step) #[wExpr, mLit, hmPf,
          mkNatLit s, mkNatLit co, mkNatLit i0, mkNatLit i1, mkNatLit i3, mkNatLit cin,
          v0, k0, v1, k1, v3, k3, vc, kc, hc, h0, h1, h3, hci]
        let tyS := mkDualLeTy s svE skE
        let tyC := mkDualLeTy co cvE ckE
        let hS := mkAppN (mkConst ``And.left) #[tyS, tyC, hPair]
        let hC := mkAppN (mkConst ``And.right) #[tyS, tyC, hPair]
        let (hfs, m5) ← m4.assert (Name.mkSimple s!"hd_{s}") tyS hS >>= fun m => m.intro1P
        let (hfc, m6) ← m5.assert (Name.mkSimple s!"hd_{co}") tyC hC >>= fun m => m.intro1P
        mvarId := m6
        wireMap := wireMap.insert s (svE, skE, mkFVar hfs)
        wireMap := wireMap.insert co (cvE, ckE, mkFVar hfc)
    | _ =>
      throwError "unroll_cone_3state: unsupported cell at index {j} (handle RAM/DSP separately)"
  replaceMainGoal [mvarId]

/-- Unpack all `dffBitsEq st idxs bv` and `dffBitsDual st idxs bv k` hypotheses in the local context
    into individual `hd_<idx>` hypotheses! -/
elab "unpack_dff_bits" : tactic => withMainContext do
  let mut mvarId ← getMainGoal
  let lctx ← getLCtx
  let bit4Ty := mkConst ``Bit4
  let bit4X := mkConst ``Bit4.x
  let mut toAdd : Array (Nat × Expr × Expr) := #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``dffBitsEq 4 then
      let args := ty.getAppArgs
      let stExpr := args[0]!; let idxsExpr := args[1]!; let nExpr := args[2]!; let bvExpr := args[3]!
      let some n ← getNatLit? nExpr | continue
      let idxs : Array Nat ← unsafe evalExpr (Array Nat) (mkApp (mkConst ``Array [0]) (mkConst ``Nat)) idxsExpr
      for k in [:n] do
        let idx := idxs.getD k 0
        let kLit := mkNatLit k
        let hkTy := mkAppN (mkConst ``LT.lt [0]) #[mkConst ``Nat, mkConst ``instLTNat, kLit, nExpr]
        let hkPf ← mkDecideProof hkTy
        let pf := mkAppN (mkConst ``dffBitsEq_get) #[stExpr, idxsExpr, nExpr, bvExpr, ldecl.toExpr, kLit, hkPf]
        let valExpr := mkAppN (mkConst ``BitVec.getLsbD) #[nExpr, bvExpr, kLit]
        let eqTy := mkAppN (mkConst ``Eq [1]) #[bit4Ty,
          mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, mkApp (mkConst ``CircuitState.dffs) stExpr, mkNatLit idx, bit4X],
          mkApp (mkConst ``Bit4.ofBool) valExpr]
        toAdd := toAdd.push (idx, eqTy, pf)
    else if ty.isAppOfArity ``dffBitsDual 5 then
      let args := ty.getAppArgs
      let stExpr := args[0]!; let idxsExpr := args[1]!; let nExpr := args[2]!; let bvExpr := args[3]!; let kExpr := args[4]!
      let some n ← getNatLit? nExpr | continue
      let idxs : Array Nat ← unsafe evalExpr (Array Nat) (mkApp (mkConst ``Array [0]) (mkConst ``Nat)) idxsExpr
      for k in [:n] do
        let idx := idxs.getD k 0
        let kLit := mkNatLit k
        let hkTy := mkAppN (mkConst ``LT.lt [0]) #[mkConst ``Nat, mkConst ``instLTNat, kLit, nExpr]
        let hkPf ← mkDecideProof hkTy
        let pf := mkAppN (mkConst ``dffBitsDual_get) #[stExpr, idxsExpr, nExpr, bvExpr, kExpr, ldecl.toExpr, kLit, hkPf]
        let valExpr := mkAppN (mkConst ``BitVec.getLsbD) #[nExpr, bvExpr, kLit]
        let leTy := mkAppN (mkConst ``LE.le [0]) #[bit4Ty, mkConst ``Bit4.instLE,
          mkApp2 (mkConst ``ofDual) valExpr kExpr,
          mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, mkApp (mkConst ``CircuitState.dffs) stExpr, mkNatLit idx, bit4X]]
        toAdd := toAdd.push (idx, leTy, pf)
  for (idx, eqTy, pf) in toAdd do
    let (_, m') ← mvarId.assert (Name.mkSimple s!"hd_{idx}") eqTy pf >>= fun m => m.intro1P
    mvarId := m'
  replaceMainGoal [mvarId]

/-- Bind all DFF Q wires in `specs` (verified by `hSpecs : checkDffSpecs serviceNetlist specs = true`)
    into wire hypotheses `hw_<q> : W.getD <q> .x = Bit4.ofBool v` (or dual-rail `ofDual v k ≤ ...`)
    for `W := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))`! -/
elab "bind_dff_wires " hSpecsId:ident stId:ident hshId:ident rstId:ident rxId:ident : tactic => withMainContext do
  let hSpecsExpr ← elabTerm hSpecsId none
  let stExpr ← elabTerm stId none
  let hshExpr ← elabTerm hshId none
  let rstExpr ← elabTerm rstId none
  let rxExpr ← elabTerm rxId none
  let hSpecsTy ← instantiateMVars (← inferType hSpecsExpr)
  -- hSpecsTy : checkDffSpecs serviceNetlist specs = true
  let some (_, lhs, _) := hSpecsTy.eq?
    | throwError "bind_dff_wires: expected `checkDffSpecs serviceNetlist specs = true`"
  if !lhs.isAppOfArity ``checkDffSpecs 2 then
    throwError "bind_dff_wires: expected `checkDffSpecs serviceNetlist specs = true`"
  let specsExpr := lhs.getAppArgs[1]!
  let specs : Array DffPinSpec ← unsafe evalExpr (Array DffPinSpec)
    (mkApp (mkConst ``Array [0]) (mkConst ``DffPinSpec)) specsExpr
  -- Collect `st.dffs.getD <idx> .x = Bit4.ofBool v` and `ofDual v k ≤ st.dffs.getD <idx> .x`
  let stDffs := mkApp (mkConst ``CircuitState.dffs) stExpr
  let mut eqMap : Std.HashMap Nat (Expr × Expr) := {}
  let mut dualMap : Std.HashMap Nat (Expr × Expr × Expr) := {}
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if let some (_, elhs, erhs) := ty.eq? then
      if erhs.isAppOfArity ``Bit4.ofBool 1 && elhs.isAppOfArity ``Array.getD 4 then
        let a := elhs.getAppArgs
        if (← withTransparency .reducible (isDefEq a[1]! stDffs)) then
          if let some idx ← getNatLit? a[2]! then
            eqMap := eqMap.insert idx (erhs.appArg!, ldecl.toExpr)
    else if ty.isAppOfArity ``LE.le 4 then
      let a := ty.getAppArgs
      let elhs := a[2]!; let erhs := a[3]!
      if elhs.isAppOfArity ``ofDual 2 && erhs.isAppOfArity ``Array.getD 4 then
        let ra := erhs.getAppArgs
        if (← withTransparency .reducible (isDefEq ra[1]! stDffs)) then
          if let some idx ← getNatLit? ra[2]! then
            let la := elhs.getAppArgs
            dualMap := dualMap.insert idx (la[0]!, la[1]!, ldecl.toExpr)
  let netExpr := mkConst ``serviceNetlist
  let inExpr := mkApp2 (mkConst ``svcInputs) rstExpr rxExpr
  let seedExpr := mkApp3 (mkConst ``seedAll) netExpr stExpr inExpr
  let wExpr := mkApp3 (mkConst ``evalCombAll) netExpr stExpr seedExpr
  let bit4Ty := mkConst ``Bit4
  let bit4X := mkConst ``Bit4.x
  let mut mvarId ← getMainGoal
  for j in [:specs.size] do
    let sp := specs[j]!
    let jLit := mkNatLit j
    let hjTy := mkAppN (mkConst ``LT.lt [0]) #[mkConst ``Nat, mkConst ``instLTNat, jLit,
      mkAppN (mkConst ``Array.size [0]) #[mkConst ``DffPinSpec, specsExpr]]
    if let some (vExpr, hqExpr) := eqMap[sp.idx]? then
      let hjPf ← mvarId.withContext (mkDecideProof hjTy)
      let pf := mkAppN (mkConst ``dffSpec_q_wire_of_eq)
        #[specsExpr, hSpecsExpr, jLit, hjPf, stExpr, hshExpr, rstExpr, rxExpr, vExpr, hqExpr]
      let eqTy := mkAppN (mkConst ``Eq [1]) #[bit4Ty,
        mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, wExpr, mkNatLit sp.q, bit4X],
        mkApp (mkConst ``Bit4.ofBool) vExpr]
      let (_, m') ← mvarId.assert (Name.mkSimple s!"hw_{sp.q}") eqTy pf >>= fun m => m.intro1P
      mvarId := m'
    else if let some (vExpr, kExpr, hqExpr) := dualMap[sp.idx]? then
      let hjPf ← mvarId.withContext (mkDecideProof hjTy)
      let pf := mkAppN (mkConst ``dffSpec_q_wire_of_dual)
        #[specsExpr, hSpecsExpr, jLit, hjPf, stExpr, hshExpr, rstExpr, rxExpr, vExpr, kExpr, hqExpr]
      let leTy := mkAppN (mkConst ``LE.le [0]) #[bit4Ty, mkConst ``Bit4.instLE,
        mkApp2 (mkConst ``ofDual) vExpr kExpr,
        mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, wExpr, mkNatLit sp.q, bit4X]]
      let (_, m') ← mvarId.assert (Name.mkSimple s!"hd_{sp.q}") leTy pf >>= fun m => m.intro1P
      mvarId := m'
  replaceMainGoal [mvarId]

/-- After `unroll_cone_2state`, emit next-state `Bool` bindings `nxt_<idx>` and proofs
    `hnxt_<idx> : (stepSeqEdge serviceNetlist roms st preW false).dffs.getD <idx> .x = Bit4.ofBool nxt_<idx>`
    for every DFF in `specs` whose `q`, `d`, `ce`, `ctrl` are 2-state in scope! -/
elab "step_dff_2state " hSpecsId:ident romsId:ident stId:ident rstId:ident rxId:ident : tactic => withMainContext do
  let hSpecsExpr ← elabTerm hSpecsId none
  let romsExpr ← elabTerm romsId none
  let stExpr ← elabTerm stId none
  let rstExpr ← elabTerm rstId none
  let rxExpr ← elabTerm rxId none
  let netExpr := mkConst ``serviceNetlist
  let preWExpr := mkApp3 (mkConst ``evalCombAll) netExpr stExpr
    (mkApp3 (mkConst ``seedAll) netExpr stExpr (mkApp2 (mkConst ``svcInputs) rstExpr rxExpr))
  let hSpecsTy ← instantiateMVars (← inferType hSpecsExpr)
  let some (_, lhs, _) := hSpecsTy.eq?
    | throwError "step_dff_2state: expected `checkDffSpecs serviceNetlist specs = true`"
  let specsExpr := lhs.getAppArgs[1]!
  let specs : Array DffPinSpec ← unsafe evalExpr (Array DffPinSpec)
    (mkApp (mkConst ``Array [0]) (mkConst ``DffPinSpec)) specsExpr
  let wireMap ← collectLeafWires preWExpr
  let stDffs := mkApp (mkConst ``CircuitState.dffs) stExpr
  let mut dffMap : Std.HashMap Nat (Expr × Expr) := {}
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if let some (_, elhs, erhs) := ty.eq? then
      if erhs.isAppOfArity ``Bit4.ofBool 1 && elhs.isAppOfArity ``Array.getD 4 then
        let a := elhs.getAppArgs
        if (← withTransparency .reducible (isDefEq a[1]! stDffs)) then
          if let some idx ← getNatLit? a[2]! then
            dffMap := dffMap.insert idx (erhs.appArg!, ldecl.toExpr)
  let boolTy := mkConst ``Bool
  let bit4Ty := mkConst ``Bit4
  let bit4X := mkConst ``Bit4.x
  let trueLit := mkBoolLit true
  let falseLit := mkBoolLit false
  let nextStExpr := mkAppN (mkConst ``stepSeqEdge)
    #[mkConst ``serviceNetlist, romsExpr, stExpr, preWExpr, falseLit]
  let nextDffsExpr := mkApp (mkConst ``CircuitState.dffs) nextStExpr
  let mkBoolIte (c t e : Expr) : Expr :=
    mkAppN (mkConst ``ite [1]) #[boolTy, mkApp3 (mkConst ``Eq [1]) boolTy c trueLit,
      mkApp2 (mkConst ``instDecidableEqBool) c trueLit, t, e]
  let mut mvarId ← getMainGoal
  for j in [:specs.size] do
    let sp := specs[j]!
    let some (vq, hq) := dffMap[sp.idx]? | continue
    let some (vd, hd) := wireMap[sp.d]? | continue
    let some (vce, hce) := wireMap[sp.ce]? | continue
    let some (vctrl, hctrl) := wireMap[sp.ctrl]? | continue
    let jLit := mkNatLit j
    let hjTy := mkAppN (mkConst ``LT.lt [0]) #[mkConst ``Nat, mkConst ``instLTNat, jLit,
      mkAppN (mkConst ``Array.size [0]) #[mkConst ``DffPinSpec, specsExpr]]
    let hjPf ← mvarId.withContext (mkDecideProof hjTy)
    let (lemmaName, isSetLit, kindCtor) := match sp.kind with
      | .dffre => (``dffSpec_next_ofBool_dffre, falseLit, ``DffKind.dffre)
      | .dffse => (``dffSpec_next_ofBool_dffse, trueLit,  ``DffKind.dffse)
      | .dffce => (``dffSpec_next_ofBool_dffce, falseLit, ``DffKind.dffce)
      | .dffpe => (``dffSpec_next_ofBool_dffpe, trueLit,  ``DffKind.dffpe)
    let hkPf := mkAppN (mkConst ``Eq.refl [1]) #[mkConst ``DffKind, mkConst kindCtor]
    let rhs := mkBoolIte vctrl isSetLit (mkBoolIte vce vd vq)
    let (vf, m1) ← mvarId.define (Name.mkSimple s!"nxt_{sp.idx}") boolTy rhs >>= fun m => m.intro1P
    let vExpr := mkFVar vf
    let pf := mkAppN (mkConst lemmaName)
      #[specsExpr, hSpecsExpr, jLit, hjPf, hkPf, romsExpr, stExpr, preWExpr,
        vq, vd, vce, vctrl, hq, hd, hce, hctrl]
    let eqTy := mkAppN (mkConst ``Eq [1]) #[bit4Ty,
      mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, nextDffsExpr, mkNatLit sp.idx, bit4X],
      mkApp (mkConst ``Bit4.ofBool) vExpr]
    let (_, m2) ← m1.assert (Name.mkSimple s!"hnxt_{sp.idx}") eqTy pf >>= fun m => m.intro1P
    mvarId := m2
  replaceMainGoal [mvarId]

/-- Unpack all `wireBitsEq W wids bv` and `wireBitsDual W wids bv k` hypotheses in the local context
    into individual `hw_<wid>` / `hd_<wid>` hypotheses! -/
elab "unpack_wire_bits" : tactic => withMainContext do
  let mut mvarId ← getMainGoal
  let lctx ← getLCtx
  let bit4Ty := mkConst ``Bit4
  let bit4X := mkConst ``Bit4.x
  let mut toAdd : Array (Name × Expr × Expr) := #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``wireBitsEq 4 then
      let args := ty.getAppArgs
      let wExpr := args[0]!; let widsExpr := args[1]!; let nExpr := args[2]!; let bvExpr := args[3]!
      let some n ← getNatLit? nExpr | continue
      let wids : Array Nat ← unsafe evalExpr (Array Nat) (mkApp (mkConst ``Array [0]) (mkConst ``Nat)) widsExpr
      for k in [:n] do
        let wid := wids.getD k 0
        let kLit := mkNatLit k
        let widLit := mkNatLit wid
        let hkPf ← mkDecideProof (mkAppN (mkConst ``LT.lt [0]) #[mkConst ``Nat, mkConst ``instLTNat, kLit, nExpr])
        let hwidPf ← mkDecideProof (mkAppN (mkConst ``Eq [1]) #[mkConst ``Nat,
          mkAppN (mkConst ``Array.getD [0]) #[mkConst ``Nat, widsExpr, kLit, mkNatLit 0], widLit])
        let pf := mkAppN (mkConst ``wireBitsEq_get) #[wExpr, widsExpr, nExpr, bvExpr, ldecl.toExpr, kLit, hkPf, widLit, hwidPf]
        let valExpr := mkAppN (mkConst ``BitVec.getLsbD) #[nExpr, bvExpr, kLit]
        let eqTy := mkAppN (mkConst ``Eq [1]) #[bit4Ty,
          mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, wExpr, widLit, bit4X],
          mkApp (mkConst ``Bit4.ofBool) valExpr]
        toAdd := toAdd.push (Name.mkSimple s!"hw_{wid}", eqTy, pf)
    else if ty.isAppOfArity ``wireBitsDual 5 then
      let args := ty.getAppArgs
      let wExpr := args[0]!; let widsExpr := args[1]!; let nExpr := args[2]!; let bvExpr := args[3]!; let kExpr := args[4]!
      let some n ← getNatLit? nExpr | continue
      let wids : Array Nat ← unsafe evalExpr (Array Nat) (mkApp (mkConst ``Array [0]) (mkConst ``Nat)) widsExpr
      for k in [:n] do
        let wid := wids.getD k 0
        let kLit := mkNatLit k
        let widLit := mkNatLit wid
        let hkPf ← mkDecideProof (mkAppN (mkConst ``LT.lt [0]) #[mkConst ``Nat, mkConst ``instLTNat, kLit, nExpr])
        let hwidPf ← mkDecideProof (mkAppN (mkConst ``Eq [1]) #[mkConst ``Nat,
          mkAppN (mkConst ``Array.getD [0]) #[mkConst ``Nat, widsExpr, kLit, mkNatLit 0], widLit])
        let pf := mkAppN (mkConst ``wireBitsDual_get) #[wExpr, widsExpr, nExpr, bvExpr, kExpr, ldecl.toExpr, kLit, hkPf, widLit, hwidPf]
        let valExpr := mkAppN (mkConst ``BitVec.getLsbD) #[nExpr, bvExpr, kLit]
        let leTy := mkAppN (mkConst ``LE.le [0]) #[bit4Ty, mkConst ``Bit4.instLE,
          mkApp2 (mkConst ``ofDual) valExpr kExpr,
          mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, wExpr, widLit, bit4X]]
        toAdd := toAdd.push (Name.mkSimple s!"hd_{wid}", leTy, pf)
  for (nm, ty, pf) in toAdd do
    let (_, m') ← mvarId.assert nm ty pf >>= fun m => m.intro1P
    mvarId := m'
  replaceMainGoal [mvarId]

/-- After `unroll_cone_3state`, emit next-state bindings for every DFF in `specs`:
    - When `q, d, ce, ctrl` all have known `k = true` literal, uses the 1-Bool fast path (`hnxt_<idx>`).
    - Otherwise emits dual-rail `(dnxt_<idx>, dnxtk_<idx>)` with `hdnxt_<idx> : ofDual ... ≤ ...`. -/
elab "step_dff_3state " hSpecsId:ident romsId:ident stId:ident rstId:ident rxId:ident : tactic => withMainContext do
  let hSpecsExpr ← elabTerm hSpecsId none
  let romsExpr ← elabTerm romsId none
  let stExpr ← elabTerm stId none
  let rstExpr ← elabTerm rstId none
  let rxExpr ← elabTerm rxId none
  let netExpr := mkConst ``serviceNetlist
  let preWExpr := mkApp3 (mkConst ``evalCombAll) netExpr stExpr
    (mkApp3 (mkConst ``seedAll) netExpr stExpr (mkApp2 (mkConst ``svcInputs) rstExpr rxExpr))
  let hSpecsTy ← instantiateMVars (← inferType hSpecsExpr)
  let some (_, lhs, _) := hSpecsTy.eq?
    | throwError "step_dff_3state: expected `checkDffSpecs serviceNetlist specs = true`"
  let specsExpr := lhs.getAppArgs[1]!
  let specs : Array DffPinSpec ← unsafe evalExpr (Array DffPinSpec)
    (mkApp (mkConst ``Array [0]) (mkConst ``DffPinSpec)) specsExpr
  let wireMap ← collectDualLeafWires preWExpr
  let stDffs := mkApp (mkConst ``CircuitState.dffs) stExpr
  let mut dffMap : Std.HashMap Nat (Expr × Expr × Expr) := {}
  let trueLit := mkBoolLit true
  let falseLit := mkBoolLit false
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if let some (_, elhs, erhs) := ty.eq? then
      if erhs.isAppOfArity ``Bit4.ofBool 1 && elhs.isAppOfArity ``Array.getD 4 then
        let a := elhs.getAppArgs
        if (← withTransparency .reducible (isDefEq a[1]! stDffs)) then
          if let some idx ← getNatLit? a[2]! then
            let vE := erhs.appArg!
            dffMap := dffMap.insert idx (vE, trueLit, mkAppN (mkConst ``ofDual_of_eq) #[elhs, vE, ldecl.toExpr])
    else if ty.isAppOfArity ``LE.le 4 then
      let a := ty.getAppArgs
      let elhs := a[2]!; let erhs := a[3]!
      if elhs.isAppOfArity ``ofDual 2 && erhs.isAppOfArity ``Array.getD 4 then
        let ra := erhs.getAppArgs
        if (← withTransparency .reducible (isDefEq ra[1]! stDffs)) then
          if let some idx ← getNatLit? ra[2]! then
            let la := elhs.getAppArgs
            dffMap := dffMap.insert idx (la[0]!, la[1]!, ldecl.toExpr)
  let boolTy := mkConst ``Bool
  let bit4Ty := mkConst ``Bit4
  let bit4X := mkConst ``Bit4.x
  let nextStExpr := mkAppN (mkConst ``stepSeqEdge)
    #[netExpr, romsExpr, stExpr, preWExpr, falseLit]
  let nextDffsExpr := mkApp (mkConst ``CircuitState.dffs) nextStExpr
  let mkBoolIte (c t e : Expr) : Expr :=
    mkAppN (mkConst ``ite [1]) #[boolTy, mkApp3 (mkConst ``Eq [1]) boolTy c trueLit,
      mkApp2 (mkConst ``instDecidableEqBool) c trueLit, t, e]
  let lookupWire (wid : Nat) : Expr × Expr × Expr :=
    match wireMap[wid]? with
    | some p => p
    | none => (falseLit, falseLit, mkApp2 (mkConst ``ofDual_x) falseLit
        (mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, preWExpr, mkNatLit wid, bit4X]))
  let lookupDff (idx : Nat) : Expr × Expr × Expr :=
    match dffMap[idx]? with
    | some p => p
    | none => (falseLit, falseLit, mkApp2 (mkConst ``ofDual_x) falseLit
        (mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, stDffs, mkNatLit idx, bit4X]))
  let mut mvarId ← getMainGoal
  for j in [:specs.size] do
    let sp := specs[j]!
    let (vq, kq, hq) := lookupDff sp.idx
    let (vd, kd, hd) := lookupWire sp.d
    let (vce, kce, hce) := lookupWire sp.ce
    let (vctrl, kctrl, hctrl) := lookupWire sp.ctrl
    let jLit := mkNatLit j
    let hjTy := mkAppN (mkConst ``LT.lt [0]) #[mkConst ``Nat, mkConst ``instLTNat, jLit,
      mkAppN (mkConst ``Array.size [0]) #[mkConst ``DffPinSpec, specsExpr]]
    let hjPf ← mvarId.withContext (mkDecideProof hjTy)
    let (eqLemma, dualLemma, isSetLit, kindCtor) := match sp.kind with
      | .dffre => (``dffSpec_next_ofBool_dffre, ``dffSpec_next_dual_dffre, falseLit, ``DffKind.dffre)
      | .dffse => (``dffSpec_next_ofBool_dffse, ``dffSpec_next_dual_dffse, trueLit,  ``DffKind.dffse)
      | .dffce => (``dffSpec_next_ofBool_dffce, ``dffSpec_next_dual_dffce, falseLit, ``DffKind.dffce)
      | .dffpe => (``dffSpec_next_ofBool_dffpe, ``dffSpec_next_dual_dffpe, trueLit,  ``DffKind.dffpe)
    let hkPf := mkAppN (mkConst ``Eq.refl [1]) #[mkConst ``DffKind, mkConst kindCtor]
    if isTrueLit kq && isTrueLit kd && isTrueLit kce && isTrueLit kctrl then
      let rhs := mkBoolIte vctrl isSetLit (mkBoolIte vce vd vq)
      let (vf, m1) ← mvarId.define (Name.mkSimple s!"nxt_{sp.idx}") boolTy rhs >>= fun m => m.intro1P
      let vExpr := mkFVar vf
      let hqEq := mkAppN (mkConst ``eq_of_ofDual_le) #[vq, mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, stDffs, mkNatLit sp.idx, bit4X], hq]
      let hdEq := mkAppN (mkConst ``eq_of_ofDual_le) #[vd, mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, preWExpr, mkNatLit sp.d, bit4X], hd]
      let hceEq := mkAppN (mkConst ``eq_of_ofDual_le) #[vce, mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, preWExpr, mkNatLit sp.ce, bit4X], hce]
      let hctrlEq := mkAppN (mkConst ``eq_of_ofDual_le) #[vctrl, mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, preWExpr, mkNatLit sp.ctrl, bit4X], hctrl]
      let pf := mkAppN (mkConst eqLemma)
        #[specsExpr, hSpecsExpr, jLit, hjPf, hkPf, romsExpr, stExpr, preWExpr,
          vq, vd, vce, vctrl, hqEq, hdEq, hceEq, hctrlEq]
      let eqTy := mkAppN (mkConst ``Eq [1]) #[bit4Ty,
        mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, nextDffsExpr, mkNatLit sp.idx, bit4X],
        mkApp (mkConst ``Bit4.ofBool) vExpr]
      let (_, m2) ← m1.assert (Name.mkSimple s!"hnxt_{sp.idx}") eqTy pf >>= fun m => m.intro1P
      mvarId := m2
    else
      let rhsV := mkAppN (mkConst ``dDffNextV) #[isSetLit, vq, vd, vce, vctrl]
      let rhsK := mkAppN (mkConst ``dDffNextK) #[isSetLit, vq, kq, vd, kd, vce, kce, vctrl, kctrl]
      let (vf, m1) ← mvarId.define (Name.mkSimple s!"dnxt_{sp.idx}") boolTy rhsV >>= fun m => m.intro1P
      let (kf, m2) ← m1.define (Name.mkSimple s!"dnxtk_{sp.idx}") boolTy rhsK >>= fun m => m.intro1P
      let vExpr := mkFVar vf
      let kExpr := mkFVar kf
      let pf := mkAppN (mkConst dualLemma)
        #[specsExpr, hSpecsExpr, jLit, hjPf, hkPf, romsExpr, stExpr, preWExpr,
          vq, kq, vd, kd, vce, kce, vctrl, kctrl, hq, hd, hce, hctrl]
      let leTy := mkAppN (mkConst ``LE.le [0]) #[bit4Ty, mkConst ``Bit4.instLE,
        mkApp2 (mkConst ``ofDual) vExpr kExpr,
        mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, nextDffsExpr, mkNatLit sp.idx, bit4X]]
      let (_, m3) ← m2.assert (Name.mkSimple s!"hdnxt_{sp.idx}") leTy pf >>= fun m => m.intro1P
      mvarId := m3
  replaceMainGoal [mvarId]

/-- Collected bit witness from the local context: either 2-state equality or 3-state dual-rail. -/
private inductive BitWitness
  | eq (val : Expr) (pf : Expr)
  | dual (val : Expr) (known : Expr) (pf : Expr)
  deriving Inhabited

private partial def mkBalancedAnd (props : Array Expr) (lo hi : Nat) : Expr :=
  if lo + 1 >= hi then props[lo]!
  else
    let mid := (lo + hi) / 2
    mkApp2 (mkConst ``And) (mkBalancedAnd props lo mid) (mkBalancedAnd props mid hi)

private partial def extractBalanced (lo hi : Nat) (h ty : Expr) (out : Array Expr) : Array Expr :=
  if lo + 1 >= hi then out.push h
  else
    let mid := (lo + hi) / 2
    let a := ty.appFn!.appArg!
    let b := ty.appArg!
    let hL := mkAppN (mkConst ``And.left) #[a, b, h]
    let hR := mkAppN (mkConst ``And.right) #[a, b, h]
    let out := extractBalanced lo mid hL a out
    extractBalanced mid hi hR b out

/-- Plan node for `reduce_bit_goals` so proof reconstruction is strictly O(N log N). -/
private inductive GoalPlan
  | andNode (aTy bTy : Expr) (l r : GoalPlan)
  | singleBit (arrExpr : Expr) (idx : Nat) (target : Expr) (wit : BitWitness) (propIdx : Nat)
  | singleDual (arrExpr : Expr) (idx : Nat) (target tk : Expr) (wit : BitWitness) (propIdx : Nat)
  | dffVec (stExpr idxsExpr nExpr bvExpr : Expr) (n : Nat) (bits : Array (Nat × Expr × BitWitness × Nat))
  | dffDualVec (stExpr idxsExpr nExpr bvExpr tkExpr : Expr) (n : Nat) (bits : Array (Nat × Expr × BitWitness × Nat))
  | wireVec (wExpr widsExpr nExpr bvExpr : Expr) (n : Nat) (bits : Array (Nat × Expr × BitWitness × Nat))

private partial def planBitGoal
    (lookupWit : Expr → Nat → MetaM BitWitness)
    (mkWitProp : BitWitness → Expr → Expr)
    (mkDualWitProp : BitWitness → Expr → Expr → Expr)
    (ty : Expr) (props : Array Expr) : MetaM (GoalPlan × Array Expr) := do
  let ty := (← instantiateMVars ty).consumeMData
  if ty.isAppOfArity ``And 2 then
    let aTy := ty.appFn!.appArg!
    let bTy := ty.appArg!
    let (pL, props) ← planBitGoal lookupWit mkWitProp mkDualWitProp aTy props
    let (pR, props) ← planBitGoal lookupWit mkWitProp mkDualWitProp bTy props
    return (.andNode aTy bTy pL pR, props)
  else if ty.isAppOfArity ``dffBitsEq 4 then
    let args := ty.getAppArgs
    let stE := args[0]!; let idxsE := args[1]!; let nE := args[2]!; let bvE := args[3]!
    let some n ← getNatLit? nE | throwError "reduce_bit_goals: non-literal width {nE}"
    let idxs : Array Nat ← unsafe evalExpr (Array Nat) (mkApp (mkConst ``Array [0]) (mkConst ``Nat)) idxsE
    let arrE := mkApp (mkConst ``CircuitState.dffs) stE
    let mut bits := #[]
    let mut props := props
    for k in [:n] do
      let idx := idxs.getD k 0
      let target := mkAppN (mkConst ``BitVec.getLsbD) #[nE, bvE, mkNatLit k]
      let wit ← lookupWit arrE idx
      let pIdx := props.size
      props := props.push (mkWitProp wit target)
      bits := bits.push (idx, target, wit, pIdx)
    return (.dffVec stE idxsE nE bvE n bits, props)
  else if ty.isAppOfArity ``dffBitsDual 5 then
    let args := ty.getAppArgs
    let stE := args[0]!; let idxsE := args[1]!; let nE := args[2]!; let bvE := args[3]!; let tkE := args[4]!
    let some n ← getNatLit? nE | throwError "reduce_bit_goals: non-literal width {nE}"
    let idxs : Array Nat ← unsafe evalExpr (Array Nat) (mkApp (mkConst ``Array [0]) (mkConst ``Nat)) idxsE
    let arrE := mkApp (mkConst ``CircuitState.dffs) stE
    let mut bits := #[]
    let mut props := props
    for k in [:n] do
      let idx := idxs.getD k 0
      let target := mkAppN (mkConst ``BitVec.getLsbD) #[nE, bvE, mkNatLit k]
      let wit ← lookupWit arrE idx
      let pIdx := props.size
      props := props.push (mkDualWitProp wit target tkE)
      bits := bits.push (idx, target, wit, pIdx)
    return (.dffDualVec stE idxsE nE bvE tkE n bits, props)
  else if ty.isAppOfArity ``wireBitsEq 4 then
    let args := ty.getAppArgs
    let wE := args[0]!; let widsE := args[1]!; let nE := args[2]!; let bvE := args[3]!
    let some n ← getNatLit? nE | throwError "reduce_bit_goals: non-literal width {nE}"
    let wids : Array Nat ← unsafe evalExpr (Array Nat) (mkApp (mkConst ``Array [0]) (mkConst ``Nat)) widsE
    let mut bits := #[]
    let mut props := props
    for k in [:n] do
      let wid := wids.getD k 0
      let target := mkAppN (mkConst ``BitVec.getLsbD) #[nE, bvE, mkNatLit k]
      let wit ← lookupWit wE wid
      let pIdx := props.size
      props := props.push (mkWitProp wit target)
      bits := bits.push (wid, target, wit, pIdx)
    return (.wireVec wE widsE nE bvE n bits, props)
  else if ty.isAppOfArity ``LE.le 4 then
    let a := ty.getAppArgs
    let lhs := a[2]!; let rhs := a[3]!
    if lhs.isAppOfArity ``ofDual 2 && rhs.isAppOfArity ``Array.getD 4 then
      let ra := rhs.getAppArgs
      let some idx ← getNatLit? ra[2]! | throwError "reduce_bit_goals: non-literal index {ra[2]!}"
      let la := lhs.getAppArgs
      let arrE := ra[1]!
      let wit ← lookupWit arrE idx
      let pIdx := props.size
      let props := props.push (mkDualWitProp wit la[0]! la[1]!)
      return (.singleDual arrE idx la[0]! la[1]! wit pIdx, props)
    else
      throwError "reduce_bit_goals: unsupported goal {ty}"
  else if let some (_, lhs, rhs) := ty.eq? then
    if rhs.isAppOfArity ``Bit4.ofBool 1 && lhs.isAppOfArity ``Array.getD 4 then
      let a := lhs.getAppArgs
      let some idx ← getNatLit? a[2]! | throwError "reduce_bit_goals: non-literal index {a[2]!}"
      let arrE := a[1]!
      let target := rhs.appArg!
      let wit ← lookupWit arrE idx
      let pIdx := props.size
      let props := props.push (mkWitProp wit target)
      return (.singleBit arrE idx target wit pIdx, props)
    else
      throwError "reduce_bit_goals: unsupported goal {ty}"
  else
    throwError "reduce_bit_goals: unsupported goal {ty}"

/-- Reduce any conjunction of `dffBitsEq`, `wireBitsEq`, and single-bit
    `arr.getD idx .x = Bit4.ofBool target` goals into ONE balanced conjunction of pure `Bool`
    equalities ready for `clear_netlist_hyps; bv_decide`! -/
elab "reduce_bit_goals" : tactic => withMainContext do
  let mvarId ← getMainGoal
  let goalTy ← instantiateMVars (← mvarId.getType)
  -- Collect all `Array.getD arr idx .x = Bit4.ofBool v` and `ofDual v k ≤ Array.getD arr idx .x`
  let mut buckets : Array (Expr × Std.HashMap Nat BitWitness) := #[]
  let lctx ← getLCtx
  let findOrAddBucket (bs : Array (Expr × Std.HashMap Nat BitWitness)) (arrE : Expr) :
      MetaM (Nat × Array (Expr × Std.HashMap Nat BitWitness)) := do
    for i in [:bs.size] do
      if (← withTransparency .reducible (isDefEq bs[i]!.1 arrE)) then
        return (i, bs)
    return (bs.size, bs.push (arrE, {}))
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if let some (_, lhs, rhs) := ty.eq? then
      if rhs.isAppOfArity ``Bit4.ofBool 1 && lhs.isAppOfArity ``Array.getD 4 then
        let a := lhs.getAppArgs
        if let some idx ← getNatLit? a[2]! then
          let (bi, bs') ← findOrAddBucket buckets a[1]!
          buckets := bs'.modify bi fun (e, m) => (e, m.insert idx (.eq rhs.appArg! ldecl.toExpr))
    else if ty.isAppOfArity ``LE.le 4 then
      let a := ty.getAppArgs
      let lhs := a[2]!; let rhs := a[3]!
      if lhs.isAppOfArity ``ofDual 2 && rhs.isAppOfArity ``Array.getD 4 then
        let ra := rhs.getAppArgs
        if let some idx ← getNatLit? ra[2]! then
          let la := lhs.getAppArgs
          let (bi, bs') ← findOrAddBucket buckets ra[1]!
          buckets := bs'.modify bi fun (e, m) =>
            -- Prefer existing exact 2-state eq if present, else store dual
            match m[idx]? with
            | some (.eq _ _) => (e, m)
            | _ => (e, m.insert idx (.dual la[0]! la[1]! ldecl.toExpr))
  let lookupWit (arrE : Expr) (idx : Nat) : MetaM BitWitness := do
    for (candE, m) in buckets do
      if (← withTransparency .reducible (isDefEq candE arrE)) then
        if let some w := m[idx]? then
          return w
    throwError "reduce_bit_goals: no witness in context for ({arrE}).getD {idx} .x"
  let boolTy := mkConst ``Bool
  let trueLit := mkBoolLit true
  let mkBoolEq (a b : Expr) : Expr := mkAppN (mkConst ``Eq [1]) #[boolTy, a, b]
  let mkWitProp (wit : BitWitness) (target : Expr) : Expr :=
    match wit with
    | .eq v _ => mkBoolEq v target
    | .dual v k _ =>
      if isTrueLit k then mkBoolEq v target
      else mkApp2 (mkConst ``And) (mkBoolEq k trueLit) (mkBoolEq v target)
  let mkBeqBool (a b : Expr) : Expr :=
    mkAppN (mkConst ``BEq.beq [0]) #[boolTy,
      mkApp2 (mkConst ``instBEqOfDecidableEq [0]) boolTy (mkConst ``instDecidableEqBool), a, b]
  let mkDualWitProp (wit : BitWitness) (target tk : Expr) : Expr :=
    let notTk := mkApp (mkConst ``Bool.not) tk
    let rhs := match wit with
      | .eq v _ => mkBeqBool v target
      | .dual v k _ =>
        if isTrueLit k then mkBeqBool v target
        else mkApp2 (mkConst ``Bool.and) k (mkBeqBool v target)
    mkBoolEq (mkApp2 (mkConst ``Bool.or) notTk rhs) trueLit
  let (plan, props) ← planBitGoal lookupWit mkWitProp mkDualWitProp goalTy #[]
  if props.isEmpty then
    throwError "reduce_bit_goals: empty goal"
  let bigProp := mkBalancedAnd props 0 props.size
  let gMVar ← mkFreshExprSyntheticOpaqueMVar bigProp
  let pfs := extractBalanced 0 props.size gMVar bigProp #[]
  let bit4Ty := mkConst ``Bit4
  let bit4X := mkConst ``Bit4.x
  let mkSinglePf (arrE : Expr) (idx : Nat) (target : Expr) (wit : BitWitness) (pIdx : Nat) : Expr :=
    let aExpr := mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, arrE, mkNatLit idx, bit4X]
    let p := pfs[pIdx]!
    match wit with
    | .eq v h => mkAppN (mkConst ``eq_ofBool_of_eq) #[aExpr, v, target, h, p]
    | .dual v k h =>
      if isTrueLit k then
        mkAppN (mkConst ``eq_ofBool_of_dual) #[aExpr, v, trueLit, target, h,
          mkAppN (mkConst ``Eq.refl [1]) #[boolTy, trueLit], p]
      else
        let hk := mkAppN (mkConst ``And.left) #[mkBoolEq k trueLit, mkBoolEq v target, p]
        let hv := mkAppN (mkConst ``And.right) #[mkBoolEq k trueLit, mkBoolEq v target, p]
        mkAppN (mkConst ``eq_ofBool_of_dual) #[aExpr, v, k, target, h, hk, hv]
  let mkSingleDualPf (arrE : Expr) (idx : Nat) (target tk : Expr) (wit : BitWitness) (pIdx : Nat) : Expr :=
    let aExpr := mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, arrE, mkNatLit idx, bit4X]
    let p := pfs[pIdx]!
    match wit with
    | .eq v h => mkAppN (mkConst ``dual_of_eq_bool) #[aExpr, v, target, tk, h, p]
    | .dual v k h =>
      if isTrueLit k then
        let hEq := mkAppN (mkConst ``eq_of_ofDual_le) #[v, aExpr, h]
        mkAppN (mkConst ``dual_of_eq_bool) #[aExpr, v, target, tk, hEq, p]
      else
        mkAppN (mkConst ``dual_of_dual_bool) #[aExpr, v, k, target, tk, h, p]
  let rec buildPf : GoalPlan → Expr
    | .andNode aTy bTy l r => mkAppN (mkConst ``And.intro) #[aTy, bTy, buildPf l, buildPf r]
    | .singleBit arrE idx target wit pIdx => mkSinglePf arrE idx target wit pIdx
    | .singleDual arrE idx target tk wit pIdx => mkSingleDualPf arrE idx target tk wit pIdx
    | .dffVec stE idxsE nE bvE n bits =>
      let arrE := mkApp (mkConst ``CircuitState.dffs) stE
      let acc := Id.run do
        let mut acc := mkConst ``True.intro
        for k in [:n] do
          let (idx, target, wit, pIdx) := bits[k]!
          let headPf := mkSinglePf arrE idx target wit pIdx
          let headTy := mkAppN (mkConst ``Eq [1]) #[bit4Ty,
            mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, arrE,
              mkAppN (mkConst ``Array.getD [0]) #[mkConst ``Nat, idxsE, mkNatLit k, mkNatLit 0], bit4X],
            mkApp (mkConst ``Bit4.ofBool) target]
          let tailTy := mkAppN (mkConst ``dffBitsCheck) #[stE, idxsE, nE, bvE, mkNatLit k]
          acc := mkAppN (mkConst ``And.intro) #[headTy, tailTy, headPf, acc]
        return acc
      mkAppN (mkConst ``dffBitsEq_of_check) #[stE, idxsE, nE, bvE, acc]
    | .dffDualVec stE idxsE nE bvE tkE n bits =>
      let arrE := mkApp (mkConst ``CircuitState.dffs) stE
      let acc := Id.run do
        let mut acc := mkConst ``True.intro
        for k in [:n] do
          let (idx, target, wit, pIdx) := bits[k]!
          let headPf := mkSingleDualPf arrE idx target tkE wit pIdx
          let headTy := mkAppN (mkConst ``LE.le [0]) #[bit4Ty, mkConst ``Bit4.instLE,
            mkApp2 (mkConst ``ofDual) target tkE,
            mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, arrE,
              mkAppN (mkConst ``Array.getD [0]) #[mkConst ``Nat, idxsE, mkNatLit k, mkNatLit 0], bit4X]]
          let tailTy := mkAppN (mkConst ``dffBitsDualCheck) #[stE, idxsE, nE, bvE, tkE, mkNatLit k]
          acc := mkAppN (mkConst ``And.intro) #[headTy, tailTy, headPf, acc]
        return acc
      mkAppN (mkConst ``dffBitsDual_of_check) #[stE, idxsE, nE, bvE, tkE, acc]
    | .wireVec wE widsE nE bvE n bits =>
      let acc := Id.run do
        let mut acc := mkConst ``True.intro
        for k in [:n] do
          let (wid, target, wit, pIdx) := bits[k]!
          let headPf := mkSinglePf wE wid target wit pIdx
          let headTy := mkAppN (mkConst ``Eq [1]) #[bit4Ty,
            mkAppN (mkConst ``Array.getD [0]) #[bit4Ty, wE,
              mkAppN (mkConst ``Array.getD [0]) #[mkConst ``Nat, widsE, mkNatLit k, mkNatLit 0], bit4X],
            mkApp (mkConst ``Bit4.ofBool) target]
          let tailTy := mkAppN (mkConst ``wireBitsCheck) #[wE, widsE, nE, bvE, mkNatLit k]
          acc := mkAppN (mkConst ``And.intro) #[headTy, tailTy, headPf, acc]
        return acc
      mkAppN (mkConst ``wireBitsEq_of_check) #[wE, widsE, nE, bvE, acc]
  mvarId.assign (buildPf plan)
  replaceMainGoal [gMVar.mvarId!]

/-- Clear every non-`let` hypothesis whose type mentions `CircuitState`, `Bit4`, `Netlist`,
    `CombCell`, `Array`, or `StateShape`, leaving ONLY pure `Bool`/`BitVec` variables and
    `let`-bound cone wires (`v_*`, `dv_*`, `dk_*`, `nxt_*`) so `bv_decide` never touches
    `serviceNetlist`! -/
elab "clear_netlist_hyps" : tactic => withMainContext do
  let mut mvarId ← getMainGoal
  let lctx ← getLCtx
  let mut toClear : Array FVarId := #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    if ldecl.isLet then continue
    let ty ← instantiateMVars ldecl.type
    let mut dirty := false
    for c in ty.getUsedConstants do
      if c == ``CircuitState || c == ``Bit4 || c == ``Netlist || c == ``CombCell ||
         c == ``StateShape || c == ``CombCellEq || c == ``dffBitsEq || c == ``dffBitsDual ||
         c == ``wireBitsEq || c == ``wireBitsDual || c == ``ofDual || c == ``serviceNetlist || c == ``Array then
        dirty := true
        break
    if dirty then
      toClear := toClear.push ldecl.fvarId
  -- Clear in reverse order so dependent hyps are cleared before their dependencies
  for fvarId in toClear.reverse do
    try
      mvarId ← mvarId.clear fvarId
    catch _ => pure ()
  replaceMainGoal [mvarId]

end MetaTactic

end Stories260k.Proof.ConeEngine
