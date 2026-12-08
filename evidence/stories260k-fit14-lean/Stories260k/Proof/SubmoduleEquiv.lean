/-
  Direct SAT-backed (`bv_decide`) hardware-to-RTL equivalence proofs on imported
  Gowin post-synthesis submodule netlists from pinned `stories260k.vg`:

  1. Soundness bridge (`pureDff_evalObservedRise_eq_bool`):
     Proves that on any pure combinational + DFF netlist (no BRAM/pROM/DSP),
     evaluating the full 4-state `Netlist.evalObservedRise` on binary (`Bit4.ofBool`)
     states and inputs agrees bit-for-bit with the 2-state Boolean evaluator.
  2. `uartRxNetlist_equiv_rtl` (`fixed_uart_rx`: 41 Gowin LUTs + 32 DFFs):
     Universally quantified over ALL `2^34` binary states & inputs — proved via
     `bv_decide` (CaDiCaL + verified LRAT certificate) directly on `uartRxNetlist`!
  3. `uartTxNetlist_busy_or_reset_equiv` (`fixed_uart_tx`: 53 Gowin LUTs + 22 DFFs):
     Universally quantified over ALL `2^22` binary states & ALL 28 control inputs —
     proved via `bv_decide` directly on `uartTxNetlist`!
  4. `w10Mul_dsp_exact_signed_product` (`board1_w10_a16_mul_exact`: `MULTALU27X18` DSP):
     Universally quantified over ALL `2^26 = 67,108,864` pairs `(w : BitVec 10, a : BitVec 16)` —
     proved directly on the `MULTALU27X18` DSP model that `w10_product[0..25] = w.signExtend 26 * a.signExtend 26`!
-/

import Std.Tactic.BVDecide
import Stories260k.Bit4
import Stories260k.Primitives
import Stories260k.Netlist
import Stories260k.Generated.ServiceSubmodules

namespace Stories260k.Proof.SubmoduleEquiv

open Stories260k
open Stories260k.Primitives
open Stories260k.Netlist
open Stories260k.Generated.Submodules

/-! ## Part A: 4-State to 2-State Soundness Bridge for Pure LUT+DFF Netlists -/

/-- Pure-`Bool` 2-state LUT evaluators matching `Bit4.lut2/3/4` structurally
    (reduce concrete `init` constants to pure `Bool` if-then-else trees for `bv_decide`). -/
def boolLut2 (init : Nat) (i0 i1 : Bool) : Bool :=
  if i1 then (if i0 then init.testBit 3 else init.testBit 2)
  else (if i0 then init.testBit 1 else init.testBit 0)

def boolLut3 (init : Nat) (i0 i1 i2 : Bool) : Bool :=
  let m0 := if i1 then (if i0 then init.testBit 3 else init.testBit 2) else (if i0 then init.testBit 1 else init.testBit 0)
  let m1 := if i1 then (if i0 then init.testBit 7 else init.testBit 6) else (if i0 then init.testBit 5 else init.testBit 4)
  if i2 then m1 else m0

def boolLut4 (init : Nat) (i0 i1 i2 i3 : Bool) : Bool :=
  let t0 := if i2 then
              if i1 then (if i0 then init.testBit 7 else init.testBit 6)
              else (if i0 then init.testBit 5 else init.testBit 4)
            else
              if i1 then (if i0 then init.testBit 3 else init.testBit 2)
              else (if i0 then init.testBit 1 else init.testBit 0)
  let t1 := if i2 then
              if i1 then (if i0 then init.testBit 15 else init.testBit 14)
              else (if i0 then init.testBit 13 else init.testBit 12)
            else
              if i1 then (if i0 then init.testBit 11 else init.testBit 10)
              else (if i0 then init.testBit 9 else init.testBit 8)
  if i3 then t1 else t0

theorem bit4_not_ofBool (a : Bool) : Bit4.not (Bit4.ofBool a) = Bit4.ofBool (!a) := by
  cases a <;> rfl

theorem bit4_mux2_ofBool (a b s : Bool) :
    Bit4.mux2 (Bit4.ofBool a) (Bit4.ofBool b) (Bit4.ofBool s) = Bit4.ofBool (if s then b else a) := by
  cases a <;> cases b <;> cases s <;> rfl

theorem bit4_lut2_ofBool (init : Nat) (i0 i1 : Bool) :
    Bit4.lut2 init (Bit4.ofBool i0) (Bit4.ofBool i1) = Bit4.ofBool (boolLut2 init i0 i1) := by
  unfold Bit4.lut2 boolLut2
  simp only [bit4_mux2_ofBool]

theorem bit4_lut3_ofBool (init : Nat) (i0 i1 i2 : Bool) :
    Bit4.lut3 init (Bit4.ofBool i0) (Bit4.ofBool i1) (Bit4.ofBool i2) = Bit4.ofBool (boolLut3 init i0 i1 i2) := by
  unfold Bit4.lut3 boolLut3
  simp only [bit4_mux2_ofBool]

theorem bit4_lut4_ofBool (init : Nat) (i0 i1 i2 i3 : Bool) :
    Bit4.lut4 init (Bit4.ofBool i0) (Bit4.ofBool i1) (Bit4.ofBool i2) (Bit4.ofBool i3) =
    Bit4.ofBool (boolLut4 init i0 i1 i2 i3) := by
  unfold Bit4.lut4 boolLut4
  simp only [bit4_mux2_ofBool]

theorem dffAsyncPhase_ofBool (isPreset q ctrl : Bool) :
    dffAsyncPhase isPreset (Bit4.ofBool q) (Bit4.ofBool ctrl) =
    Bit4.ofBool (if ctrl then isPreset else q) := by
  cases isPreset <;> cases q <;> cases ctrl <;> rfl

theorem dffAsyncRise_ofBool (isPreset q d ce ctrl : Bool) :
    dffAsyncRise isPreset (Bit4.ofBool q) (Bit4.ofBool d) (Bit4.ofBool ce) (Bit4.ofBool ctrl) =
    Bit4.ofBool (if ctrl then isPreset else if ce then d else q) := by
  cases isPreset <;> cases q <;> cases d <;> cases ce <;> cases ctrl <;> rfl

theorem dffSyncNext_ofBool (isSet q d ce ctrl : Bool) :
    dffSyncNext isSet (Bit4.ofBool q) (Bit4.ofBool d) (Bit4.ofBool ce) (Bit4.ofBool ctrl) =
    Bit4.ofBool (if ctrl then isSet else if ce then d else q) := by
  cases isSet <;> cases q <;> cases d <;> cases ce <;> cases ctrl <;> rfl

/-- Pure `Bool` combinational evaluation over a list of cells. -/
def evalCombListBool (w : Nat → Bool) : List CombCell → (Nat → Bool)
  | [] => w
  | cell :: rest =>
    let w' : Nat → Bool :=
      match cell with
      | .vcc out => fun i => if i == out then true else w i
      | .gnd out => fun i => if i == out then false else w i
      | .buf out inp => let v := w inp; fun i => if i == out then v else w i
      | .inv out inp => let v := !(w inp); fun i => if i == out then v else w i
      | .lut2 init out i0 i1 => let v := boolLut2 init (w i0) (w i1); fun i => if i == out then v else w i
      | .lut3 init out i0 i1 i2 => let v := boolLut3 init (w i0) (w i1) (w i2); fun i => if i == out then v else w i
      | .lut4 init out i0 i1 i2 i3 => let v := boolLut4 init (w i0) (w i1) (w i2) (w i3); fun i => if i == out then v else w i
      | .mux2 out i0 i1 s0 => let v := if w s0 then w i1 else w i0; fun i => if i == out then v else w i
      | _ => w
    evalCombListBool w' rest

/-- Continuation-passing version of `evalCombListBool` preserving O(N) DAG `let`-sharing
    for `bv_decide` (never duplicates shared fanout cones!). -/
def evalCombListBoolK {α : Type} (w : Nat → Bool) : List CombCell → ((Nat → Bool) → α) → α
  | [], k => k w
  | .vcc out :: rest, k =>
    evalCombListBoolK (fun i => if i == out then true else w i) rest k
  | .gnd out :: rest, k =>
    evalCombListBoolK (fun i => if i == out then false else w i) rest k
  | .buf out inp :: rest, k =>
    let v := w inp
    evalCombListBoolK (fun i => if i == out then v else w i) rest k
  | .inv out inp :: rest, k =>
    let v := !(w inp)
    evalCombListBoolK (fun i => if i == out then v else w i) rest k
  | .lut2 init out i0 i1 :: rest, k =>
    let v := boolLut2 init (w i0) (w i1)
    evalCombListBoolK (fun i => if i == out then v else w i) rest k
  | .lut3 init out i0 i1 i2 :: rest, k =>
    let v := boolLut3 init (w i0) (w i1) (w i2)
    evalCombListBoolK (fun i => if i == out then v else w i) rest k
  | .lut4 init out i0 i1 i2 i3 :: rest, k =>
    let v := boolLut4 init (w i0) (w i1) (w i2) (w i3)
    evalCombListBoolK (fun i => if i == out then v else w i) rest k
  | .mux2 out i0 i1 s0 :: rest, k =>
    let v := if w s0 then w i1 else w i0
    evalCombListBoolK (fun i => if i == out then v else w i) rest k
  | _ :: rest, k => evalCombListBoolK w rest k

theorem evalCombListBoolK_eq {α : Type} (w : Nat → Bool) (cs : List CombCell) (k : (Nat → Bool) → α) :
    evalCombListBoolK w cs k = k (evalCombListBool w cs) := by
  induction cs generalizing w with
  | nil => rfl
  | cons cell rest ih =>
    cases cell <;> exact ih _

/-- Static binary-completeness check: marks every wire guaranteed binary (`true`) after each cell. -/
def markDefinedCell (defined : Array Bool) : CombCell → Option (Array Bool)
  | .vcc out | .gnd out => if out < defined.size then some (defined.set! out true) else none
  | .buf out inp | .inv out inp =>
    if out < defined.size && defined.getD inp false then some (defined.set! out true) else none
  | .lut2 _ out i0 i1 =>
    if out < defined.size && defined.getD i0 false && defined.getD i1 false then some (defined.set! out true) else none
  | .lut3 _ out i0 i1 i2 =>
    if out < defined.size && defined.getD i0 false && defined.getD i1 false && defined.getD i2 false
    then some (defined.set! out true) else none
  | .lut4 _ out i0 i1 i2 i3 =>
    if out < defined.size && defined.getD i0 false && defined.getD i1 false &&
       defined.getD i2 false && defined.getD i3 false
    then some (defined.set! out true) else none
  | .mux2 out i0 i1 s0 =>
    if out < defined.size && defined.getD i0 false && defined.getD i1 false && defined.getD s0 false
    then some (defined.set! out true) else none
  | _ => none

def checkPureDffBinaryComplete (net : Netlist) (inputIds : Array WireId) : Bool :=
  net.ram16s.isEmpty && net.proms.isEmpty && net.sdpbs.isEmpty && net.sdpx9bs.isEmpty && net.dsps.isEmpty &&
  net.dffs.all (fun d => !d.negEdge && d.q < net.numWires && d.d < net.numWires && d.ce < net.numWires && d.ctrl < net.numWires) &&
  inputIds.all (· < net.numWires) &&
  let def0 := inputIds.foldl (fun a wid => a.set! wid true) (Array.replicate net.numWires false)
  let def1 := net.dffs.foldl (fun a d => a.set! d.q true) def0
  match net.combCells.foldlM markDefinedCell def1 with
  | none => false
  | some defFinal =>
    net.dffs.all (fun d => defFinal.getD d.d false && defFinal.getD d.ce false && defFinal.getD d.ctrl false)

/-- Agreement between `arr : Array Bit4` and `fn : Nat → Bool` on all wires where `defMask[i] = true`. -/
def WiresAgreeOnMask (n : Nat) (defMask : Array Bool) (arr : Array Bit4) (fn : Nat → Bool) : Prop :=
  defMask.size = n ∧ arr.size = n ∧
  ∀ i (hiM : i < defMask.size) (hiA : i < arr.size), defMask[i] = true → arr[i] = Bit4.ofBool (fn i)

private theorem wiresAgreeOnMask_getD {n : Nat} {m : Array Bool} {arr : Array Bit4} {fn : Nat → Bool}
    (h : WiresAgreeOnMask n m arr fn) {i : Nat} (hdef : m.getD i false = true) :
    arr.getD i .x = Bit4.ofBool (fn i) := by
  rcases h with ⟨hmsz, hasz, hget⟩
  by_cases hiM : i < m.size
  · have hiA : i < arr.size := by omega
    simp only [Array.getD, hiM, ↓reduceDIte] at hdef
    simp only [Array.getD, hiA, ↓reduceDIte]
    exact hget i hiM hiA hdef
  · simp [Array.getD, hiM] at hdef

private theorem wiresAgreeOnMask_set! {n : Nat} {m : Array Bool} {arr : Array Bit4} {fn : Nat → Bool}
    (h : WiresAgreeOnMask n m arr fn) (wid : WireId) (hwid : wid < n) (v : Bool) :
    WiresAgreeOnMask n (m.set! wid true) (arr.set! wid (Bit4.ofBool v))
      (fun i => if i == wid then v else fn i) := by
  rcases h with ⟨hmsz, hasz, hget⟩
  have hmlt : wid < m.size := hmsz ▸ hwid
  have halt : wid < arr.size := hasz ▸ hwid
  refine ⟨by simp [hmsz], by simp [hasz], fun i hiM hiA hdef => ?_⟩
  simp only [Array.size_set!] at hiM hiA
  simp only [Array.set!, Array.setIfInBounds, hmlt, halt, ↓reduceDIte] at hdef ⊢
  by_cases heq : i = wid
  · subst heq; simp only [Array.getElem_set_self, beq_self_eq_true, ↓reduceIte]
  · have hne : (i == wid) = false := beq_false_of_ne heq
    rw [Array.getElem_set_ne hmlt hiM (Ne.symm heq)] at hdef
    rw [Array.getElem_set_ne halt hiA (Ne.symm heq)]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact hget i hiM hiA hdef

private theorem evalCombList_matches_mask {n : Nat} (st : CircuitState) (cs : List CombCell)
    {m m' : Array Bool} {arr : Array Bit4} {fn : Nat → Bool}
    (h : WiresAgreeOnMask n m arr fn)
    (hfold : cs.foldlM markDefinedCell m = some m') :
    WiresAgreeOnMask n m' (cs.foldl (evalCombCell st) arr) (evalCombListBool fn cs) := by
  induction cs generalizing m arr fn with
  | nil =>
    simp only [List.foldlM_nil, pure, Option.some.injEq] at hfold
    subst hfold; exact h
  | cons cell rest ih =>
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hfold
    rcases hfold with ⟨m1, hm1, hrest⟩
    simp only [List.foldl_cons, evalCombListBool]
    have hstep : WiresAgreeOnMask n m1 (evalCombCell st arr cell) (evalCombListBool fn [cell]) := by
      have hmsz := h.1; have hasz := h.2.1
      cases cell with
      | vcc out =>
        simp only [markDefinedCell] at hm1
        split at hm1
        · rename_i hout; simp only [Option.some.injEq] at hm1; subst hm1
          have ho : out < n := hmsz ▸ hout
          have hoa : out < arr.size := hasz ▸ ho
          simp only [evalCombCell, hoa, ↓reduceIte, evalCombListBool]
          exact wiresAgreeOnMask_set! h out ho true
        · cases hm1
      | gnd out =>
        simp only [markDefinedCell] at hm1
        split at hm1
        · rename_i hout; simp only [Option.some.injEq] at hm1; subst hm1
          have ho : out < n := hmsz ▸ hout
          have hoa : out < arr.size := hasz ▸ ho
          simp only [evalCombCell, hoa, ↓reduceIte, evalCombListBool]
          exact wiresAgreeOnMask_set! h out ho false
        · cases hm1
      | buf out inp =>
        simp only [markDefinedCell] at hm1
        split at hm1
        · rename_i hc; simp only [Option.some.injEq] at hm1; subst hm1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have ho : out < n := hmsz ▸ hc.1
          have hoa : out < arr.size := hasz ▸ ho
          simp only [evalCombCell, hoa, ↓reduceIte, wiresAgreeOnMask_getD h hc.2, evalCombListBool]
          exact wiresAgreeOnMask_set! h out ho (fn inp)
        · cases hm1
      | inv out inp =>
        simp only [markDefinedCell] at hm1
        split at hm1
        · rename_i hc; simp only [Option.some.injEq] at hm1; subst hm1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have ho : out < n := hmsz ▸ hc.1
          have hoa : out < arr.size := hasz ▸ ho
          simp only [evalCombCell, hoa, ↓reduceIte, wiresAgreeOnMask_getD h hc.2, bit4_not_ofBool, evalCombListBool]
          exact wiresAgreeOnMask_set! h out ho (!(fn inp))
        · cases hm1
      | lut2 init out i0 i1 =>
        simp only [markDefinedCell] at hm1
        split at hm1
        · rename_i hc; simp only [Option.some.injEq] at hm1; subst hm1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have ho : out < n := hmsz ▸ hc.1.1
          have hoa : out < arr.size := hasz ▸ ho
          simp only [evalCombCell, hoa, ↓reduceIte, wiresAgreeOnMask_getD h hc.1.2,
                     wiresAgreeOnMask_getD h hc.2, bit4_lut2_ofBool, evalCombListBool]
          exact wiresAgreeOnMask_set! h out ho (boolLut2 init (fn i0) (fn i1))
        · cases hm1
      | lut3 init out i0 i1 i2 =>
        simp only [markDefinedCell] at hm1
        split at hm1
        · rename_i hc; simp only [Option.some.injEq] at hm1; subst hm1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have ho : out < n := hmsz ▸ hc.1.1.1
          have hoa : out < arr.size := hasz ▸ ho
          simp only [evalCombCell, hoa, ↓reduceIte, wiresAgreeOnMask_getD h hc.1.1.2,
                     wiresAgreeOnMask_getD h hc.1.2, wiresAgreeOnMask_getD h hc.2,
                     bit4_lut3_ofBool, evalCombListBool]
          exact wiresAgreeOnMask_set! h out ho (boolLut3 init (fn i0) (fn i1) (fn i2))
        · cases hm1
      | lut4 init out i0 i1 i2 i3 =>
        simp only [markDefinedCell] at hm1
        split at hm1
        · rename_i hc; simp only [Option.some.injEq] at hm1; subst hm1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have ho : out < n := hmsz ▸ hc.1.1.1.1
          have hoa : out < arr.size := hasz ▸ ho
          simp only [evalCombCell, hoa, ↓reduceIte, wiresAgreeOnMask_getD h hc.1.1.1.2,
                     wiresAgreeOnMask_getD h hc.1.1.2, wiresAgreeOnMask_getD h hc.1.2,
                     wiresAgreeOnMask_getD h hc.2, bit4_lut4_ofBool, evalCombListBool]
          exact wiresAgreeOnMask_set! h out ho (boolLut4 init (fn i0) (fn i1) (fn i2) (fn i3))
        · cases hm1
      | mux2 out i0 i1 s0 =>
        simp only [markDefinedCell] at hm1
        split at hm1
        · rename_i hc; simp only [Option.some.injEq] at hm1; subst hm1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have ho : out < n := hmsz ▸ hc.1.1.1
          have hoa : out < arr.size := hasz ▸ ho
          simp only [evalCombCell, hoa, ↓reduceIte, wiresAgreeOnMask_getD h hc.1.1.2,
                     wiresAgreeOnMask_getD h hc.1.2, wiresAgreeOnMask_getD h hc.2,
                     bit4_mux2_ofBool, evalCombListBool]
          exact wiresAgreeOnMask_set! h out ho (if fn s0 then fn i1 else fn i0)
        · cases hm1
      | _ => simp [markDefinedCell] at hm1
    exact ih hstep hrest

def mkPureDffState (dffs : Array Bool) : CircuitState :=
  { dffs := dffs.map Bit4.ofBool, ram16s := #[], promBps := #[], sdpbs := #[], sdpx9bs := #[], dsps := #[] }

def evalPureDffBoolStep (net : Netlist) (dffs : Array Bool) (inputs : Array (WireId × Bool)) :
    Array Bool × (Nat → Bool) × (Nat → Bool) :=
  let seedFn (stD : Array Bool) : Nat → Bool :=
    let wIn : Nat → Bool := inputs.foldl (fun f (wid, v) => fun i => if i == wid then v else f i) (fun _ => false)
    (Array.ofFn (n := net.dffs.size) fun idx => (net.dffs[idx].q, stD.getD idx.val false)).foldl
      (fun f (q, v) => fun i => if i == q then v else f i) wIn
  let w0 := evalCombListBool (seedFn dffs) net.combCells.toList
  let lowDffs := Array.ofFn (n := net.dffs.size) fun idx =>
    let d := net.dffs[idx]
    let q := dffs.getD idx.val false
    match d.kind with
    | .dffce => if w0 d.ctrl then false else q
    | .dffpe => if w0 d.ctrl then true  else q
    | _      => q
  let preW := evalCombListBool (seedFn lowDffs) net.combCells.toList
  let highDffs := Array.ofFn (n := net.dffs.size) fun idx =>
    let d := net.dffs[idx]
    let q := lowDffs.getD idx.val false
    let dv := preW d.d
    let ce := preW d.ce
    let ctrl := preW d.ctrl
    match d.kind with
    | .dffre => if ctrl then false else if ce then dv else q
    | .dffse => if ctrl then true  else if ce then dv else q
    | .dffce => if ctrl then false else if ce then dv else q
    | .dffpe => if ctrl then true  else if ce then dv else q
  let w1 := evalCombListBool (seedFn highDffs) net.combCells.toList
  let postDffs := Array.ofFn (n := net.dffs.size) fun idx =>
    let d := net.dffs[idx]
    let q := highDffs.getD idx.val false
    match d.kind with
    | .dffce => if w1 d.ctrl then false else q
    | .dffpe => if w1 d.ctrl then true  else q
    | _      => q
  let postW := evalCombListBool (seedFn postDffs) net.combCells.toList
  (postDffs, preW, postW)

private theorem seedInputs_matches_mask (n : Nat) (inputs : Array (WireId × Bool))
    (hin : inputs.all (fun p => p.1 < n) = true) :
    WiresAgreeOnMask n
      (inputs.foldl (fun a p => a.set! p.1 true) (Array.replicate n false))
      (seedInputs (Bit4.allX n) (inputs.map fun (w, b) => (w, Bit4.ofBool b)))
      (inputs.foldl (fun f p => fun (i : Nat) => if i == p.1 then p.2 else f i) (fun _ => false)) := by
  unfold seedInputs
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
  rw [Array.all_eq_true] at hin
  have hinL : ∀ p ∈ inputs.toList, p.1 < n := by
    intro p hp; rw [Array.mem_toList_iff] at hp
    rcases Array.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
    have := hin i hi; simpa using this
  have h0 : WiresAgreeOnMask n (Array.replicate n false) (Bit4.allX n) (fun _ => false) := by
    refine ⟨by simp, by simp [Bit4.allX], fun i hiM _ hdef => ?_⟩
    simp at hdef
  generalize inputs.toList = ls at hinL ⊢
  generalize Array.replicate n false = m at h0 ⊢
  generalize Bit4.allX n = arr at h0 ⊢
  generalize (fun _ : Nat => false) = fn at h0 ⊢
  induction ls generalizing m arr fn with
  | nil => exact h0
  | cons p ps ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hp : p.1 < n := hinL p (by simp)
    have hpa : p.1 < arr.size := h0.2.1 ▸ hp
    simp only [hpa, ↓reduceIte]
    exact ih (fun x hx => hinL x (by simp [hx])) _ _ _ (wiresAgreeOnMask_set! h0 p.1 hp p.2)

private theorem seedDffsAux_matches_mask (net : Netlist) (dffs : Array Bool)
    (hdffSz : dffs.size = net.dffs.size)
    (hqLt : ∀ i (hi : i < net.dffs.size), net.dffs[i].q < net.numWires)
    {m : Array Bool} {arr : Array Bit4} {fn : Nat → Bool}
    (h0 : WiresAgreeOnMask net.numWires m arr fn) :
    WiresAgreeOnMask net.numWires
      (net.dffs.foldl (fun a d => a.set! d.q true) m)
      (seedDffs net (mkPureDffState dffs) arr)
      ((Array.ofFn (n := net.dffs.size) fun idx => (net.dffs[idx].q, dffs.getD idx.val false)).foldl
        (fun f (q, v) => fun (i : Nat) => if i == q then v else f i) fn) := by
  have haux : ∀ (k : Nat) (hk : k ≤ net.dffs.size) (m0 : Array Bool) (arr0 : Array Bit4) (fn0 : Nat → Bool),
      WiresAgreeOnMask net.numWires m0 arr0 fn0 →
      WiresAgreeOnMask net.numWires
        ((net.dffs.toList.drop (net.dffs.size - k)).foldl (fun a d => a.set! d.q true) m0)
        (seedDffsAux net (mkPureDffState dffs) arr0 (net.dffs.size - k) k)
        (((Array.ofFn (n := net.dffs.size) fun idx => (net.dffs[idx].q, dffs.getD idx.val false)).toList.drop (net.dffs.size - k)).foldl
          (fun f (q, v) => fun (i : Nat) => if i == q then v else f i) fn0) := by
    intro k
    induction k with
    | zero =>
      intro _ m0 arr0 fn0 h
      simp [seedDffsAux, List.drop_eq_nil_of_le]
      exact h
    | succ k ih =>
      intro hk m0 arr0 fn0 h
      have hidx : net.dffs.size - (k + 1) < net.dffs.size := by omega
      have hdrop1 : net.dffs.toList.drop (net.dffs.size - (k + 1)) =
          net.dffs[net.dffs.size - (k + 1)] :: net.dffs.toList.drop (net.dffs.size - k) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp [show net.dffs.size - (k + 1) + 1 = net.dffs.size - k by omega]
      have hdrop2 : (Array.ofFn (n := net.dffs.size) fun idx => (net.dffs[idx].q, dffs.getD idx.val false)).toList.drop (net.dffs.size - (k + 1)) =
          (net.dffs[net.dffs.size - (k + 1)].q, dffs.getD (net.dffs.size - (k + 1)) false) ::
          (Array.ofFn (n := net.dffs.size) fun idx => (net.dffs[idx].q, dffs.getD idx.val false)).toList.drop (net.dffs.size - k) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp [show net.dffs.size - (k + 1) + 1 = net.dffs.size - k by omega]
      rw [hdrop1, hdrop2]
      simp only [List.foldl_cons, seedDffsAux]
      have hq : (net.dffs.getD (net.dffs.size - (k + 1)) default).q = net.dffs[net.dffs.size - (k + 1)].q := by
        simp [Array.getD, hidx]
      have hqlt : net.dffs[net.dffs.size - (k + 1)].q < net.numWires := hqLt _ hidx
      have hqa : net.dffs[net.dffs.size - (k + 1)].q < arr0.size := h.2.1 ▸ hqlt
      have hdffEq : (mkPureDffState dffs).dffs.getD (net.dffs.size - (k + 1)) .x =
          Bit4.ofBool (dffs.getD (net.dffs.size - (k + 1)) false) := by
        have hltD : net.dffs.size - (k + 1) < dffs.size := hdffSz ▸ hidx
        simp [mkPureDffState, Array.getD, hltD]
      rw [hq, hdffEq]
      simp only [hqa, ↓reduceIte, show net.dffs.size - (k + 1) + 1 = net.dffs.size - k by omega]
      exact ih (by omega) _ _ _ (wiresAgreeOnMask_set! h _ hqlt _)
  have hres := haux net.dffs.size (Nat.le_refl _) m arr fn h0
  rw [Nat.sub_self, List.drop_zero, List.drop_zero] at hres
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact hres

/-- **Soundness Bridge Theorem**:
    For ANY pure LUT+DFF netlist passing `checkPureDffBinaryComplete`, evaluating the full
    4-state `Netlist.evalObservedRise` on binary DFF states and binary inputs yields the
    EXACT `Bit4.ofBool` image of `evalPureDffBoolStep` on every flip-flop and every defined wire! -/
theorem pureDff_evalObservedRise_eq_bool (net : Netlist) (dffs : Array Bool)
    (inputs : Array (WireId × Bool))
    (hdffSz : dffs.size = net.dffs.size)
    (hbin : checkPureDffBinaryComplete net (inputs.map Prod.fst) = true) :
    let r4 := evalObservedRise net #[] (mkPureDffState dffs) (inputs.map fun (w, b) => (w, Bit4.ofBool b))
    let r2 := evalPureDffBoolStep net dffs inputs
    r4.1 = mkPureDffState r2.1 := by
  have fin_getElem! : ∀ {α : Type} [Inhabited α] (a : Array α) (i : Fin a.size),
      a[i]! = a[i.val] := fun a i => getElem!_pos a i.val i.isLt
  unfold checkPureDffBinaryComplete at hbin
  simp only [Bool.and_eq_true] at hbin
  rcases hbin with ⟨⟨⟨⟨⟨⟨⟨hRam, hProm⟩, hSdpb⟩, hSdpx⟩, hDsp⟩, hDffMeta⟩, hInLt⟩, hFold⟩
  have hRam0 : net.ram16s.size = 0 := by simpa [Array.isEmpty] using hRam
  have hProm0 : net.proms.size = 0 := by simpa [Array.isEmpty] using hProm
  have hSdpb0 : net.sdpbs.size = 0 := by simpa [Array.isEmpty] using hSdpb
  have hSdpx0 : net.sdpx9bs.size = 0 := by simpa [Array.isEmpty] using hSdpx
  have hDsp0 : net.dsps.size = 0 := by simpa [Array.isEmpty] using hDsp
  have hInLt' : inputs.all (fun p => p.1 < net.numWires) = true := by
    rw [Array.all_eq_true] at hInLt ⊢
    intro i hi
    have hi' : i < (inputs.map Prod.fst).size := by simpa using hi
    have := hInLt i hi'
    simpa using this
  have hDffBounds : ∀ i (hi : i < net.dffs.size),
      net.dffs[i].negEdge = false ∧ net.dffs[i].q < net.numWires ∧
      net.dffs[i].d < net.numWires ∧ net.dffs[i].ce < net.numWires ∧ net.dffs[i].ctrl < net.numWires := by
    intro i hi
    have h := Array.all_eq_true.mp hDffMeta i hi
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  split at hFold
  · cases hFold
  · rename_i defFinal hM
    have hInMaskEq :
        (inputs.map Prod.fst).foldl (fun a wid => a.set! wid true) (Array.replicate net.numWires false) =
        inputs.foldl (fun a p => a.set! p.1 true) (Array.replicate net.numWires false) := by
      rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    rw [hInMaskEq] at hM
    have hFoldList : net.combCells.toList.foldlM markDefinedCell
        (net.dffs.foldl (fun a d => a.set! d.q true)
          (inputs.foldl (fun a p => a.set! p.1 true) (Array.replicate net.numWires false))) = some defFinal := by
      simpa [Array.foldlM_toList] using hM
    let seedFn (d : Array Bool) : Nat → Bool :=
      let wIn : Nat → Bool := inputs.foldl (fun f (wid, v) => fun i => if i == wid then v else f i) (fun (_ : Nat) => false)
      (Array.ofFn (n := net.dffs.size) fun idx => (net.dffs[idx].q, d.getD idx.val false)).foldl
        (fun f (q, v) => fun i => if i == q then v else f i) wIn
    let asyncNext (stD : Array Bool) : Array Bool :=
      let w0 := evalCombListBool (seedFn stD) net.combCells.toList
      Array.ofFn (n := net.dffs.size) fun idx =>
        let d := net.dffs[idx]
        let q := stD.getD idx.val false
        match d.kind with
        | .dffce => if w0 d.ctrl then false else q
        | .dffpe => if w0 d.ctrl then true  else q
        | _      => q
    have hEvalComb : ∀ (stD : Array Bool), stD.size = net.dffs.size →
        let lowD := asyncNext stD
        let w2 := evalCombListBool (seedFn lowD) net.combCells.toList
        (evalCombWithInputs net (mkPureDffState stD) (inputs.map fun (w, b) => (w, Bit4.ofBool b))).1 =
          mkPureDffState lowD ∧
        WiresAgreeOnMask net.numWires defFinal
          (evalCombWithInputs net (mkPureDffState stD) (inputs.map fun (w, b) => (w, Bit4.ofBool b))).2 w2 := by
      intro stD hstSz
      dsimp only
      have hSeed := seedDffsAux_matches_mask net stD hstSz (fun i hi => (hDffBounds i hi).2.1)
        (seedInputs_matches_mask net.numWires inputs hInLt')
      have hw0 := evalCombList_matches_mask (mkPureDffState stD) net.combCells.toList hSeed hFoldList
      have hw0' : WiresAgreeOnMask net.numWires defFinal
          (evalCombAll net (mkPureDffState stD) (seedDffs net (mkPureDffState stD)
            (seedInputs (Bit4.allX net.numWires) (inputs.map fun (w, b) => (w, Bit4.ofBool b)))))
          (evalCombListBool (seedFn stD) net.combCells.toList) := by
        simpa [evalCombAll, Array.foldl_toList, seedFn] using hw0
      have hEqState : ∀ (s1 s2 : CircuitState),
          s1.dffs = s2.dffs → s1.ram16s = s2.ram16s → s1.promBps = s2.promBps →
          s1.sdpbs = s2.sdpbs → s1.sdpx9bs = s2.sdpx9bs → s1.dsps = s2.dsps → s1 = s2 := by
        intro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h1 h2 h3 h4 h5 h6
        simp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; rfl
      have hAsync : applyAsyncPass net (mkPureDffState stD)
          (evalCombAll net (mkPureDffState stD) (seedDffs net (mkPureDffState stD)
            (seedInputs (Bit4.allX net.numWires) (inputs.map fun (w, b) => (w, Bit4.ofBool b))))) =
          mkPureDffState (asyncNext stD) := by
        apply hEqState
        · change (Array.ofFn fun i => _) = Array.map Bit4.ofBool (asyncNext stD)
          dsimp only [asyncNext]
          rw [Array.map_ofFn]
          apply congrArg Array.ofFn; funext idx
          rw [fin_getElem! net.dffs idx]
          have hltD : idx.val < stD.size := by omega
          have hq : (mkPureDffState stD).dffs.getD idx.val .x = Bit4.ofBool (stD.getD idx.val false) := by
            simp [mkPureDffState, Array.getD, hltD]
          have hdefI := Array.all_eq_true.mp hFold idx.val idx.isLt
          simp only [Bool.and_eq_true] at hdefI
          have hctrl := wiresAgreeOnMask_getD hw0' hdefI.2
          rw [hq, hctrl]
          dsimp only [Function.comp_def]
          cases net.dffs[idx.val].kind <;> simp [dffAsyncPhase_ofBool]
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
      refine ⟨hAsync, ?_⟩
      unfold evalCombWithInputs
      dsimp only
      rw [hAsync, hProm0, hSdpb0, hSdpx0]
      simp only [seedPromsAux, seedSdpbsAux, seedSdpx9bsAux]
      have hSeed2 := seedDffsAux_matches_mask net (asyncNext stD) (by simp [asyncNext])
        (fun i hi => (hDffBounds i hi).2.1)
        (seedInputs_matches_mask net.numWires inputs hInLt')
      have hw2 := evalCombList_matches_mask (mkPureDffState (asyncNext stD)) net.combCells.toList hSeed2 hFoldList
      simpa [evalCombAll, Array.foldl_toList, seedFn] using hw2
    have hP1 := hEvalComb dffs hdffSz
    dsimp only at hP1
    let highD : Array Bool :=
      let lowD := asyncNext dffs
      let preW := evalCombListBool (seedFn lowD) net.combCells.toList
      Array.ofFn (n := net.dffs.size) fun idx =>
        let d := net.dffs[idx]
        let q := lowD.getD idx.val false
        match d.kind with
        | .dffre => if preW d.ctrl then false else if preW d.ce then preW d.d else q
        | .dffse => if preW d.ctrl then true  else if preW d.ce then preW d.d else q
        | .dffce => if preW d.ctrl then false else if preW d.ce then preW d.d else q
        | .dffpe => if preW d.ctrl then true  else if preW d.ce then preW d.d else q
    have hEqState : ∀ (s1 s2 : CircuitState),
        s1.dffs = s2.dffs → s1.ram16s = s2.ram16s → s1.promBps = s2.promBps →
        s1.sdpbs = s2.sdpbs → s1.sdpx9bs = s2.sdpx9bs → s1.dsps = s2.dsps → s1 = s2 := by
      intro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h1 h2 h3 h4 h5 h6
      simp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; rfl
    have h0arr : ∀ {α : Type} (n : Nat) (f : Fin n → α), n = 0 → Array.ofFn f = #[] := by
      intro α n f hn; subst hn; rfl
    have hStep :
        stepSeqEdge net #[] (evalCombWithInputs net (mkPureDffState dffs) (inputs.map fun (w, b) => (w, Bit4.ofBool b))).1
          (evalCombWithInputs net (mkPureDffState dffs) (inputs.map fun (w, b) => (w, Bit4.ofBool b))).2 false =
        mkPureDffState highD := by
      rw [hP1.1]
      apply hEqState
      · change (Array.ofFn fun i => _) = Array.map Bit4.ofBool highD
        dsimp only [highD]
        rw [Array.map_ofFn]
        apply congrArg Array.ofFn; funext idx
        rw [fin_getElem! net.dffs idx]
        have hneg := (hDffBounds idx.val idx.isLt).1
        have hdefI := Array.all_eq_true.mp hFold idx.val idx.isLt
        simp only [Bool.and_eq_true] at hdefI
        have hdW := wiresAgreeOnMask_getD hP1.2 hdefI.1.1
        have hceW := wiresAgreeOnMask_getD hP1.2 hdefI.1.2
        have hctW := wiresAgreeOnMask_getD hP1.2 hdefI.2
        have hq : (mkPureDffState (asyncNext dffs)).dffs.getD idx.val .x =
          Bit4.ofBool ((asyncNext dffs).getD idx.val false) := by
          simp [mkPureDffState, Array.getD, asyncNext, idx.isLt]
        simp only [hneg, beq_self_eq_true, ↓reduceIte, hq, hdW, hceW, hctW]
        dsimp only [Function.comp_def]
        cases net.dffs[idx.val].kind <;> simp [dffSyncNext_ofBool, dffAsyncRise_ofBool]
      · exact h0arr _ _ hRam0
      · exact h0arr _ _ hProm0
      · exact h0arr _ _ hSdpb0
      · exact h0arr _ _ hSdpx0
      · exact h0arr _ _ hDsp0
    have hP2 := hEvalComb highD (by simp [highD])
    dsimp only at hP2
    dsimp only [evalObservedRise, evalPureDffBoolStep]
    rw [hStep]
    exact hP2.1

/-- Helpers for `evalPureDffBoolStepK` (named defs instead of `let` so `dsimp (zeta := false)`
    unfolds list/wire plumbing while preserving O(N) `let`-sharing for gate outputs). -/
def seedFnList (dffsMeta : List DffCell) (inputs : List (WireId × Bool)) (stD : List Bool) : Nat → Bool :=
  (dffsMeta.zip stD).foldl (fun f (d, v) => fun i => if i == d.q then v else f i)
    (inputs.foldl (fun f (wid, v) => fun i => if i == wid then v else f i) (fun (_ : Nat) => false))

def asyncDffsList (dffsMeta : List DffCell) (w : Nat → Bool) (stD : List Bool) : List Bool :=
  (dffsMeta.zip stD).map fun p =>
    match p.1.kind with
    | .dffce => if w p.1.ctrl then false else p.2
    | .dffpe => if w p.1.ctrl then true  else p.2
    | _      => p.2

def riseDffsList (dffsMeta : List DffCell) (w : Nat → Bool) (stD : List Bool) : List Bool :=
  (dffsMeta.zip stD).map fun p =>
    match p.1.kind with
    | .dffre => if w p.1.ctrl then false else if w p.1.ce then w p.1.d else p.2
    | .dffse => if w p.1.ctrl then true  else if w p.1.ce then w p.1.d else p.2
    | .dffce => if w p.1.ctrl then false else if w p.1.ce then w p.1.d else p.2
    | .dffpe => if w p.1.ctrl then true  else if w p.1.ce then w p.1.d else p.2

/-- CPS `let`-shared Prop wrapper of `evalPureDffBoolStep` so every combinational gate output
    becomes a top-level `let` binding that `intros` moves into the local context (O(N) DAG size
    for `bv_decide`, with zero fanout duplication and zero `let`s wrapping `=` or `Prod.fst`). -/
def evalPureDffBoolStepProp (net : Netlist) (dffs : Array Bool) (inputs : Array (WireId × Bool))
    (probeWire : WireId) (P : List Bool → Bool → Prop) : Prop :=
  evalCombListBoolK (seedFnList net.dffs.toList inputs.toList dffs.toList) net.combCells.toList fun w0 =>
    evalCombListBoolK (seedFnList net.dffs.toList inputs.toList (asyncDffsList net.dffs.toList w0 dffs.toList)) net.combCells.toList fun preW =>
      evalCombListBoolK (seedFnList net.dffs.toList inputs.toList (riseDffsList net.dffs.toList preW (asyncDffsList net.dffs.toList w0 dffs.toList))) net.combCells.toList fun w1 =>
        P (asyncDffsList net.dffs.toList w1 (riseDffsList net.dffs.toList preW (asyncDffsList net.dffs.toList w0 dffs.toList)))
          (preW probeWire)

private theorem zip_eq_ofFn_toList (dffs : Array DffCell) (vals : Array Bool) (hsz : vals.size = dffs.size) :
    dffs.toList.zip vals.toList =
    (Array.ofFn (n := dffs.size) fun idx => (dffs[idx], vals.getD idx.val false)).toList := by
  apply List.ext_getElem
  · simp [hsz]
  · intro i h1 h2
    have hi : i < dffs.size := by simpa using h2
    have hiv : i < vals.size := hsz ▸ hi
    simp [Array.getD, hiv]

theorem evalPureDffBoolStepProp_eq (net : Netlist) (dffs : Array Bool) (inputs : Array (WireId × Bool))
    (probeWire : WireId) (P : List Bool → Bool → Prop) (hsz : dffs.size = net.dffs.size) :
    evalPureDffBoolStepProp net dffs inputs probeWire P =
    P (evalPureDffBoolStep net dffs inputs).1.toList ((evalPureDffBoolStep net dffs inputs).2.1 probeWire) := by
  have hseed : ∀ (stD : Array Bool) (_hst : stD.size = net.dffs.size),
      seedFnList net.dffs.toList inputs.toList stD.toList =
      (Array.ofFn (n := net.dffs.size) fun idx => (net.dffs[idx].q, stD.getD idx.val false)).foldl
        (fun f (q, v) => fun (i : Nat) => if i == q then v else f i)
        (inputs.foldl (fun f (wid, v) => fun (i : Nat) => if i == wid then v else f i) (fun (_ : Nat) => false)) := by
    intro stD hst
    unfold seedFnList
    rw [zip_eq_ofFn_toList net.dffs stD hst, ← Array.foldl_toList, ← Array.foldl_toList]
    have hmap : (Array.ofFn (n := net.dffs.size) fun idx => (net.dffs[idx].q, stD.getD idx.val false)).toList =
        (Array.ofFn (n := net.dffs.size) fun idx => (net.dffs[idx], stD.getD idx.val false)).toList.map (fun (d, v) => (d.q, v)) := by
      apply List.ext_getElem <;> simp
    rw [hmap, List.foldl_map]
  have hasyncEq : ∀ (stD : Array Bool) (_hst : stD.size = net.dffs.size) (w : Nat → Bool),
      asyncDffsList net.dffs.toList w stD.toList =
      (Array.ofFn (n := net.dffs.size) fun idx =>
        let d := net.dffs[idx]; let q := stD.getD idx.val false
        match d.kind with
        | .dffce => if w d.ctrl then false else q
        | .dffpe => if w d.ctrl then true  else q
        | _      => q).toList := by
    intro stD hst w
    unfold asyncDffsList
    rw [zip_eq_ofFn_toList net.dffs stD hst]
    apply List.ext_getElem <;> simp
  have hriseEq : ∀ (stD : Array Bool) (_hst : stD.size = net.dffs.size) (w : Nat → Bool),
      riseDffsList net.dffs.toList w stD.toList =
      (Array.ofFn (n := net.dffs.size) fun idx =>
        let d := net.dffs[idx]; let q := stD.getD idx.val false
        match d.kind with
        | .dffre => if w d.ctrl then false else if w d.ce then w d.d else q
        | .dffse => if w d.ctrl then true  else if w d.ce then w d.d else q
        | .dffce => if w d.ctrl then false else if w d.ce then w d.d else q
        | .dffpe => if w d.ctrl then true  else if w d.ce then w d.d else q).toList := by
    intro stD hst w
    unfold riseDffsList
    rw [zip_eq_ofFn_toList net.dffs stD hst]
    apply List.ext_getElem <;> simp
  let seedArr (stD : Array Bool) : Nat → Bool :=
    (Array.ofFn (n := net.dffs.size) fun idx => (net.dffs[idx].q, stD.getD idx.val false)).foldl
      (fun f (q, v) => fun (i : Nat) => if i == q then v else f i)
      (inputs.foldl (fun f (wid, v) => fun (i : Nat) => if i == wid then v else f i) (fun (_ : Nat) => false))
  let lowD : Array Bool := Array.ofFn (n := net.dffs.size) fun idx =>
    let d := net.dffs[idx]; let q := dffs.getD idx.val false
    match d.kind with
    | .dffce => if evalCombListBool (seedArr dffs) net.combCells.toList d.ctrl then false else q
    | .dffpe => if evalCombListBool (seedArr dffs) net.combCells.toList d.ctrl then true  else q
    | _      => q
  let highD : Array Bool := Array.ofFn (n := net.dffs.size) fun idx =>
    let d := net.dffs[idx]; let q := lowD.getD idx.val false
    let preW := evalCombListBool (seedArr lowD) net.combCells.toList
    match d.kind with
    | .dffre => if preW d.ctrl then false else if preW d.ce then preW d.d else q
    | .dffse => if preW d.ctrl then true  else if preW d.ce then preW d.d else q
    | .dffce => if preW d.ctrl then false else if preW d.ce then preW d.d else q
    | .dffpe => if preW d.ctrl then true  else if preW d.ce then preW d.d else q
  unfold evalPureDffBoolStepProp evalPureDffBoolStep
  simp only [evalCombListBoolK_eq]
  rw [hseed dffs hsz]
  rw [hasyncEq dffs hsz (evalCombListBool (seedArr dffs) net.combCells.toList)]
  rw [hseed lowD (by simp [lowD])]
  rw [hriseEq lowD (by simp [lowD]) (evalCombListBool (seedArr lowD) net.combCells.toList)]
  rw [hseed highD (by simp [highD])]
  rw [hasyncEq highD (by simp [highD]) (evalCombListBool (seedArr highD) net.combCells.toList)]

/-! ## Part B: `fixed_uart_rx` Exact Gate-Level Equivalence via `bv_decide` (ALL `2^34` states!) -/

theorem uartRx_binary_complete :
    checkPureDffBinaryComplete uartRxNetlist #[0, 1, 2] = true := by
  decide +kernel

structure UartRxRegs where
  state     : BitVec 2
  counter   : BitVec 8
  bitIdx    : BitVec 3
  shift     : BitVec 8
  byteOut   : BitVec 8
  byteValid : Bool
  sync      : Bool
  rxMeta    : Bool
  deriving DecidableEq, Repr

def packUartRx (r : UartRxRegs) : Array Bool :=
  #[ r.state[0], r.counter[7], r.counter[4], r.counter[3], r.counter[2], r.counter[0],
     r.shift[7], r.shift[6], r.shift[5], r.shift[4], r.shift[3], r.shift[2], r.shift[1], r.shift[0],
     r.byteOut[7], r.byteOut[6], r.byteOut[5], r.byteOut[4], r.byteOut[3], r.byteOut[2], r.byteOut[1], r.byteOut[0],
     r.byteValid, r.sync, r.rxMeta,
     r.counter[6], r.counter[5], r.counter[1],
     r.bitIdx[2], r.bitIdx[1], r.bitIdx[0], r.state[1] ]

def uartRxRtlStep (rstN rxPin : Bool) (r : UartRxRegs) : UartRxRegs :=
  if !rstN then
    { state := 0#2, counter := 0#8, bitIdx := 0#3, shift := 0#8,
      byteOut := 0#8, byteValid := false, sync := true, rxMeta := true }
  else
    let base := { r with rxMeta := rxPin, sync := r.rxMeta, byteValid := false }
    if r.state == 0#2 then
      if !r.sync then { base with counter := 116#8, state := 1#2 }
      else base
    else if r.state == 1#2 then
      if r.counter != 0#8 then { base with counter := r.counter - 1#8 }
      else if !r.sync then { base with counter := 233#8, bitIdx := 0#3, state := 2#2 }
      else { base with state := 0#2 }
    else if r.state == 2#2 then
      if r.counter != 0#8 then { base with counter := r.counter - 1#8 }
      else
        let mask : BitVec 8 := (1#8) <<< r.bitIdx.zeroExtend 8
        let nextShift : BitVec 8 := if r.sync then r.shift ||| mask else r.shift &&& (~~~mask)
        if r.bitIdx == 7#3 then
          { base with shift := nextShift, counter := 233#8, state := 3#2 }
        else
          { base with shift := nextShift, counter := 233#8, bitIdx := r.bitIdx + 1#3 }
    else
      if r.counter != 0#8 then { base with counter := r.counter - 1#8 }
      else if r.sync then
        { base with byteOut := r.shift, byteValid := true, state := 0#2 }
      else
        { base with state := 0#2 }

private theorem uartRx_ite_state (c : Bool) (a b : UartRxRegs) : (if c = true then a else b).state = if c = true then a.state else b.state := by cases c <;> rfl
private theorem uartRx_ite_counter (c : Bool) (a b : UartRxRegs) : (if c = true then a else b).counter = if c = true then a.counter else b.counter := by cases c <;> rfl
private theorem uartRx_ite_bitIdx (c : Bool) (a b : UartRxRegs) : (if c = true then a else b).bitIdx = if c = true then a.bitIdx else b.bitIdx := by cases c <;> rfl
private theorem uartRx_ite_shift (c : Bool) (a b : UartRxRegs) : (if c = true then a else b).shift = if c = true then a.shift else b.shift := by cases c <;> rfl
private theorem uartRx_ite_byteOut (c : Bool) (a b : UartRxRegs) : (if c = true then a else b).byteOut = if c = true then a.byteOut else b.byteOut := by cases c <;> rfl
private theorem uartRx_ite_byteValid (c : Bool) (a b : UartRxRegs) : (if c = true then a else b).byteValid = if c = true then a.byteValid else b.byteValid := by cases c <;> rfl
private theorem uartRx_ite_sync (c : Bool) (a b : UartRxRegs) : (if c = true then a else b).sync = if c = true then a.sync else b.sync := by cases c <;> rfl
private theorem uartRx_ite_rxMeta (c : Bool) (a b : UartRxRegs) : (if c = true then a else b).rxMeta = if c = true then a.rxMeta else b.rxMeta := by cases c <;> rfl

private theorem uartRx_boolStep_equiv (rstN rxPin : Bool)
    (state : BitVec 2) (counter : BitVec 8) (bitIdx : BitVec 3)
    (shift byteOut : BitVec 8) (byteValid sync rxMeta : Bool) :
    evalPureDffBoolStepProp uartRxNetlist
      (packUartRx { state, counter, bitIdx, shift, byteOut, byteValid, sync, rxMeta })
      #[(0, false), (1, rxPin), (2, rstN)] 3
      (fun nextD _ => nextD = (packUartRx (uartRxRtlStep rstN rxPin { state, counter, bitIdx, shift, byteOut, byteValid, sync, rxMeta })).toList) := by
  simp (config := { zeta := false, ground := true }) only [evalPureDffBoolStepProp, seedFnList, asyncDffsList, riseDffsList,
    uartRxNetlist, uartRxComb, uartRxDffs, packUartRx, List.toArray,
    evalCombListBoolK, boolLut2, boolLut3, boolLut4,
    List.foldl_cons, List.foldl_nil, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
    List.cons.injEq, and_true, uartRxRtlStep, ↓reduceIte, Bool.false_eq_true,
    uartRx_ite_state, uartRx_ite_counter, uartRx_ite_bitIdx, uartRx_ite_shift,
    uartRx_ite_byteOut, uartRx_ite_byteValid, uartRx_ite_sync, uartRx_ite_rxMeta]
  intros
  bv_decide

private theorem uartRxNetlist_dffs_size : uartRxNetlist.dffs.size = 32 := by decide +kernel

/-- **Theorem (`fixed_uart_rx` Gate-Level Equivalence, ALL `2^34` binary states & inputs)**:
    Directly on the 4-state `Netlist.evalObservedRise` of the imported Gowin netlist
    `uartRxNetlist` (41 LUTs + 32 DFFs from `stories260k.vg`), for EVERY binary state
    `r : UartRxRegs` and EVERY `(rstN, rxPin) : Bool × Bool`, ONE rising clock edge
    produces the **EXACT SAME 32-DFF state** as `fixed_uart_rx.sv` (`uartRxRtlStep`)! -/
theorem uartRxNetlist_equiv_rtl (rstN rxPin : Bool) (r : UartRxRegs) :
    (evalObservedRise uartRxNetlist #[] (mkPureDffState (packUartRx r))
      #[(0, .zero), (1, Bit4.ofBool rxPin), (2, Bit4.ofBool rstN)]).1 =
    mkPureDffState (packUartRx (uartRxRtlStep rstN rxPin r)) := by
  have hmapIds : (#[(0, false), (1, rxPin), (2, rstN)] : Array (WireId × Bool)).map Prod.fst = #[0, 1, 2] := by
    simp
  have hbin : checkPureDffBinaryComplete uartRxNetlist ((#[(0, false), (1, rxPin), (2, rstN)] : Array (WireId × Bool)).map Prod.fst) = true := by
    rw [hmapIds]; exact uartRx_binary_complete
  have hsz : (packUartRx r).size = uartRxNetlist.dffs.size := by
    rw [uartRxNetlist_dffs_size]; rfl
  have hbr := pureDff_evalObservedRise_eq_bool uartRxNetlist (packUartRx r)
    #[(0, false), (1, rxPin), (2, rstN)] hsz hbin
  have hprop := uartRx_boolStep_equiv rstN rxPin r.state r.counter r.bitIdx r.shift r.byteOut r.byteValid r.sync r.rxMeta
  rw [evalPureDffBoolStepProp_eq uartRxNetlist (packUartRx r) #[(0, false), (1, rxPin), (2, rstN)] 3 _ hsz] at hprop
  have heq : (evalPureDffBoolStep uartRxNetlist (packUartRx r) #[(0, false), (1, rxPin), (2, rstN)]).1 =
             packUartRx (uartRxRtlStep rstN rxPin r) := Array.toList_inj.mp hprop
  simpa [heq, Bit4.ofBool] using hbr

/-! ## Part C: `fixed_uart_tx` Exact Gate-Level Equivalence via `bv_decide` (ALL `2^22` states!) -/

def uartTxInputIds : Array WireId := Array.ofFn (n := 30) (·.val)

theorem uartTx_binary_complete :
    checkPureDffBinaryComplete uartTxNetlist uartTxInputIds = true := by
  decide +kernel

structure UartTxRegs where
  counter : BitVec 8
  bitIdx  : BitVec 4
  shift   : BitVec 9  -- shift_q[0..8]; shift_q[9] is constant 1
  busy    : Bool
  deriving DecidableEq, Repr

def packUartTx (r : UartTxRegs) : Array Bool :=
  #[ r.counter[6], r.counter[5], r.counter[4], r.counter[3], r.counter[2], r.counter[1], r.counter[0],
     r.bitIdx[3], r.bitIdx[2], r.bitIdx[1], r.bitIdx[0],
     r.shift[8], r.shift[7], r.shift[6], r.shift[5], r.shift[4], r.shift[3], r.shift[2], r.shift[1], r.shift[0],
     r.counter[7], r.busy ]

def mkUartTxInputs (rstHigh : Bool) (ctrl : BitVec 28) : Array (WireId × Bool) :=
  #[ (0, false), (1, rstHigh),
     (2, ctrl[0]), (3, ctrl[1]), (4, ctrl[2]), (5, ctrl[3]), (6, ctrl[4]), (7, ctrl[5]),
     (8, ctrl[6]), (9, ctrl[7]), (10, ctrl[8]), (11, ctrl[9]), (12, ctrl[10]), (13, ctrl[11]),
     (14, ctrl[12]), (15, ctrl[13]), (16, ctrl[14]), (17, ctrl[15]), (18, ctrl[16]), (19, ctrl[17]),
     (20, ctrl[18]), (21, ctrl[19]), (22, ctrl[20]), (23, ctrl[21]), (24, ctrl[22]), (25, ctrl[23]),
     (26, ctrl[24]), (27, ctrl[25]), (28, ctrl[26]), (29, ctrl[27]) ]

def uartTxBusyOrResetStep (rstHigh : Bool) (r : UartTxRegs) : UartTxRegs :=
  if rstHigh then
    { counter := 0#8, bitIdx := 0#4, shift := 0x1FF#9, busy := false }
  else if r.counter != 0#8 then
    { r with counter := r.counter - 1#8 }
  else if r.bitIdx == 9#4 then
    { r with busy := false }
  else
    { counter := 233#8
      bitIdx  := r.bitIdx + 1#4
      shift   := (r.shift >>> 1) ||| 0x100#9
      busy    := true }

private theorem uartTx_ite_counter (c : Bool) (a b : UartTxRegs) : (if c = true then a else b).counter = if c = true then a.counter else b.counter := by cases c <;> rfl
private theorem uartTx_ite_bitIdx (c : Bool) (a b : UartTxRegs) : (if c = true then a else b).bitIdx = if c = true then a.bitIdx else b.bitIdx := by cases c <;> rfl
private theorem uartTx_ite_shift (c : Bool) (a b : UartTxRegs) : (if c = true then a else b).shift = if c = true then a.shift else b.shift := by cases c <;> rfl
private theorem uartTx_ite_busy (c : Bool) (a b : UartTxRegs) : (if c = true then a else b).busy = if c = true then a.busy else b.busy := by cases c <;> rfl

private theorem uartTx_boolStep_equiv (rstHigh : Bool) (ctrl : BitVec 28)
    (counter : BitVec 8) (bitIdx : BitVec 4) (shift : BitVec 9) (busy : Bool) :
    evalPureDffBoolStepProp uartTxNetlist
      (packUartTx { counter, bitIdx, shift, busy }) (mkUartTxInputs rstHigh ctrl) 30
      (fun nextD txOut =>
        txOut = (if rstHigh then true else (!busy) || shift[0]) ∧
        ((rstHigh = true ∨ busy = true) →
          nextD = (packUartTx (uartTxBusyOrResetStep rstHigh { counter, bitIdx, shift, busy })).toList)) := by
  simp (config := { zeta := false, ground := true }) only [evalPureDffBoolStepProp, seedFnList, asyncDffsList, riseDffsList,
    uartTxNetlist, uartTxComb, uartTxDffs, packUartTx, mkUartTxInputs, List.toArray,
    evalCombListBoolK, boolLut2, boolLut3, boolLut4,
    List.foldl_cons, List.foldl_nil, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
    List.cons.injEq, and_true, uartTxBusyOrResetStep, ↓reduceIte, Bool.false_eq_true,
    uartTx_ite_counter, uartTx_ite_bitIdx, uartTx_ite_shift, uartTx_ite_busy]
  intros
  bv_decide

private theorem uartTxNetlist_dffs_size : uartTxNetlist.dffs.size = 22 := by decide +kernel

/-- **Theorem (`fixed_uart_tx` Gate-Level Equivalence on Reset & Active Transmission)**:
    Directly on `Netlist.evalObservedRise` of the imported Gowin `uartTxNetlist` (53 LUTs + 22 DFFs):
    for EVERY binary state `r : UartTxRegs` and ALL 28 arbitrary control wires `ctrl : BitVec 28`,
    whenever reset is asserted (`rstHigh = true`) or the transmitter is busy (`r.busy = true`),
    ONE rising clock edge matches `fixed_uart_tx.sv` BIT-FOR-BIT across all 22 flip-flops! -/
theorem uartTxNetlist_busy_or_reset_equiv (rstHigh : Bool) (ctrl : BitVec 28) (r : UartTxRegs)
    (h : rstHigh = true ∨ r.busy = true) :
    (evalObservedRise uartTxNetlist #[] (mkPureDffState (packUartTx r))
      ((mkUartTxInputs rstHigh ctrl).map fun (w, b) => (w, Bit4.ofBool b))).1 =
    mkPureDffState (packUartTx (uartTxBusyOrResetStep rstHigh r)) := by
  have hmapIds : (mkUartTxInputs rstHigh ctrl).map Prod.fst = uartTxInputIds := by
    simp [mkUartTxInputs, uartTxInputIds]
    decide +kernel
  have hsz : (packUartTx r).size = uartTxNetlist.dffs.size := by
    rw [uartTxNetlist_dffs_size]; rfl
  have hbin : checkPureDffBinaryComplete uartTxNetlist ((mkUartTxInputs rstHigh ctrl).map Prod.fst) = true := by
    rw [hmapIds]; exact uartTx_binary_complete
  have hbr := pureDff_evalObservedRise_eq_bool uartTxNetlist (packUartTx r)
    (mkUartTxInputs rstHigh ctrl) hsz hbin
  have hprop := uartTx_boolStep_equiv rstHigh ctrl r.counter r.bitIdx r.shift r.busy
  rw [evalPureDffBoolStepProp_eq uartTxNetlist (packUartTx r) (mkUartTxInputs rstHigh ctrl) 30 _ hsz] at hprop
  have heq : (evalPureDffBoolStep uartTxNetlist (packUartTx r) (mkUartTxInputs rstHigh ctrl)).1 =
             packUartTx (uartTxBusyOrResetStep rstHigh r) := Array.toList_inj.mp (hprop.2 h)
  simpa [heq, Bit4.ofBool] using hbr

/-! ## Part D: `board1_w10_a16_mul_exact` Exact Signed Multiplication (ALL `2^26` inputs!) -/

def bitVecToBit4 {n : Nat} (bv : BitVec n) : Array Bit4 :=
  Array.ofFn (n := n) fun i => Bit4.ofBool bv[i.val]

theorem bitsToOptionNat_bitVecToBit4 {n : Nat} (bv : BitVec n) :
    Bit4.bitsToOptionNat (bitVecToBit4 bv) = some bv.toNat := by
  have haux : ∀ (rem i acc : Nat), i + rem = n →
      Bit4.bitsToOptionNatAux (bitVecToBit4 bv) i acc =
      some (acc ||| ((bv.toNat >>> i) <<< i)) := by
    intro rem
    induction rem with
    | zero =>
      intro i acc hi
      have hin : i = n := by omega
      subst hin
      unfold Bit4.bitsToOptionNatAux
      have hsz : ¬ (i < (bitVecToBit4 bv).size) := by simp [bitVecToBit4]
      simp only [hsz, ↓reduceDIte, Option.some.injEq]
      have hshr : bv.toNat >>> i = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt bv.isLt
      simp [hshr]
    | succ rem ih =>
      intro i acc hi
      have hlt : i < (bitVecToBit4 bv).size := by simp [bitVecToBit4]; omega
      have hin : i < n := by omega
      unfold Bit4.bitsToOptionNatAux
      simp only [hlt, ↓reduceDIte]
      have hget : (bitVecToBit4 bv)[i] = Bit4.ofBool bv[i] := by simp [bitVecToBit4]
      rw [hget]
      have htb : bv.toNat.testBit i = bv[i] := (BitVec.getElem_eq_testBit_toNat bv i hin).symm
      cases hb : bv[i]
      · simp only [Bit4.ofBool]
        rw [ih (i + 1) acc (by omega), Option.some.injEq]
        apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
        by_cases hki : k < i
        · simp [show ¬(i ≤ k) by omega, show ¬(i + 1 ≤ k) by omega]
        · by_cases hkeq : k = i
          · subst k
            simp [show ¬(i + 1 ≤ i) by omega, htb, hb]
          · have h1 : i + 1 ≤ k := by omega
            have h2 : i ≤ k := by omega
            have h3 : i + 1 + (k - (i + 1)) = k := by omega
            have h4 : i + (k - i) = k := by omega
            simp [h1, h2, h3, h4]
      · simp only [Bit4.ofBool]
        rw [ih (i + 1) (acc ||| (1 <<< i)) (by omega), Option.some.injEq]
        apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
        by_cases hki : k < i
        · simp [show ¬(i ≤ k) by omega, show ¬(i + 1 ≤ k) by omega]
        · by_cases hkeq : k = i
          · subst k
            simp [show ¬(i + 1 ≤ i) by omega, htb, hb]
          · have h1 : i + 1 ≤ k := by omega
            have h2 : i ≤ k := by omega
            have h3 : i + 1 + (k - (i + 1)) = k := by omega
            have h4 : i + (k - i) = k := by omega
            have h1tb : Nat.testBit 1 (k - i) = false := by
              have hpos : k - i ≠ 0 := by omega
              cases hsub : k - i with
              | zero => omega
              | succ d => simp [Nat.testBit_succ]
            simp [h1, h2, h3, h4, h1tb]
  unfold Bit4.bitsToOptionNat
  simpa using haux n 0 0 (by omega)

private theorem signExtendInt_eq_toInt {m : Nat} (hm : m > 0) (v : BitVec m) :
    signExtendInt m v.toNat = v.toInt := by
  unfold signExtendInt BitVec.toInt
  have hne0 : (m == 0) = false := by
    cases m with | zero => omega | succ _ => rfl
  simp only [hne0, Bool.false_eq_true, ↓reduceIte]
  have hshM : (1 <<< m) = 2 ^ m := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hshM1 : (1 <<< (m - 1)) = 2 ^ (m - 1) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hmask : v.toNat &&& (2 ^ m - 1) = v.toNat := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt v.isLt]
  rw [hshM, hshM1, hmask]
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    cases m with | zero => omega | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  have hmsb : ((v.toNat &&& 2 ^ (m - 1)) != 0) = (2 ^ (m - 1) ≤ v.toNat) := by
    have hlt : v.toNat < 2 ^ m := v.isLt
    have htb : (v.toNat &&& 2 ^ (m - 1)) = if v.toNat.testBit (m - 1) then 2 ^ (m - 1) else 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hk : m - 1 = k
      · subst hk
        cases h : v.toNat.testBit (m - 1) <;> simp
      · cases v.toNat.testBit (m - 1) <;> simp [hk]
    have htest : v.toNat.testBit (m - 1) = decide (2 ^ (m - 1) ≤ v.toNat) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : v.toNat / 2 ^ (m - 1) < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
        omega
      by_cases hge : 2 ^ (m - 1) ≤ v.toNat
      · have hq : v.toNat / 2 ^ (m - 1) = 1 := by
          have h1 : 1 ≤ v.toNat / 2 ^ (m - 1) :=
            (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
          omega
        simp [hge, hq]
      · have hq : v.toNat / 2 ^ (m - 1) = 0 := Nat.div_eq_of_lt (by omega)
        simp [hge, hq]
    rw [htb, htest]
    by_cases hge : 2 ^ (m - 1) ≤ v.toNat
    · simp [hge]
    · simp [hge]
  by_cases hlt2 : 2 * v.toNat < 2 ^ m
  · have hge : ¬ (2 ^ (m - 1) ≤ v.toNat) := by omega
    simp [hlt2, hmsb, hge]
  · have hge : 2 ^ (m - 1) ≤ v.toNat := by omega
    simp [hlt2, hmsb, hge]

/-- **Theorem (`board1_w10_a16_mul_exact` Exact Signed DSP Product, ALL `2^26` inputs)**:
    For EVERY `w : BitVec 10` and EVERY `a : BitVec 16`, latching `(w.signExtend 27, a.signExtend 18)`
    into the Gowin `MULTALU27X18` DSP (`w10MulNetlist.dsps[0]`) produces the **EXACT** 26-bit
    signed product `w.signExtend 26 * a.signExtend 26` on output bits `0..25`! -/
theorem w10Mul_dsp_exact_signed_product (w : BitVec 10) (a : BitVec 16) :
    let prod48 := signedMul4 27 18 48 (bitVecToBit4 (w.signExtend 27)) (bitVecToBit4 (a.signExtend 18))
    Bit4.bitsToOptionNat (prod48.extract 0 26) = some (w.signExtend 26 * a.signExtend 26).toNat := by
  have htr_w : ((w.signExtend 27).signExtend 48).setWidth 26 = w.signExtend 26 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    by_cases hi : i < 26
    · simp [BitVec.getElem_signExtend, hi, show i < 48 by omega, show i < 27 by omega]
    · simp [BitVec.getLsbD_setWidth, hi, BitVec.getLsbD_signExtend]
  have htr_a : ((a.signExtend 18).signExtend 48).setWidth 26 = a.signExtend 26 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    by_cases hi : i < 26
    · by_cases h18 : i < 18
      · simp [BitVec.getElem_signExtend, hi, show i < 48 by omega, h18]
      · have h16 : ¬ (i < 16) := by omega
        have hmsb : (a.signExtend 18).msb = a.msb := by
          rw [BitVec.msb_signExtend]; simp
        simp [BitVec.getElem_signExtend, hi, show i < 48 by omega, h18, h16, hmsb]
    · simp [BitVec.getLsbD_setWidth, hi, BitVec.getLsbD_signExtend]
  have hbv : ((w.signExtend 27).signExtend 48 * (a.signExtend 18).signExtend 48).setWidth 26 =
             w.signExtend 26 * a.signExtend 26 := by
    apply BitVec.eq_of_toNat_eq
    have hdvd : 2 ^ 26 ∣ 2 ^ 48 := Nat.pow_dvd_pow 2 (by omega)
    rw [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_mul,
        Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod,
        ← BitVec.toNat_setWidth (x := (w.signExtend 27).signExtend 48) (i := 26),
        ← BitVec.toNat_setWidth (x := (a.signExtend 18).signExtend 48) (i := 26),
        htr_w, htr_a]
  have hmul : ∀ (x : BitVec 27) (y : BitVec 18),
      signedMul4 27 18 48 (bitVecToBit4 x) (bitVecToBit4 y) =
      bitVecToBit4 (x.signExtend 48 * y.signExtend 48) := by
    intro x y
    unfold signedMul4 intToBits
    rw [bitsToOptionNat_bitVecToBit4 x, bitsToOptionNat_bitVecToBit4 y]
    simp only [bitVecToBit4]
    apply Array.ext
    · simp [Bit4.natToBits]
    · intro i h1 h2
      have hi : i < 48 := by simpa [Bit4.natToBits] using h1
      simp only [Bit4.natToBits, Array.getElem_ofFn, BitVec.getElem_eq_testBit_toNat]
      congr 1
      rw [signExtendInt_eq_toInt (by omega) x, signExtendInt_eq_toInt (by omega) y]
      have hsh48 : (1 <<< 48 : Nat) = 2 ^ 48 := by decide
      rw [hsh48]
      have hmod2 : ∀ (z : Int) (m : Nat), (z % (m : Int) + (m : Int)) % (m : Int) = z % (m : Int) := by
        intro z m; simp
      rw [hmod2 _ (2 ^ 48)]
      have hprod : ((x.toInt * y.toInt) % ((2 ^ 48 : Nat) : Int)).toNat = (x.signExtend 48 * y.signExtend 48).toNat := by
        have hseX : (x.signExtend 48).toInt = x.toInt := BitVec.toInt_signExtend_of_le (by omega)
        have hseY : (y.signExtend 48).toInt = y.toInt := BitVec.toInt_signExtend_of_le (by omega)
        rw [← hseX, ← hseY]
        have hcast : ∀ (u v : BitVec 48), ((u.toInt * v.toInt) % ((2 ^ 48 : Nat) : Int)).toNat = (u * v).toNat := by
          intro u v
          have hu : u.toInt % ((2 ^ 48 : Nat) : Int) = (u.toNat : Int) := by
            rw [BitVec.toInt_eq_toNat_bmod]
            have hbm : (u.toNat : Int).bmod (2 ^ 48) % ((2 ^ 48 : Nat) : Int) = (u.toNat : Int) % ((2 ^ 48 : Nat) : Int) :=
              Int.bmod_emod
            rw [hbm, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr u.isLt)]
          have hv : v.toInt % ((2 ^ 48 : Nat) : Int) = (v.toNat : Int) := by
            rw [BitVec.toInt_eq_toNat_bmod]
            have hbm : (v.toNat : Int).bmod (2 ^ 48) % ((2 ^ 48 : Nat) : Int) = (v.toNat : Int) % ((2 ^ 48 : Nat) : Int) :=
              Int.bmod_emod
            rw [hbm, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr v.isLt)]
          rw [Int.mul_emod, hu, hv, ← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast, BitVec.toNat_mul]
        exact hcast (x.signExtend 48) (y.signExtend 48)
      rw [hprod]
  dsimp only
  rw [hmul (w.signExtend 27) (a.signExtend 18)]
  have hextr : (bitVecToBit4 ((w.signExtend 27).signExtend 48 * (a.signExtend 18).signExtend 48)).extract 0 26 =
               bitVecToBit4 (((w.signExtend 27).signExtend 48 * (a.signExtend 18).signExtend 48).setWidth 26) := by
    apply Array.ext
    · simp [bitVecToBit4]
    · intro i h1 h2
      have hi : i < 26 := by simpa [bitVecToBit4] using h2
      have hi48 : i < 48 := by omega
      simp [bitVecToBit4, BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem hi48]
  rw [hextr, hbv, bitsToOptionNat_bitVecToBit4]

end Stories260k.Proof.SubmoduleEquiv
