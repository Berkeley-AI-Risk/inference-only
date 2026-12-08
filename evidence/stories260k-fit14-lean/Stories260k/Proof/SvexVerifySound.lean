/-
  Pure-Kernel Soundness of the 2-Pass Symbolic Step Checker (`checkStepCaseNet_sound`)
  and Top-Level Certified SVEX Machine Checker (`checkSvexMachineNet_sound`, `checkSvexMachine_sound`),
  plus Pure-Kernel Fail-Closed Rejection Theorems.

  Every theorem in this file is proved in the pure Lean kernel (zero `sorry`, zero `native_decide`).
-/

import Stories260k.Proof.SvexVerifySym

set_option Elab.async false

namespace Stories260k.Proof.SvexVerifySound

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
open Stories260k.Proof.SvexVerifyBase

/-! ## 1. Structural Key Disjointness (`checkDisjointKeysNet_sound`) & `halfClockEnv` Lookups -/

private theorem except_ite_throw_ok {α : Type} {c : Bool} {msg : String} {k : Except String α} {v : α}
    (h : (if c = true then (do throw msg; k) else k) = .ok v) : c = false ∧ k = .ok v := by
  cases c with
  | true => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  | false => exact ⟨rfl, h⟩

private theorem except_prop_ite_throw_ok {α : Type} {P : Prop} [Decidable P] {msg : String}
    {k : Except String α} {v : α}
    (h : (if P then (do throw msg; k) else k) = .ok v) : ¬ P ∧ k = .ok v := by
  by_cases hp : P
  · simp [hp, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

private theorem except_ite_throw_end {c : Bool} {msg : String}
    (h : (if c = true then (throw msg : Except String Unit) else pure ()) = .ok ()) : c = false := by
  cases c with
  | true => cases h
  | false => rfl

private theorem except_match_memRdVec_ok {α : Type} {sv : SymVal}
    {f : Array (SymMemSrc × SymAddr) → Except String α} {msg : String} {v : α}
    (h : (match sv with | .memRdVec rds => f rds | _ => throw msg) = .ok v) :
    ∃ rds, sv = .memRdVec rds ∧ f rds = .ok v := by
  cases sv with
  | memRdVec rds => exact ⟨rds, rfl, h⟩
  | _ => cases h

theorem lookupAlistAux_some_mem {α : Type} (arr : Array (String × α)) (k : String) (v : α) (i : Nat)
    (h : lookupAlistAux arr k i = some v) :
    ∃ j, ∃ hj : j < arr.size, arr[j] = (k, v) := by
  induction hn : arr.size - i generalizing i with
  | zero =>
    have hge : ¬ (i < arr.size) := by omega
    unfold lookupAlistAux at h; simp [hge] at h
  | succ d ih =>
    have hi : i < arr.size := by omega
    unfold lookupAlistAux at h; simp only [hi, ↓reduceDIte] at h
    by_cases hkeq : arr[i].1 == k
    · simp only [hkeq, ↓reduceIte, Option.some.injEq] at h
      refine ⟨i, hi, ?_⟩
      cases hp : arr[i] with
      | mk k' v' =>
        have hk' : k' = k := by rw [hp] at hkeq; exact beq_iff_eq.mp hkeq
        have hv' : v' = v := by rw [hp] at h; exact h
        rw [hk', hv']
    · simp only [hkeq, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (i + 1) h (by omega)

theorem lookupAlist_some_mem {α : Type} (arr : Array (String × α)) (k : String) (v : α)
    (h : lookupAlist arr k = some v) :
    ∃ j, ∃ hj : j < arr.size, arr[j] = (k, v) :=
  lookupAlistAux_some_mem arr k v 0 h

theorem fourVec_bit_ofBool_pos (b : Bool) {k : Nat} (hk : 1 ≤ k) :
    (FourVec.ofBool b).bit k = .zero := by
  cases k with
  | zero => omega
  | succ m =>
    cases b with
    | false => exact FourVec.bit_zero (m + 1)
    | true =>
      change FourVec.bit (FourVec.ofInt 1) (m + 1) = .zero
      rw [FourVec.bit_ofInt]
      change Bit4.ofBool ((1 : Nat).testBit (m + 1)) = .zero
      rw [Nat.testBit_succ]; simp [Nat.zero_testBit]; rfl

/-- Structural invariants established by `checkDisjointKeysNet net roms seqMap paramMap m = .ok ()`. -/
structure DisjointKeysProps (net : Netlist) (roms : Array (Array Nat))
    (seqMap : Std.HashMap String Nat) (paramMap : Std.HashMap String FourVec)
    (m : SvexMachine) : Prop where
  hwf          : checkNetlistSvexWfNet net roms = true
  hObsCorr     : checkSvexObserverCorrespondence = true
  hSeqNotExt   : seqMap.contains svexCoreClkKey = false ∧
                 seqMap.contains svexRstKey = false ∧
                 seqMap.contains svexRxKey = false
  hParamNotExt : paramMap.contains svexCoreClkKey = false ∧
                 paramMap.contains svexRstKey = false ∧
                 paramMap.contains svexRxKey = false
  hSeqOk       : ∀ k nid, seqMap.get? k = some nid → nid < m.nodes.size ∧ paramMap.contains k = false
  hDffSeq      : ∀ i (_hi : i < svexDffBindings.size), seqMap.contains svexDffBindings[i].1 = true
  hCoreClkSeq  : seqMap.contains svexCoreClkDelayKey = true
  hN66Seq      : seqMap.contains svexN66DelayKey = true
  hPromSeq     : ∀ i (_hi : i < net.proms.size),
    seqMap.contains (hierToSvar ((net.proms.getD i default).name ++ "/bp_reg_sync") 1) = true
  hSdpbSeq     : ∀ i (_hi : i < net.sdpbs.size),
    seqMap.contains (hierToSvar ((net.sdpbs.getD i default).name ++ "/bp_reg_sync") 1) = true ∧
    seqMap.contains (hierToSvar ((net.sdpbs.getD i default).name ++ "/ram_MEM") 1) = true
  hSdpxSeq     : ∀ i (_hi : i < net.sdpx9bs.size),
    seqMap.contains (hierToSvar ((net.sdpx9bs.getD i default).name ++ "/bp_reg_sync") 1) = true ∧
    seqMap.contains (hierToSvar ((net.sdpx9bs.getD i default).name ++ "/ram_MEM") 1) = true
  hRam16Seq    : ∀ i (_hi : i < net.ram16s.size) (pl : Nat), pl < 4 →
    seqMap.contains (hierToSvar ((net.ram16s.getD i default).name ++ s!"/mem{pl}") 1) = true
  hDspSeq      : ∀ i (_hi : i < net.dsps.size),
    seqMap.contains (hierToSvar ((net.dsps.getD i default).name ++ "/ina_reg_sync") 1) = true ∧
    seqMap.contains (hierToSvar ((net.dsps.getD i default).name ++ "/inb_reg_sync") 1) = true ∧
    seqMap.contains (hierToSvar ((net.dsps.getD i default).name ++ "/A_CLK") 1) = true ∧
    seqMap.contains (hierToSvar ((net.dsps.getD i default).name ++ "/B_CLK") 1) = true

theorem checkDisjointKeysNet_sound (net : Netlist) (roms : Array (Array Nat))
    (seqMap : Std.HashMap String Nat) (paramMap : Std.HashMap String FourVec)
    (m : SvexMachine)
    (hSeq : buildUniqueMap m.seq = .ok seqMap)
    (hCheck : checkDisjointKeysNet net roms seqMap paramMap m = .ok ()) :
    DisjointKeysProps net roms seqMap paramMap m := by
  unfold checkDisjointKeysNet at hCheck
  dsimp only at hCheck
  rcases except_ite_throw_ok hCheck with ⟨hwfB, hCheck⟩
  rcases except_ite_throw_ok hCheck with ⟨hobsB, hCheck⟩
  rcases except_ite_throw_ok hCheck with ⟨hseqExt, hCheck⟩
  rcases except_ite_throw_ok hCheck with ⟨hparExt, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hSeqArr, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨_hPreArr, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨_hPostArr, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hDffArr, hCheck⟩
  rcases except_ite_throw_ok hCheck with ⟨hClkSeq, hCheck⟩
  rcases except_ite_throw_ok hCheck with ⟨hN66Seq, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hPromArr, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hSdpbArr, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hSdpxArr, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hRam16Arr, hDspArr⟩
  simp only [Bool.not_eq_false'] at hwfB hobsB hClkSeq hN66Seq
  simp only [Bool.or_eq_false_iff] at hseqExt hparExt
  refine ⟨hwfB, hobsB,
    ⟨hseqExt.1.1, hseqExt.1.2, hseqExt.2⟩,
    ⟨hparExt.1.1, hparExt.1.2, hparExt.2⟩,
    ?_, ?_, hClkSeq, hN66Seq, ?_, ?_, ?_, ?_, ?_⟩
  · intro k nid hget
    rw [buildUniqueMap_ok m.seq seqMap hSeq k] at hget
    rcases lookupAlist_some_mem m.seq k nid hget with ⟨j, hj, hjeq⟩
    have h1 := checkArray_ok m.seq _ hSeqArr j hj
    rw [hjeq] at h1; dsimp only at h1
    rcases except_prop_ite_throw_ok h1 with ⟨hge, h2⟩
    have hpar := except_ite_throw_end h2
    exact ⟨Nat.lt_of_not_le hge, hpar⟩
  · intro i hi
    have h1 := checkArray_ok svexDffBindings _ hDffArr i hi
    cases hp : svexDffBindings[i] with
    | mk sv b =>
      rw [hp] at h1; dsimp only at h1 ⊢
      have h2 := except_ite_throw_end h1; simpa using h2
  · intro i hi
    have hget : net.proms.getD i default = net.proms[i] := by simp [Array.getD, hi]
    rw [hget]
    have h1 := except_ite_throw_end (checkArray_ok net.proms _ hPromArr i hi)
    simpa using h1
  · intro i hi
    have hget : net.sdpbs.getD i default = net.sdpbs[i] := by simp [Array.getD, hi]
    rw [hget]
    have h1 := except_ite_throw_end (checkArray_ok net.sdpbs _ hSdpbArr i hi)
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h1
    exact h1
  · intro i hi
    have hget : net.sdpx9bs.getD i default = net.sdpx9bs[i] := by simp [Array.getD, hi]
    rw [hget]
    have h1 := except_ite_throw_end (checkArray_ok net.sdpx9bs _ hSdpxArr i hi)
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h1
    exact h1
  · intro i hi pl hpl
    have hget : net.ram16s.getD i default = net.ram16s[i] := by simp [Array.getD, hi]
    rw [hget]
    have h1 := checkArray_ok net.ram16s _ hRam16Arr i hi
    have h2 := except_ite_throw_end (checkRange_ok 4 _ h1 pl hpl)
    simpa using h2
  · intro i hi
    have hget : net.dsps.getD i default = net.dsps[i] := by simp [Array.getD, hi]
    rw [hget]
    have h1 := except_ite_throw_end (checkArray_ok net.dsps _ hDspArr i hi)
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

theorem halfClockEnv_of_seq {net : Netlist} {roms : Array (Array Nat)}
    {seqMap : Std.HashMap String Nat} {paramMap : Std.HashMap String FourVec}
    {m : SvexMachine}
    (hParam : buildUniqueMap m.params = .ok paramMap)
    (hd : DisjointKeysProps net roms seqMap paramMap m)
    (prior : SvexEnv) (clk rst rx : Bool) {k : String}
    (hk : seqMap.contains k = true) :
    halfClockEnv m prior clk rst rx k = prior k := by
  have hne1 : (k == svexCoreClkKey) = false := by
    cases hc : (k == svexCoreClkKey); rfl
    rw [beq_iff_eq.mp hc, hd.hSeqNotExt.1] at hk; cases hk
  have hne2 : (k == svexRstKey) = false := by
    cases hc : (k == svexRstKey); rfl
    rw [beq_iff_eq.mp hc, hd.hSeqNotExt.2.1] at hk; cases hk
  have hne3 : (k == svexRxKey) = false := by
    cases hc : (k == svexRxKey); rfl
    rw [beq_iff_eq.mp hc, hd.hSeqNotExt.2.2] at hk; cases hk
  rw [hashMap_contains_eq] at hk
  rcases Option.isSome_iff_exists.mp hk with ⟨nid, hnid⟩
  have hparF := (hd.hSeqOk k nid hnid).2
  have hparNone : lookupAlist m.params k = none := by
    rw [← buildUniqueMap_ok m.params paramMap hParam k]
    rw [hashMap_contains_eq] at hparF
    cases hq : paramMap.get? k with
    | none => rfl
    | some _ => rw [hq] at hparF; cases hparF
  unfold halfClockEnv
  simp [hne1, hne2, hne3, hparNone]

theorem halfClockEnv_of_param {net : Netlist} {roms : Array (Array Nat)}
    {seqMap : Std.HashMap String Nat} {paramMap : Std.HashMap String FourVec}
    {m : SvexMachine}
    (hParam : buildUniqueMap m.params = .ok paramMap)
    (hd : DisjointKeysProps net roms seqMap paramMap m)
    (prior : SvexEnv) (clk rst rx : Bool) {k : String} {v : FourVec}
    (hk : paramMap.get? k = some v) :
    halfClockEnv m prior clk rst rx k = v := by
  have hpCont : paramMap.contains k = true := by
    rw [hashMap_contains_eq, hk]; rfl
  have hne1 : (k == svexCoreClkKey) = false := by
    cases hc : (k == svexCoreClkKey); rfl
    rw [beq_iff_eq.mp hc, hd.hParamNotExt.1] at hpCont; cases hpCont
  have hne2 : (k == svexRstKey) = false := by
    cases hc : (k == svexRstKey); rfl
    rw [beq_iff_eq.mp hc, hd.hParamNotExt.2.1] at hpCont; cases hpCont
  have hne3 : (k == svexRxKey) = false := by
    cases hc : (k == svexRxKey); rfl
    rw [beq_iff_eq.mp hc, hd.hParamNotExt.2.2] at hpCont; cases hpCont
  have hparSome : lookupAlist m.params k = some v := by
    rw [← buildUniqueMap_ok m.params paramMap hParam k]; exact hk
  unfold halfClockEnv
  simp [hne1, hne2, hne3, hparSome]

private theorem collectConstSeqKeysAux_in_seq (m : SvexMachine)
    (seqMap : Std.HashMap String Nat) (paramMap : Std.HashMap String FourVec)
    (hSeq : buildUniqueMap m.seq = .ok seqMap)
    (i : Nat) (acc : Array (String × FourVec))
    (hacc : ∀ p ∈ acc.toList, seqMap.contains p.1 = true) :
    ∀ p ∈ (collectConstSeqKeysAux m paramMap i acc).toList, seqMap.contains p.1 = true := by
  induction hn : m.seq.size - i generalizing i acc with
  | zero =>
    have hge : ¬ (i < m.seq.size) := by omega
    unfold collectConstSeqKeysAux; simp only [hge, ↓reduceDIte]; exact hacc
  | succ d ih =>
    have hi : i < m.seq.size := by omega
    unfold collectConstSeqKeysAux
    simp only [hi, ↓reduceDIte]
    have hki : seqMap.contains m.seq[i].1 = true := by
      rw [hashMap_contains_eq, buildUniqueMap_get?_elem m.seq seqMap hSeq i hi]; rfl
    have hPush : ∀ v, ∀ p ∈ (acc.push (m.seq[i].1, v)).toList, seqMap.contains p.1 = true := by
      intro v p hp
      rw [Array.toList_push, List.mem_append] at hp
      rcases hp with h1 | h2
      · exact hacc p h1
      · rcases List.mem_singleton.mp h2 with rfl; exact hki
    cases hm : m.seq[i] with
    | mk k nid =>
      have hkEq : k = m.seq[i].1 := by rw [hm]
      dsimp only
      apply ih (i + 1) _ _ (by omega)
      split
      · split
        · rw [hkEq]; exact hPush _
        · exact hacc
      · split
        · split
          · split
            · split
              · rw [hkEq]; exact hPush _
              · exact hacc
            · exact hacc
          · exact hacc
        · exact hacc
      · exact hacc

theorem collectConstSeqKeys_in_seq (m : SvexMachine)
    (seqMap : Std.HashMap String Nat) (paramMap : Std.HashMap String FourVec)
    (hSeq : buildUniqueMap m.seq = .ok seqMap) :
    ∀ i (hi : i < (collectConstSeqKeys m paramMap).size),
      seqMap.contains (collectConstSeqKeys m paramMap)[i].1 = true := by
  intro i hi
  have h := collectConstSeqKeysAux_in_seq m seqMap paramMap hSeq 0 #[] (fun _ h => by simp at h)
  exact h _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))

/-! ## 2. Pass-1 Symbolic Environment Soundness (`buildPass1EnvNet_ok`) -/

/-- Soundness of a symbolic variable environment `symEnv` against concrete `SvexEnv`
    (defined as `def`, not `abbrev`, so `envSymOk_insert` unifies syntactically in O(1) without
    unfolding `SymValOkNet` or `Std.HashMap.getD`). -/
def EnvSymOk (net : Netlist) (roms : Array (Array Nat)) (st : StepTables)
    (lowSt : CircuitState) (preW : Array Bit4) (highSt : CircuitState) (postW : Array Bit4)
    (symEnv : Std.HashMap String SymVal) (concreteEnv : SvexEnv) : Prop :=
  ∀ name : String,
    SymValOkNet net roms st lowSt preW highSt postW (symEnv.getD name .x) (concreteEnv name)

theorem envSymOk_empty (net : Netlist) (roms : Array (Array Nat)) (st : StepTables)
    (lowSt : CircuitState) (preW : Array Bit4) (highSt : CircuitState) (postW : Array Bit4)
    (cap : Nat) (concreteEnv : SvexEnv) :
    EnvSymOk net roms st lowSt preW highSt postW (Std.HashMap.emptyWithCapacity cap) concreteEnv := by
  intro name
  have hemp : (Std.HashMap.emptyWithCapacity cap : Std.HashMap String SymVal).getD name .x = .x := by
    rw [hashMap_getD_eq]; simp [Std.HashMap.get?_eq_getElem?]
  rw [hemp]; exact True.intro

theorem envSymOk_insert {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt : CircuitState} {preW : Array Bit4} {highSt : CircuitState} {postW : Array Bit4}
    {symEnv : Std.HashMap String SymVal} {concreteEnv : SvexEnv}
    (h : EnvSymOk net roms st lowSt preW highSt postW symEnv concreteEnv)
    (k0 : String) (sv : SymVal)
    (hv : SymValOkNet net roms st lowSt preW highSt postW sv (concreteEnv k0)) :
    EnvSymOk net roms st lowSt preW highSt postW (symEnv.insert k0 sv) concreteEnv := by
  intro name
  rw [hashMap_getD_insert]
  by_cases hk : k0 == name
  · have hEq : k0 = name := beq_iff_eq.mp hk
    subst hEq; simp only [beq_self_eq_true, ↓reduceIte]; exact hv
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]; exact h name

theorem envSymOk_insert2 {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt : CircuitState} {preW : Array Bit4} {highSt : CircuitState} {postW : Array Bit4}
    {symEnv : Std.HashMap String SymVal} {concreteEnv : SvexEnv}
    (h : EnvSymOk net roms st lowSt preW highSt postW symEnv concreteEnv)
    (k1 : String) (sv1 : SymVal)
    (hv1 : SymValOkNet net roms st lowSt preW highSt postW sv1 (concreteEnv k1))
    (k2 : String) (sv2 : SymVal)
    (hv2 : SymValOkNet net roms st lowSt preW highSt postW sv2 (concreteEnv k2)) :
    EnvSymOk net roms st lowSt preW highSt postW ((symEnv.insert k1 sv1).insert k2 sv2) concreteEnv :=
  envSymOk_insert (envSymOk_insert h k1 sv1 hv1) k2 sv2 hv2

theorem envSymOk_getD {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt : CircuitState} {preW : Array Bit4} {highSt : CircuitState} {postW : Array Bit4}
    {symEnv : Std.HashMap String SymVal} {concreteEnv : SvexEnv}
    (h : EnvSymOk net roms st lowSt preW highSt postW symEnv concreteEnv) :
    ∀ name : String,
      SymValOkNet net roms st lowSt preW highSt postW (symEnv.getD name .x) (concreteEnv name) :=
  h

attribute [irreducible] EnvSymOk

private theorem array_set!_symBit_getElem {arr : Array SymBit} {b : Nat} {sb : SymBit}
    {k : Nat} (hk : k < (arr.set! b sb).size) :
    ∃ hk0 : k < arr.size, (arr.set! b sb)[k]'hk = if k = b then sb else arr[k]'hk0 := by
  have hsz : (arr.set! b sb).size = arr.size := by simp
  have hk0 : k < arr.size := hsz ▸ hk
  refine ⟨hk0, ?_⟩
  by_cases hkb : k = b
  · subst hkb
    simp [Array.set!, Array.setIfInBounds, hk0]
  · by_cases hbLt : b < arr.size
    · simp [hkb, Array.set!, Array.setIfInBounds, hbLt, Array.getElem_set_ne hbLt hk0 (Ne.symm hkb)]
    · simp [hkb, Array.set!, Array.setIfInBounds, hbLt]

private theorem pass1_dffGroups_ok {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {seqMap : Std.HashMap String Nat} {paramMap : Std.HashMap String FourVec}
    {m : SvexMachine} {binds : Array (String × Nat)}
    {leanSt lowSt highSt : CircuitState} {preW postW : Array Bit4}
    {svexEnv : SvexEnv} {prevN6 currRst rx : Bool}
    (hParam : buildUniqueMap m.params = .ok paramMap)
    (hd : DisjointKeysProps net roms seqMap paramMap m)
    (hBindSz : binds.size = net.dffs.size)
    (hBindSeq : ∀ i (hi : i < binds.size), seqMap.contains binds[i].1 = true)
    (hDffRel : ∀ i (_hi : i < net.dffs.size),
      leanSt.dffs.getD i .x ≤ (svexEnv (binds.getD i ("", 0)).1).bit (binds.getD i ("", 0)).2)
    (hAsyncPrev : prevN6 = true → AsyncResetConsistent net leanSt)
    (hlowDffs : ∀ i (_hi : i < net.dffs.size),
      lowSt.dffs.getD i .x =
        if currRst then leanSt.dffs.getD i .x
        else dffAsyncResetVal (net.dffs.getD i default).kind (leanSt.dffs.getD i .x))
    (hDffSeed : ∀ i (_hi : i < net.dffs.size),
      preW.getD (net.dffs.getD i default).q .x = lowSt.dffs.getD i .x)
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    {dffInit : Std.HashMap String (Array (Nat × Nat))}
    (hdffEmpty : ∀ sv, dffInit.get? sv = none)
    {e4 : Std.HashMap String SymVal}
    (he4 : EnvSymOk net roms st lowSt preW highSt postW e4 (halfClockEnv m svexEnv false currRst rx)) :
    EnvSymOk net roms st lowSt preW highSt postW
      ((foldRange net.dffs.size dffInit
          fun acc idx =>
            match binds[idx]? with
            | some (sv, bit) => acc.insert sv ((acc.getD sv #[]).push (bit, idx))
            | none => acc).toList.foldl (init := e4) fun acc (sv, lst) =>
        let mx := lst.foldl (fun a (b, _) => max a (b + 1)) 0
        let bits := lst.foldl (init := Array.replicate mx SymBit.ofX) fun arr (b, didx) =>
          let d := net.dffs.getD didx default
          let sb :=
            if (d.kind == .dffce || d.kind == .dffpe) && !prevN6 && !currRst then SymBit.ofX
            else SymBit.ofRes (st.preTbl.resolve d.q) 0
          arr.set! b sb
        acc.insert sv (.bits bits .x))
      (halfClockEnv m svexEnv false currRst rx) := by
  let W := stepWireValNet net lowSt preW highSt postW
  let cEnv := halfClockEnv m svexEnv false currRst rx
  let dffGroups : Std.HashMap String (Array (Nat × Nat)) :=
    foldRange net.dffs.size dffInit fun acc idx =>
      match binds[idx]? with
      | some (sv, bit) => acc.insert sv ((acc.getD sv #[]).push (bit, idx))
      | none => acc
  have hDffGroups : ∀ sv lst, dffGroups.get? sv = some lst →
      seqMap.contains sv = true ∧
      ∀ p ∈ lst.toList, p.2 < net.dffs.size ∧ binds.getD p.2 ("", 0) = (sv, p.1) := by
    dsimp only [dffGroups]
    apply foldRange_inv net.dffs.size dffInit _
      (fun (g : Std.HashMap String (Array (Nat × Nat))) => ∀ sv lst, g.get? sv = some lst →
        seqMap.contains sv = true ∧
        ∀ p ∈ lst.toList, p.2 < net.dffs.size ∧ binds.getD p.2 ("", 0) = (sv, p.1))
    · intro sv lst h; rw [hdffEmpty sv] at h; cases h
    · intro acc idx hidx hacc sv lst hget
      have hidxB : idx < binds.size := hBindSz.symm ▸ hidx
      have hElem : binds[idx]? = some binds[idx] := Array.getElem?_eq_getElem hidxB
      rw [hElem] at hget
      cases hbi : binds[idx] with
      | mk sv0 bit0 =>
        rw [hbi] at hget; dsimp only at hget
        rw [hashMap_get?_insert] at hget
        by_cases hkeq : sv0 == sv
        · have hEq : sv0 = sv := beq_iff_eq.mp hkeq; subst hEq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
          subst hget
          have hsvSeq : seqMap.contains sv0 = true := by
            have h1 := hBindSeq idx hidxB; rw [hbi] at h1; exact h1
          refine ⟨hsvSeq, fun p hp => ?_⟩
          rw [Array.toList_push, List.mem_append] at hp
          rcases hp with hold | hnew
          · cases hprev : acc.get? sv0 with
            | none => rw [hashMap_getD_eq, hprev] at hold; simp at hold
            | some prevLst =>
              rw [hashMap_getD_eq, hprev] at hold
              exact (hacc sv0 prevLst hprev).2 p hold
          · rcases List.mem_singleton.mp hnew with rfl
            refine ⟨hidx, ?_⟩
            rw [array_getD_pos _ _ _ hidxB, hbi]
        · simp only [hkeq, Bool.false_eq_true, ↓reduceIte] at hget
          exact hacc sv lst hget
  exact list_foldl_inv dffGroups.toList e4 _ (fun e => EnvSymOk net roms st lowSt preW highSt postW e cEnv) he4
    fun acc entry hentry hacc => by
      rcases entry with ⟨sv, lst⟩
      dsimp only
      have hget := hashMap_mem_toList_get? dffGroups sv lst hentry
      rcases hDffGroups sv lst hget with ⟨hsvSeq, hLstOk⟩
      refine envSymOk_insert hacc sv _ ?_
      dsimp only [cEnv]; rw [halfClockEnv_of_seq hParam hd svexEnv false currRst rx hsvSeq]
      refine ⟨?_, fun _ _ => Bit4.x_le _⟩
      let mx := lst.foldl (fun a (b, _) => max a (b + 1)) 0
      apply array_foldl_inv lst (Array.replicate mx SymBit.ofX) _
        (fun arr => ∀ k (hk : k < arr.size), SymBitOk W arr[k] ((svexEnv sv).bit k))
      · intro k hk; simp only [Array.getElem_replicate]; exact symBitOk_ofX W _
      · intro arr j hj harr
        have hmemL : lst[j] ∈ lst.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hj)
        rcases hlj : lst[j] with ⟨b, didx⟩
        rw [hlj] at hmemL
        dsimp only
        intro k hk
        rcases array_set!_symBit_getElem hk with ⟨hk0, hsetEq⟩
        rw [hsetEq]
        by_cases hkb : k = b
        · subst hkb; simp only [↓reduceIte]
          rcases hLstOk (k, didx) hmemL with ⟨hdidx, hbindEq⟩
          by_cases hcond : (((net.dffs.getD didx default).kind == .dffce ||
                             (net.dffs.getD didx default).kind == .dffpe) && !prevN6 && !currRst) = true
          · simp only [hcond, ↓reduceIte]; exact symBitOk_ofX W _
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            have hqLt : (net.dffs.getD didx default).q < net.numWires := (netlist_dff_in_bounds hd.hwf didx hdidx).1
            have hRes := symBitOk_ofRes W (st.preTbl.resolve (net.dffs.getD didx default).q) 0
            rw [evalResWire_pre_eq hst.hPreTbl hqLt, hDffSeed didx hdidx] at hRes
            have hLowEqLean : lowSt.dffs.getD didx .x = leanSt.dffs.getD didx .x := by
              rw [hlowDffs didx hdidx]
              cases currRst with
              | true => rfl
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases hdk : (net.dffs.getD didx default).kind with
                | dffre | dffse => rfl
                | dffce =>
                  have hp6 : prevN6 = true := by
                    cases hp : prevN6
                    · exfalso; apply hcond; rw [hdk, hp]; decide
                    · rfl
                  have hc := hAsyncPrev hp6 didx hdidx
                  change match (net.dffs.getD didx default).kind with | .dffce => _ | .dffpe => _ | _ => True at hc
                  rw [hdk] at hc; rw [hc]; rfl
                | dffpe =>
                  have hp6 : prevN6 = true := by
                    cases hp : prevN6
                    · exfalso; apply hcond; rw [hdk, hp]; decide
                    · rfl
                  have hc := hAsyncPrev hp6 didx hdidx
                  change match (net.dffs.getD didx default).kind with | .dffce => _ | .dffpe => _ | _ => True at hc
                  rw [hdk] at hc; rw [hc]; rfl
            rw [hLowEqLean] at hRes
            have hRelDff := hDffRel didx hdidx
            rw [hbindEq] at hRelDff
            exact hRes.mono hRelDff
        · simp only [hkb, ↓reduceIte]; exact harr k hk0

private theorem pass1_e1_to_e3_ok {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {seqMap : Std.HashMap String Nat} {paramMap : Std.HashMap String FourVec}
    {m : SvexMachine} {constSeqKeys : Array (String × FourVec)}
    {leanSt lowSt highSt : CircuitState} {preW postW : Array Bit4}
    {svexEnv : SvexEnv} {currRst rx : Bool}
    (hParam : buildUniqueMap m.params = .ok paramMap)
    (hd : DisjointKeysProps net roms seqMap paramMap m)
    (hPromParams : ∀ j (_hj : j < net.proms.size),
      paramMap.get? (hierToSvar ((net.proms.getD j default).name ++ "/ram_MEM") 0) =
        some (FourVec.ofNat (romRowsToNat (roms.getD (net.proms.getD j default).romIdx #[]))))
    (hConstInSeq : ∀ i (hi : i < constSeqKeys.size), seqMap.contains constSeqKeys[i].1 = true)
    (hRel : SvexStateRelNet net constSeqKeys leanSt svexEnv)
    {e0 : Std.HashMap String SymVal}
    (he0 : EnvSymOk net roms st lowSt preW highSt postW e0 (halfClockEnv m svexEnv false currRst rx)) :
    EnvSymOk net roms st lowSt preW highSt postW
      (foldRange net.proms.size
        (constSeqKeys.foldl (init := m.params.foldl (init := e0) fun acc (k, v) => acc.insert k (.q v))
          fun acc (k, v) => acc.insert k (.q v))
        fun acc idx =>
          let pr := net.proms.getD idx default
          acc.insert (hierToSvar (pr.name ++ "/ram_MEM") 0) (.promRom idx))
      (halfClockEnv m svexEnv false currRst rx) := by
  apply foldRange_inv net.proms.size _ _
    (fun e => EnvSymOk net roms st lowSt preW highSt postW e (halfClockEnv m svexEnv false currRst rx))
  · apply array_foldl_inv constSeqKeys _ _
      (fun e => EnvSymOk net roms st lowSt preW highSt postW e (halfClockEnv m svexEnv false currRst rx))
    · apply array_foldl_inv m.params e0 _
        (fun e => EnvSymOk net roms st lowSt preW highSt postW e (halfClockEnv m svexEnv false currRst rx)) he0
      intro acc i hi hacc
      have hget := buildUniqueMap_get?_elem m.params paramMap hParam i hi
      cases hp : m.params[i] with
      | mk k v =>
        rw [hp] at hget; dsimp only at hget ⊢
        apply envSymOk_insert hacc
        rw [halfClockEnv_of_param hParam hd svexEnv false currRst rx hget]
        exact FourVec.le_refl v
    · intro acc i hi hacc
      have hseqK := hConstInSeq i hi
      have hleK := hRel.hConsts i hi
      cases hp : constSeqKeys[i] with
      | mk k v =>
        rw [hp] at hseqK hleK; dsimp only at hseqK hleK ⊢
        apply envSymOk_insert hacc
        rw [halfClockEnv_of_seq hParam hd svexEnv false currRst rx hseqK]
        exact hleK
  · intro acc idx hidx hacc
    apply envSymOk_insert hacc
    rw [halfClockEnv_of_param hParam hd svexEnv false currRst rx (hPromParams idx hidx)]
    refine ⟨hidx, fun k _ => ?_⟩
    rw [FourVec.bit_ofNat]; exact Bit4.le_refl _

private theorem pass1_e4a_ok {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {m : SvexMachine}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    {svexEnv : SvexEnv} {currRst rx : Bool}
    (hnw : 2 < net.numWires)
    (hSeedRx : preW.getD 2 .x = Bit4.ofBool rx)
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    {e3 : Std.HashMap String SymVal}
    (he3 : EnvSymOk net roms st lowSt preW highSt postW e3 (halfClockEnv m svexEnv false currRst rx)) :
    EnvSymOk net roms st lowSt preW highSt postW
      (e3
        |>.insert svexCoreClkKey (.q FourVec.zero)
        |>.insert svexRstKey (.q (FourVec.ofBool currRst))
        |>.insert svexRxKey (.bits #[SymBit.ofRes (st.preTbl.resolve 2) 0] .zero))
      (halfClockEnv m svexEnv false currRst rx) := by
  refine envSymOk_insert2 (envSymOk_insert he3 _ _ ?_) _ _ ?_ _ _ ?_
  · have hc : halfClockEnv m svexEnv false currRst rx svexCoreClkKey = FourVec.zero := by
      unfold halfClockEnv; simp [FourVec.ofBool, FourVec.zero]
    rw [hc]; exact FourVec.le_refl _
  · have hc : halfClockEnv m svexEnv false currRst rx svexRstKey = FourVec.ofBool currRst := by
      unfold halfClockEnv
      have h1 : (svexRstKey == svexCoreClkKey) = false := by decide
      simp [h1]
    rw [hc]; exact FourVec.le_refl _
  · have hc : halfClockEnv m svexEnv false currRst rx svexRxKey = FourVec.ofBool rx := by
      unfold halfClockEnv
      have h1 : (svexRxKey == svexCoreClkKey) = false := by decide
      have h2 : (svexRxKey == svexRstKey) = false := by decide
      simp [h1, h2]
    rw [hc]
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      change SymBitOk (stepWireValNet net lowSt preW highSt postW)
        (SymBit.ofRes (st.preTbl.resolve 2) 0) ((FourVec.ofBool rx).bit 0)
      rw [FourVec.bit_ofBool_zero]
      have h1 := symBitOk_ofRes (stepWireValNet net lowSt preW highSt postW) (st.preTbl.resolve 2) 0
      rw [evalResWire_pre_eq hst.hPreTbl hnw, hSeedRx] at h1
      exact h1
    · rw [fourVec_bit_ofBool_pos rx hk]; exact Bit4.le_refl .zero

private theorem pass1_e4b_ok {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {seqMap : Std.HashMap String Nat} {paramMap : Std.HashMap String FourVec}
    {m : SvexMachine} {constSeqKeys : Array (String × FourVec)}
    {leanSt lowSt highSt : CircuitState} {preW postW : Array Bit4}
    {svexEnv : SvexEnv} {prevN6 currRst rx : Bool}
    (hParam : buildUniqueMap m.params = .ok paramMap)
    (hd : DisjointKeysProps net roms seqMap paramMap m)
    (hRel : SvexStateRelNet net constSeqKeys leanSt svexEnv)
    (hN66Eq : svexEnv svexN66DelayKey = FourVec.ofBool prevN6)
    {e4a : Std.HashMap String SymVal}
    (he4a : EnvSymOk net roms st lowSt preW highSt postW e4a (halfClockEnv m svexEnv false currRst rx)) :
    EnvSymOk net roms st lowSt preW highSt postW
      (e4a
        |>.insert svexCoreClkDelayKey (.q FourVec.one)
        |>.insert svexN66DelayKey (.q (FourVec.ofBool prevN6)))
      (halfClockEnv m svexEnv false currRst rx) := by
  refine envSymOk_insert2 he4a _ _ ?_ _ _ ?_
  · rw [halfClockEnv_of_seq hParam hd svexEnv false currRst rx hd.hCoreClkSeq, hRel.hCoreClk]
    exact FourVec.le_refl _
  · rw [halfClockEnv_of_seq hParam hd svexEnv false currRst rx hd.hN66Seq, hN66Eq]
    exact FourVec.le_refl _

private theorem pass1_e6_to_e8_ok {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {seqMap : Std.HashMap String Nat} {paramMap : Std.HashMap String FourVec}
    {m : SvexMachine} {constSeqKeys : Array (String × FourVec)}
    {leanSt lowSt highSt : CircuitState} {preW postW : Array Bit4}
    {svexEnv : SvexEnv} {currRst rx : Bool}
    (hParam : buildUniqueMap m.params = .ok paramMap)
    (hd : DisjointKeysProps net roms seqMap paramMap m)
    (hRel : SvexStateRelNet net constSeqKeys leanSt svexEnv)
    (hlowSh : StateShape net lowSt)
    (hlowProm : lowSt.promBps = leanSt.promBps)
    (hlowSdpb : lowSt.sdpbs = leanSt.sdpbs)
    (hlowSdpx : lowSt.sdpx9bs = leanSt.sdpx9bs)
    (hSeedProm : ∀ idx (_hidx : idx < net.proms.size) k (_hk1 : k < (net.proms.getD idx default).dout.size)
      (_hk2 : k < (net.proms.getD idx default).bitWidth),
      preW.getD ((net.proms.getD idx default).dout.getD k 0) .x =
        (lowSt.promBps.getD idx (Bit4.allX (net.proms.getD idx default).bitWidth)).getD k .x)
    (hSeedSdpb : ∀ idx (_hidx : idx < net.sdpbs.size) k (_hk1 : k < (net.sdpbs.getD idx default).dout.size)
      (_hk2 : k < (net.sdpbs.getD idx default).bitWidth),
      preW.getD ((net.sdpbs.getD idx default).dout.getD k 0) .x =
        (lowSt.sdpbs.getD idx (sdpbAllX (net.sdpbs.getD idx default).bitWidth)).bpReg.getD k .x)
    (hSeedSdpx : ∀ idx (_hidx : idx < net.sdpx9bs.size) k (_hk1 : k < (net.sdpx9bs.getD idx default).dout.size)
      (_hk2 : k < 9),
      preW.getD ((net.sdpx9bs.getD idx default).dout.getD k 0) .x =
        (lowSt.sdpx9bs.getD idx sdpx9bAllX).bpReg.getD k .x)
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    {e5 : Std.HashMap String SymVal}
    (he5 : EnvSymOk net roms st lowSt preW highSt postW e5 (halfClockEnv m svexEnv false currRst rx)) :
    EnvSymOk net roms st lowSt preW highSt postW
      (foldRange net.sdpx9bs.size
        (foldRange net.sdpbs.size
          (foldRange net.proms.size e5 fun acc idx =>
            let pr := net.proms.getD idx default
            acc.insert (hierToSvar (pr.name ++ "/bp_reg_sync") 1)
              (.bits (pr.dout.map fun w => SymBit.ofRes (st.preTbl.resolve w) 0) .x))
          fun acc idx =>
            let s := net.sdpbs.getD idx default
            acc
              |>.insert (hierToSvar (s.name ++ "/bp_reg_sync") 1)
                  (.bits (s.dout.map fun w => SymBit.ofRes (st.preTbl.resolve w) 0) .x)
              |>.insert (hierToSvar (s.name ++ "/ram_MEM") 1) (.sdpbMem idx false))
        fun acc idx =>
          let s := net.sdpx9bs.getD idx default
          acc
            |>.insert (hierToSvar (s.name ++ "/bp_reg_sync") 1)
                (.bits (s.dout.map fun w => SymBit.ofRes (st.preTbl.resolve w) 0) .x)
            |>.insert (hierToSvar (s.name ++ "/ram_MEM") 1) (.sdpx9bMem false))
      (halfClockEnv m svexEnv false currRst rx) := by
  let W := stepWireValNet net lowSt preW highSt postW
  apply foldRange_inv net.sdpx9bs.size _ _
    (fun e => EnvSymOk net roms st lowSt preW highSt postW e (halfClockEnv m svexEnv false currRst rx))
  · apply foldRange_inv net.sdpbs.size _ _
      (fun e => EnvSymOk net roms st lowSt preW highSt postW e (halfClockEnv m svexEnv false currRst rx))
    · apply foldRange_inv net.proms.size e5 _
        (fun e => EnvSymOk net roms st lowSt preW highSt postW e (halfClockEnv m svexEnv false currRst rx)) he5
      intro acc idx hidx hacc
      apply envSymOk_insert hacc
      rw [halfClockEnv_of_seq hParam hd svexEnv false currRst rx (hd.hPromSeq idx hidx)]
      have hpWf := netlist_prom_wf hd.hwf idx hidx
      dsimp only at hpWf
      refine ⟨fun k hk => ?_, fun _ _ => Bit4.x_le _⟩
      have hkSz : k < (net.proms.getD idx default).dout.size := by simpa using hk
      have hkBw : k < (net.proms.getD idx default).bitWidth := hpWf.2.2.1 ▸ hkSz
      have hwLt : (net.proms.getD idx default).dout[k] < net.numWires :=
        of_decide_eq_true (Array.all_eq_true.mp hpWf.2.2.2.2.2.2.2.1 k hkSz)
      simp only [Array.getElem_map]
      have hRes := symBitOk_ofRes W (st.preTbl.resolve (net.proms.getD idx default).dout[k]) 0
      have hWireEq : evalResWire W 0 (st.preTbl.resolve (net.proms.getD idx default).dout[k]) =
          (leanSt.promBps.getD idx (Bit4.allX (net.proms.getD idx default).bitWidth)).getD k .x := by
        rw [evalResWire_pre_eq hst.hPreTbl hwLt, ← array_getD_pos _ k 0 hkSz,
            hSeedProm idx hidx k hkSz hkBw, hlowProm]
      rw [hWireEq] at hRes
      exact hRes.mono (hRel.hPromBps idx hidx k hkBw)
    · intro acc idx hidx hacc
      have hsSeq := hd.hSdpbSeq idx hidx
      have hsWf := netlist_sdpb_wf hd.hwf idx hidx
      dsimp only at hsWf
      apply envSymOk_insert
      · apply envSymOk_insert hacc
        rw [halfClockEnv_of_seq hParam hd svexEnv false currRst rx hsSeq.1]
        refine ⟨fun k hk => ?_, fun _ _ => Bit4.x_le _⟩
        have hkSz : k < (net.sdpbs.getD idx default).dout.size := by simpa using hk
        have hkBw : k < (net.sdpbs.getD idx default).bitWidth := hsWf.2.2.2.2.1 ▸ hkSz
        have hwLt : (net.sdpbs.getD idx default).dout[k] < net.numWires :=
          of_decide_eq_true (Array.all_eq_true.mp hsWf.2.2.2.2.2.2.2.2.2.2.2 k hkSz)
        simp only [Array.getElem_map]
        have hRes := symBitOk_ofRes W (st.preTbl.resolve (net.sdpbs.getD idx default).dout[k]) 0
        have hWireEq : evalResWire W 0 (st.preTbl.resolve (net.sdpbs.getD idx default).dout[k]) =
            (leanSt.sdpbs.getD idx (sdpbAllX (net.sdpbs.getD idx default).bitWidth)).bpReg.getD k .x := by
          rw [evalResWire_pre_eq hst.hPreTbl hwLt, ← array_getD_pos _ k 0 hkSz,
              hSeedSdpb idx hidx k hkSz hkBw, hlowSdpb]
        rw [hWireEq] at hRes
        exact hRes.mono (hRel.hSdpbBp idx hidx k hkBw)
      · rw [halfClockEnv_of_seq hParam hd svexEnv false currRst rx hsSeq.2]
        refine ⟨hidx, fun k hk => ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hsLow : idx < lowSt.sdpbs.size := hlowSh.2.2.2.2.2.1.symm ▸ hidx
        have hsLean : idx < leanSt.sdpbs.size := hlowSdpb ▸ hsLow
        rw [hlowSdpb, array_getD_pos leanSt.sdpbs idx _ hsLean]
        have hRelMem := hRel.hSdpbMem idx hidx k hk
        rwa [array_getD_pos leanSt.sdpbs idx _ hsLean] at hRelMem
  · intro acc idx hidx hacc
    have hsSeq := hd.hSdpxSeq idx hidx
    have hsWfAll := netlist_sdpx9b_wf hd.hwf
    have hsWf := hsWfAll.2 idx hidx
    dsimp only at hsWf
    have hidx0 : idx = 0 := by have := hsWfAll.1; omega
    apply envSymOk_insert
    · apply envSymOk_insert hacc
      rw [halfClockEnv_of_seq hParam hd svexEnv false currRst rx hsSeq.1]
      refine ⟨fun k hk => ?_, fun _ _ => Bit4.x_le _⟩
      have hkSz : k < (net.sdpx9bs.getD idx default).dout.size := by simpa using hk
      have hk9 : k < 9 := hsWf.2.2.2.1 ▸ hkSz
      have hwLt : (net.sdpx9bs.getD idx default).dout[k] < net.numWires :=
        of_decide_eq_true (Array.all_eq_true.mp hsWf.2.2.2.2.2.2.2.2.2.2 k hkSz)
      simp only [Array.getElem_map]
      have hRes := symBitOk_ofRes W (st.preTbl.resolve (net.sdpx9bs.getD idx default).dout[k]) 0
      have hWireEq : evalResWire W 0 (st.preTbl.resolve (net.sdpx9bs.getD idx default).dout[k]) =
          (leanSt.sdpx9bs.getD idx sdpx9bAllX).bpReg.getD k .x := by
        rw [evalResWire_pre_eq hst.hPreTbl hwLt, ← array_getD_pos _ k 0 hkSz,
            hSeedSdpx idx hidx k hkSz hk9, hlowSdpx]
      rw [hWireEq] at hRes
      exact hRes.mono (hRel.hSdpxBp idx hidx k hk9)
    · rw [halfClockEnv_of_seq hParam hd svexEnv false currRst rx hsSeq.2]
      subst hidx0
      refine ⟨hidx, fun k hk => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsLow : 0 < lowSt.sdpx9bs.size := hlowSh.2.2.2.2.2.2.2.1.symm ▸ hidx
      have hsLean : 0 < leanSt.sdpx9bs.size := hlowSdpx ▸ hsLow
      rw [hlowSdpx, array_getD_pos leanSt.sdpx9bs 0 _ hsLean]
      have hRelMem := hRel.hSdpxMem 0 hidx k hk
      rwa [array_getD_pos leanSt.sdpx9bs 0 _ hsLean] at hRelMem

private theorem pass1_e9_to_e10_ok {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {seqMap : Std.HashMap String Nat} {paramMap : Std.HashMap String FourVec}
    {m : SvexMachine} {constSeqKeys : Array (String × FourVec)}
    {leanSt lowSt highSt : CircuitState} {preW postW : Array Bit4}
    {svexEnv : SvexEnv} {currRst rx : Bool}
    (hParam : buildUniqueMap m.params = .ok paramMap)
    (hd : DisjointKeysProps net roms seqMap paramMap m)
    (hRel : SvexStateRelNet net constSeqKeys leanSt svexEnv)
    (hlowSh : StateShape net lowSt)
    (hlowRam16 : lowSt.ram16s = leanSt.ram16s)
    (hlowDsp : lowSt.dsps = leanSt.dsps)
    (hnwLe : net.numWires ≤ DSP_A_OFF)
    {e8 : Std.HashMap String SymVal}
    (he8 : EnvSymOk net roms st lowSt preW highSt postW e8 (halfClockEnv m svexEnv false currRst rx)) :
    EnvSymOk net roms st lowSt preW highSt postW
      (foldRange net.dsps.size
        (foldRange net.ram16s.size e8 fun acc idx =>
          let r := net.ram16s.getD idx default
          foldRange 4 acc fun acc2 pl =>
            acc2.insert (hierToSvar (r.name ++ s!"/mem{pl}") 1) (.ram16 idx pl false))
        fun acc idx =>
          let d := net.dsps.getD idx default
          acc
            |>.insert (hierToSvar (d.name ++ "/ina_reg_sync") 1)
                (.bits (Array.ofFn (n := d.wa) fun k => SymBit.ofWire (dspAVar idx k.val)) .x)
            |>.insert (hierToSvar (d.name ++ "/inb_reg_sync") 1)
                (.bits (Array.ofFn (n := d.wb) fun k => SymBit.ofWire (dspBVar idx k.val)) .x)
            |>.insert (hierToSvar (d.name ++ "/A_CLK") 1) (.q FourVec.one)
            |>.insert (hierToSvar (d.name ++ "/B_CLK") 1) (.q FourVec.one))
      (halfClockEnv m svexEnv false currRst rx) := by
  let W := stepWireValNet net lowSt preW highSt postW
  apply foldRange_inv net.dsps.size _ _
    (fun e => EnvSymOk net roms st lowSt preW highSt postW e (halfClockEnv m svexEnv false currRst rx))
  · apply foldRange_inv net.ram16s.size e8 _
      (fun e => EnvSymOk net roms st lowSt preW highSt postW e (halfClockEnv m svexEnv false currRst rx)) he8
    intro acc idx hidx hacc
    apply foldRange_inv 4 acc _
      (fun e => EnvSymOk net roms st lowSt preW highSt postW e (halfClockEnv m svexEnv false currRst rx)) hacc
    intro acc2 pl hpl hacc2
    apply envSymOk_insert hacc2
    rw [halfClockEnv_of_seq hParam hd svexEnv false currRst rx (hd.hRam16Seq idx hidx pl hpl)]
    refine ⟨hidx, hpl, fun addr haddr => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hrLow : idx < lowSt.ram16s.size := hlowSh.2.1.symm ▸ hidx
    have hrLean : idx < leanSt.ram16s.size := hlowRam16 ▸ hrLow
    rw [hlowRam16, array_getD_pos leanSt.ram16s idx _ hrLean]
    have hRelR := hRel.hRam16s idx hidx pl hpl addr haddr
    rwa [array_getD_pos leanSt.ram16s idx _ hrLean] at hRelR
  · intro acc idx hidx hacc
    have hdSeq := hd.hDspSeq idx hidx
    have hdWfAll := netlist_dsp_svex_wf hd.hwf
    have hdWf := hdWfAll.2 idx hidx
    dsimp only at hdWf
    have hd3 : idx < 3 := hdWfAll.1 ▸ hidx
    have hdLow : idx < lowSt.dsps.size := hlowSh.2.2.2.2.2.2.2.2.2.1.symm ▸ hidx
    have hdLean : idx < leanSt.dsps.size := hlowDsp ▸ hdLow
    refine envSymOk_insert2 (envSymOk_insert2 hacc _ _ ?_ _ _ ?_) _ _ ?_ _ _ ?_
    · rw [halfClockEnv_of_seq hParam hd svexEnv false currRst rx hdSeq.1]
      refine ⟨fun k hk => ?_, fun _ _ => Bit4.x_le _⟩
      have hkWa : k < (net.dsps.getD idx default).wa := by simpa using hk
      have hk40 : k < 40 := Nat.lt_of_lt_of_le hkWa hdWf.2.2.2.2.1
      simp only [Array.getElem_ofFn]
      have hW := symBitOk_ofWire W (dspAVar idx k)
      dsimp only [W] at hW
      rw [stepWireValNet_dspA hnwLe lowSt preW highSt postW hd3 hk40, hlowDsp,
          array_getD_pos leanSt.dsps idx _ hdLean] at hW
      have hRelA := hRel.hDspA idx hidx k hkWa
      rw [array_getD_pos leanSt.dsps idx _ hdLean] at hRelA
      exact hW.mono hRelA
    · rw [halfClockEnv_of_seq hParam hd svexEnv false currRst rx hdSeq.2.1]
      refine ⟨fun k hk => ?_, fun _ _ => Bit4.x_le _⟩
      have hkWb : k < (net.dsps.getD idx default).wb := by simpa using hk
      have hk40 : k < 40 := Nat.lt_of_lt_of_le hkWb hdWf.2.2.2.2.2.1
      simp only [Array.getElem_ofFn]
      have hW := symBitOk_ofWire W (dspBVar idx k)
      dsimp only [W] at hW
      rw [stepWireValNet_dspB hnwLe lowSt preW highSt postW hd3 hk40, hlowDsp,
          array_getD_pos leanSt.dsps idx _ hdLean] at hW
      have hRelB := hRel.hDspB idx hidx k hkWb
      rw [array_getD_pos leanSt.dsps idx _ hdLean] at hRelB
      exact hW.mono hRelB
    · rw [halfClockEnv_of_seq hParam hd svexEnv false currRst rx hdSeq.2.2.1,
          (hRel.hDspClk idx hidx).1]
      exact FourVec.le_refl _
    · rw [halfClockEnv_of_seq hParam hd svexEnv false currRst rx hdSeq.2.2.2,
          (hRel.hDspClk idx hidx).2]
      exact FourVec.le_refl _

private def buildPass1EnvGen (net : Netlist) (m : SvexMachine) (st : StepTables)
    (constSeqKeys : Array (String × FourVec))
    (prevN6 currRst : Bool)
    (e0 : Std.HashMap String SymVal)
    (dffInit : Std.HashMap String (Array (Nat × Nat)))
    (binds : Array (String × Nat)) : Std.HashMap String SymVal :=
  let e1 := m.params.foldl (init := e0) fun acc (k, v) => acc.insert k (.q v)
  let e2 := constSeqKeys.foldl (init := e1) fun acc (k, v) => acc.insert k (.q v)
  let e3 := foldRange net.proms.size e2 fun acc idx =>
    let pr := net.proms.getD idx default
    acc.insert (hierToSvar (pr.name ++ "/ram_MEM") 0) (.promRom idx)
  let e4 := e3
    |>.insert svexCoreClkKey (.q FourVec.zero)
    |>.insert svexRstKey (.q (FourVec.ofBool currRst))
    |>.insert svexRxKey (.bits #[SymBit.ofRes (st.preTbl.resolve 2) 0] .zero)
    |>.insert svexCoreClkDelayKey (.q FourVec.one)
    |>.insert svexN66DelayKey (.q (FourVec.ofBool prevN6))
  let dffGroups : Std.HashMap String (Array (Nat × Nat)) :=
    foldRange net.dffs.size dffInit fun acc idx =>
      match binds[idx]? with
      | some (sv, bit) => acc.insert sv ((acc.getD sv #[]).push (bit, idx))
      | none => acc
  let e5 := dffGroups.toList.foldl (init := e4) fun acc (sv, lst) =>
    let mx := lst.foldl (fun a (b, _) => max a (b + 1)) 0
    let bits := lst.foldl (init := Array.replicate mx SymBit.ofX) fun arr (b, didx) =>
      let d := net.dffs.getD didx default
      let sb :=
        if (d.kind == .dffce || d.kind == .dffpe) && !prevN6 && !currRst then SymBit.ofX
        else SymBit.ofRes (st.preTbl.resolve d.q) 0
      arr.set! b sb
    acc.insert sv (.bits bits .x)
  let e6 := foldRange net.proms.size e5 fun acc idx =>
    let pr := net.proms.getD idx default
    acc.insert (hierToSvar (pr.name ++ "/bp_reg_sync") 1)
      (.bits (pr.dout.map fun w => SymBit.ofRes (st.preTbl.resolve w) 0) .x)
  let e7 := foldRange net.sdpbs.size e6 fun acc idx =>
    let s := net.sdpbs.getD idx default
    acc
      |>.insert (hierToSvar (s.name ++ "/bp_reg_sync") 1)
          (.bits (s.dout.map fun w => SymBit.ofRes (st.preTbl.resolve w) 0) .x)
      |>.insert (hierToSvar (s.name ++ "/ram_MEM") 1) (.sdpbMem idx false)
  let e8 := foldRange net.sdpx9bs.size e7 fun acc idx =>
    let s := net.sdpx9bs.getD idx default
    acc
      |>.insert (hierToSvar (s.name ++ "/bp_reg_sync") 1)
          (.bits (s.dout.map fun w => SymBit.ofRes (st.preTbl.resolve w) 0) .x)
      |>.insert (hierToSvar (s.name ++ "/ram_MEM") 1) (.sdpx9bMem false)
  let e9 := foldRange net.ram16s.size e8 fun acc idx =>
    let r := net.ram16s.getD idx default
    foldRange 4 acc fun acc2 pl =>
      acc2.insert (hierToSvar (r.name ++ s!"/mem{pl}") 1) (.ram16 idx pl false)
  foldRange net.dsps.size e9 fun acc idx =>
    let d := net.dsps.getD idx default
    acc
      |>.insert (hierToSvar (d.name ++ "/ina_reg_sync") 1)
          (.bits (Array.ofFn (n := d.wa) fun k => SymBit.ofWire (dspAVar idx k.val)) .x)
      |>.insert (hierToSvar (d.name ++ "/inb_reg_sync") 1)
          (.bits (Array.ofFn (n := d.wb) fun k => SymBit.ofWire (dspBVar idx k.val)) .x)
      |>.insert (hierToSvar (d.name ++ "/A_CLK") 1) (.q FourVec.one)
      |>.insert (hierToSvar (d.name ++ "/B_CLK") 1) (.q FourVec.one)

private theorem array_foldl_pair_eq {α β γ : Type} (arr : Array (α × β))
    (f1 f2 : γ → α × β → γ) (hf : ∀ c a b, f1 c (a, b) = f2 c (a, b))
    (init1 init2 : γ) (hi : init1 = init2) :
    arr.foldl f1 init1 = arr.foldl f2 init2 := by
  subst hi
  have hfun : f1 = f2 := funext fun c => funext fun ⟨a, b⟩ => hf c a b
  rw [hfun]

private theorem list_foldl_pair_eq2 {α β γ : Type} (xs1 xs2 : List (α × β)) (hxs : xs1 = xs2)
    (f1 f2 : γ → α × β → γ) (hf : ∀ c a b, f1 c (a, b) = f2 c (a, b))
    (init1 init2 : γ) (hi : init1 = init2) :
    xs1.foldl f1 init1 = xs2.foldl f2 init2 := by
  subst hxs; subst hi
  have hfun : f1 = f2 := funext fun c => funext fun ⟨a, b⟩ => hf c a b
  rw [hfun]

private theorem foldRange_step_congr {α : Type} (n : Nat) (init1 init2 : α) (hi : init1 = init2)
    (f1 f2 : α → Nat → α) (hf : ∀ a idx, f1 a idx = f2 a idx) :
    foldRange n init1 f1 = foldRange n init2 f2 := by
  subst hi
  have hfun : f1 = f2 := funext fun a => funext fun idx => hf a idx
  rw [hfun]

private theorem buildPass1EnvNet_eq_gen (net : Netlist) (m : SvexMachine) (st : StepTables)
    (constSeqKeys : Array (String × FourVec)) (prevN6 currRst : Bool) :
    buildPass1EnvNet net m st constSeqKeys prevN6 currRst =
      buildPass1EnvGen net m st constSeqKeys prevN6 currRst
        (Std.HashMap.emptyWithCapacity 4096)
        (Std.HashMap.emptyWithCapacity 128)
        svexDffBindings := by
  dsimp only [buildPass1EnvNet, buildPass1EnvGen]
  refine congrArg (fun x => foldRange net.dsps.size x _) ?_
  refine congrArg (fun x => foldRange net.ram16s.size x _) ?_
  refine congrArg (fun x => foldRange net.sdpx9bs.size x _) ?_
  refine congrArg (fun x => foldRange net.sdpbs.size x _) ?_
  refine congrArg (fun x => foldRange net.proms.size x _) ?_
  apply list_foldl_pair_eq2
  · apply congrArg Std.HashMap.toList
    apply foldRange_step_congr _ _ _ rfl
    intro acc idx
    cases svexDffBindings[idx]? with
    | none => rfl
    | some p => cases p; rfl
  · intro acc sv lst
    dsimp only
  · refine congrArg (fun x => Std.HashMap.insert x _ _) ?_
    refine congrArg (fun x => Std.HashMap.insert x _ _) ?_
    refine congrArg (fun x => Std.HashMap.insert x _ _) ?_
    refine congrArg (fun x => Std.HashMap.insert x _ _) ?_
    refine congrArg (fun x => Std.HashMap.insert x _ _) ?_
    refine congrArg (fun x => foldRange net.proms.size x _) ?_
    apply array_foldl_pair_eq constSeqKeys _ _ (fun _ _ _ => rfl)
    exact array_foldl_pair_eq m.params _ _ (fun _ _ _ => rfl) _ _ rfl

private theorem buildPass1EnvGen_ok {net : Netlist} {roms : Array (Array Nat)}
    {seqMap : Std.HashMap String Nat} {paramMap : Std.HashMap String FourVec}
    {m : SvexMachine} {st : StepTables}
    {constSeqKeys : Array (String × FourVec)}
    {leanSt lowSt highSt : CircuitState} {preW postW : Array Bit4}
    {svexEnv : SvexEnv} {prevN6 currRst rx : Bool}
    {e0 : Std.HashMap String SymVal}
    {dffInit : Std.HashMap String (Array (Nat × Nat))}
    {binds : Array (String × Nat)}
    (hParam : buildUniqueMap m.params = .ok paramMap)
    (hd : DisjointKeysProps net roms seqMap paramMap m)
    (hPromParams : ∀ j (_hj : j < net.proms.size),
      paramMap.get? (hierToSvar ((net.proms.getD j default).name ++ "/ram_MEM") 0) =
        some (FourVec.ofNat (romRowsToNat (roms.getD (net.proms.getD j default).romIdx #[]))))
    (hConstInSeq : ∀ i (hi : i < constSeqKeys.size), seqMap.contains constSeqKeys[i].1 = true)
    (hRel : SvexStateRelNet net constSeqKeys leanSt svexEnv)
    (hN66Eq : svexEnv svexN66DelayKey = FourVec.ofBool prevN6)
    (hAsyncPrev : prevN6 = true → AsyncResetConsistent net leanSt)
    (hlowSh : StateShape net lowSt)
    (hlowRam16 : lowSt.ram16s = leanSt.ram16s)
    (hlowProm : lowSt.promBps = leanSt.promBps)
    (hlowSdpb : lowSt.sdpbs = leanSt.sdpbs)
    (hlowSdpx : lowSt.sdpx9bs = leanSt.sdpx9bs)
    (hlowDsp : lowSt.dsps = leanSt.dsps)
    (hlowDffs : ∀ i (_hi : i < net.dffs.size),
      lowSt.dffs.getD i .x =
        if currRst then leanSt.dffs.getD i .x
        else dffAsyncResetVal (net.dffs.getD i default).kind (leanSt.dffs.getD i .x))
    (hPreW : preW = evalCombAll net lowSt (seedAll net lowSt (svcInputs currRst rx)))
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    (hBindSz : binds.size = net.dffs.size)
    (hBindSeq : ∀ i (hi : i < binds.size), seqMap.contains binds[i].1 = true)
    (hDffRel : ∀ i (_hi : i < net.dffs.size),
      leanSt.dffs.getD i .x ≤ (svexEnv (binds.getD i ("", 0)).1).bit (binds.getD i ("", 0)).2)
    (he0 : EnvSymOk net roms st lowSt preW highSt postW e0 (halfClockEnv m svexEnv false currRst rx))
    (hdffEmpty : ∀ sv, dffInit.get? sv = none) :
    EnvSymOk net roms st lowSt preW highSt postW
      (buildPass1EnvGen net m st constSeqKeys prevN6 currRst e0 dffInit binds)
      (halfClockEnv m svexEnv false currRst rx) := by
  rcases netlist_cone_wf net roms hd.hwf with ⟨hssa, hdisj, _, _, hnw, hnwLe⟩
  have hSeeds := evalCombAll_seedAll_wires_getD net hssa hdisj hnw lowSt hlowSh currRst rx
  dsimp only at hSeeds
  rw [← hPreW] at hSeeds
  rcases hSeeds with ⟨_, _, hSeedRx, hSeedDff, hSeedProm, hSeedSdpb, hSeedSdpx⟩
  dsimp only [buildPass1EnvGen]
  exact pass1_e9_to_e10_ok hParam hd hRel hlowSh hlowRam16 hlowDsp hnwLe
    (pass1_e6_to_e8_ok hParam hd hRel hlowSh hlowProm hlowSdpb hlowSdpx hSeedProm hSeedSdpb hSeedSdpx hst
      (pass1_dffGroups_ok hParam hd hBindSz hBindSeq hDffRel hAsyncPrev hlowDffs hSeedDff hst hdffEmpty
        (pass1_e4b_ok hParam hd hRel hN66Eq
          (pass1_e4a_ok hnw hSeedRx hst
            (pass1_e1_to_e3_ok hParam hd hPromParams hConstInSeq hRel he0)))))

theorem buildPass1EnvNet_ok {net : Netlist} {roms : Array (Array Nat)}
    {seqMap : Std.HashMap String Nat} {paramMap : Std.HashMap String FourVec}
    {m : SvexMachine} {st : StepTables}
    {constSeqKeys : Array (String × FourVec)}
    {leanSt lowSt highSt : CircuitState} {preW postW : Array Bit4}
    {svexEnv : SvexEnv} {prevN6 currRst rx : Bool}
    (hParam : buildUniqueMap m.params = .ok paramMap)
    (hd : DisjointKeysProps net roms seqMap paramMap m)
    (hPromParams : ∀ j (_hj : j < net.proms.size),
      paramMap.get? (hierToSvar ((net.proms.getD j default).name ++ "/ram_MEM") 0) =
        some (FourVec.ofNat (romRowsToNat (roms.getD (net.proms.getD j default).romIdx #[]))))
    (hConstInSeq : ∀ i (hi : i < constSeqKeys.size), seqMap.contains constSeqKeys[i].1 = true)
    (hRel : SvexStateRelNet net constSeqKeys leanSt svexEnv)
    (hN66Eq : svexEnv svexN66DelayKey = FourVec.ofBool prevN6)
    (hAsyncPrev : prevN6 = true → AsyncResetConsistent net leanSt)
    (hlowSh : StateShape net lowSt)
    (hlowRam16 : lowSt.ram16s = leanSt.ram16s)
    (hlowProm : lowSt.promBps = leanSt.promBps)
    (hlowSdpb : lowSt.sdpbs = leanSt.sdpbs)
    (hlowSdpx : lowSt.sdpx9bs = leanSt.sdpx9bs)
    (hlowDsp : lowSt.dsps = leanSt.dsps)
    (hlowDffs : ∀ i (_hi : i < net.dffs.size),
      lowSt.dffs.getD i .x =
        if currRst then leanSt.dffs.getD i .x
        else dffAsyncResetVal (net.dffs.getD i default).kind (leanSt.dffs.getD i .x))
    (hPreW : preW = evalCombAll net lowSt (seedAll net lowSt (svcInputs currRst rx)))
    (hst : StepTablesOkNet net st lowSt preW highSt postW) :
    EnvSymOk net roms st lowSt preW highSt postW
      (buildPass1EnvNet net m st constSeqKeys prevN6 currRst)
      (halfClockEnv m svexEnv false currRst rx) := by
  rw [buildPass1EnvNet_eq_gen]
  exact buildPass1EnvGen_ok hParam hd hPromParams hConstInSeq hRel hN66Eq hAsyncPrev
    hlowSh hlowRam16 hlowProm hlowSdpb hlowSdpx hlowDsp hlowDffs hPreW hst
    (svexDffBindings_size_eq_net hd.hwf) hd.hDffSeq hRel.hDffs
    (envSymOk_empty net roms st lowSt preW highSt postW 4096 _)
    (fun sv => by simp [Std.HashMap.get?_eq_getElem?])

/-! ## 3. 2-Pass Symbolic Step Soundness (`checkStepCaseWith_sound`, `checkStepCaseNet_sound`) -/

private theorem promMemT_upgrade_ok {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hwf : checkNetlistSvexWfNet net roms = true)
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    (idx : Nat) (hidx : idx < net.proms.size) (actual : FourVec)
    (rds : Array (SymMemSrc × SymAddr))
    (hVec : SymValOkNet net roms st lowSt preW highSt postW (.memRdVec rds) actual)
    (hSz : rds.size = (net.proms.getD idx default).bitWidth)
    (hChk : checkRange (net.proms.getD idx default).bitWidth (fun bitK => do
      let pr := net.proms.getD idx default
      let bw := pr.bitWidth
      let sh := if bw == 1 then 0 else if bw == 4 then 2 else 4
      match rds[bitK]? with
      | some (.promRom p2, .sh abits off) =>
        let lo0 := (List.range sh).all fun j => (abits.getD j SymBit.ofX).constVal == some .zero
        let hiOk := (List.range (14 - sh)).all fun j =>
          let k := sh + j
          (abits.getD k SymBit.ofX).matchesRes (st.preTbl.resolve (pr.ad.getD k 0)) 0
        if p2 != idx || off != bitK || abits.size < 14 || !highBitsZeroFrom abits 14 || !lo0 || !hiOk then
          throw s!"pROM {idx} mem_t bit {bitK} read mismatch"
      | _ => throw s!"pROM {idx} mem_t unexpected read node") = .ok ()) :
    SymValOkNet net roms st lowSt preW highSt postW (.promRdOk idx) actual := by
  let pr := net.proms.getD idx default
  have hpWf := netlist_prom_wf hwf idx hidx
  dsimp only at hpWf
  rcases hpWf with ⟨hbwOr, hadSz, _, _, _, _, hadBnd, _, hromSz⟩
  refine ⟨hidx, fun bitK hbk => ?_⟩
  have hbkPr : bitK < pr.bitWidth := hbk
  have hadSzPr : pr.ad.size = 14 := hadSz
  change (promLookup (roms.getD pr.romIdx #[]) pr.bitWidth (getWires preW pr.ad)).getD bitK .x ≤ actual.bit bitK
  unfold promLookup
  cases hadOpt : Bit4.bitsToOptionNat (getWires preW pr.ad) with
  | none =>
    rw [array_getD_pos _ _ _ (by simp [Bit4.allX, hbkPr])]
    simp only [Bit4.allX, Array.getElem_replicate]; exact Bit4.x_le _
  | some adVal =>
    dsimp only
    rw [array_getD_pos _ _ _ (by simp [hbkPr]), Array.getElem_ofFn]
    have hgwSz : (getWires preW pr.ad).size = 14 := by simp [getWires, hadSzPr]
    rcases bitsToOptionNat_spec hadOpt with ⟨hadLt, hadBits, _⟩
    rw [hgwSz] at hadLt
    have hbkRds : bitK < rds.size := hSz ▸ hbk
    have hcb := checkRange_ok pr.bitWidth _ hChk bitK hbk
    have hElem : rds[bitK]? = some rds[bitK] := Array.getElem?_eq_getElem hbkRds
    rw [hElem] at hcb
    rcases hrdEq : rds[bitK] with ⟨src, ad⟩
    rw [hrdEq] at hcb
    cases src with
    | sdpbMem _ | sdpx9bMem => cases hcb
    | promRom p2 =>
      cases ad with
      | m9 _ _ => cases hcb
      | sh abits off =>
        dsimp only at hcb
        have hcond := except_ite_throw_end hcb
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not,
                   Nat.not_lt, Bool.not_eq_false'] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨hp2Eq, hoffEq⟩, habSz⟩, hhz⟩, hlo0⟩, hhiOk⟩
        subst hp2Eq; subst off
        have hRdBit := hVec bitK hbkRds
        rw [hrdEq] at hRdBit
        rcases hRdBit with ⟨v0, hm, hv0Rd⟩
        let sh := if pr.bitWidth == 1 then 0 else if pr.bitWidth == 4 then 2 else 4
        have hbwOrPr : pr.bitWidth = 1 ∨ pr.bitWidth = 4 ∨ pr.bitWidth = 16 := hbwOr
        have hSh14 : sh ≤ 14 := by rcases hbwOrPr with hbw | hbw | hbw <;> (dsimp only [sh]; rw [hbw]; decide)
        have h2Sh : 2 ^ sh = pr.bitWidth := by rcases hbwOrPr with hbw | hbw | hbw <;> (dsimp only [sh]; rw [hbw]; decide)
        have hBwLe : pr.bitWidth ≤ 16 := by rcases hbwOrPr with hbw | hbw | hbw <;> omega
        let hi := adVal >>> sh
        have hHiLt : hi < 2 ^ (14 - sh) := by
          have hpow : 2 ^ 14 = 2 ^ (14 - sh) * 2 ^ sh := by
            rcases hbwOrPr with hbw | hbw | hbw <;> (dsimp only [sh]; rw [hbw]; decide)
          dsimp only [hi]; rw [Nat.shiftRight_eq_div_pow]
          rw [hpow] at hadLt
          exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos sh)).mpr hadLt
        have hHiBits : ∀ j < 14 - sh, Bit4.ofBool (hi.testBit j) ≤ v0.bit (sh + j) := fun j hj => by
          have hm1 := List.all_eq_true.mp hhiOk j (List.mem_range.mpr hj)
          have hkj14 : sh + j < 14 := by omega
          have hkja : sh + j < pr.ad.size := hadSz ▸ hkj14
          have hkjLt : pr.ad.getD (sh + j) 0 < net.numWires := by
            rw [array_getD_pos _ _ _ hkja]
            exact of_decide_eq_true (Array.all_eq_true.mp hadBnd (sh + j) hkja)
          have hkjAb : sh + j < abits.size := by omega
          rw [array_getD_pos _ _ _ hkjAb] at hm1
          have hle := symBit_matchesRes_le (hm.1 (sh + j) hkjAb) hm1
          rw [evalResWire_pre_eq hst.hPreTbl hkjLt] at hle
          have hgwBit := hadBits (sh + j) (hgwSz ▸ hkj14)
          simp only [getWires, Array.getElem_map] at hgwBit
          rw [array_getD_pos _ _ _ hkja, hgwBit] at hle
          have htb : hi.testBit j = adVal.testBit (sh + j) := by
            dsimp only [hi]; rw [Nat.testBit_shiftRight]
          rw [htb]; exact hle
        rcases addrVecMatch_sh_decode hSh14 hHiLt hm habSz hhz hlo0 hHiBits with ⟨hv0Eq, hHiBnd⟩
        have hv2 : v0.is2Vec = true := by rw [hv0Eq]; exact fourVec_ofNat_is2Vec _
        have hvTo : v0.upper.toNat = hi <<< sh := by rw [hv0Eq]; rfl
        have hIdxLt : v0.upper.toNat + bitK < 16384 := by
          rw [h2Sh] at hHiBnd; rw [hvTo]; omega
        dsimp only at hv0Rd
        have hLeSrc := hv0Rd hv2 hIdxLt
        unfold srcMemBit at hLeSrc
        simp only [hIdxLt, ↓reduceIte] at hLeSrc
        have hromSzPr : (roms.getD pr.romIdx #[]).size = 64 := hromSz
        rw [romRowsToNat_testBit (roms.getD pr.romIdx #[]) _ (by rw [hromSzPr]; omega)] at hLeSrc
        rw [hvTo] at hLeSrc
        dsimp only [hi] at hLeSrc ⊢
        rcases hbwOrPr with hbw | hbw | hbw <;> simp only [sh, hbw] at hLeSrc ⊢ <;> exact hLeSrc

private theorem sdpbMemB_upgrade_ok {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hwf : checkNetlistSvexWfNet net roms = true)
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    (idx : Nat) (hidx : idx < net.sdpbs.size) (actual : FourVec)
    (rds : Array (SymMemSrc × SymAddr))
    (hVec : SymValOkNet net roms st lowSt preW highSt postW (.memRdVec rds) actual)
    (hSz : rds.size = (net.sdpbs.getD idx default).bitWidth)
    (hChk : checkRange (net.sdpbs.getD idx default).bitWidth (fun bitK => do
      let s := net.sdpbs.getD idx default
      let bw := s.bitWidth
      let sh := if bw == 1 then 0 else if bw == 16 then 4 else 5
      match rds[bitK]? with
      | some (.sdpbMem s2, .sh abits off) =>
        let lo0 := (List.range sh).all fun j => (abits.getD j SymBit.ofX).constVal == some .zero
        let hiOk := (List.range (14 - sh)).all fun j =>
          let k := sh + j
          (abits.getD k SymBit.ofX).matchesRes (st.preTbl.resolve (s.adb.getD k 0)) 0
        if s2 != idx || off != bitK || abits.size < 14 || !highBitsZeroFrom abits 14 || !lo0 || !hiOk then
          throw s!"SDPB {idx} mem_b bit {bitK} read mismatch"
      | _ => throw s!"SDPB {idx} mem_b unexpected read node") = .ok ()) :
    SymValOkNet net roms st lowSt preW highSt postW (.sdpbRdOk idx) actual := by
  let s := net.sdpbs.getD idx default
  have hsWf := netlist_sdpb_wf hwf idx hidx
  dsimp only at hsWf
  rcases hsWf with ⟨hbwOr, _, hadbSz, _, _, _, _, _, _, hadbBnd, _, _⟩
  refine ⟨hidx, fun bitK hbk => ?_⟩
  have hbkS : bitK < s.bitWidth := hbk
  have hadbSzS : s.adb.size = 14 := hadbSz
  change (sdpbReadBits (lowSt.sdpbs.getD idx default).mem s.bitWidth (getWires preW s.adb)).getD bitK .x ≤ actual.bit bitK
  unfold sdpbReadBits
  cases hadOpt : Bit4.bitsToOptionNat (getWires preW s.adb) with
  | none =>
    rw [array_getD_pos _ _ _ (by simp [Bit4.allX, hbkS])]
    simp only [Bit4.allX, Array.getElem_replicate]; exact Bit4.x_le _
  | some adVal =>
    dsimp only
    rw [array_getD_pos _ _ _ (by simp [hbkS]), Array.getElem_ofFn]
    have hgwSz : (getWires preW s.adb).size = 14 := by simp [getWires, hadbSzS]
    rcases bitsToOptionNat_spec hadOpt with ⟨hadLt, hadBits, _⟩
    rw [hgwSz] at hadLt
    have hMask : adVal &&& 0x3FFF = adVal := by
      have : (0x3FFF : Nat) = 2 ^ 14 - 1 := by decide
      rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hadLt]
    rw [hMask]
    have hbkRds : bitK < rds.size := hSz ▸ hbk
    have hcb := checkRange_ok s.bitWidth _ hChk bitK hbk
    have hElem : rds[bitK]? = some rds[bitK] := Array.getElem?_eq_getElem hbkRds
    rw [hElem] at hcb
    rcases hrdEq : rds[bitK] with ⟨src, ad⟩
    rw [hrdEq] at hcb
    cases src with
    | promRom _ | sdpx9bMem => cases hcb
    | sdpbMem s2 =>
      cases ad with
      | m9 _ _ => cases hcb
      | sh abits off =>
        dsimp only at hcb
        have hcond := except_ite_throw_end hcb
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not,
                   Nat.not_lt, Bool.not_eq_false'] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨hs2Eq, hoffEq⟩, habSz⟩, hhz⟩, hlo0⟩, hhiOk⟩
        subst hs2Eq; subst off
        have hRdBit := hVec bitK hbkRds
        rw [hrdEq] at hRdBit
        rcases hRdBit with ⟨v0, hm, hv0Rd⟩
        let sh := if s.bitWidth == 1 then 0 else if s.bitWidth == 16 then 4 else 5
        have hbwOrS : s.bitWidth = 1 ∨ s.bitWidth = 16 ∨ s.bitWidth = 32 := hbwOr
        have hSh14 : sh ≤ 14 := by rcases hbwOrS with hbw | hbw | hbw <;> (dsimp only [sh]; rw [hbw]; decide)
        have h2Sh : 2 ^ sh = s.bitWidth := by rcases hbwOrS with hbw | hbw | hbw <;> (dsimp only [sh]; rw [hbw]; decide)
        have hBwLe : s.bitWidth ≤ 32 := by rcases hbwOrS with hbw | hbw | hbw <;> omega
        let hi := adVal >>> sh
        have hHiLt : hi < 2 ^ (14 - sh) := by
          have hpow : 2 ^ 14 = 2 ^ (14 - sh) * 2 ^ sh := by
            rcases hbwOrS with hbw | hbw | hbw <;> (dsimp only [sh]; rw [hbw]; decide)
          dsimp only [hi]; rw [Nat.shiftRight_eq_div_pow]
          rw [hpow] at hadLt
          exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos sh)).mpr hadLt
        have hHiBits : ∀ j < 14 - sh, Bit4.ofBool (hi.testBit j) ≤ v0.bit (sh + j) := fun j hj => by
          have hm1 := List.all_eq_true.mp hhiOk j (List.mem_range.mpr hj)
          have hkj14 : sh + j < 14 := by omega
          have hkja : sh + j < s.adb.size := hadbSz ▸ hkj14
          have hkjLt : s.adb.getD (sh + j) 0 < net.numWires := by
            rw [array_getD_pos _ _ _ hkja]
            exact of_decide_eq_true (Array.all_eq_true.mp hadbBnd (sh + j) hkja)
          have hkjAb : sh + j < abits.size := by omega
          rw [array_getD_pos _ _ _ hkjAb] at hm1
          have hle := symBit_matchesRes_le (hm.1 (sh + j) hkjAb) hm1
          rw [evalResWire_pre_eq hst.hPreTbl hkjLt] at hle
          have hgwBit := hadBits (sh + j) (hgwSz ▸ hkj14)
          simp only [getWires, Array.getElem_map] at hgwBit
          rw [array_getD_pos _ _ _ hkja, hgwBit] at hle
          have htb : hi.testBit j = adVal.testBit (sh + j) := by
            dsimp only [hi]; rw [Nat.testBit_shiftRight]
          rw [htb]; exact hle
        rcases addrVecMatch_sh_decode hSh14 hHiLt hm habSz hhz hlo0 hHiBits with ⟨hv0Eq, hHiBnd⟩
        have hv2 : v0.is2Vec = true := by rw [hv0Eq]; exact fourVec_ofNat_is2Vec _
        have hvTo : v0.upper.toNat = hi <<< sh := by rw [hv0Eq]; rfl
        have hIdxLt : v0.upper.toNat + bitK < 16384 := by
          rw [h2Sh] at hHiBnd; rw [hvTo]; omega
        dsimp only at hv0Rd
        have hLeSrc := hv0Rd hv2 hIdxLt
        unfold srcMemBit at hLeSrc
        simp only [hIdxLt, ↓reduceIte] at hLeSrc
        rw [hvTo] at hLeSrc
        dsimp only [hi] at hLeSrc ⊢
        rcases hbwOrS with hbw | hbw | hbw <;> simp only [sh, hbw] at hLeSrc ⊢ <;> exact hLeSrc

private theorem sdpx9bMemB_upgrade_ok {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt highSt : CircuitState} {preW postW : Array Bit4}
    (hwf : checkNetlistSvexWfNet net roms = true)
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    (hs0Lt : 0 < net.sdpx9bs.size) (actual : FourVec)
    (rds : Array (SymMemSrc × SymAddr))
    (hVec : SymValOkNet net roms st lowSt preW highSt postW (.memRdVec rds) actual)
    (hSz : rds.size = 9)
    (hChk : checkRange 9 (fun bitK => do
      let s0 := net.sdpx9bs.getD 0 default
      match rds[bitK]? with
      | some (.sdpx9bMem, .m9 abits off) =>
        let hiOk := (List.range 11).all fun j =>
          (abits.getD j SymBit.ofX).matchesRes (st.preTbl.resolve (s0.adb.getD (j + 3) 0)) 0
        if off != bitK || abits.size < 11 || !highBitsZeroFrom abits 11 || !hiOk then
          throw s!"SDPX9B mem_b bit {bitK} read mismatch"
      | _ => throw "SDPX9B mem_b unexpected read node") = .ok ()) :
    SymValOkNet net roms st lowSt preW highSt postW .sdpx9bRdOk actual := by
  let s0 := net.sdpx9bs.getD 0 default
  have hsWf := (netlist_sdpx9b_wf hwf).2 0 hs0Lt
  dsimp only at hsWf
  rcases hsWf with ⟨_, hadbSz, _, _, _, _, _, _, hadbBnd, _, _⟩
  refine ⟨hs0Lt, fun bitK hbk => ?_⟩
  have hadbSz0 : s0.adb.size = 14 := hadbSz
  cases hadOpt : Bit4.bitsToOptionNat ((getWires preW s0.adb).extract 3 14) with
  | none =>
    rw [array_getD_pos _ _ _ (by simp [Bit4.allX, hbk])]
    simp only [Bit4.allX, Array.getElem_replicate]; exact Bit4.x_le _
  | some wordIdx =>
    dsimp only
    rw [array_getD_pos _ _ _ (by simp [hbk]), Array.getElem_ofFn]
    have hgwSz : (getWires preW s0.adb).size = 14 := by simp [getWires, hadbSz0]
    have hexSz : ((getWires preW s0.adb).extract 3 14).size = 11 := by simp [Array.size_extract, hgwSz]
    rcases bitsToOptionNat_spec hadOpt with ⟨hwLt, hwBits, _⟩
    rw [hexSz] at hwLt
    have hbkRds : bitK < rds.size := hSz ▸ hbk
    have hcb := checkRange_ok 9 _ hChk bitK hbk
    have hElem : rds[bitK]? = some rds[bitK] := Array.getElem?_eq_getElem hbkRds
    rw [hElem] at hcb
    rcases hrdEq : rds[bitK] with ⟨src, ad⟩
    rw [hrdEq] at hcb
    cases src with
    | promRom _ | sdpbMem _ => cases hcb
    | sdpx9bMem =>
      cases ad with
      | sh _ _ => cases hcb
      | m9 abits off =>
        dsimp only at hcb
        have hcond := except_ite_throw_end hcb
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not,
                   Nat.not_lt, Bool.not_eq_false'] at hcond
        rcases hcond with ⟨⟨⟨hoffEq, habSz⟩, hhz⟩, hhiOk⟩
        subst off
        have hRdBit := hVec bitK hbkRds
        rw [hrdEq] at hRdBit
        rcases hRdBit with ⟨v0, hm, hv0Rd⟩
        have hBits : ∀ j < 11, Bit4.ofBool (wordIdx.testBit j) ≤ v0.bit j := fun j hj => by
          have hm1 := List.all_eq_true.mp hhiOk j (List.mem_range.mpr hj)
          have hkj14 : j + 3 < 14 := by omega
          have hkja : j + 3 < s0.adb.size := hadbSz ▸ hkj14
          have hkjLt : s0.adb.getD (j + 3) 0 < net.numWires := by
            rw [array_getD_pos _ _ _ hkja]
            exact of_decide_eq_true (Array.all_eq_true.mp hadbBnd (j + 3) hkja)
          have hjAb : j < abits.size := by omega
          rw [array_getD_pos _ _ _ hjAb] at hm1
          have hle := symBit_matchesRes_le (hm.1 j hjAb) hm1
          rw [evalResWire_pre_eq hst.hPreTbl hkjLt] at hle
          have hexBit := hwBits j (hexSz ▸ hj)
          rw [Array.getElem_extract] at hexBit
          simp only [getWires, Array.getElem_map] at hexBit
          have h3j : 3 + j < s0.adb.size := by omega
          rw [← array_getD_pos s0.adb (3 + j) 0 h3j] at hexBit
          have hadd : 3 + j = j + 3 := by omega
          rw [hadd] at hexBit
          rw [hexBit] at hle
          exact hle
        have hv0Eq := addrVecMatch_m9_decode hwLt hm habSz hhz hBits
        have hv2 : v0.is2Vec = true := by rw [hv0Eq]; exact fourVec_ofNat_is2Vec _
        have hvTo : v0.upper.toNat = wordIdx := by rw [hv0Eq]; rfl
        have h211 : 2 ^ 11 = 2048 := by decide
        have hIdx18 : wordIdx * 9 + bitK < 18432 := by omega
        have hIdx32 : v0.upper.toNat * 9 + bitK < 32768 := by rw [hvTo]; omega
        dsimp only at hv0Rd
        have hLeSrc := hv0Rd hv2 hIdx32
        unfold srcMemBit at hLeSrc
        rw [hvTo] at hLeSrc
        simp only [hIdx18, ↓reduceIte] at hLeSrc
        exact hLeSrc

private theorem symValOk_of_eq {net : Netlist} {roms : Array (Array Nat)} {st : StepTables}
    {lowSt : CircuitState} {preW : Array Bit4} {highSt : CircuitState} {postW : Array Bit4}
    {sv1 sv2 : SymVal} {v : FourVec}
    (hOk : SymValOkNet net roms st lowSt preW highSt postW sv1 v) (hEq : sv1 = sv2) :
    SymValOkNet net roms st lowSt preW highSt postW sv2 v :=
  hEq ▸ hOk

private theorem checkPostConst_ok {sv : SymVal} {cv : FourVec} {msg1 msg2 : String}
    (h : (match sv with
          | .q v => if !cv.leBool v then throw msg1 else pure ()
          | _    => throw msg2 : Except String Unit) = .ok ()) :
    ∃ v, sv = .q v ∧ cv ≤ v := by
  cases sv with
  | q v =>
    have hle := except_ite_throw_end h
    simp only [Bool.not_eq_false', FourVec.leBool_eq_true_iff] at hle
    exact ⟨v, rfl, hle⟩
  | _ => cases h

/-- Soundness of `checkStepCaseWith` parameterized over opaque `(net, roms, st)`. -/
theorem checkStepCaseWith_sound {net : Netlist} {roms : Array (Array Nat)}
    {seqMap preMap postMap : Std.HashMap String Nat}
    {paramMap : Std.HashMap String FourVec}
    {m : SvexMachine} {st : StepTables}
    {constSeqKeys : Array (String × FourVec)}
    {neededW : Array Nat}
    {leanSt lowSt highSt : CircuitState} {preW postW : Array Bit4}
    {svexEnv : SvexEnv} {prevN6 currRst rx : Bool}
    (hSeq : buildUniqueMap m.seq = .ok seqMap)
    (hPre : buildUniqueMap m.pre = .ok preMap)
    (hPost : buildUniqueMap m.post = .ok postMap)
    (hParam : buildUniqueMap m.params = .ok paramMap)
    (hd : DisjointKeysProps net roms seqMap paramMap m)
    (hPromParams : ∀ j (_hj : j < net.proms.size),
      paramMap.get? (hierToSvar ((net.proms.getD j default).name ++ "/ram_MEM") 0) =
        some (FourVec.ofNat (romRowsToNat (roms.getD (net.proms.getD j default).romIdx #[]))))
    (hConstInSeq : ∀ i (hi : i < constSeqKeys.size), seqMap.contains constSeqKeys[i].1 = true)
    (hRel : SvexStateRelNet net constSeqKeys leanSt svexEnv)
    (hN66Eq : svexEnv svexN66DelayKey = FourVec.ofBool prevN6)
    (hAsyncPrev : prevN6 = true → AsyncResetConsistent net leanSt)
    (hlowSh : StateShape net lowSt) (hlowNoZ : StateNoZ lowSt)
    (hlowRam16 : lowSt.ram16s = leanSt.ram16s)
    (hlowProm : lowSt.promBps = leanSt.promBps)
    (hlowSdpb : lowSt.sdpbs = leanSt.sdpbs)
    (hlowSdpx : lowSt.sdpx9bs = leanSt.sdpx9bs)
    (hlowDsp : lowSt.dsps = leanSt.dsps)
    (hlowDffs : ∀ i (_hi : i < net.dffs.size),
      lowSt.dffs.getD i .x =
        if currRst then leanSt.dffs.getD i .x
        else dffAsyncResetVal (net.dffs.getD i default).kind (leanSt.dffs.getD i .x))
    (hPreW : preW = evalCombAll net lowSt (seedAll net lowSt (svcInputs currRst rx)))
    (hHighSt : highSt = stepSeqEdge net roms lowSt preW false)
    (hPostW : postW = evalCombAll net highSt (seedAll net highSt (svcInputs currRst rx)))
    (hHighNoZ : StateNoZ highSt)
    (hHighAsync : currRst = false → AsyncResetConsistent net highSt)
    (hst : StepTablesOkNet net st lowSt preW highSt postW)
    (hCheck : checkStepCaseWith net st m seqMap preMap postMap constSeqKeys neededW prevN6 currRst = .ok ()) :
    let rS := s14NativeObservedRise m svexEnv currRst rx
    SvexStateRelNet net constSeqKeys highSt rS.1 ∧
    (∀ p ∈ svexPreContacts.toList, evalProbeBit preW p.2 ≤ (rS.2.1 p.1).bit 0) ∧
    (∀ p ∈ svexPostContacts.toList, evalProbeBit postW p.2 ≤ (rS.2.2 p.1).bit 0) := by
  rcases netlist_cone_wf net roms hd.hwf with ⟨hssa, hdisj, _, hdspWf, hnw, hnwLe⟩
  have hhighSh : StateShape net highSt := hHighSt ▸ stepSeqEdge_shape net hdspWf roms hlowSh preW
  have hPreSeeds := evalCombAll_seedAll_wires_getD net hssa hdisj hnw lowSt hlowSh currRst rx
  have hPostSeeds := evalCombAll_seedAll_wires_getD net hssa hdisj hnw highSt hhighSh currRst rx
  dsimp only at hPreSeeds hPostSeeds
  rw [← hPreW] at hPreSeeds
  rw [← hPostW] at hPostSeeds
  let W := stepWireValNet net lowSt preW highSt postW
  -- Unpack `checkStepCaseWith`
  unfold checkStepCaseWith at hCheck
  dsimp only at hCheck
  rcases except_bind_ok_unit hCheck with ⟨hPreContacts, hCheck⟩
  rcases except_bind_ok hCheck with ⟨env2_4, hPromFold, hCheck⟩
  rcases except_bind_ok hCheck with ⟨env2_5, hSdpbFold, hCheck⟩
  rcases except_ite_throw_ok hCheck with ⟨hSdpxSzB, hCheck⟩
  simp only [bne_eq_false_iff_eq] at hSdpxSzB
  let s0 := net.sdpx9bs.getD 0 default
  let kMb0 := hierToSvar (s0.name ++ "/mem_b") 1
  rcases except_match_memRdVec_ok hCheck with ⟨rds0, hm0Eq, hCheck⟩
  rcases except_ite_throw_ok hCheck with ⟨hSz9, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hChk9, hCheck⟩
  simp only [bne_eq_false_iff_eq] at hSz9
  let env2 := env2_5.insert kMb0 .sdpx9bRdOk
  rcases except_ite_throw_ok hCheck with ⟨hPostClk, hCheck⟩
  rcases except_ite_throw_ok hCheck with ⟨hPostN66, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hPostDspClks, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hPostConsts, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hPostDffs, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hPostRam16, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hPostProm, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hPostSdpb, hCheck⟩
  rcases except_ite_throw_ok hCheck with ⟨hPostSdpxMem, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hPostSdpxBp, hCheck⟩
  rcases except_bind_ok_unit hCheck with ⟨hPostDsp, hPostContacts⟩
  simp only [bne_eq_false_iff_eq] at hPostClk hPostN66 hPostSdpxMem
  -- Pass 1 DAG Soundness
  let env1 := buildPass1EnvNet net m st constSeqKeys prevN6 currRst
  let sv1 := evalDagSymNet net st m.nodes neededW env1 false
  let vals1 := evalDag m.nodes (halfClockEnv m svexEnv false currRst rx)
  let svexLow := evalAlistToEnv m.seq vals1
  let svexPre := evalAlistToEnv m.pre vals1
  have hEnv1Ok := buildPass1EnvNet_ok hParam hd hPromParams hConstInSeq hRel hN66Eq hAsyncPrev
    hlowSh hlowRam16 hlowProm hlowSdpb hlowSdpx hlowDsp hlowDffs hPreW hst
  have hSv1 := (evalDagSymNet_sound hd.hwf hlowSh hlowNoZ hPreW hHighSt hPostW hst
    m.nodes neededW env1 (halfClockEnv m svexEnv false currRst rx) false (envSymOk_getD hEnv1Ok)).2.2
  -- 1. PRE contacts bound
  have hPreOut : ∀ p ∈ svexPreContacts.toList, evalProbeBit preW p.2 ≤ (svexPre p.1).bit 0 := by
    intro p hp
    rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
    have hj' : j < svexPreContacts.size := by simpa using hj
    have hcj := checkArray_ok svexPreContacts _ hPreContacts j hj'
    rcases hpair : svexPreContacts[j] with ⟨cname, pb⟩
    rw [hpair] at hcj
    simp only [Array.getElem_toList, hpair]
    dsimp only at hcj
    cases hpm : preMap.get? cname with
    | none => rw [hpm] at hcj; cases hcj
    | some nid =>
      rw [hpm] at hcj; dsimp only at hcj
      have hlu : lookupAlist m.pre cname = some nid := by
        rw [← buildUniqueMap_ok m.pre preMap hPre cname]; exact hpm
      have hPreVal : svexPre cname = vals1.getD nid FourVec.x := by
        dsimp only [svexPre, evalAlistToEnv]; rw [hlu]
      have hGotOk : SymBitOk W (symGetBit st (sv1.getD nid .x) 0) ((svexPre cname).bit 0) := by
        rw [hPreVal]; exact symGetBit_sound (hSv1 nid) 0
      cases pb with
      | and _ _ => cases hcj
      | const b =>
        dsimp only at hcj
        have hm := except_ite_throw_end hcj
        simp only [Bool.not_eq_false'] at hm
        exact symBit_matchesRes_le hGotOk hm
      | wire w =>
        dsimp only at hcj
        by_cases hw : w < net.numWires
        · simp only [hw, ↓reduceIte] at hcj
          have hm := except_ite_throw_end hcj
          simp only [Bool.not_eq_false'] at hm
          have hle := symBit_matchesRes_le hGotOk hm
          rw [evalResWire_pre_eq hst.hPreTbl hw] at hle
          exact hle
        · simp only [hw, ↓reduceIte] at hcj; cases hcj
  -- 2. Pass 2 environment soundness (`env2_0 .. env2`)
  let cEnv2 := halfClockEnv m svexLow true currRst rx
  let env2_0 : Std.HashMap String SymVal :=
    m.seq.foldl (init := Std.HashMap.emptyWithCapacity (m.seq.size + m.params.size + 16))
      fun acc (k, nid) => acc.insert k (sv1.getD nid .x)
  have hEnv2_0 : EnvSymOk net roms st lowSt preW highSt postW env2_0 cEnv2 :=
    array_foldl_inv m.seq _ _ (fun e => EnvSymOk net roms st lowSt preW highSt postW e cEnv2)
      (envSymOk_empty net roms st lowSt preW highSt postW _ cEnv2)
      fun acc i hi hacc => by
        have hget := buildUniqueMap_get?_elem m.seq seqMap hSeq i hi
        cases hp : m.seq[i] with
        | mk k nid =>
          rw [hp] at hget; dsimp only at hget ⊢
          have hkSeq : seqMap.contains k = true := by rw [hashMap_contains_eq, hget]; rfl
          have hlu : lookupAlist m.seq k = some nid := by
            rw [← buildUniqueMap_ok m.seq seqMap hSeq k]; exact hget
          apply envSymOk_insert hacc k (sv1.getD nid .x)
          dsimp only [cEnv2]
          rw [halfClockEnv_of_seq hParam hd svexLow true currRst rx hkSeq]
          dsimp only [svexLow, evalAlistToEnv]; rw [hlu]
          exact hSv1 nid
  let env2_1 := m.params.foldl (init := env2_0) fun acc (k, v) => acc.insert k (.q v)
  have hEnv2_1 : EnvSymOk net roms st lowSt preW highSt postW env2_1 cEnv2 :=
    array_foldl_inv m.params env2_0 _ (fun e => EnvSymOk net roms st lowSt preW highSt postW e cEnv2) hEnv2_0
      fun acc i hi hacc => by
        have hget := buildUniqueMap_get?_elem m.params paramMap hParam i hi
        cases hp : m.params[i] with
        | mk k v =>
          rw [hp] at hget; dsimp only at hget ⊢
          apply envSymOk_insert hacc k (.q v)
          dsimp only [cEnv2]; rw [halfClockEnv_of_param hParam hd svexLow true currRst rx hget]
          exact FourVec.le_refl v
  let env2_2 := foldRange net.proms.size env2_1 fun acc idx =>
    let pr := net.proms.getD idx default
    acc.insert (hierToSvar (pr.name ++ "/ram_MEM") 0) (.promRom idx)
  have hEnv2_2 : EnvSymOk net roms st lowSt preW highSt postW env2_2 cEnv2 :=
    foldRange_inv net.proms.size env2_1 _ (fun e => EnvSymOk net roms st lowSt preW highSt postW e cEnv2) hEnv2_1
      fun acc idx hidx hacc => by
        apply envSymOk_insert hacc
        dsimp only [cEnv2]
        rw [halfClockEnv_of_param hParam hd svexLow true currRst rx (hPromParams idx hidx)]
        refine ⟨hidx, fun k _ => ?_⟩
        rw [FourVec.bit_ofNat]; exact Bit4.le_refl _
  let rxPre := match st.preTbl.resolve 2 with | .wire w => w | .const _ => 2
  let rxPost := match st.postTbl.resolve 2 with | .wire w => w | .const _ => 2
  let env2_3 := env2_2
    |>.insert svexCoreClkKey (.q FourVec.one)
    |>.insert svexRstKey (.q (FourVec.ofBool currRst))
    |>.insert svexRxKey (.bits #[⟨none, [.wire rxPre, .wire (POST_OFF + rxPost)]⟩] .zero)
  have hEnv2_3 : EnvSymOk net roms st lowSt preW highSt postW env2_3 cEnv2 := by
    apply envSymOk_insert
    · apply envSymOk_insert
      · apply envSymOk_insert hEnv2_2
        have hc : cEnv2 svexCoreClkKey = FourVec.one := by
          unfold cEnv2 halfClockEnv; simp [FourVec.ofBool, FourVec.one]
        rw [hc]; exact FourVec.le_refl _
      · have hc : cEnv2 svexRstKey = FourVec.ofBool currRst := by
          unfold cEnv2 halfClockEnv
          have h1 : (svexRstKey == svexCoreClkKey) = false := by decide
          simp [h1]
        rw [hc]; exact FourVec.le_refl _
    · have hc : cEnv2 svexRxKey = FourVec.ofBool rx := by
        unfold cEnv2 halfClockEnv
        have h1 : (svexRxKey == svexCoreClkKey) = false := by decide
        have h2 : (svexRxKey == svexRstKey) = false := by decide
        simp [h1, h2]
      rw [hc]
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        change SymBitOk W ⟨none, [.wire rxPre, .wire (POST_OFF + rxPost)]⟩ ((FourVec.ofBool rx).bit 0)
        rw [FourVec.bit_ofBool_zero]
        refine ⟨fun _ h => (by cases h), fun e he => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · dsimp only [W, evalBitExpr, rxPre]
          have hpr := evalResWire_pre_eq (lowSt := lowSt) (highSt := highSt) (postW := postW) hst.hPreTbl hnw
          cases hr : st.preTbl.resolve 2 with
          | wire w =>
            rw [hr] at hpr; dsimp only [evalResWire] at hpr; rw [Nat.add_zero] at hpr
            rw [hpr, hPreSeeds.2.2.1]; exact Bit4.le_refl _
          | const _ =>
            dsimp only
            rw [stepWireValNet_pre lowSt preW highSt postW hnw, hPreSeeds.2.2.1]
            exact Bit4.le_refl _
        · dsimp only [W, evalBitExpr, rxPost]
          have hpo := evalResWire_post_eq (lowSt := lowSt) (highSt := highSt) (preW := preW) hnwLe hst.hPostTbl hnw
          cases hr : st.postTbl.resolve 2 with
          | wire w =>
            rw [hr] at hpo; dsimp only [evalResWire] at hpo; rw [Nat.add_comm] at hpo
            rw [hpo, hPostSeeds.2.2.1]; exact Bit4.le_refl _
          | const _ =>
            dsimp only
            rw [stepWireValNet_post hnwLe lowSt preW highSt postW hnw, hPostSeeds.2.2.1]
            exact Bit4.le_refl _
      · have hk1 : 1 ≤ k := hk
        rw [fourVec_bit_ofBool_pos rx hk1]; exact Bit4.le_refl .zero
  -- Upgrade pROM `mem_t` -> `env2_4`
  have hEnv2_4 : EnvSymOk net roms st lowSt preW highSt postW env2_4 cEnv2 :=
    foldRangeE_inv net.proms.size env2_3 env2_4 _
      (fun e => EnvSymOk net roms st lowSt preW highSt postW e cEnv2) hPromFold hEnv2_3
      fun acc acc' idx hidx hacc hstep => by
        rcases except_ite_throw_ok hstep with ⟨_, hstep⟩
        let pr := net.proms.getD idx default
        let kMt := hierToSvar (pr.name ++ "/mem_t") 1
        have hPrev := envSymOk_getD hacc kMt
        cases hm : acc.getD kMt .x with
        | memRdVec rds =>
          rw [hm] at hstep hPrev; dsimp only at hstep
          rcases except_ite_throw_ok hstep with ⟨hSzB, hstep⟩
          rcases except_bind_ok hstep with ⟨u, hChk, hRet⟩
          cases u; injection hRet with hAccEq; subst hAccEq
          simp only [bne_eq_false_iff_eq] at hSzB
          exact envSymOk_insert hacc kMt (.promRdOk idx)
            (promMemT_upgrade_ok hd.hwf hst idx hidx (cEnv2 kMt) rds hPrev hSzB hChk)
        | _ => rw [hm] at hstep; cases hstep
  -- Upgrade SDPB `mem_b` -> `env2_5`
  have hEnv2_5 : EnvSymOk net roms st lowSt preW highSt postW env2_5 cEnv2 :=
    foldRangeE_inv net.sdpbs.size env2_4 env2_5 _
      (fun e => EnvSymOk net roms st lowSt preW highSt postW e cEnv2) hSdpbFold hEnv2_4
      fun acc acc' idx hidx hacc hstep => by
        rcases except_ite_throw_ok hstep with ⟨_, hstep⟩
        let s := net.sdpbs.getD idx default
        let kMb := hierToSvar (s.name ++ "/mem_b") 1
        have hPrev := envSymOk_getD hacc kMb
        cases hm : acc.getD kMb .x with
        | memRdVec rds =>
          rw [hm] at hstep hPrev; dsimp only at hstep
          rcases except_ite_throw_ok hstep with ⟨hSzB, hstep⟩
          rcases except_bind_ok hstep with ⟨u, hChk, hRet⟩
          cases u; injection hRet with hAccEq; subst hAccEq
          simp only [bne_eq_false_iff_eq] at hSzB
          exact envSymOk_insert hacc kMb (.sdpbRdOk idx)
            (sdpbMemB_upgrade_ok hd.hwf hst idx hidx (cEnv2 kMb) rds hPrev hSzB hChk)
        | _ => rw [hm] at hstep; cases hstep
  -- Upgrade SDPX9B `mem_b` -> `env2`
  have hs0Lt : 0 < net.sdpx9bs.size := by omega
  have hEnv2 : EnvSymOk net roms st lowSt preW highSt postW env2 cEnv2 := by
    have hPrev := envSymOk_getD hEnv2_5 kMb0
    rw [hm0Eq] at hPrev
    exact envSymOk_insert hEnv2_5 kMb0 .sdpx9bRdOk
      (sdpx9bMemB_upgrade_ok hd.hwf hst hs0Lt (cEnv2 kMb0) rds0 hPrev hSz9 hChk9)
  -- 3. Pass 2 DAG Soundness
  let sv2 := evalDagSymNet net st m.nodes neededW env2 true
  let vals2 := evalDag m.nodes cEnv2
  let svexHigh := evalAlistToEnv m.seq vals2
  let svexPost := evalAlistToEnv m.post vals2
  have hSv2 := (evalDagSymNet_sound hd.hwf hlowSh hlowNoZ hPreW hHighSt hPostW hst
    m.nodes neededW env2 cEnv2 true (envSymOk_getD hEnv2)).2.2
  have hGetSeq2 : ∀ k, SymValOkNet net roms st lowSt preW highSt postW
      (match seqMap.get? k with
       | some nid =>
         (evalDagSymNet net st m.nodes neededW
           (env2_5.insert (hierToSvar ((net.sdpx9bs.getD 0 default).name ++ "/mem_b") 1) .sdpx9bRdOk) true).getD nid .x
       | none => .x)
      (svexHigh k) := by
    intro k
    dsimp only [svexHigh, evalAlistToEnv]
    rw [buildUniqueMap_ok m.seq seqMap hSeq k]
    cases lookupAlist m.seq k with
    | some nid => exact hSv2 nid
    | none => exact True.intro
  -- 4. Prove `SvexStateRelNet net constSeqKeys highSt svexHigh`
  have hNextRel : SvexStateRelNet net constSeqKeys highSt svexHigh := by
    refine ⟨hhighSh, hHighNoZ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- DFFs
      intro idx hidx
      have hdi := checkRange_ok net.dffs.size _ hPostDffs idx hidx
      rcases except_ite_throw_ok hdi with ⟨hOkF, _⟩
      simp only [Bool.not_eq_false'] at hOkF
      let d := net.dffs.getD idx default
      let sv := (svexDffBindings.getD idx ("", 0)).1
      let bit := (svexDffBindings.getD idx ("", 0)).2
      have hGotOk := symGetBit_sound (hGetSeq2 sv) bit
      cases hdc : st.dffNextConst.get? idx with
      | some c =>
        rw [hdc] at hOkF
        have hcEq := beq_iff_eq.mp hOkF
        have hdffC := (hst.hDffNextConst idx c hdc).2
        rw [hdffC]; exact hGotOk.1 c hcEq
      | none =>
        rw [hdc] at hOkF
        have hqLt : d.q < net.numWires := (netlist_dff_in_bounds hd.hwf idx hidx).1
        have hle := symBit_matchesRes_le hGotOk hOkF
        rw [evalResWire_post_eq hnwLe hst.hPostTbl hqLt, hPostSeeds.2.2.2.1 idx hidx] at hle
        exact hle
    · -- RAM16s
      intro idx hidx pl hpl addr haddr
      have h1 := checkRange_ok net.ram16s.size _ hPostRam16 idx hidx
      have h2 := except_ite_throw_end (checkRange_ok 4 _ h1 pl hpl)
      simp only [bne_eq_false_iff_eq] at h2
      have hOk := symValOk_of_eq (hGetSeq2 (hierToSvar ((net.ram16s.getD idx default).name ++ s!"/mem{pl}") 1)) h2
      have hle := hOk.2.2 addr haddr
      simp only [↓reduceIte] at hle
      have hrHi : idx < highSt.ram16s.size := hhighSh.2.1.symm ▸ hidx
      rw [array_getD_pos highSt.ram16s idx _ hrHi] at hle ⊢
      exact hle
    · -- pROM bps
      intro idx hidx k hk
      have hpWf := netlist_prom_wf hd.hwf idx hidx
      dsimp only at hpWf
      have hkSz : k < (net.proms.getD idx default).dout.size := hpWf.2.2.1.symm ▸ hk
      have hwLt : (net.proms.getD idx default).dout.getD k 0 < net.numWires := by
        rw [array_getD_pos _ _ _ hkSz]
        exact of_decide_eq_true (Array.all_eq_true.mp hpWf.2.2.2.2.2.2.2.1 k hkSz)
      have h1 := checkRange_ok net.proms.size _ hPostProm idx hidx
      have h2 := except_ite_throw_end (checkRange_ok (net.proms.getD idx default).bitWidth _ h1 k hk)
      simp only [Bool.not_eq_false'] at h2
      have hGotOk := symGetBit_sound
        (hGetSeq2 (hierToSvar ((net.proms.getD idx default).name ++ "/bp_reg_sync") 1)) k
      have hle := symBit_matchesRes_le hGotOk h2
      rw [evalResWire_post_eq hnwLe hst.hPostTbl hwLt, hPostSeeds.2.2.2.2.1 idx hidx k hkSz hk] at hle
      exact hle
    · -- SDPB mem
      intro idx hidx k hk
      have h1 := checkRange_ok net.sdpbs.size _ hPostSdpb idx hidx
      rcases except_ite_throw_ok h1 with ⟨hMemEq, _⟩
      simp only [bne_eq_false_iff_eq] at hMemEq
      have hOk := symValOk_of_eq (hGetSeq2 (hierToSvar ((net.sdpbs.getD idx default).name ++ "/ram_MEM") 1)) hMemEq
      have hle := hOk.2 k hk
      simp only [↓reduceIte] at hle
      have hsHi : idx < highSt.sdpbs.size := hhighSh.2.2.2.2.2.1.symm ▸ hidx
      rw [array_getD_pos highSt.sdpbs idx _ hsHi] at hle ⊢
      exact hle
    · -- SDPB bp
      intro idx hidx k hk
      have hsWf := netlist_sdpb_wf hd.hwf idx hidx
      dsimp only at hsWf
      have hkSz : k < (net.sdpbs.getD idx default).dout.size := hsWf.2.2.2.2.1.symm ▸ hk
      have hwLt : (net.sdpbs.getD idx default).dout.getD k 0 < net.numWires := by
        rw [array_getD_pos _ _ _ hkSz]
        exact of_decide_eq_true (Array.all_eq_true.mp hsWf.2.2.2.2.2.2.2.2.2.2.2 k hkSz)
      have h1 := checkRange_ok net.sdpbs.size _ hPostSdpb idx hidx
      rcases except_ite_throw_ok h1 with ⟨_, hBpChk⟩
      have h2 := except_ite_throw_end (checkRange_ok (net.sdpbs.getD idx default).bitWidth _ hBpChk k hk)
      simp only [Bool.not_eq_false'] at h2
      have hGotOk := symGetBit_sound
        (hGetSeq2 (hierToSvar ((net.sdpbs.getD idx default).name ++ "/bp_reg_sync") 1)) k
      have hle := symBit_matchesRes_le hGotOk h2
      rw [evalResWire_post_eq hnwLe hst.hPostTbl hwLt, hPostSeeds.2.2.2.2.2.1 idx hidx k hkSz hk] at hle
      exact hle
    · -- SDPX9B mem
      intro idx hidx k hk
      have hidx0 : idx = 0 := by omega
      subst hidx0
      have hOk := symValOk_of_eq (hGetSeq2 (hierToSvar ((net.sdpx9bs.getD 0 default).name ++ "/ram_MEM") 1)) hPostSdpxMem
      have hle := hOk.2 k hk
      simp only [↓reduceIte] at hle
      have hsHi : 0 < highSt.sdpx9bs.size := hhighSh.2.2.2.2.2.2.2.1.symm ▸ hidx
      rw [array_getD_pos highSt.sdpx9bs 0 _ hsHi] at hle ⊢
      exact hle
    · -- SDPX9B bp
      intro idx hidx k hk
      have hidx0 : idx = 0 := by omega
      subst hidx0
      have hsWf := (netlist_sdpx9b_wf hd.hwf).2 0 hidx
      dsimp only at hsWf
      have hkSz : k < s0.dout.size := hsWf.2.2.2.1.symm ▸ hk
      have hwLt : s0.dout.getD k 0 < net.numWires := by
        rw [array_getD_pos _ _ _ hkSz]
        exact of_decide_eq_true (Array.all_eq_true.mp hsWf.2.2.2.2.2.2.2.2.2.2 k hkSz)
      have h2 := except_ite_throw_end (checkRange_ok 9 _ hPostSdpxBp k hk)
      simp only [Bool.not_eq_false'] at h2
      have hGotOk := symGetBit_sound (hGetSeq2 (hierToSvar (s0.name ++ "/bp_reg_sync") 1)) k
      have hle := symBit_matchesRes_le hGotOk h2
      rw [evalResWire_post_eq hnwLe hst.hPostTbl hwLt, hPostSeeds.2.2.2.2.2.2 0 hidx k hkSz hk] at hle
      exact hle
    · -- DSP regA
      intro idx hidx k hk
      have hdWfAll := netlist_dsp_svex_wf hd.hwf
      have hd3 : idx < 3 := hdWfAll.1 ▸ hidx
      have hk40 : k < 40 := Nat.lt_of_lt_of_le hk (hdWfAll.2 idx hidx).2.2.2.2.1
      have h1 := checkRange_ok net.dsps.size _ hPostDsp idx hidx
      rcases except_bind_ok_unit h1 with ⟨hAChk, _⟩
      have h2 := except_ite_throw_end (checkRange_ok (net.dsps.getD idx default).wa _ hAChk k hk)
      simp only [Bool.not_eq_false'] at h2
      have hGotOk := symGetBit_sound
        (hGetSeq2 (hierToSvar ((net.dsps.getD idx default).name ++ "/ina_reg_sync") 1)) k
      have hle := symBit_hasWire_le hGotOk h2
      rw [stepWireValNet_postDspA hnwLe lowSt preW highSt postW hd3 hk40] at hle
      have hdHi : idx < highSt.dsps.size := hhighSh.2.2.2.2.2.2.2.2.2.1.symm ▸ hidx
      rw [array_getD_pos highSt.dsps idx _ hdHi] at hle ⊢
      exact hle
    · -- DSP regB
      intro idx hidx k hk
      have hdWfAll := netlist_dsp_svex_wf hd.hwf
      have hd3 : idx < 3 := hdWfAll.1 ▸ hidx
      have hk40 : k < 40 := Nat.lt_of_lt_of_le hk (hdWfAll.2 idx hidx).2.2.2.2.2.1
      have h1 := checkRange_ok net.dsps.size _ hPostDsp idx hidx
      rcases except_bind_ok_unit h1 with ⟨_, hBChk⟩
      have h2 := except_ite_throw_end (checkRange_ok (net.dsps.getD idx default).wb _ hBChk k hk)
      simp only [Bool.not_eq_false'] at h2
      have hGotOk := symGetBit_sound
        (hGetSeq2 (hierToSvar ((net.dsps.getD idx default).name ++ "/inb_reg_sync") 1)) k
      have hle := symBit_hasWire_le hGotOk h2
      rw [stepWireValNet_postDspB hnwLe lowSt preW highSt postW hd3 hk40] at hle
      have hdHi : idx < highSt.dsps.size := hhighSh.2.2.2.2.2.2.2.2.2.1.symm ▸ hidx
      rw [array_getD_pos highSt.dsps idx _ hdHi] at hle ⊢
      exact hle
    · -- core_clk@1 = 1
      exact FourVec.eq_of_is2Vec_le rfl (symValOk_of_eq (hGetSeq2 svexCoreClkDelayKey) hPostClk)
    · -- DSP A_CLK / B_CLK = 1
      intro idx hidx
      have hget : net.dsps.getD idx default = net.dsps[idx] := by simp [Array.getD, hidx]
      rw [hget]
      have h1 := checkArray_ok net.dsps _ hPostDspClks idx hidx
      rcases except_ite_throw_ok h1 with ⟨haEq, hbChk⟩
      have hbEq := except_ite_throw_end hbChk
      simp only [bne_eq_false_iff_eq] at haEq hbEq
      have haOk := symValOk_of_eq (hGetSeq2 (hierToSvar (net.dsps[idx].name ++ "/A_CLK") 1)) haEq
      have hbOk := symValOk_of_eq (hGetSeq2 (hierToSvar (net.dsps[idx].name ++ "/B_CLK") 1)) hbEq
      exact ⟨FourVec.eq_of_is2Vec_le rfl haOk, FourVec.eq_of_is2Vec_le rfl hbOk⟩
    · -- n6_6@1 = !currRst ∧ ((!currRst) = true → AsyncResetConsistent net highSt)
      refine ⟨!currRst, ?_, fun hnot => hHighAsync (by cases currRst; rfl; cases hnot)⟩
      exact FourVec.eq_of_is2Vec_le (by cases currRst <;> rfl)
        (symValOk_of_eq (hGetSeq2 svexN66DelayKey) hPostN66)
    · -- constSeqKeys
      intro idx hidx
      have h1 := checkArray_ok constSeqKeys _ hPostConsts idx hidx
      rcases hp : constSeqKeys[idx] with ⟨ck, cv⟩
      rw [hp] at h1; dsimp only at h1 ⊢
      rcases checkPostConst_ok h1 with ⟨v, hvEq, hleB⟩
      exact FourVec.le_trans hleB (symValOk_of_eq (hGetSeq2 ck) hvEq)
  -- 5. POST contacts bound
  let dffQConst : Std.HashMap Nat Bit4 :=
    st.dffNextConst.toList.foldl (init := Std.HashMap.emptyWithCapacity st.dffNextConst.size)
      fun acc (didx, cval) =>
        match st.postTbl.resolve (net.dffs.getD didx default).q with
        | .wire w => acc.insert w cval
        | .const _ => acc
  have hDffQConst : ∀ w cval, dffQConst.get? w = some cval →
      evalResWire W POST_OFF (.wire w) = cval := by
    dsimp only [dffQConst]
    apply list_foldl_inv st.dffNextConst.toList _ _
      (fun (mp : Std.HashMap Nat Bit4) => ∀ w cval, mp.get? w = some cval → evalResWire W POST_OFF (.wire w) = cval)
    · intro w cval h; simp [Std.HashMap.get?_eq_getElem?] at h
    · intro acc entry hentry hacc w cval hget
      rcases entry with ⟨didx, cv⟩
      dsimp only at hget
      have hdc := hashMap_mem_toList_get? st.dffNextConst didx cv hentry
      rcases hst.hDffNextConst didx cv hdc with ⟨hdidx, hdffEq⟩
      have hqLt : (net.dffs.getD didx default).q < net.numWires :=
        (netlist_dff_in_bounds hd.hwf didx hdidx).1
      cases hr : st.postTbl.resolve (net.dffs.getD didx default).q with
      | const _ =>
        rw [hr] at hget; exact hacc w cval hget
      | wire cw =>
        rw [hr] at hget
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hget
        by_cases hkeq : cw == w
        · have hEq : cw = w := beq_iff_eq.mp hkeq; subst hEq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
          subst hget
          have hpo := evalResWire_post_eq (lowSt := lowSt) (highSt := highSt) (preW := preW)
            hnwLe hst.hPostTbl hqLt
          rw [hr] at hpo
          rw [hpo, hPostSeeds.2.2.2.1 didx hdidx, hdffEq]
        · simp only [hkeq, Bool.false_eq_true, ↓reduceIte] at hget
          exact hacc w cval (by rwa [Std.HashMap.get?_eq_getElem?])
  have hPostOut : ∀ p ∈ svexPostContacts.toList, evalProbeBit postW p.2 ≤ (svexPost p.1).bit 0 := by
    intro p hp
    rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
    have hj' : j < svexPostContacts.size := by simpa using hj
    have hcj := checkArray_ok svexPostContacts _ hPostContacts j hj'
    rcases hpair : svexPostContacts[j] with ⟨cname, pb⟩
    rw [hpair] at hcj
    simp only [Array.getElem_toList, hpair]
    dsimp only at hcj
    cases hpm : postMap.get? cname with
    | none => rw [hpm] at hcj; cases hcj
    | some nid =>
      rw [hpm] at hcj; dsimp only at hcj
      have hlu : lookupAlist m.post cname = some nid := by
        rw [← buildUniqueMap_ok m.post postMap hPost cname]; exact hpm
      have hPostVal : svexPost cname = vals2.getD nid FourVec.x := by
        dsimp only [svexPost, evalAlistToEnv]; rw [hlu]
      have hGotOk : SymBitOk W (symGetBit st (sv2.getD nid .x) 0) ((svexPost cname).bit 0) := by
        rw [hPostVal]; exact symGetBit_sound (hSv2 nid) 0
      cases pb with
      | and _ _ => cases hcj
      | const b =>
        dsimp only at hcj
        have hm := except_ite_throw_end hcj
        simp only [Bool.not_eq_false', Bool.or_false] at hm
        exact symBit_matchesRes_le hGotOk hm
      | wire w =>
        dsimp only at hcj
        by_cases hw : w < net.numWires
        · simp only [hw, ↓reduceIte] at hcj
          have hm := except_ite_throw_end hcj
          simp only [Bool.not_eq_false', Bool.or_eq_true] at hm
          rcases hm with hMatch | hConstMatch
          · have hle := symBit_matchesRes_le hGotOk hMatch
            rw [evalResWire_post_eq hnwLe hst.hPostTbl hw] at hle
            exact hle
          · cases hr : st.postTbl.resolve w with
            | const _ => rw [hr] at hConstMatch; cases hConstMatch
            | wire cw =>
              rw [hr] at hConstMatch
              simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hConstMatch
              rcases hConstMatch with ⟨hdqEq, cval, hcval⟩
              rw [hcval] at hdqEq
              have hcwVal := hDffQConst cw cval hdqEq
              have hpo := evalResWire_post_eq (lowSt := lowSt) (highSt := highSt) (preW := preW)
                hnwLe hst.hPostTbl hw
              rw [hr, hcwVal] at hpo
              change postW.getD w .x ≤ (svexPost cname).bit 0
              rw [← hpo]
              exact hGotOk.1 cval hcval
        · simp only [hw, ↓reduceIte] at hcj; cases hcj
  exact ⟨hNextRel, hPreOut, hPostOut⟩

/-- Soundness of `checkStepCaseNet` for a single `(prevN6, currRst)` transition case! -/
theorem checkStepCaseNet_sound {net : Netlist} {roms : Array (Array Nat)}
    {seqMap preMap postMap : Std.HashMap String Nat}
    {paramMap : Std.HashMap String FourVec}
    {m : SvexMachine} {constSeqKeys : Array (String × FourVec)}
    {neededW : Array Nat}
    {leanSt : CircuitState} {svexEnv : SvexEnv}
    {prevN6 currRst rx : Bool}
    (hSeq : buildUniqueMap m.seq = .ok seqMap)
    (hPre : buildUniqueMap m.pre = .ok preMap)
    (hPost : buildUniqueMap m.post = .ok postMap)
    (hParam : buildUniqueMap m.params = .ok paramMap)
    (hd : DisjointKeysProps net roms seqMap paramMap m)
    (hPromParams : ∀ j (_hj : j < net.proms.size),
      paramMap.get? (hierToSvar ((net.proms.getD j default).name ++ "/ram_MEM") 0) =
        some (FourVec.ofNat (romRowsToNat (roms.getD (net.proms.getD j default).romIdx #[]))))
    (hConstInSeq : ∀ i (hi : i < constSeqKeys.size), seqMap.contains constSeqKeys[i].1 = true)
    (hRel : SvexStateRelNet net constSeqKeys leanSt svexEnv)
    (hN66Eq : svexEnv svexN66DelayKey = FourVec.ofBool prevN6)
    (hAsyncPrev : prevN6 = true → AsyncResetConsistent net leanSt)
    (hCheck : checkStepCaseNet net m seqMap preMap postMap constSeqKeys neededW prevN6 currRst = .ok ()) :
    let rL := evalObservedRise net roms leanSt (AssertedReset.serviceInputs currRst rx)
    let rS := s14NativeObservedRise m svexEnv currRst rx
    SvexStateRelNet net constSeqKeys rL.1 rS.1 ∧
    (∀ p ∈ svexPreContacts.toList, evalProbeBit rL.2.1 p.2 ≤ (rS.2.1 p.1).bit 0) ∧
    (∀ p ∈ svexPostContacts.toList, evalProbeBit rL.2.2 p.2 ≤ (rS.2.2 p.1).bit 0) := by
  rcases evalObservedRise_step_decomp_net net roms hd.hwf leanSt hRel.hShape hRel.hNoZ
    prevN6 currRst rx hAsyncPrev with
    ⟨lowSt, hlowSh, hlowNoZ, hRam16, hProm, hSdpb, hSdpx, hDsp, hDffs,
     hPreAsync, hPreW, hHighSt, hPostW, hHighAsync⟩
  have hHighNoZ : StateNoZ (evalObservedRise net roms leanSt (AssertedReset.serviceInputs currRst rx)).1 :=
    (evalObservedRise_noZ net roms leanSt hRel.hNoZ currRst rx).1
  have hPostAsync : (!currRst) = true → AsyncResetConsistent net
      (stepSeqEdge net roms lowSt
        (evalCombAll net lowSt (seedAll net lowSt (svcInputs currRst rx))) false) := by
    intro hnot
    have hrF : currRst = false := by cases currRst; rfl; cases hnot
    have hc := hHighAsync hrF
    rwa [hHighSt, hPreW] at hc
  have hst := buildStepTablesNet_ok net roms hd.hwf lowSt hlowSh prevN6 currRst rx hPreAsync hPostAsync
  dsimp only at hst
  rw [← hPreW] at hst
  rw [← hHighSt] at hst
  rw [← hPostW] at hst
  exact checkStepCaseWith_sound hSeq hPre hPost hParam hd hPromParams hConstInSeq hRel
    hN66Eq hAsyncPrev hlowSh hlowNoZ hRam16 hProm hSdpb hSdpx hDsp hDffs
    hPreW hHighSt hPostW hHighNoZ hHighAsync hst hCheck

/-! ## 4. Top-Level Certified SVEX Machine Soundness (`checkSvexMachineNet_sound`, `checkSvexMachine_sound`) -/

/-- Canonical static `constSeqKeys` extracted from an `SvexMachine`. -/
def machineConstSeqKeys (m : SvexMachine) : Array (String × FourVec) :=
  match buildUniqueMap m.params with
  | .ok paramMap => collectConstSeqKeys m paramMap
  | .error _     => #[]

/-- Complete semantic validity package proved by `checkSvexMachineNet net roms m = .ok ()`. -/
structure SvexMachineValidNet (net : Netlist) (roms : Array (Array Nat)) (m : SvexMachine) : Prop where
  hAcyclic  : ∀ j (hj : j < m.nodes.size) (op : SvexOp) (args : Array Nat),
    m.nodes[j] = .call op args → ∀ k (hk : k < args.size), args[k] < j
  hwf       : checkNetlistSvexWfNet net roms = true
  hObsCorr  : checkSvexObserverCorrespondence = true
  hEdge0    : ∀ (powerup : String → Int) (rx0 : Bool) (edge : Nat) (ghost : ObserverGhost),
    let b1 := intBit (powerup svexBOperandKey) 1
    let rL0 := evalObservedRise net roms (coldLeanStateNet net b1) (AssertedReset.serviceInputs false rx0)
    let rS0 := s14NativeObservedRise m (s14NativeCold m powerup) false rx0
    observeSvexBoardEdge rS0.2.1 rS0.2.2 edge ghost =
      ({ uartTx := some true, events := [.reset] }, ObserverGhost.empty) ∧
    SvexStateRelNet net (machineConstSeqKeys m) rL0.1 rS0.1
  hStep     : ∀ (leanSt : CircuitState) (svexEnv : SvexEnv) (currRst rx : Bool),
    SvexStateRelNet net (machineConstSeqKeys m) leanSt svexEnv →
    let rL := evalObservedRise net roms leanSt (AssertedReset.serviceInputs currRst rx)
    let rS := s14NativeObservedRise m svexEnv currRst rx
    SvexStateRelNet net (machineConstSeqKeys m) rL.1 rS.1 ∧
    (∀ p ∈ svexPreContacts.toList, evalProbeBit rL.2.1 p.2 ≤ (rS.2.1 p.1).bit 0) ∧
    (∀ p ∈ svexPostContacts.toList, evalProbeBit rL.2.2 p.2 ≤ (rS.2.2 p.1).bit 0)

abbrev SvexMachineValid (m : SvexMachine) : Prop :=
  SvexMachineValidNet serviceNetlist serviceRoms m

/-- **Generic Pure-Kernel SVEX Machine Checker Soundness (`checkSvexMachineNet_sound`)**:
    Parameterized over opaque `(net, roms)` (zero `sorry`, zero `native_decide`). -/
theorem checkSvexMachineNet_sound (net : Netlist) (roms : Array (Array Nat)) (m : SvexMachine)
    (hOk : checkSvexMachineNet net roms m = .ok ()) :
    SvexMachineValidNet net roms m := by
  unfold checkSvexMachineNet at hOk
  dsimp only at hOk
  rcases except_ite_throw_ok hOk with ⟨hAcycB, hOk⟩
  rcases except_bind_ok hOk with ⟨seqMap, hSeq, hOk⟩
  rcases except_bind_ok hOk with ⟨preMap, hPre, hOk⟩
  rcases except_bind_ok hOk with ⟨postMap, hPost, hOk⟩
  rcases except_bind_ok hOk with ⟨paramMap, hParam, hOk⟩
  rcases except_bind_ok_unit hOk with ⟨hDisj, hOk⟩
  rcases except_ite_throw_ok hOk with ⟨hBOpB, hOk⟩
  rcases except_bind_ok_unit hOk with ⟨hPromP, hOk⟩
  rcases except_bind_ok_unit hOk with ⟨hE0_ff, hOk⟩
  rcases except_bind_ok_unit hOk with ⟨hE0_ft, hOk⟩
  rcases except_bind_ok_unit hOk with ⟨hE0_tf, hOk⟩
  rcases except_bind_ok_unit hOk with ⟨hE0_tt, hOk⟩
  rcases except_bind_ok_unit hOk with ⟨hSt_ff, hOk⟩
  rcases except_bind_ok_unit hOk with ⟨hSt_ft, hOk⟩
  rcases except_bind_ok_unit hOk with ⟨hSt_tf, hSt_tt⟩
  simp only [Bool.not_eq_false'] at hAcycB hBOpB
  have hd := checkDisjointKeysNet_sound net roms seqMap paramMap m hSeq hDisj
  have hPromParams := checkPromParamsNet_sound roms net.proms paramMap hPromP
  have hConstEq : machineConstSeqKeys m = collectConstSeqKeys m paramMap := by
    unfold machineConstSeqKeys; rw [hParam]
  have hConstInSeq := collectConstSeqKeys_in_seq m seqMap paramMap hSeq
  refine ⟨checkDagAcyclic_sound m.nodes hAcycB, hd.hwf, hd.hObsCorr, ?_, ?_⟩
  · intro powerup rx0 edge ghost
    dsimp only
    rw [hConstEq]
    cases hb1 : intBit (powerup svexBOperandKey) 1 <;> cases rx0
    · exact checkEdge0CaseNet_sound net roms hd.hwf m seqMap preMap postMap paramMap _
        hSeq hPre hPost hParam hBOpB false false hE0_ff powerup hb1 edge ghost
    · exact checkEdge0CaseNet_sound net roms hd.hwf m seqMap preMap postMap paramMap _
        hSeq hPre hPost hParam hBOpB false true hE0_ft powerup hb1 edge ghost
    · exact checkEdge0CaseNet_sound net roms hd.hwf m seqMap preMap postMap paramMap _
        hSeq hPre hPost hParam hBOpB true false hE0_tf powerup hb1 edge ghost
    · exact checkEdge0CaseNet_sound net roms hd.hwf m seqMap preMap postMap paramMap _
        hSeq hPre hPost hParam hBOpB true true hE0_tt powerup hb1 edge ghost
  · intro leanSt svexEnv currRst rx hRel
    dsimp only
    rw [hConstEq] at hRel ⊢
    rcases hRel.hN66 with ⟨prevN6, hN66Eq, hAsyncPrev⟩
    cases prevN6 <;> cases currRst
    · exact checkStepCaseNet_sound hSeq hPre hPost hParam hd hPromParams hConstInSeq hRel
        hN66Eq hAsyncPrev hSt_ff
    · exact checkStepCaseNet_sound hSeq hPre hPost hParam hd hPromParams hConstInSeq hRel
        hN66Eq hAsyncPrev hSt_ft
    · exact checkStepCaseNet_sound hSeq hPre hPost hParam hd hPromParams hConstInSeq hRel
        hN66Eq hAsyncPrev hSt_tf
    · exact checkStepCaseNet_sound hSeq hPre hPost hParam hd hPromParams hConstInSeq hRel
        hN66Eq hAsyncPrev hSt_tt

/-- **Top-Level Pure-Kernel SVEX Machine Checker Soundness (`checkSvexMachine_sound`)**:
    Depends ONLY on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`). -/
theorem checkSvexMachine_sound (m : SvexMachine) (hOk : checkSvexMachine m = .ok ()) :
    SvexMachineValid m :=
  checkSvexMachineNet_sound serviceNetlist serviceRoms m hOk

/-! ## 5. Pure-Kernel Fail-Closed Rejection Theorems -/

/-- Fail-closed Theorem 1: Any `SvexMachine` containing a non-topological / cyclic `.call` node
    (`args[k] ≥ j`) is rejected by `checkSvexMachineNet`. -/
theorem svexVerify_rejects_cyclic_dag (net : Netlist) (roms : Array (Array Nat)) (m : SvexMachine)
    {j : Nat} (hj : j < m.nodes.size) {op : SvexOp} {args : Array Nat}
    (hNode : m.nodes[j] = .call op args)
    {k : Nat} (hk : k < args.size) (hCycle : j ≤ args[k]) :
    ∃ e, checkSvexMachineNet net roms m = .error e := by
  cases hRes : checkSvexMachineNet net roms m with
  | error e => exact ⟨e, rfl⟩
  | ok u =>
    have hV := checkSvexMachineNet_sound net roms m hRes
    have hlt := hV.hAcyclic j hj op args hNode k hk
    omega

/-- Fail-closed Theorem 2: Any `SvexMachine` with duplicate keys in `m.seq`
    is rejected by `checkSvexMachineNet`. -/
theorem svexVerify_rejects_duplicate_seq_key (net : Netlist) (roms : Array (Array Nat)) (m : SvexMachine)
    {a b : Nat} (ha : a < m.seq.size) (hb : b < m.seq.size) (hab : a < b)
    (hDup : m.seq[a].1 = m.seq[b].1) :
    ∃ e, checkSvexMachineNet net roms m = .error e := by
  cases hRes : checkSvexMachineNet net roms m with
  | error e => exact ⟨e, rfl⟩
  | ok u =>
    unfold checkSvexMachineNet at hRes; dsimp only at hRes
    rcases except_ite_throw_ok hRes with ⟨_, hRes⟩
    rcases except_bind_ok hRes with ⟨seqMap, hSeq, _⟩
    exact absurd hDup (unique_keys_of_buildUniqueMap m.seq seqMap hSeq a b ha hb hab)

/-- Fail-closed Theorem 3: Any `SvexMachine` where an external input pin (`"core_clk"`,
    `"service_rst_n"`, or `"uart_rx_d"`) appears in `m.seq` is rejected by `checkSvexMachineNet`. -/
theorem svexVerify_rejects_external_pin_in_seq (net : Netlist) (roms : Array (Array Nat)) (m : SvexMachine)
    {i : Nat} (hi : i < m.seq.size)
    (hExt : m.seq[i].1 = svexCoreClkKey ∨ m.seq[i].1 = svexRstKey ∨ m.seq[i].1 = svexRxKey) :
    ∃ e, checkSvexMachineNet net roms m = .error e := by
  cases hRes : checkSvexMachineNet net roms m with
  | error e => exact ⟨e, rfl⟩
  | ok u =>
    unfold checkSvexMachineNet at hRes; dsimp only at hRes
    rcases except_ite_throw_ok hRes with ⟨_, hRes⟩
    rcases except_bind_ok hRes with ⟨seqMap, hSeq, hRes⟩
    rcases except_bind_ok hRes with ⟨_, _, hRes⟩
    rcases except_bind_ok hRes with ⟨_, _, hRes⟩
    rcases except_bind_ok hRes with ⟨paramMap, _, hRes⟩
    rcases except_bind_ok_unit hRes with ⟨hDisj, _⟩
    have hd := checkDisjointKeysNet_sound net roms seqMap paramMap m hSeq hDisj
    have hCont : seqMap.contains m.seq[i].1 = true := by
      rw [hashMap_contains_eq, buildUniqueMap_get?_elem m.seq seqMap hSeq i hi]; rfl
    rcases hExt with h1 | h2 | h3
    · rw [h1, hd.hSeqNotExt.1] at hCont; cases hCont
    · rw [h2, hd.hSeqNotExt.2.1] at hCont; cases hCont
    · rw [h3, hd.hSeqNotExt.2.2] at hCont; cases hCont

/-- Fail-closed Theorem 4: Any `SvexMachine` with an out-of-bounds node index `nid ≥ m.nodes.size`
    in `m.seq` is rejected by `checkSvexMachineNet`. -/
theorem svexVerify_rejects_out_of_bounds_seq_nid (net : Netlist) (roms : Array (Array Nat)) (m : SvexMachine)
    {i : Nat} (hi : i < m.seq.size) (hOob : m.nodes.size ≤ m.seq[i].2) :
    ∃ e, checkSvexMachineNet net roms m = .error e := by
  cases hRes : checkSvexMachineNet net roms m with
  | error e => exact ⟨e, rfl⟩
  | ok u =>
    unfold checkSvexMachineNet at hRes; dsimp only at hRes
    rcases except_ite_throw_ok hRes with ⟨_, hRes⟩
    rcases except_bind_ok hRes with ⟨seqMap, hSeq, hRes⟩
    rcases except_bind_ok hRes with ⟨_, _, hRes⟩
    rcases except_bind_ok hRes with ⟨_, _, hRes⟩
    rcases except_bind_ok hRes with ⟨paramMap, _, hRes⟩
    rcases except_bind_ok_unit hRes with ⟨hDisj, _⟩
    have hd := checkDisjointKeysNet_sound net roms seqMap paramMap m hSeq hDisj
    have hget := buildUniqueMap_get?_elem m.seq seqMap hSeq i hi
    have hlt := (hd.hSeqOk m.seq[i].1 m.seq[i].2 hget).1
    omega

end Stories260k.Proof.SvexVerifySound
