/-
  Netlist Observer & Control-Contact Step Facts (`SvexStepFacts.lean`) for composing
  `CoreServiceRel` and `AssertedReset` with `SvexObserverTransfer`.

  Kept in its own lightweight module (importing only `CoreRefinement`, without `SvexContacts`,
  `SvexVerifySound`, or `GowinTransfer`) so peak memory during compilation stays well under 6 GB.
-/

import Stories260k.Proof.CoreRefinement

namespace Stories260k.Proof.SvexStepFacts

open Stories260k
open Stories260k.Primitives
open Stories260k.Netlist
open Stories260k.Observer
open Stories260k.Spec
open Stories260k.Generated.Service
open Stories260k.Generated.RomData
open Stories260k.Generated.ObserverContacts
open Stories260k.Proof.Monotonicity
open Stories260k.Proof.ConeEngine
open Stories260k.Proof.ArithCommon
open Stories260k.Proof.AssertedReset
open Stories260k.Proof.ServiceCones
open Stories260k.Proof.ServiceWrapper
open Stories260k.Proof.ServiceRefinement
open Stories260k.Proof.ExpUnit
open Stories260k.Proof.ArithCones
open Stories260k.Proof.RootUnit
open Stories260k.Proof.DivUnit
open Stories260k.Proof.CoreControl
open Stories260k.Proof.CoreControlCones
open Stories260k.Proof.CorePlan
open Stories260k.Proof.CoreObserverCommon
open Stories260k.Proof.CoreRefinement

private def noInvalidEvs (evs : List Event) : Prop :=
  ∀ e ∈ evs, match e with | .invalid _ => False | _ => True

private theorem noInvalidEvs_append {a b : List Event} :
    noInvalidEvs (a ++ b) ↔ noInvalidEvs a ∧ noInvalidEvs b := by
  constructor
  · intro h; exact ⟨fun e he => h e (List.mem_append_left b he), fun e he => h e (List.mem_append_right a he)⟩
  · rintro ⟨ha, hb⟩ e he
    rcases List.mem_append.mp he with h1 | h2
    · exact ha e h1
    · exact hb e h2

private theorem bit4_beq_zero_iff' (b : Bit4) : (b == .zero) = true ↔ b = .zero := by
  cases b <;> decide

private theorem tpReads_noInvalid' (args : List (Option Addr × Int)) (owner : Nat) :
    noInvalidEvs (tpReads args owner) := by
  induction args with
  | nil => intro e he; cases he
  | cons a rest ih =>
    intro e he
    unfold tpReads at he
    simp only [List.filterMap_cons] at he
    cases ha : a.1 with
    | none => rw [ha] at he; exact ih e he
    | some addr =>
      rw [ha] at he
      rcases List.mem_cons.mp he with rfl | hmem
      · trivial
      · exact ih e hmem

private theorem tpEngine_noInvalid' (rom : RomFn) (s : ServiceState) :
    noInvalidEvs (tpEngine rom s).2.1 := by
  unfold tpEngine
  cases s.plan with
  | nil => intro e he; cases he
  | cons blk rest =>
    dsimp only
    generalize (if s.age == 0 then tpTransaction (tpDecode blk s.index) s.ram rom s.tape
                else s.txn.getD { op := .copy, args := [], dst := .scalar .a, val := 0 }) = txn
    have hBase : noInvalidEvs (if s.age == 0 then
          tpReads (if txn.op == .embed || txn.op == .lut then txn.args.dropLast else txn.args) s.owner
        else if s.age == 1 && (txn.op == .embed || txn.op == .lut) then
          tpReads (match txn.args.getLast? with | some x => [x] | none => []) s.owner
        else if s.age == 2 then
          [.issue s.owner txn.op txn.args txn.dst]
        else if s.age == tpSlot txn.op - 1 then
          [.write s.owner txn.dst txn.val]
        else []) := by
      split
      · exact tpReads_noInvalid' _ _
      · split
        · exact tpReads_noInvalid' _ _
        · split
          · intro e he; rcases List.mem_singleton.mp he with rfl; trivial
          · split
            · intro e he; rcases List.mem_singleton.mp he with rfl; trivial
            · intro e he; cases he
    split
    · exact hBase
    · split
      · exact hBase
      · rw [noInvalidEvs_append]
        refine ⟨hBase, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | h2
        · trivial
        · rcases List.mem_singleton.mp h2 with rfl; trivial

private theorem tpDispatch_noInvalid' (rom : RomFn) (pkt : Option (List Nat)) (edge : Nat) (s : ServiceState) :
    noInvalidEvs (tpDispatch rom pkt edge s).2.1 := by
  unfold tpDispatch
  dsimp only
  cases tpKind pkt with
  | none =>
    simp only; split
    · exact tpEngine_noInvalid' rom s
    · intro e he; cases he
  | some k =>
    cases k with
    | clear =>
      simp only; split
      · intro e he; rcases List.mem_singleton.mp he with rfl; trivial
      · split
        · exact tpEngine_noInvalid' rom s
        · intro e he; cases he
    | malformed =>
      simp only; split
      · exact tpEngine_noInvalid' rom s
      · intro e he; cases he
    | append =>
      simp only; split
      · exact tpEngine_noInvalid' rom s
      · split
        · intro e he; rcases List.mem_singleton.mp he with rfl; trivial
        · intro e he; cases he
    | step =>
      simp only; split
      · exact tpEngine_noInvalid' rom s
      · split <;> (intro e he; cases he)

private theorem tpCycle_noInvalid' (pins : Bool × Bool) (edge : Nat) (rom : RomFn) (s : ServiceState) :
    noInvalidEvs (tpCycle pins edge rom s).2.1 := by
  rcases pins with ⟨rst, rx⟩
  unfold tpCycle
  cases rst with
  | false => intro e he; rcases List.mem_singleton.mp he with rfl; trivial
  | true =>
    dsimp only
    cases htx : s.tx.isSome with
    | true => simp; intro e he; cases he
    | false =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact tpDispatch_noInvalid' rom _ edge _

private theorem tpV2MatchReads_sub' (expected observed seen : List Event)
    (h : tpV2MatchReads expected observed seen = true) :
    ∀ e ∈ observed, e ∈ expected := by
  induction expected generalizing observed seen with
  | nil =>
    intro e he
    unfold tpV2MatchReads at h
    cases observed with
    | nil => cases he
    | cons _ _ => cases h
  | cons x xs ih =>
    intro e he
    unfold tpV2MatchReads at h
    cases observed with
    | nil => cases he
    | cons o os =>
      dsimp only at h
      split at h
      · rename_i hxo
        have hEq : x = o := beq_iff_eq.mp hxo
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hEq ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem x (ih os (x :: seen) h e hmem)
      · simp only [Bool.and_eq_true] at h
        exact List.mem_cons_of_mem x (ih (o :: os) seen h.2 e he)

private theorem tpV2EffectsOk_noInvalid' {expected observed : List Event}
    (h : tpV2EffectsOk expected observed = true) (hexp : noInvalidEvs expected) :
    noInvalidEvs observed := by
  unfold tpV2EffectsOk at h
  split at h
  · intro e he
    exact hexp e (tpV2MatchReads_sub' expected observed [] h e he)
  · have hEq : expected = observed := beq_iff_eq.mp h
    rw [← hEq]; exact hexp

private def checkAllXResetProbes' (rx : Bool) : Bool :=
  let r := evalObservedRise serviceNetlist serviceRoms (allXState serviceNetlist) (AssertedReset.serviceInputs false rx)
  controlSample ":rst" r.2.1 == some 0 &&
  controlSample ":permit" r.2.1 == some 1 &&
  controlSample ":done" r.2.1 == some 0 &&
  observedUartTx r.2.2 == some true &&
  all47LanesSilent r.2.1 &&
  (observedIssueClasses r.2.1 r.2.2).isEmpty &&
  checkTerminalAliases physicalStrobeFields r.2.1 r.2.2

private theorem checkAllXResetProbes'_true (rx : Bool) : checkAllXResetProbes' rx = true := by
  cases rx <;> native_decide

private theorem allX_reset_probes_ok' (rx : Bool) :
    let r := evalObservedRise serviceNetlist serviceRoms (allXState serviceNetlist) (AssertedReset.serviceInputs false rx)
    controlSample ":rst" r.2.1 = some 0 ∧
    controlSample ":permit" r.2.1 = some 1 ∧
    controlSample ":done" r.2.1 = some 0 ∧
    observedUartTx r.2.2 = some true ∧
    all47LanesSilent r.2.1 = true ∧
    observedIssueClasses r.2.1 r.2.2 = [] ∧
    checkTerminalAliases physicalStrobeFields r.2.1 r.2.2 = true := by
  have h := checkAllXResetProbes'_true rx
  unfold checkAllXResetProbes' at h
  dsimp only at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private theorem evalProbeWord_arrayLe {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    (bits : Array ProbeBit) {v : Nat} (h : evalProbeWord w1 bits = some v) :
    evalProbeWord w2 bits = some v := by
  unfold evalProbeWord at h ⊢
  apply bitsToOptionNat_mono _ h
  refine ⟨by simp, fun i _ _ => ?_⟩
  simp only [Array.getElem_map]; exact evalProbeBit_mono hw _

private theorem controlSample_arrayLe {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    (name : String) {v : Nat} (h : controlSample name w1 = some v) :
    controlSample name w2 = some v := by
  unfold controlSample at h ⊢
  cases hf : findContact controlContacts name with
  | none => rw [hf] at h; cases h
  | some bits => rw [hf] at h; exact evalProbeWord_arrayLe hw bits h

private theorem issuedConnectedWord_arrayLe {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    (name : String) {v : Nat} (h : issuedConnectedWord name w1 = some v) :
    issuedConnectedWord name w2 = some v := by
  unfold issuedConnectedWord at h ⊢
  cases hf : findContact physicalIssuePins name with
  | none => rw [hf] at h; cases h
  | some bits => rw [hf] at h; exact evalProbeWord_arrayLe hw bits h

private theorem observedUartTx_arrayLe {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    {b : Bool} (h : observedUartTx w1 = some b) :
    observedUartTx w2 = some b := by
  unfold observedUartTx at h ⊢
  have hbit := arrayLe_getD hw wire_uart_tx_d
  cases h1 : w1.getD wire_uart_tx_d .x <;> rw [h1] at h hbit
  · cases h; rw [Bit4.eq_of_zero_le hbit]; rfl
  · cases h; rw [Bit4.eq_of_one_le hbit]; rfl
  · cases h
  · cases h

private theorem all47LanesSilent_arrayLe {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    (h : all47LanesSilent w1 = true) : all47LanesSilent w2 = true := by
  unfold all47LanesSilent at h ⊢
  rw [Array.all_eq_true] at h ⊢
  intro i hi
  have h1 := h i hi
  simp only [Bool.and_eq_true, bit4_beq_zero_iff'] at h1 ⊢
  exact ⟨Bit4.eq_of_zero_le (h1.1 ▸ evalProbeBit_mono hw _),
         Bit4.eq_of_zero_le (h1.2 ▸ evalProbeBit_mono hw _)⟩

private theorem checkTerminalAliases_arrayLe {pre1 pre2 post1 post2 : Array Bit4}
    (hpre : Bit4.arrayLe pre1 pre2) (hpost : Bit4.arrayLe post1 post2)
    (fields : List (String × Bool)) (h : checkTerminalAliases fields pre1 post1 = true) :
    checkTerminalAliases fields pre2 post2 = true := by
  unfold checkTerminalAliases at h ⊢
  induction fields with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h ⊢
    rcases f with ⟨name, isPost⟩
    have h1 := h.1
    dsimp only at h1 ⊢
    have hsnap : Bit4.arrayLe (if isPost then post1 else pre1) (if isPost then post2 else pre2) := by
      cases isPost <;> assumption
    cases hc : issuedConnectedWord name (if isPost then post1 else pre1) with
    | none => rw [hc] at h1; cases h1
    | some w =>
      cases hp : issuedPinWord name (if isPost then post1 else pre1) with
      | none => rw [hc, hp] at h1; cases h1
      | some fv =>
        rw [hc, hp] at h1
        unfold issuedPinWord at hp ⊢
        rw [issuedConnectedWord_arrayLe hsnap name hc,
            issuedConnectedWord_arrayLe hsnap ("formal/" ++ name) hp]
        exact ⟨h1, ih h.2⟩

private theorem observedIssueClasses_nil_arrayLe {pre1 pre2 post1 post2 : Array Bit4}
    (hpre : Bit4.arrayLe pre1 pre2) (hpost : Bit4.arrayLe post1 post2)
    (h : observedIssueClasses pre1 post1 = []) :
    observedIssueClasses pre2 post2 = [] := by
  have hNoUnobs : ∀ c ∈ observedIssueClasses pre1 post1,
      match c with | .unobserved _ => False | _ => True := by
    rw [h]; intro _ hc; cases hc
  have hSamp : ∀ (cls : IssueClass) (name : String),
      (∀ c ∈ sampledStrobe cls name pre1, match c with | .unobserved _ => False | _ => True) →
      sampledStrobe cls name pre2 = sampledStrobe cls name pre1 := by
    intro cls name hu
    unfold sampledStrobe at hu ⊢
    cases hc : controlSample name pre1 with
    | none => rw [hc] at hu; exact False.elim (hu _ List.mem_cons_self)
    | some v => rw [controlSample_arrayLe hpre name hc]
  have hSlow : ∀ (cls : IssueClass) (name : String),
      (∀ c ∈ slowLaunchStrobe cls name pre1 post1, match c with | .unobserved _ => False | _ => True) →
      slowLaunchStrobe cls name pre2 post2 = slowLaunchStrobe cls name pre1 post1 := by
    intro cls name hu
    unfold slowLaunchStrobe at hu ⊢
    cases h1 : controlSample name pre1 <;> cases h2 : controlSample name post1 <;> rw [h1, h2] at hu
    · exact False.elim (hu _ List.mem_cons_self)
    · rename_i v2
      cases v2 with
      | zero =>
        rw [controlSample_arrayLe hpost name h2]
        cases controlSample name pre2 with | none => rfl | some w => cases w <;> rfl
      | succ k2 => cases k2 <;> exact False.elim (hu _ List.mem_cons_self)
    · rename_i v1
      cases v1 with
      | zero => exact False.elim (hu _ List.mem_cons_self)
      | succ k1 =>
        cases k1 with
        | zero =>
          rw [controlSample_arrayLe hpre name h1]; simp only [Nat.zero_add]
          cases controlSample name post2 with
          | none => rfl
          | some w => cases w with | zero => rfl | succ _ => simp
        | succ _ => exact False.elim (hu _ List.mem_cons_self)
    · rw [controlSample_arrayLe hpre name h1, controlSample_arrayLe hpost name h2]
  have hEq : observedIssueClasses pre2 post2 = observedIssueClasses pre1 post1 := by
    unfold observedIssueClasses at hNoUnobs ⊢
    rw [hSamp .fast ":fast" (fun c hc => hNoUnobs c (by simp [hc])),
        hSamp .general ":general" (fun c hc => hNoUnobs c (by simp [hc])),
        hSamp .trained ":trained" (fun c hc => hNoUnobs c (by simp [hc])),
        hSlow .divider ":divider" (fun c hc => hNoUnobs c (by simp [hc])),
        hSlow .root ":root" (fun c hc => hNoUnobs c (by simp [hc]))]
  exact hEq.trans h

private theorem wire4_cone_valid' :
    checkConeCells serviceNetlist #[3734] #[.lut3 0xef 4 5 6 7] = true := by
  native_decide

private theorem wire2534_cone_valid' :
    checkConeCells serviceNetlist #[2488] #[.lut3 0x40 2534 5395 3805 5396] = true := by
  native_decide

private theorem wire2534_zero_of_valid_false' (st : CircuitState) (wSeed : Array Bit4)
    (hwsz : wSeed.size = serviceNetlist.numWires)
    (h5396 : (evalCombAll serviceNetlist st wSeed).getD 5396 .x = .zero) :
    (evalCombAll serviceNetlist st wSeed).getD 2534 .x = .zero := by
  have hc := checkConeCells_sound serviceNetlist #[2488] #[.lut3 0x40 2534 5395 3805 5396]
    serviceNetlist_ssa wire2534_cone_valid' st wSeed hwsz
  have h2534 := hc 0 (by decide)
  dsimp only [CombCellEq] at h2534
  rw [h2534, h5396]
  cases (evalCombAll serviceNetlist st wSeed).getD 5395 .x <;>
    cases (evalCombAll serviceNetlist st wSeed).getD 3805 .x <;> decide

private theorem wire4_one_of_done_permit' (st : CircuitState) (wSeed : Array Bit4)
    (hwsz : wSeed.size = serviceNetlist.numWires)
    (h6 : (evalCombAll serviceNetlist st wSeed).getD 6 .x = .one)
    (h7 : (evalCombAll serviceNetlist st wSeed).getD 7 .x = .one) :
    (evalCombAll serviceNetlist st wSeed).getD 4 .x = .one := by
  have hc := checkConeCells_sound serviceNetlist #[3734] #[.lut3 0xef 4 5 6 7]
    serviceNetlist_ssa wire4_cone_valid' st wSeed hwsz
  have h4 := hc 0 (by decide)
  dsimp only [CombCellEq] at h4
  rw [h4, h6, h7]
  cases (evalCombAll serviceNetlist st wSeed).getD 5 .x <;> decide

private theorem wireBitsEq_of_dffRange' {n : Nat} (specs : Array DffPinSpec)
    (hval : checkDffSpecs serviceNetlist specs = true)
    (dffIdxs qWires : Array Nat) (off : Nat) (v : BitVec n)
    (hmatch : ∀ k : Fin n, off + k.val < specs.size ∧
      (specs.getD (off + k.val) default).idx = dffIdxs.getD k.val 0 ∧
      (specs.getD (off + k.val) default).q = qWires.getD k.val 0)
    (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (h : dffBitsEq st dffIdxs v) :
    wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) qWires v := by
  intro k hk
  rcases hmatch ⟨k, hk⟩ with ⟨hbound, hidx, hq⟩
  have hwire := dffSpec_q_wire specs hval (off + k) hbound st hsh rst rx
  have hget : specs[off + k]'hbound = specs.getD (off + k) default := by
    simp [Array.getD, hbound]
  rw [hget, hq, hidx] at hwire
  exact hwire.trans (h k hk)

private def checkDffRangeMatch' (specs : Array DffPinSpec) (off n : Nat) (dffIdxs qWires : Array Nat) : Bool :=
  (List.range n).all fun k =>
    decide (off + k < specs.size) &&
    (specs.getD (off + k) default).idx == dffIdxs.getD k 0 &&
    (specs.getD (off + k) default).q == qWires.getD k 0

private theorem checkDffRangeMatch'_ok {specs : Array DffPinSpec} {off n : Nat} {dffIdxs qWires : Array Nat}
    (h : checkDffRangeMatch' specs off n dffIdxs qWires = true) :
    ∀ k : Fin n, off + k.val < specs.size ∧
      (specs.getD (off + k.val) default).idx = dffIdxs.getD k.val 0 ∧
      (specs.getD (off + k.val) default).q = qWires.getD k.val 0 := by
  intro k
  have hk := List.all_eq_true.mp h k.val (List.mem_range.mpr k.isLt)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

private def checkCtrlContactDefs' : Bool :=
  decide (0 < coreCtrlDffs.size) &&
  decide (1 < rootDffs.size) &&
  decide (3 < divCtrlDffs.size) &&
  decide (0 < expDffs.size) &&
  (expDffs.getD 0 default).idx == exp_valid_dff &&
  (expDffs.getD 0 default).q == 5396 &&
  findContact controlContacts ":busy" == some #[.wire 93] &&
  findContact controlContacts ":done" == some #[.wire 6] &&
  findContact controlContacts ":respond" == some #[.wire 4] &&
  findContact controlContacts ":pc" == some (#[1182, 2240, 1181, 2241, 2148, 2151, 2154, 2157].map .wire) &&
  findContact controlContacts ":age" == some (#[768, 769, 2093, 2097, 2099, 2102, 2105].map .wire) &&
  findContact controlContacts ":ell" == some (#[282, 283, 284].map .wire) &&
  findContact controlContacts ":i" == some (#[1270, 1267, 1264, 1260, 1257, 1254, 1251, 1248, 1245].map .wire) &&
  findContact controlContacts ":j" == some (#[1995, 1993, 1991, 1989, 1987, 1985, 1983, 1961].map .wire) &&
  findContact controlContacts ":k" == some (#[2066, 2065, 2067].map .wire) &&
  findContact controlContacts ":pos" == some (#[951, 952, 947, 5174, 940, 936, 932].map .wire) &&
  checkDffRangeMatch' coreCtrlDffs 2 8 ctrl_pc_dffs #[1182, 2240, 1181, 2241, 2148, 2151, 2154, 2157] &&
  checkDffRangeMatch' coreCtrlDffs 10 7 ctrl_age_dffs #[768, 769, 2093, 2097, 2099, 2102, 2105] &&
  checkDffRangeMatch' coreCtrlDffs 31 3 ctrl_ell_dffs #[282, 283, 284] &&
  checkDffRangeMatch' coreCtrlDffs 34 9 ctrl_ii_dffs #[1270, 1267, 1264, 1260, 1257, 1254, 1251, 1248, 1245] &&
  checkDffRangeMatch' coreCtrlDffs 43 8 ctrl_jj_dffs #[1995, 1993, 1991, 1989, 1987, 1985, 1983, 1961] &&
  checkDffRangeMatch' coreCtrlDffs 51 3 ctrl_kk_dffs #[2066, 2065, 2067] &&
  checkDffRangeMatch' coreCtrlDffs 17 7 ctrl_pos_dffs #[951, 952, 947, 5174, 940, 936, 932]

private theorem checkCtrlContactDefs'_true : checkCtrlContactDefs' = true := by native_decide

private theorem ctrl_contact_defs' :
    0 < coreCtrlDffs.size ∧
    1 < rootDffs.size ∧
    3 < divCtrlDffs.size ∧
    0 < expDffs.size ∧
    (expDffs.getD 0 default).idx = exp_valid_dff ∧
    (expDffs.getD 0 default).q = 5396 ∧
    findContact controlContacts ":busy"    = some #[.wire 93] ∧
    findContact controlContacts ":done"    = some #[.wire 6] ∧
    findContact controlContacts ":respond" = some #[.wire 4] ∧
    findContact controlContacts ":pc"  = some (#[1182, 2240, 1181, 2241, 2148, 2151, 2154, 2157].map .wire) ∧
    findContact controlContacts ":age" = some (#[768, 769, 2093, 2097, 2099, 2102, 2105].map .wire) ∧
    findContact controlContacts ":ell" = some (#[282, 283, 284].map .wire) ∧
    findContact controlContacts ":i"   = some (#[1270, 1267, 1264, 1260, 1257, 1254, 1251, 1248, 1245].map .wire) ∧
    findContact controlContacts ":j"   = some (#[1995, 1993, 1991, 1989, 1987, 1985, 1983, 1961].map .wire) ∧
    findContact controlContacts ":k"   = some (#[2066, 2065, 2067].map .wire) ∧
    findContact controlContacts ":pos" = some (#[951, 952, 947, 5174, 940, 936, 932].map .wire) ∧
    (∀ k : Fin 8, 2 + k.val < coreCtrlDffs.size ∧ (coreCtrlDffs.getD (2 + k.val) default).idx = ctrl_pc_dffs.getD k.val 0 ∧ (coreCtrlDffs.getD (2 + k.val) default).q = (#[1182, 2240, 1181, 2241, 2148, 2151, 2154, 2157] : Array Nat).getD k.val 0) ∧
    (∀ k : Fin 7, 10 + k.val < coreCtrlDffs.size ∧ (coreCtrlDffs.getD (10 + k.val) default).idx = ctrl_age_dffs.getD k.val 0 ∧ (coreCtrlDffs.getD (10 + k.val) default).q = (#[768, 769, 2093, 2097, 2099, 2102, 2105] : Array Nat).getD k.val 0) ∧
    (∀ k : Fin 3, 31 + k.val < coreCtrlDffs.size ∧ (coreCtrlDffs.getD (31 + k.val) default).idx = ctrl_ell_dffs.getD k.val 0 ∧ (coreCtrlDffs.getD (31 + k.val) default).q = (#[282, 283, 284] : Array Nat).getD k.val 0) ∧
    (∀ k : Fin 9, 34 + k.val < coreCtrlDffs.size ∧ (coreCtrlDffs.getD (34 + k.val) default).idx = ctrl_ii_dffs.getD k.val 0 ∧ (coreCtrlDffs.getD (34 + k.val) default).q = (#[1270, 1267, 1264, 1260, 1257, 1254, 1251, 1248, 1245] : Array Nat).getD k.val 0) ∧
    (∀ k : Fin 8, 43 + k.val < coreCtrlDffs.size ∧ (coreCtrlDffs.getD (43 + k.val) default).idx = ctrl_jj_dffs.getD k.val 0 ∧ (coreCtrlDffs.getD (43 + k.val) default).q = (#[1995, 1993, 1991, 1989, 1987, 1985, 1983, 1961] : Array Nat).getD k.val 0) ∧
    (∀ k : Fin 3, 51 + k.val < coreCtrlDffs.size ∧ (coreCtrlDffs.getD (51 + k.val) default).idx = ctrl_kk_dffs.getD k.val 0 ∧ (coreCtrlDffs.getD (51 + k.val) default).q = (#[2066, 2065, 2067] : Array Nat).getD k.val 0) ∧
    (∀ k : Fin 7, 17 + k.val < coreCtrlDffs.size ∧ (coreCtrlDffs.getD (17 + k.val) default).idx = ctrl_pos_dffs.getD k.val 0 ∧ (coreCtrlDffs.getD (17 + k.val) default).q = (#[951, 952, 947, 5174, 940, 936, 932] : Array Nat).getD k.val 0) := by
  have h := checkCtrlContactDefs'_true
  unfold checkCtrlContactDefs' at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
         checkDffRangeMatch'_ok h17, checkDffRangeMatch'_ok h18, checkDffRangeMatch'_ok h19,
         checkDffRangeMatch'_ok h20, checkDffRangeMatch'_ok h21, checkDffRangeMatch'_ok h22,
         checkDffRangeMatch'_ok h23⟩

private theorem coreCtrlGood_bvBounds'' {c : CoreCtrlRegs} {len : Nat} (hg : CoreCtrlGood c len) :
    c.pc < 104#8 ∧ c.ell < 5#3 ∧
    c.ii.zeroExtend 10 < pcNi c.pc ∧
    c.jj.zeroExtend 10 < pcNj c.pc c.pos ∧
    c.kk.zeroExtend 10 < pcNk c.pc := by
  rcases hg with ⟨_, hpc, hell, hii, hjj, hkk, _, _⟩
  refine ⟨BitVec.lt_def.mpr hpc, BitVec.lt_def.mpr hell, ?_, ?_, ?_⟩
  · rw [BitVec.lt_def, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.ii.isLt; omega)]; exact hii
  · rw [BitVec.lt_def, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.jj.isLt; omega)]; exact hjj
  · rw [BitVec.lt_def, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.kk.isLt; omega)]; exact hkk

private theorem prod3_eq' {α β γ : Type} {p : α × β × γ} {a : α} {b : β} {c : γ}
    (h : p = (a, b, c)) : p.1 = a ∧ p.2.1 = b ∧ p.2.2 = c := by
  cases h; exact ⟨rfl, rfl, rfl⟩

private def checkDff279LtService : Bool := decide (279 < serviceNetlist.dffs.size)
private theorem checkDff279LtService_true : checkDff279LtService = true := by native_decide

theorem dff279_lt_service : 279 < serviceNetlist.dffs.size :=
  of_decide_eq_true checkDff279LtService_true

theorem lean_reset_probes_facts (leanSt : CircuitState) (hsh : StateShape serviceNetlist leanSt) (rx : Bool) :
    let rL := evalObservedRise serviceNetlist serviceRoms leanSt (AssertedReset.serviceInputs false rx)
    controlSample ":rst" rL.2.1 = some 0 ∧
    controlSample ":permit" rL.2.1 = some 1 ∧
    controlSample ":done" rL.2.1 = some 0 ∧
    observedUartTx rL.2.2 = some true ∧
    all47LanesSilent rL.2.1 = true ∧
    observedIssueClasses rL.2.1 rL.2.2 = [] ∧
    checkTerminalAliases physicalStrobeFields rL.2.1 rL.2.2 = true := by
  have hmono := evalObservedRise_mono serviceNetlist serviceNetlist_dsp_wf serviceRoms
    (allXState_le serviceNetlist leanSt hsh) hsh (AssertedReset.serviceInputs false rx)
  rcases allX_reset_probes_ok' rx with ⟨hRst, hPerm, hDone, hTx, hSil, hIss, hStr⟩
  exact ⟨controlSample_arrayLe hmono.2.1 ":rst" hRst,
         controlSample_arrayLe hmono.2.1 ":permit" hPerm,
         controlSample_arrayLe hmono.2.1 ":done" hDone,
         observedUartTx_arrayLe hmono.2.2 hTx,
         all47LanesSilent_arrayLe hmono.2.1 hSil,
         observedIssueClasses_nil_arrayLe hmono.2.1 hmono.2.2 hIss,
         checkTerminalAliases_arrayLe hmono.2.1 hmono.2.2 physicalStrobeFields hStr⟩

theorem lean_active_observer_facts
    (leanSt : CircuitState) (sp : ServiceState) (edge : Nat) (ghost : ObserverGhost) (rx : Bool)
    (hsh : StateShape serviceNetlist leanSt)
    (hCore : CoreServiceRel leanSt sp ghost) :
    let rL := evalObservedRise serviceNetlist serviceRoms leanSt (AssertedReset.serviceInputs true rx)
    CoreServiceRel rL.1 (tpCycle (true, rx) edge RomBinding.netlistRomFn sp).1 (observeBoardEdge rL.2.1 rL.2.2 edge ghost).2 ∧
    (controlSample ":done" rL.2.1).isSome = true ∧
    (controlSample ":done" rL.2.1 = some 1 → (controlSample ":respond" rL.2.1).isSome = true) ∧
    (controlSample ":busy" rL.2.1).isSome = true ∧
    (controlSample ":busy" rL.2.2).isSome = true ∧
    (controlSample ":pc" rL.2.1).isSome = true ∧
    (controlSample ":age" rL.2.1).isSome = true ∧
    (controlSample ":ell" rL.2.1).isSome = true ∧
    (controlSample ":i" rL.2.1).isSome = true ∧
    (controlSample ":j" rL.2.1).isSome = true ∧
    (controlSample ":k" rL.2.1).isSome = true ∧
    (controlSample ":pos" rL.2.1).isSome = true ∧
    (observedUartTx rL.2.2).isSome = true ∧
    (∀ e ∈ (observeBoardEdge rL.2.1 rL.2.2 edge ghost).1.events,
      match e with | .invalid _ => False | _ => True) := by
  have hCoreStep := core_service_step_refines leanSt sp ghost (true, rx) edge hsh hCore
  let rL := evalObservedRise serviceNetlist serviceRoms leanSt (AssertedReset.serviceInputs true rx)
  let preW := evalCombAll serviceNetlist leanSt (seedAll serviceNetlist leanSt (svcInputs true rx))
  let st1 := stepSeqEdge serviceNetlist serviceRoms leanSt preW false
  let postW := evalCombAll serviceNetlist st1 (seedAll serviceNetlist st1 (svcInputs true rx))
  have hRstHigh : evalObservedRise serviceNetlist serviceRoms leanSt (svcInputs true rx) = (st1, preW, postW) :=
    evalObservedRise_rstHigh_service serviceRoms leanSt hsh rx
      (stepSeqEdge_shape serviceNetlist serviceNetlist_dsp_wf serviceRoms hsh preW)
  have hInpEq := evalObservedRise_serviceInputs_eq_svcInputs serviceNetlist serviceRoms leanSt true rx
  rcases prod3_eq' (hInpEq.trans hRstHigh) with ⟨hst1Eq, hpreEq, hpostEq0⟩
  have hpostEq : rL.2.2 = evalCombAll serviceNetlist rL.1 (seedAll serviceNetlist rL.1 (svcInputs true rx)) := by
    rw [hpostEq0, hst1Eq]
  rcases hCore with ⟨w, hinv⟩
  rcases hCoreStep.1 with ⟨w', hinv'⟩
  have hshL1 : StateShape serviceNetlist rL.1 :=
    evalObservedRise_shape serviceNetlist serviceNetlist_dsp_wf serviceRoms hsh (AssertedReset.serviceInputs true rx)
  rcases ctrl_contact_defs' with ⟨hCtrlSz, hRootSz, hDivSz, hExpSz, hExpIdx, hExpQ,
                                  hfBusy, hfDone, hfResp, hfPc, hfAge, hfEll, hfI, hfJ, hfK, hfPos,
                                  hmPc, hmAge, hmEll, hmI, hmJ, hmK, hmPos⟩
  have hCtrlQ : ∀ (s0 : CircuitState) (hs0 : StateShape serviceNetlist s0) (c0 : CoreCtrlRegs),
      CoreCtrlHwState s0 c0 →
      let W := evalCombAll serviceNetlist s0 (seedAll serviceNetlist s0 (svcInputs true rx))
      controlSample ":busy" W = some (if c0.busy then 1 else 0) ∧
      controlSample ":pc" W = some c0.pc.toNat ∧
      controlSample ":age" W = some c0.age.toNat ∧
      controlSample ":ell" W = some c0.ell.toNat ∧
      controlSample ":i" W = some c0.ii.toNat ∧
      controlSample ":j" W = some c0.jj.toNat ∧
      controlSample ":k" W = some c0.kk.toNat ∧
      controlSample ":pos" W = some c0.pos.toNat := by
    intro s0 hs0 c0 hc0 W
    rcases hc0 with ⟨hb, _, hpc, hage, hpos, _, hell, hii, hjj, hkk⟩
    exact ⟨controlSample_bit W ":busy" 93 c0.busy hfBusy
             ((dffSpec_q_wire coreCtrlDffs coreCtrlDffs_valid 0 hCtrlSz s0 hs0 true rx).trans hb),
           controlSample_word W ":pc" _ c0.pc rfl hfPc (wireBitsEq_of_dffRange' coreCtrlDffs coreCtrlDffs_valid ctrl_pc_dffs _ 2 c0.pc hmPc s0 hs0 true rx hpc),
           controlSample_word W ":age" _ c0.age rfl hfAge (wireBitsEq_of_dffRange' coreCtrlDffs coreCtrlDffs_valid ctrl_age_dffs _ 10 c0.age hmAge s0 hs0 true rx hage),
           controlSample_word W ":ell" _ c0.ell rfl hfEll (wireBitsEq_of_dffRange' coreCtrlDffs coreCtrlDffs_valid ctrl_ell_dffs _ 31 c0.ell hmEll s0 hs0 true rx hell),
           controlSample_word W ":i" _ c0.ii rfl hfI (wireBitsEq_of_dffRange' coreCtrlDffs coreCtrlDffs_valid ctrl_ii_dffs _ 34 c0.ii hmI s0 hs0 true rx hii),
           controlSample_word W ":j" _ c0.jj rfl hfJ (wireBitsEq_of_dffRange' coreCtrlDffs coreCtrlDffs_valid ctrl_jj_dffs _ 43 c0.jj hmJ s0 hs0 true rx hjj),
           controlSample_word W ":k" _ c0.kk rfl hfK (wireBitsEq_of_dffRange' coreCtrlDffs coreCtrlDffs_valid ctrl_kk_dffs _ 51 c0.kk hmK s0 hs0 true rx hkk),
           controlSample_word W ":pos" _ c0.pos rfl hfPos (wireBitsEq_of_dffRange' coreCtrlDffs coreCtrlDffs_valid ctrl_pos_dffs _ 17 c0.pos hmPos s0 hs0 true rx hpos)⟩
  have hPreC := hCtrlQ leanSt hsh w.c hinv.hCtrlHw
  have hPostC := hCtrlQ rL.1 hshL1 w'.c hinv'.hCtrlHw
  have hBusyW : preW.getD 93 .x = Bit4.ofBool w.c.busy :=
    (dffSpec_q_wire coreCtrlDffs coreCtrlDffs_valid 0 hCtrlSz leanSt hsh true rx).trans hinv.hCtrlHw.1
  have hPermStart := service_permit_start_equiv leanSt hsh rx w.sv hinv.hSvcHw w.r.byteValid w.r.byteOut
    hinv.hRxHw.2.2.1 hinv.hRxHw.2.2.2.2.2.2.2 w.c.busy hBusyW
  rcases hPermStart with ⟨_, hPermW, h56, hStartW, _, _, _, _, _, _, _, _⟩
  have hBnd := coreCtrlGood_bvBounds'' hinv.hCtrlGood
  let out0 := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy false 0#9
  let permB := out0.permit
  let startB := out0.start
  have hStartNotBusy : (startB && w.c.busy) = false := by
    cases hb : w.c.busy
    · simp
    · simp [startB, out0, hb]
  have h2532 : preW.getD 2532 .x = Bit4.ofBool w.rt.busy :=
    (dffSpec_q_wire rootDffs rootDffs_valid 0 (by omega) leanSt hsh true rx).trans hinv.hRootHw.1
  have h2533 : preW.getD 2533 .x = Bit4.ofBool w.rt.valid :=
    (dffSpec_q_wire rootDffs rootDffs_valid 1 hRootSz leanSt hsh true rx).trans hinv.hRootHw.2.1
  have h3866 : preW.getD 3866 .x = Bit4.ofBool w.dv.busy :=
    (dffSpec_q_wire divCtrlDffs divCtrlDffs_valid 0 (by omega) leanSt hsh true rx).trans hinv.hDivHw.1
  have h3865 : preW.getD 3865 .x = Bit4.ofBool w.dv.valid :=
    (dffSpec_q_wire divCtrlDffs divCtrlDffs_valid 2 (by omega) leanSt hsh true rx).trans hinv.hDivHw.2.2.2.1
  have h3867 : preW.getD 3867 .x = Bit4.ofBool w.dv.fault :=
    (dffSpec_q_wire divCtrlDffs divCtrlDffs_valid 3 hDivSz leanSt hsh true rx).trans hinv.hDivHw.2.2.2.2.1
  have h2534 : preW.getD 2534 .x = Bit4.ofBool w.e.valid := by
    by_cases hreq : (w.c.toStatus.busy && permB && !w.c.toStatus.fault &&
        (w.c.toStatus.age == 1#7) && isLutPc w.c.toStatus.pc) = true
    · have hage1 : w.c.age = 1#7 := by
        simp only [CoreCtrlRegs.toStatus, Bool.and_eq_true, beq_iff_eq] at hreq
        exact hreq.1.2
      have hvF : w.e.valid = false := by
        rw [hinv.hExpInv.2.1, hage1]; simp
      have h5396 : preW.getD 5396 .x = .zero := by
        have hw := dffSpec_q_wire expDffs expDffs_valid 0 hExpSz leanSt hsh true rx
        have hget : expDffs[0]'hExpSz = expDffs.getD 0 default := by simp [Array.getD, hExpSz]
        rw [hget, hExpQ, hExpIdx] at hw
        rw [hw, hinv.hExpHw.1, hvF]; rfl
      rw [hvF]
      exact wire2534_zero_of_valid_false' leanSt (seedAll serviceNetlist leanSt (svcInputs true rx))
        (seedAll_size serviceNetlist leanSt (svcInputs true rx)) h5396
    · exact (exp_step_equiv leanSt hsh rx permB w.c.toStatus w.e 0#64 false
        hinv.hCtrlHw.toStatus hinv.hExpHw hinv.hExpInv.1 hPermW
        (wireBitsDual_false _ _ _) (ofDual_x _ _) (ofDual_x _ _) (ofDual_x _ _) (ofDual_x _ _)
        (fun h => absurd h hreq)).2.2.1
  let doneB := w.c.busy && permB && !w.c.fault && pcIsFinalAge w.c.pc w.c.age &&
      (w.c.pc == 103#8) && (w.c.ii == 511#9)
  have hDoneW : preW.getD 6 .x = Bit4.ofBool doneB :=
    (core_ctrl_step_equiv serviceRoms leanSt hsh rx permB startB w.sv.length w.sv.cached
      w.rt.busy w.rt.valid w.e.valid w.dv.valid w.dv.busy w.dv.fault w.c hinv.hCtrlHw
      hinv.hSvcHw.2.2.2.1 hinv.hSvcHw.2.2.2.2.1 hPermW h56 hStartW
      h2532 h2533 h2534 h3865 h3866 h3867
      hBnd.1 hBnd.2.1 hBnd.2.2.1 hBnd.2.2.2.1 hBnd.2.2.2.2 hStartNotBusy).2.1
  have hDoneVal : controlSample ":done" rL.2.1 = some (if doneB then 1 else 0) := by
    rw [hpreEq]; exact controlSample_bit _ ":done" 6 doneB hfDone hDoneW
  have hDoneSome : (controlSample ":done" rL.2.1).isSome = true := by
    rw [hDoneVal]; rfl
  have hRespSome : controlSample ":done" rL.2.1 = some 1 → (controlSample ":respond" rL.2.1).isSome = true := by
    intro hd1
    rw [hDoneVal] at hd1
    have hdbT : doneB = true := by cases hdb : doneB <;> simp [hdb] at hd1 ⊢
    have hpermT : permB = true := by
      simp only [doneB, Bool.and_eq_true] at hdbT
      exact hdbT.1.1.1.1.2
    have h6one : preW.getD 6 .x = .one := by rw [hDoneW, hdbT]; rfl
    have h7one : preW.getD 7 .x = .one := by
      rw [hPermW]; change Bit4.ofBool permB = .one; rw [hpermT]; rfl
    have h4one := wire4_one_of_done_permit' leanSt (seedAll serviceNetlist leanSt (svcInputs true rx))
      (seedAll_size serviceNetlist leanSt (svcInputs true rx)) h6one h7one
    rw [hpreEq, controlSample_bit _ ":respond" 4 true hfResp h4one]; rfl
  have hNoInvL : noInvalidEvs (observeBoardEdge rL.2.1 rL.2.2 edge ghost).1.events :=
    tpV2EffectsOk_noInvalid' hCoreStep.2.2 (tpCycle_noInvalid' (true, rx) edge RomBinding.netlistRomFn sp)
  have hObsUart : ∀ (pre post : Array Bit4), (observeBoardEdge pre post edge ghost).1.uartTx = observedUartTx post :=
    fun _ _ => rfl
  have hTxEq : observedUartTx rL.2.2 = some (tpTxPin (tpCycle (true, rx) edge RomBinding.netlistRomFn sp).1.tx) :=
    (hObsUart rL.2.1 rL.2.2).symm.trans hCoreStep.2.1
  exact ⟨hCoreStep.1, hDoneSome, hRespSome,
         by rw [hpreEq, hPreC.1]; rfl,
         by rw [hpostEq, hPostC.1]; rfl,
         by rw [hpreEq, hPreC.2.1]; rfl,
         by rw [hpreEq, hPreC.2.2.1]; rfl,
         by rw [hpreEq, hPreC.2.2.2.1]; rfl,
         by rw [hpreEq, hPreC.2.2.2.2.1]; rfl,
         by rw [hpreEq, hPreC.2.2.2.2.2.1]; rfl,
         by rw [hpreEq, hPreC.2.2.2.2.2.2.1]; rfl,
         by rw [hpreEq, hPreC.2.2.2.2.2.2.2]; rfl,
         by rw [hTxEq]; rfl,
         hNoInvL⟩

end Stories260k.Proof.SvexStepFacts
