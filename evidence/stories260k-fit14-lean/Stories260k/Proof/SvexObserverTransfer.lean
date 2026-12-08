/-
  Pure-Kernel Single-Edge Observer Upward Transfer (`observeSvexBoardEdge = observeBoardEdge`).

  Depends ONLY on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`).
  Transfers all 19 control contacts, `:uart` TX output, all 47 physical observer lanes,
  all 78 physical issue-payload pin groups, and all 4 multiply-polarity contacts from
  `(preW, postW)` to `(svexPre, svexPost)` via `checkSvexObserverCorrespondence = true`.
-/

import Stories260k.SvexSem
import Stories260k.SvexVerify
import Stories260k.Proof.SvexVerifyBase

namespace Stories260k.Proof.SvexObserverTransfer

open Stories260k
open Stories260k.Primitives
open Stories260k.Netlist
open Stories260k.Observer
open Stories260k.Spec
open Stories260k.SvexSem
open Stories260k.SvexVerify
open Stories260k.Generated.Service
open Stories260k.Generated.ObserverContacts
open Stories260k.Generated.SvexContacts
open Stories260k.Proof.Monotonicity
open Stories260k.Proof.SvexVerifyBase

attribute [local irreducible] hwDecodePc hwFittedDestinationMask svexPreContacts svexPostContacts

/-! ## 1. Pure-Kernel Contact Table & Probe Upward Transfer (`checkSvexObserverCorrespondence`) -/

private theorem probeBit_beq_iff (a b : ProbeBit) : (a == b) = true ↔ a = b := by
  induction a generalizing b with
  | const va =>
    cases b with
    | const vb => change (va == vb) = true ↔ ProbeBit.const va = ProbeBit.const vb; simp
    | _ => simp [BEq.beq, instBEqProbeBit.beq]
  | wire wa =>
    cases b with
    | wire wb => change (wa == wb) = true ↔ ProbeBit.wire wa = ProbeBit.wire wb; simp
    | _ => simp [BEq.beq, instBEqProbeBit.beq]
  | and a1 a2 ih1 ih2 =>
    cases b with
    | and b1 b2 =>
      change (instBEqProbeBit.beq a1 b1 && instBEqProbeBit.beq a2 b2) = true ↔
        ProbeBit.and a1 a2 = ProbeBit.and b1 b2
      simp only [Bool.and_eq_true, ProbeBit.and.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨(ih1 b1).mp h1, (ih2 b2).mp h2⟩,
             fun ⟨h1, h2⟩ => ⟨(ih1 b1).mpr h1, (ih2 b2).mpr h2⟩⟩
    | _ => simp [BEq.beq, instBEqProbeBit.beq]

private instance : LawfulBEq ProbeBit where
  eq_of_beq h := (probeBit_beq_iff _ _).mp h
  rfl {a} := (probeBit_beq_iff a a).mpr rfl

private theorem svexProbeBit_beq_iff (a b : SvexProbeBit) : (a == b) = true ↔ a = b := by
  induction a generalizing b with
  | const va =>
    cases b with
    | const vb => change (va == vb) = true ↔ SvexProbeBit.const va = SvexProbeBit.const vb; simp
    | _ => simp [BEq.beq, instBEqSvexProbeBit.beq]
  | contact na =>
    cases b with
    | contact nb => change (na == nb) = true ↔ SvexProbeBit.contact na = SvexProbeBit.contact nb; simp
    | _ => simp [BEq.beq, instBEqSvexProbeBit.beq]
  | and a1 a2 ih1 ih2 =>
    cases b with
    | and b1 b2 =>
      change (instBEqSvexProbeBit.beq a1 b1 && instBEqSvexProbeBit.beq a2 b2) = true ↔
        SvexProbeBit.and a1 a2 = SvexProbeBit.and b1 b2
      simp only [Bool.and_eq_true, SvexProbeBit.and.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨(ih1 b1).mp h1, (ih2 b2).mp h2⟩,
             fun ⟨h1, h2⟩ => ⟨(ih1 b1).mpr h1, (ih2 b2).mpr h2⟩⟩
    | _ => simp [BEq.beq, instBEqSvexProbeBit.beq]

private instance : LawfulBEq SvexProbeBit where
  eq_of_beq h := (svexProbeBit_beq_iff _ _).mp h
  rfl {a} := (svexProbeBit_beq_iff a a).mpr rfl

private theorem lookupAlistAux_mem {α : Type} (arr : Array (String × α)) (k : String) (i : Nat) {v : α}
    (h : lookupAlistAux arr k i = some v) : (k, v) ∈ arr.toList := by
  induction hn : arr.size - i generalizing i with
  | zero =>
    have hge : ¬ i < arr.size := by omega
    unfold lookupAlistAux at h; simp [hge] at h
  | succ _ ih =>
    have hi : i < arr.size := by omega
    unfold lookupAlistAux at h; simp only [hi, ↓reduceDIte] at h
    by_cases hk : (arr[i].1 == k) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      have hEq : arr[i] = (k, v) := Prod.ext (beq_iff_eq.mp hk) h
      rw [← hEq]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hi)
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (i + 1) h (by omega)

private theorem buildUniqueMap_get?_bound (contacts : Array (String × ProbeBit))
    (cmap : Std.HashMap String ProbeBit)
    (hMap : buildUniqueMap contacts = .ok cmap)
    (wires : Array Bit4) (snap : SvexEnv)
    (hBnd : ∀ p ∈ contacts.toList, evalProbeBit wires p.2 ≤ (snap p.1).bit 0)
    (cname : String) (pb : ProbeBit)
    (hget : cmap.get? cname = some pb) :
    evalProbeBit wires pb ≤ (snap cname).bit 0 := by
  rw [buildUniqueMap_ok contacts cmap hMap cname] at hget
  exact hBnd (cname, pb) (lookupAlistAux_mem contacts cname 0 hget)

private theorem resolveSvexProbeBit_le {cmap : Std.HashMap String ProbeBit}
    {wires : Array Bit4} {snap : SvexEnv}
    (hMapBnd : ∀ cname pb, cmap.get? cname = some pb → evalProbeBit wires pb ≤ (snap cname).bit 0)
    (spb : SvexProbeBit) {lpb : ProbeBit}
    (hres : resolveSvexProbeBit cmap spb = some lpb) :
    evalProbeBit wires lpb ≤ evalSvexProbeBit snap spb := by
  induction spb generalizing lpb with
  | const v =>
    simp only [resolveSvexProbeBit, Option.some.injEq] at hres
    subst hres; exact Bit4.le_refl _
  | contact cname =>
    simp only [resolveSvexProbeBit] at hres
    exact hMapBnd cname lpb hres
  | and a b iha ihb =>
    simp only [resolveSvexProbeBit, Bind.bind, Option.bind] at hres
    cases ha : resolveSvexProbeBit cmap a with
    | none => rw [ha] at hres; cases hres
    | some pa =>
      rw [ha] at hres
      cases hb : resolveSvexProbeBit cmap b with
      | none => rw [hb] at hres; cases hres
      | some pb =>
        rw [hb, Option.some.injEq] at hres
        subst hres
        exact Bit4.and_mono (iha ha) (ihb hb)

private theorem checkProbeBitsMatch_size {cmap : Std.HashMap String ProbeBit}
    {sbits : Array SvexProbeBit} {lbits : Array ProbeBit}
    (h : checkProbeBitsMatch cmap sbits lbits = true) :
    sbits.size = lbits.size := by
  unfold checkProbeBitsMatch at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

private theorem checkProbeBitsMatch_word_mono {cmap : Std.HashMap String ProbeBit}
    {wires : Array Bit4} {snap : SvexEnv}
    (hMapBnd : ∀ cname pb, cmap.get? cname = some pb → evalProbeBit wires pb ≤ (snap cname).bit 0)
    {sbits : Array SvexProbeBit} {lbits : Array ProbeBit}
    (hMatch : checkProbeBitsMatch cmap sbits lbits = true)
    {v : Nat} (hWord : evalProbeWord wires lbits = some v) :
    evalSvexProbeWord snap sbits = some v := by
  unfold checkProbeBitsMatch at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨hsz, hall⟩
  unfold evalProbeWord at hWord
  unfold evalSvexProbeWord
  apply bitsToOptionNat_mono _ hWord
  refine ⟨by simp [hsz], fun k hk1 hk2 => ?_⟩
  simp only [Array.getElem_map]
  have hkS : k < sbits.size := by simpa [hsz] using hk1
  have hkL : k < lbits.size := by simpa using hk1
  have hkEq := List.all_eq_true.mp hall k (List.mem_range.mpr hkS)
  simp only [beq_iff_eq] at hkEq
  rw [array_getD_pos sbits k _ hkS, array_getD_pos lbits k _ hkL] at hkEq
  exact resolveSvexProbeBit_le hMapBnd sbits[k] hkEq

private theorem list_find?_snd_match {α β : Type}
    (xs : List (String × α)) (ys : List (String × β))
    (sel : String → α → β → Bool)
    (hlen : xs.length = ys.length)
    (hrel : ∀ i (hx : i < xs.length) (hy : i < ys.length),
      xs[i].1 = ys[i].1 ∧ sel xs[i].1 xs[i].2 ys[i].2 = true)
    (name : String) {b : β}
    (hf : (ys.find? fun p => p.1 == name).map Prod.snd = some b) :
    ∃ a, (xs.find? fun p => p.1 == name).map Prod.snd = some a ∧ sel name a b = true := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp at hf
    | cons _ _ => simp at hlen
  | cons x xrest ih =>
    cases ys with
    | nil => simp at hlen
    | cons y yrest =>
      have h0 := hrel 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      simp only [List.find?_cons] at hf ⊢
      rw [h0.1]
      by_cases hy : (y.1 == name) = true
      · simp only [hy, Option.map_some, Option.some.injEq] at hf ⊢
        subst hf
        have hyn : y.1 = name := beq_iff_eq.mp hy
        refine ⟨x.2, rfl, ?_⟩
        rw [← hyn, ← h0.1]; exact h0.2
      · simp only [hy] at hf ⊢
        exact ih yrest (by simpa using hlen)
          (fun i hx hy' => by simpa using hrel (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy')) hf

private theorem checkAssocTablesMatch_find
    {svexTbl : Array (String × Array SvexProbeBit)}
    {leanTbl : Array (String × Array ProbeBit)}
    {selectOk : String → Array SvexProbeBit → Array ProbeBit → Bool}
    (hMatch : checkAssocTablesMatch svexTbl leanTbl selectOk = true)
    (name : String) {lbits : Array ProbeBit}
    (hFind : findContact leanTbl name = some lbits) :
    ∃ sbits, findSvexContact svexTbl name = some sbits ∧ selectOk name sbits lbits = true := by
  unfold checkAssocTablesMatch at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨hsz, hall⟩
  unfold findContact at hFind
  unfold findSvexContact
  rw [← Array.find?_toList] at hFind ⊢
  refine list_find?_snd_match svexTbl.toList leanTbl.toList selectOk (by simp [hsz]) ?_ name hFind
  intro i hx hy
  have hiL : i < leanTbl.size := by simpa using hy
  have hiS : i < svexTbl.size := hsz ▸ hiL
  have hiOk := List.all_eq_true.mp hall i (List.mem_range.mpr hiL)
  rw [array_getD_pos svexTbl i _ hiS, array_getD_pos leanTbl i _ hiL] at hiOk
  simp only [Bool.and_eq_true, beq_iff_eq] at hiOk
  simpa [Array.getElem_toList] using hiOk

/-! ### Unpacking `checkSvexObserverCorrespondence = true` -/

private def LanePairOk (preCMap postCMap : Std.HashMap String ProbeBit)
    (sl : SvexLaneContact) (ll : LaneContact) : Prop :=
  sl.bank = ll.bank ∧
  sl.offset = ll.offset ∧
  sl.signed = ll.signed ∧
  resolveSvexProbeBit preCMap sl.re = some ll.re ∧
  resolveSvexProbeBit preCMap sl.we = some ll.we ∧
  checkProbeBitsMatch preCMap sl.ra ll.ra = true ∧
  checkProbeBitsMatch preCMap sl.wa ll.wa = true ∧
  checkProbeBitsMatch preCMap sl.wd ll.wd = true ∧
  checkProbeBitsMatch preCMap sl.rd ll.rd = true ∧
  checkProbeBitsMatch postCMap sl.rd ll.rd = true

private structure SvexObsCorrUnpacked where
  preCMap   : Std.HashMap String ProbeBit
  postCMap  : Std.HashMap String ProbeBit
  hPreMap   : buildUniqueMap svexPreContacts = .ok preCMap
  hPostMap  : buildUniqueMap svexPostContacts = .ok postCMap
  hLaneSz   : svexObserverLanes.size = observerLanes.size
  hLanes    : ∀ idx (_hs : idx < svexObserverLanes.size) (hl : idx < observerLanes.size),
    LanePairOk preCMap postCMap (svexObserverLanes[idx]'_hs) (observerLanes[idx]'hl)
  hUartFind : findSvexContact svexControlContacts ":uart" = some #[.contact "uart_tx"]
  hUartPost : postCMap.get? "uart_tx" = some (.wire wire_uart_tx_d)
  hCtrl     : checkAssocTablesMatch svexControlContacts controlContacts (fun cname sbits lbits =>
    if cname == ":uart" then
      checkProbeBitsMatch postCMap sbits lbits
    else if cname == ":busy" || cname == ":divider" || cname == ":root" then
      checkProbeBitsMatch preCMap sbits lbits && checkProbeBitsMatch postCMap sbits lbits
    else
      checkProbeBitsMatch preCMap sbits lbits) = true
  hIssue    : checkAssocTablesMatch svexPhysicalIssuePins physicalIssuePins (fun pname sbits lbits =>
    let cm := if isPostIssuePinName pname then postCMap else preCMap
    checkProbeBitsMatch cm sbits lbits) = true
  hPol      : checkAssocTablesMatch svexMultiplyPolarityContacts multiplyPolarityContacts (fun _ sbits lbits =>
    checkProbeBitsMatch preCMap sbits lbits) = true

private theorem split_and7 {a b c d e f g : Bool}
    (h : (a && b && c && d && e && f && g) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true ∧ g = true := by
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private theorem split_and10 {b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool}
    (h : (b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 && b10) = true) :
    b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧
    b6 = true ∧ b7 = true ∧ b8 = true ∧ b9 = true ∧ b10 = true := by
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private theorem unpack_svexObsCorr_aux
    (rPre rPost : Except String (Std.HashMap String ProbeBit))
    (hPre : buildUniqueMap svexPreContacts = rPre)
    (hPost : buildUniqueMap svexPostContacts = rPost)
    (h : checkSvexObserverCorrespondenceWith rPre rPost = true) :
    Nonempty SvexObsCorrUnpacked := by
  cases rPre with
  | error _ => cases rPost <;> cases h
  | ok preCMap =>
    cases rPost with
    | error _ => cases h
    | ok postCMap =>
      rcases split_and7 h with ⟨hSzB, hLanesB, hUartFB, hUartPB, hCtrl, hIssue, hPol⟩
      have hSz : svexObserverLanes.size = observerLanes.size := beq_iff_eq.mp hSzB
      have hUartF : findSvexContact svexControlContacts ":uart" = some #[.contact "uart_tx"] :=
        beq_iff_eq.mp hUartFB
      have hUartP : postCMap.get? "uart_tx" = some (.wire wire_uart_tx_d) :=
        beq_iff_eq.mp hUartPB
      refine ⟨⟨preCMap, postCMap, hPre, hPost, hSz, ?_, hUartF, hUartP, hCtrl, hIssue, hPol⟩⟩
      intro idx hs hl
      have hi := List.all_eq_true.mp hLanesB idx (List.mem_range.mpr hl)
      rw [array_getD_pos svexObserverLanes idx _ hs, array_getD_pos observerLanes idx _ hl] at hi
      rcases split_and10 hi with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2, beq_iff_eq.mp h3,
             beq_iff_eq.mp h4, beq_iff_eq.mp h5, h6, h7, h8, h9, h10⟩

private theorem unpack_svexObsCorr (h : checkSvexObserverCorrespondence = true) :
    Nonempty SvexObsCorrUnpacked :=
  unpack_svexObsCorr_aux _ _ rfl rfl h

/-! ### Component Upward Transfer Lemmas (`Observer` → `SvexSem`) -/

private theorem controlSample_pre_to_svex (u : SvexObsCorrUnpacked)
    {preW : Array Bit4} {svexPre : SvexEnv}
    (hPreM : ∀ cname pb, u.preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    (name : String) (hNotUart : (name == ":uart") = false)
    {v : Nat} (h : controlSample name preW = some v) :
    svexControlSample name svexPre = some v := by
  unfold controlSample at h
  cases hf : findContact controlContacts name with
  | none => rw [hf] at h; cases h
  | some lbits =>
    rw [hf] at h
    rcases checkAssocTablesMatch_find u.hCtrl name hf with ⟨sbits, hsf, hsel⟩
    unfold svexControlSample; rw [hsf]
    simp only [hNotUart, Bool.false_eq_true, ↓reduceIte] at hsel
    have hPreMatch : checkProbeBitsMatch u.preCMap sbits lbits = true := by
      split at hsel
      · simp only [Bool.and_eq_true] at hsel; exact hsel.1
      · exact hsel
    exact checkProbeBitsMatch_word_mono hPreM hPreMatch h

private theorem controlSample_post_to_svex (u : SvexObsCorrUnpacked)
    {postW : Array Bit4} {svexPost : SvexEnv}
    (hPostM : ∀ cname pb, u.postCMap.get? cname = some pb → evalProbeBit postW pb ≤ (svexPost cname).bit 0)
    (name : String)
    (hIsPost : (name == ":busy" || name == ":divider" || name == ":root") = true)
    {v : Nat} (h : controlSample name postW = some v) :
    svexControlSample name svexPost = some v := by
  unfold controlSample at h
  cases hf : findContact controlContacts name with
  | none => rw [hf] at h; cases h
  | some lbits =>
    rw [hf] at h
    rcases checkAssocTablesMatch_find u.hCtrl name hf with ⟨sbits, hsf, hsel⟩
    unfold svexControlSample; rw [hsf]
    have hNotUart : (name == ":uart") = false := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hIsPost
      rcases hIsPost with (rfl | rfl) | rfl <;> rfl
    simp only [hNotUart, Bool.false_eq_true, ↓reduceIte, hIsPost, Bool.and_eq_true] at hsel
    exact checkProbeBitsMatch_word_mono hPostM hsel.2 h

private theorem observedUartTx_to_svex (u : SvexObsCorrUnpacked)
    {postW : Array Bit4} {svexPost : SvexEnv}
    (hPostM : ∀ cname pb, u.postCMap.get? cname = some pb → evalProbeBit postW pb ≤ (svexPost cname).bit 0)
    {b : Bool} (h : observedUartTx postW = some b) :
    svexObservedUartTx svexPost = some b := by
  unfold observedUartTx at h
  have hle := hPostM "uart_tx" (.wire wire_uart_tx_d) u.hUartPost
  change postW.getD wire_uart_tx_d .x ≤ (svexPost "uart_tx").bit 0 at hle
  unfold svexObservedUartTx svexControlSample
  rw [u.hUartFind]
  dsimp only [evalSvexProbeWord]
  have hMap1 : (#[SvexProbeBit.contact "uart_tx"]).map (evalSvexProbeBit svexPost) =
      #[(svexPost "uart_tx").bit 0] := by
    ext i h1 h2
    · simp
    · have hi0 : i = 0 := by simp at h1; omega
      subst hi0
      simp [evalSvexProbeBit]
  rw [hMap1]
  cases hbit : postW.getD wire_uart_tx_d .x <;> rw [hbit] at h hle
  · cases h
    have h0 : (svexPost "uart_tx").bit 0 = .zero := Bit4.eq_of_zero_le hle
    rw [h0]; decide +kernel
  · cases h
    have h1 : (svexPost "uart_tx").bit 0 = .one := Bit4.eq_of_one_le hle
    rw [h1]; decide +kernel
  · cases h
  · cases h

private theorem issuedConnectedWord_to_svex (u : SvexObsCorrUnpacked)
    {preW postW : Array Bit4} {svexPre svexPost : SvexEnv}
    (hPreM : ∀ cname pb, u.preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    (hPostM : ∀ cname pb, u.postCMap.get? cname = some pb → evalProbeBit postW pb ≤ (svexPost cname).bit 0)
    (name : String) (isPost : Bool) (hPin : isPostIssuePinName name = isPost)
    {v : Nat} (h : issuedConnectedWord name (if isPost then postW else preW) = some v) :
    svexIssuedConnectedWord name (if isPost then svexPost else svexPre) = some v := by
  unfold issuedConnectedWord at h
  cases hf : findContact physicalIssuePins name with
  | none => rw [hf] at h; cases h
  | some lbits =>
    rw [hf] at h
    rcases checkAssocTablesMatch_find u.hIssue name hf with ⟨sbits, hsf, hsel⟩
    unfold svexIssuedConnectedWord; rw [hsf]
    dsimp only at hsel
    rw [hPin] at hsel
    cases isPost with
    | false => exact checkProbeBitsMatch_word_mono hPreM hsel h
    | true  => exact checkProbeBitsMatch_word_mono hPostM hsel h

private theorem issuedPinWord_pre_to_svex (u : SvexObsCorrUnpacked)
    {preW postW : Array Bit4} {svexPre svexPost : SvexEnv}
    (hPreM : ∀ cname pb, u.preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    (hPostM : ∀ cname pb, u.postCMap.get? cname = some pb → evalProbeBit postW pb ≤ (svexPost cname).bit 0)
    (name : String) (hPin : isPostIssuePinName ("formal/" ++ name) = false)
    {v : Nat} (h : issuedPinWord name preW = some v) :
    svexIssuedPinWord name svexPre = some v :=
  issuedConnectedWord_to_svex u hPreM hPostM ("formal/" ++ name) false hPin h

private theorem issuedPinWord_post_to_svex (u : SvexObsCorrUnpacked)
    {preW postW : Array Bit4} {svexPre svexPost : SvexEnv}
    (hPreM : ∀ cname pb, u.preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    (hPostM : ∀ cname pb, u.postCMap.get? cname = some pb → evalProbeBit postW pb ≤ (svexPost cname).bit 0)
    (name : String) (hPin : isPostIssuePinName ("formal/" ++ name) = true)
    {v : Nat} (h : issuedPinWord name postW = some v) :
    svexIssuedPinWord name svexPost = some v :=
  issuedConnectedWord_to_svex u hPreM hPostM ("formal/" ++ name) true hPin h

private theorem combineContact_to_svex (u : SvexObsCorrUnpacked)
    {preW : Array Bit4} {svexPre : SvexEnv}
    (hPreM : ∀ cname pb, u.preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    (name : String) {v : Nat} (h : combineContact name preW = some v) :
    svexCombineContact name svexPre = some v := by
  unfold combineContact at h
  cases hf : findContact multiplyPolarityContacts name with
  | none => rw [hf] at h; cases h
  | some lbits =>
    rw [hf] at h
    rcases checkAssocTablesMatch_find u.hPol name hf with ⟨sbits, hsf, hsel⟩
    unfold svexCombineContact; rw [hsf]
    exact checkProbeBitsMatch_word_mono hPreM hsel h

private theorem checkTerminalAliases_to_svex (u : SvexObsCorrUnpacked)
    {preW postW : Array Bit4} {svexPre svexPost : SvexEnv}
    (hPreM : ∀ cname pb, u.preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    (hPostM : ∀ cname pb, u.postCMap.get? cname = some pb → evalProbeBit postW pb ≤ (svexPost cname).bit 0)
    (fields : List (String × Bool))
    (hFields : fields.all (fun (name, isPost) =>
      isPostIssuePinName name == isPost && isPostIssuePinName ("formal/" ++ name) == isPost) = true)
    (h : checkTerminalAliases fields preW postW = true) :
    svexCheckTerminalAliases fields svexPre svexPost = true := by
  unfold checkTerminalAliases at h
  unfold svexCheckTerminalAliases
  induction fields with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hFields h ⊢
    rcases f with ⟨name, isPost⟩
    rcases hFields with ⟨⟨hP1, hP2⟩, hFsOk⟩
    have h1 := h.1
    dsimp only at h1 ⊢
    cases hc : issuedConnectedWord name (if isPost then postW else preW) with
    | none => rw [hc] at h1; cases h1
    | some w =>
      cases hp : issuedPinWord name (if isPost then postW else preW) with
      | none => rw [hc, hp] at h1; cases h1
      | some fv =>
        rw [hc, hp] at h1
        rw [issuedConnectedWord_to_svex u hPreM hPostM name isPost hP1 hc]
        have hpS : svexIssuedPinWord name (if isPost then svexPost else svexPre) = some fv :=
          issuedConnectedWord_to_svex u hPreM hPostM ("formal/" ++ name) isPost hP2 hp
        rw [hpS]
        exact ⟨h1, ih hFsOk h.2⟩

private theorem slowPinFieldGood_to_svex (u : SvexObsCorrUnpacked)
    {preW postW : Array Bit4} {svexPre svexPost : SvexEnv}
    (hPreM : ∀ cname pb, u.preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    (hPostM : ∀ cname pb, u.postCMap.get? cname = some pb → evalProbeBit postW pb ≤ (svexPost cname).bit 0)
    (base : String) (width expected : Nat)
    (hFields : ([ (base ++ "/D", false), (base ++ "/Q", true),
                  (base ++ "/CE", false), (base ++ "/CLEAR", false) ] : List (String × Bool)).all
      (fun (name, isPost) =>
        isPostIssuePinName name == isPost && isPostIssuePinName ("formal/" ++ name) == isPost) = true)
    (hDF  : isPostIssuePinName ("formal/" ++ (base ++ "/D")) = false)
    (hQF  : isPostIssuePinName ("formal/" ++ (base ++ "/Q")) = true)
    (hCEF : isPostIssuePinName ("formal/" ++ (base ++ "/CE")) = false)
    (hCLF : isPostIssuePinName ("formal/" ++ (base ++ "/CLEAR")) = false)
    (h : slowPinFieldGood base width expected preW postW = true) :
    svexSlowPinFieldGood base width expected svexPre svexPost = true := by
  unfold slowPinFieldGood at h
  unfold svexSlowPinFieldGood
  simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨⟨⟨⟨checkTerminalAliases_to_svex u hPreM hPostM _ hFields h1,
            issuedPinWord_pre_to_svex u hPreM hPostM _ hDF h2⟩,
           issuedPinWord_post_to_svex u hPreM hPostM _ hQF h3⟩,
          issuedPinWord_pre_to_svex u hPreM hPostM _ hCEF h4⟩,
         issuedPinWord_pre_to_svex u hPreM hPostM _ hCLF h5⟩

private theorem combineSelectionGood_to_svex (u : SvexObsCorrUnpacked)
    {preW : Array Bit4} {svexPre : SvexEnv}
    (hPreM : ∀ cname pb, u.preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    (op : Op) (h : combineSelectionGood op preW = true) :
    svexCombineSelectionGood op svexPre = true := by
  unfold combineSelectionGood at h
  unfold svexCombineSelectionGood
  simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨⟨⟨combineContact_to_svex u hPreM _ h1, combineContact_to_svex u hPreM _ h2⟩,
          combineContact_to_svex u hPreM _ h3⟩, combineContact_to_svex u hPreM _ h4⟩

private theorem authenticateIssuePayload_to_svex (u : SvexObsCorrUnpacked)
    {preW postW : Array Bit4} {svexPre svexPost : SvexEnv}
    (hPreM : ∀ cname pb, u.preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    (hPostM : ∀ cname pb, u.postCMap.get? cname = some pb → evalProbeBit postW pb ≤ (svexPost cname).bit 0)
    (cls : IssueClass) (op : Op) (args : List (Option Addr × Int))
    (h : authenticateIssuePayload cls op args preW postW = true) :
    svexAuthenticateIssuePayload cls op args svexPre svexPost = true := by
  unfold authenticateIssuePayload at h
  unfold svexAuthenticateIssuePayload
  dsimp only at h ⊢
  have hab :
      (issuedPinWord "native-arg0" preW == some (logheadNat 64 (args.getD 0 (none, 0)).2) &&
       (opArity op < 2 || issuedPinWord "native-arg1" preW == some (logheadNat 64 (args.getD 1 (none, 0)).2)) &&
       checkTerminalAliases [("native-arg0", false), ("native-arg1", false)] preW postW &&
       issuedPinWord "native-arg0" preW == issuedPinWord "sub-native-arg0" preW &&
       issuedPinWord "native-arg1" preW == issuedPinWord "sub-native-arg1" preW) = true := by
    cases hb : (issuedPinWord "native-arg0" preW == some (logheadNat 64 (args.getD 0 (none, 0)).2) &&
       (opArity op < 2 || issuedPinWord "native-arg1" preW == some (logheadNat 64 (args.getD 1 (none, 0)).2)) &&
       checkTerminalAliases [("native-arg0", false), ("native-arg1", false)] preW postW &&
       issuedPinWord "native-arg0" preW == issuedPinWord "sub-native-arg0" preW &&
       issuedPinWord "native-arg1" preW == issuedPinWord "sub-native-arg1" preW)
    · rw [hb] at h; cases h
    · rfl
  simp only [hab, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  have habS :
      (svexIssuedPinWord "native-arg0" svexPre == some (logheadNat 64 (args.getD 0 (none, 0)).2) &&
       (opArity op < 2 || svexIssuedPinWord "native-arg1" svexPre == some (logheadNat 64 (args.getD 1 (none, 0)).2)) &&
       svexCheckTerminalAliases [("native-arg0", false), ("native-arg1", false)] svexPre svexPost &&
       svexIssuedPinWord "native-arg0" svexPre == svexIssuedPinWord "sub-native-arg0" svexPre &&
       svexIssuedPinWord "native-arg1" svexPre == svexIssuedPinWord "sub-native-arg1" svexPre) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hab ⊢
    rcases hab with ⟨⟨⟨⟨ha0, ha1⟩, hta⟩, hsub0⟩, hsub1⟩
    have ha0' := issuedPinWord_pre_to_svex u hPreM hPostM "native-arg0" (by decide +kernel) ha0
    have hta' := checkTerminalAliases_to_svex u hPreM hPostM _ (by decide +kernel) hta
    have harg1Some : ∃ w1, issuedPinWord "native-arg1" preW = some w1 := by
      unfold checkTerminalAliases at hta
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte] at hta
      have h1 := hta.2
      cases hc : issuedConnectedWord "native-arg1" preW <;> rw [hc] at h1
      · cases h1
      · cases hp : issuedPinWord "native-arg1" preW <;> rw [hp] at h1
        · cases h1
        · exact ⟨_, rfl⟩
    rcases harg1Some with ⟨w1, hw1⟩
    have hw1' := issuedPinWord_pre_to_svex u hPreM hPostM "native-arg1" (by decide +kernel) hw1
    have hsub0' := issuedPinWord_pre_to_svex u hPreM hPostM "sub-native-arg0" (by decide +kernel) (hsub0.symm.trans ha0)
    have hsub1' := issuedPinWord_pre_to_svex u hPreM hPostM "sub-native-arg1" (by decide +kernel) (hsub1.symm.trans hw1)
    refine ⟨⟨⟨⟨ha0', ?_⟩, hta'⟩, by rw [ha0', hsub0']⟩, by rw [hw1', hsub1']⟩
    rcases ha1 with hlt | ha1eq
    · exact Or.inl hlt
    · exact Or.inr (issuedPinWord_pre_to_svex u hPreM hPostM "native-arg1" (by decide +kernel) ha1eq)
  simp only [habS, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases cls with
  | fast =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
    rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨⟨⟨checkTerminalAliases_to_svex u hPreM hPostM _ (by decide +kernel) h1,
              issuedPinWord_pre_to_svex u hPreM hPostM _ (by decide +kernel) h2⟩,
             issuedPinWord_post_to_svex u hPreM hPostM _ (by decide +kernel) h3⟩, ?_⟩
    cases op with
    | embed =>
      rw [h2] at h4; rw [issuedPinWord_pre_to_svex u hPreM hPostM _ (by decide +kernel) h2]; exact h4
    | lut =>
      simp only [beq_iff_eq] at h4 ⊢
      exact issuedPinWord_pre_to_svex u hPreM hPostM _ (by decide +kernel) h4
    | _ => exact h4
  | general =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨combineSelectionGood_to_svex u hPreM _ h1,
                     checkTerminalAliases_to_svex u hPreM hPostM _ (by decide +kernel) h2⟩,
                    issuedPinWord_pre_to_svex u hPreM hPostM _ (by decide +kernel) h3⟩,
                   issuedPinWord_pre_to_svex u hPreM hPostM _ (by decide +kernel) h4⟩,
                  h5.imp id (issuedPinWord_pre_to_svex u hPreM hPostM _ (by decide +kernel))⟩,
                 issuedPinWord_post_to_svex u hPreM hPostM _ (by decide +kernel) h6⟩,
                issuedPinWord_pre_to_svex u hPreM hPostM _ (by decide +kernel) h7⟩,
               issuedPinWord_pre_to_svex u hPreM hPostM _ (by decide +kernel) h8⟩,
              issuedPinWord_pre_to_svex u hPreM hPostM _ (by decide +kernel) h9⟩,
             issuedPinWord_pre_to_svex u hPreM hPostM _ (by decide +kernel) h10⟩, h11⟩
  | trained =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, combineSelectionGood_to_svex u hPreM _ h2⟩,
                     checkTerminalAliases_to_svex u hPreM hPostM _ (by decide +kernel) h3⟩,
                    issuedPinWord_pre_to_svex u hPreM hPostM _ (by decide +kernel) h4⟩,
                   issuedPinWord_pre_to_svex u hPreM hPostM _ (by decide +kernel) h5⟩,
                  issuedPinWord_pre_to_svex u hPreM hPostM _ (by decide +kernel) h6⟩,
                 issuedPinWord_post_to_svex u hPreM hPostM _ (by decide +kernel) h7⟩,
                issuedPinWord_pre_to_svex u hPreM hPostM _ (by decide +kernel) h8⟩,
               issuedPinWord_pre_to_svex u hPreM hPostM _ (by decide +kernel) h9⟩, h10⟩, h11⟩, h12⟩
  | root =>
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨slowPinFieldGood_to_svex u hPreM hPostM _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h.1, h.2⟩
  | divider =>
    simp only [Bool.and_eq_true] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨⟨⟨⟨⟨slowPinFieldGood_to_svex u hPreM hPostM _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h1,
               slowPinFieldGood_to_svex u hPreM hPostM _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h2⟩,
              slowPinFieldGood_to_svex u hPreM hPostM _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h3⟩,
             slowPinFieldGood_to_svex u hPreM hPostM _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h4⟩, h5⟩, h6⟩
  | unobserved _ => cases h

/-! ### 47-Lane Address, Word, Active-Row, & Issue-Class Transfer -/

private theorem laneAddress_to_svex {preCMap postCMap : Std.HashMap String ProbeBit}
    {preW : Array Bit4} {svexPre : SvexEnv}
    (hPreM : ∀ cname pb, preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    {sl : SvexLaneContact} {ll : LaneContact}
    (hPair : LanePairOk preCMap postCMap sl ll) (writep : Bool)
    {a : Addr} (h : laneAddress ll writep preW = some a) :
    svexLaneAddress sl writep svexPre = some a := by
  rcases hPair with ⟨hBank, hOff, _, _, _, hRa, hWa, _, _, _⟩
  unfold laneAddress at h
  unfold svexLaneAddress
  rw [hBank, hOff]
  cases hr : evalProbeWord preW (if writep then ll.wa else ll.ra) with
  | none => rw [hr] at h; simp [probeAddress] at h
  | some n =>
    rw [hr] at h
    have hMatch : checkProbeBitsMatch preCMap (if writep then sl.wa else sl.ra)
        (if writep then ll.wa else ll.ra) = true := by
      cases writep <;> assumption
    rw [checkProbeBitsMatch_word_mono hPreM hMatch hr]
    exact h

private theorem laneWord_pre_to_svex {preCMap postCMap : Std.HashMap String ProbeBit}
    {preW : Array Bit4} {svexPre : SvexEnv}
    (hPreM : ∀ cname pb, preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    {sl : SvexLaneContact} {ll : LaneContact}
    (hPair : LanePairOk preCMap postCMap sl ll) (writep : Bool)
    {v : Int} (h : laneWord ll writep preW = some v) :
    svexLaneWord sl writep svexPre = some v := by
  rcases hPair with ⟨_, _, hSign, _, _, _, _, hWd, hRdPre, _⟩
  unfold laneWord at h
  unfold svexLaneWord
  dsimp only at h ⊢
  have hMatch : checkProbeBitsMatch preCMap (if writep then sl.wd else sl.rd)
      (if writep then ll.wd else ll.rd) = true := by
    cases writep <;> assumption
  have hSz := checkProbeBitsMatch_size hMatch
  cases hr : evalProbeWord preW (if writep then ll.wd else ll.rd) with
  | none => rw [hr] at h; cases h
  | some w =>
    rw [hr] at h
    rw [checkProbeBitsMatch_word_mono hPreM hMatch hr, hSign, hSz]
    exact h

private theorem laneWord_rd_post_to_svex {preCMap postCMap : Std.HashMap String ProbeBit}
    {postW : Array Bit4} {svexPost : SvexEnv}
    (hPostM : ∀ cname pb, postCMap.get? cname = some pb → evalProbeBit postW pb ≤ (svexPost cname).bit 0)
    {sl : SvexLaneContact} {ll : LaneContact}
    (hPair : LanePairOk preCMap postCMap sl ll)
    {v : Int} (h : laneWord ll false postW = some v) :
    svexLaneWord sl false svexPost = some v := by
  rcases hPair with ⟨_, _, hSign, _, _, _, _, _, _, hRdPost⟩
  unfold laneWord at h
  unfold svexLaneWord
  dsimp only at h ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  have hSz := checkProbeBitsMatch_size hRdPost
  cases hr : evalProbeWord postW ll.rd with
  | none => rw [hr] at h; cases h
  | some w =>
    rw [hr] at h
    rw [checkProbeBitsMatch_word_mono hPostM hRdPost hr, hSign, hSz]
    exact h

private theorem svexActivePhysicalRowsAux_nil_of_silent
    {preCMap postCMap : Std.HashMap String ProbeBit}
    {preW : Array Bit4} {svexPre svexPost : SvexEnv}
    (hPreM : ∀ cname pb, preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    (writep : Bool) (idx : Nat)
    (slanes : List SvexLaneContact) (llanes : List LaneContact)
    (hlen : slanes.length = llanes.length)
    (hPairs : ∀ j (hs : j < slanes.length) (hl : j < llanes.length),
      LanePairOk preCMap postCMap slanes[j] llanes[j])
    (hSil : ∀ ll ∈ llanes, evalProbeBit preW ll.re = .zero ∧ evalProbeBit preW ll.we = .zero) :
    svexActivePhysicalRowsAux writep svexPre svexPost idx slanes = [] := by
  induction slanes generalizing llanes idx with
  | nil => rfl
  | cons sl srest ih =>
    cases llanes with
    | nil => simp at hlen
    | cons ll lrest =>
      have h0 := hPairs 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      have hs0 := hSil ll List.mem_cons_self
      unfold svexActivePhysicalRowsAux
      have hTail := ih (idx + 1) lrest (by simpa using hlen)
        (fun j hs hl => by simpa using hPairs (j + 1) (Nat.succ_lt_succ hs) (Nat.succ_lt_succ hl))
        (fun x hx => hSil x (List.mem_cons_of_mem ll hx))
      cases writep with
      | false =>
        have hle := resolveSvexProbeBit_le hPreM sl.re h0.2.2.2.1
        rw [hs0.1] at hle
        simp only [Bool.false_eq_true, ↓reduceIte, Bit4.eq_of_zero_le hle]
        exact hTail
      | true =>
        have hle := resolveSvexProbeBit_le hPreM sl.we h0.2.2.2.2.1
        rw [hs0.2] at hle
        simp only [↓reduceIte, Bit4.eq_of_zero_le hle]
        exact hTail

private theorem bit4_beq_zero_iff' (b : Bit4) : (b == .zero) = true ↔ b = .zero := by
  cases b <;> decide

private theorem svexActivePhysicalRows_nil_of_silent (u : SvexObsCorrUnpacked)
    {preW : Array Bit4} {svexPre svexPost : SvexEnv}
    (hPreM : ∀ cname pb, u.preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    (writep : Bool) (hSilent : all47LanesSilent preW = true) :
    svexActivePhysicalRows writep svexPre svexPost = [] := by
  unfold all47LanesSilent at hSilent
  have hSilList : ∀ ll ∈ observerLanes.toList,
      evalProbeBit preW ll.re = .zero ∧ evalProbeBit preW ll.we = .zero := by
    intro ll hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
    have hiA : i < observerLanes.size := by rw [Array.length_toList] at hi; exact hi
    have h1 := Array.all_eq_true.mp hSilent i hiA
    simp only [Bool.and_eq_true, bit4_beq_zero_iff'] at h1
    rw [Array.getElem_toList]
    exact h1
  exact svexActivePhysicalRowsAux_nil_of_silent hPreM writep 0
    svexObserverLanes.toList observerLanes.toList
    (by rw [Array.length_toList, Array.length_toList]; exact u.hLaneSz)
    (fun j hs hl => by
      have hs' : j < svexObserverLanes.size := by rw [Array.length_toList] at hs; exact hs
      have hl' : j < observerLanes.size := by rw [Array.length_toList] at hl; exact hl
      rw [Array.getElem_toList, Array.getElem_toList]
      exact u.hLanes j hs' hl')
    hSilList

private theorem svexActivePhysicalRowsAux_eq
    {preCMap postCMap : Std.HashMap String ProbeBit}
    {preW postW : Array Bit4} {svexPre svexPost : SvexEnv}
    (hPreM : ∀ cname pb, preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    (hPostM : ∀ cname pb, postCMap.get? cname = some pb → evalProbeBit postW pb ≤ (svexPost cname).bit 0)
    (writep : Bool) (idx : Nat)
    (slanes : List SvexLaneContact) (llanes : List LaneContact)
    (hlen : slanes.length = llanes.length)
    (hPairs : ∀ j (hs : j < slanes.length) (hl : j < llanes.length),
      LanePairOk preCMap postCMap slanes[j] llanes[j])
    (hValid : ∀ r ∈ activePhysicalRowsAux writep preW postW idx llanes,
      r.unobsEn = false ∧ r.addr.isSome = true ∧ r.val.isSome = true) :
    svexActivePhysicalRowsAux writep svexPre svexPost idx slanes =
      activePhysicalRowsAux writep preW postW idx llanes := by
  induction slanes generalizing llanes idx with
  | nil =>
    cases llanes with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons sl srest ih =>
    cases llanes with
    | nil => simp at hlen
    | cons ll lrest =>
      have h0 := hPairs 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      unfold activePhysicalRowsAux at hValid ⊢
      unfold svexActivePhysicalRowsAux
      have hEnLe : evalProbeBit preW (if writep then ll.we else ll.re) ≤
          evalSvexProbeBit svexPre (if writep then sl.we else sl.re) := by
        cases writep with
        | false => exact resolveSvexProbeBit_le hPreM sl.re h0.2.2.2.1
        | true  => exact resolveSvexProbeBit_le hPreM sl.we h0.2.2.2.2.1
      cases hEn : evalProbeBit preW (if writep then ll.we else ll.re) <;> rw [hEn] at hValid hEnLe
      · rw [Bit4.eq_of_zero_le hEnLe]
        exact ih (idx + 1) lrest (by simpa using hlen)
          (fun j hs hl => by simpa using hPairs (j + 1) (Nat.succ_lt_succ hs) (Nat.succ_lt_succ hl))
          hValid
      · rw [Bit4.eq_of_one_le hEnLe]
        have hHead := hValid _ List.mem_cons_self
        have hTail := fun r hr => hValid r (List.mem_cons_of_mem _ hr)
        rw [ih (idx + 1) lrest (by simpa using hlen)
          (fun j hs hl => by simpa using hPairs (j + 1) (Nat.succ_lt_succ hs) (Nat.succ_lt_succ hl))
          hTail]
        rcases Option.isSome_iff_exists.mp hHead.2.1 with ⟨a, ha⟩
        rcases Option.isSome_iff_exists.mp hHead.2.2 with ⟨v, hv⟩
        dsimp only at ha hv
        have haS := laneAddress_to_svex hPreM h0 writep ha
        have hvS : svexLaneWord sl writep (if writep then svexPre else svexPost) = some v := by
          cases writep with
          | false => exact laneWord_rd_post_to_svex hPostM h0 hv
          | true  => exact laneWord_pre_to_svex hPreM h0 true hv
        rw [h0.1, ha, hv, haS, hvS]
      · exact False.elim (by have := (hValid _ List.mem_cons_self).1; cases this)
      · exact False.elim (by have := (hValid _ List.mem_cons_self).1; cases this)

private theorem svexActivePhysicalRows_eq (u : SvexObsCorrUnpacked)
    {preW postW : Array Bit4} {svexPre svexPost : SvexEnv}
    (hPreM : ∀ cname pb, u.preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    (hPostM : ∀ cname pb, u.postCMap.get? cname = some pb → evalProbeBit postW pb ≤ (svexPost cname).bit 0)
    (writep : Bool)
    (hValid : ∀ r ∈ activePhysicalRows writep preW postW,
      r.unobsEn = false ∧ r.addr.isSome = true ∧ r.val.isSome = true) :
    svexActivePhysicalRows writep svexPre svexPost =
      activePhysicalRows writep preW postW :=
  svexActivePhysicalRowsAux_eq hPreM hPostM writep 0
    svexObserverLanes.toList observerLanes.toList
    (by rw [Array.length_toList, Array.length_toList]; exact u.hLaneSz)
    (fun j hs hl => by
      have hs' : j < svexObserverLanes.size := by rw [Array.length_toList] at hs; exact hs
      have hl' : j < observerLanes.size := by rw [Array.length_toList] at hl; exact hl
      rw [Array.getElem_toList, Array.getElem_toList]
      exact u.hLanes j hs' hl')
    hValid

private theorem svexObservedIssueClasses_eq (u : SvexObsCorrUnpacked)
    {preW postW : Array Bit4} {svexPre svexPost : SvexEnv}
    (hPreM : ∀ cname pb, u.preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    (hPostM : ∀ cname pb, u.postCMap.get? cname = some pb → evalProbeBit postW pb ≤ (svexPost cname).bit 0)
    (hNoUnobs : ∀ c ∈ observedIssueClasses preW postW,
      match c with | .unobserved _ => False | _ => True) :
    svexObservedIssueClasses svexPre svexPost = observedIssueClasses preW postW := by
  have hSamp : ∀ (cls : IssueClass) (name : String) (hNU : (name == ":uart") = false),
      (∀ c ∈ sampledStrobe cls name preW, match c with | .unobserved _ => False | _ => True) →
      svexSampledStrobe cls name svexPre = sampledStrobe cls name preW := by
    intro cls name hNU h
    unfold sampledStrobe at h ⊢
    unfold svexSampledStrobe
    cases hc : controlSample name preW with
    | none => rw [hc] at h; exact False.elim (h _ List.mem_cons_self)
    | some v => rw [controlSample_pre_to_svex u hPreM name hNU hc]; cases v with | zero => rfl | succ w => cases w <;> rfl
  have hSlow : ∀ (cls : IssueClass) (name : String)
      (hNU : (name == ":uart") = false)
      (hIP : (name == ":busy" || name == ":divider" || name == ":root") = true),
      (∀ c ∈ slowLaunchStrobe cls name preW postW, match c with | .unobserved _ => False | _ => True) →
      svexSlowLaunchStrobe cls name svexPre svexPost = slowLaunchStrobe cls name preW postW := by
    intro cls name hNU hIP h
    unfold slowLaunchStrobe at h ⊢
    unfold svexSlowLaunchStrobe
    cases h1 : controlSample name preW <;> cases h2 : controlSample name postW <;> rw [h1, h2] at h
    · exact False.elim (h _ List.mem_cons_self)
    · rename_i v2
      cases v2 with
      | zero =>
        rw [controlSample_post_to_svex u hPostM name hIP h2]
        cases svexControlSample name svexPre with
        | none => rfl
        | some w => cases w <;> rfl
      | succ k2 =>
        cases k2 <;> exact False.elim (h _ List.mem_cons_self)
    · rename_i v1
      cases v1 with
      | zero => exact False.elim (h _ List.mem_cons_self)
      | succ k1 =>
        cases k1 with
        | zero =>
          rw [controlSample_pre_to_svex u hPreM name hNU h1]
          simp only [Nat.zero_add]
          cases svexControlSample name svexPost with
          | none => rfl
          | some w =>
            cases w with
            | zero => rfl
            | succ _ => simp
        | succ _ => exact False.elim (h _ List.mem_cons_self)
    · rename_i v1 v2
      rw [controlSample_pre_to_svex u hPreM name hNU h1,
          controlSample_post_to_svex u hPostM name hIP h2]
      cases v1 with
      | zero => cases v2 with | zero => rfl | succ w2 => cases w2 <;> rfl
      | succ w1 => cases w1 <;> cases v2 <;> rfl
  unfold observedIssueClasses at hNoUnobs ⊢
  unfold svexObservedIssueClasses
  rw [hSamp .fast ":fast" rfl (fun c hc => hNoUnobs c (by simp [hc])),
      hSamp .general ":general" rfl (fun c hc => hNoUnobs c (by simp [hc])),
      hSamp .trained ":trained" rfl (fun c hc => hNoUnobs c (by simp [hc])),
      hSlow .divider ":divider" rfl rfl (fun c hc => hNoUnobs c (by simp [hc])),
      hSlow .root ":root" rfl rfl (fun c hc => hNoUnobs c (by simp [hc]))]

private theorem option_mapM_to_svex {α β : Type} (f1 f2 : α → Option β)
    (hf : ∀ a b, f1 a = some b → f2 a = some b) :
    ∀ (l : List α) {bs : List β}, l.mapM f1 = some bs → l.mapM f2 = some bs := by
  intro l
  induction l with
  | nil => intro bs h; exact h
  | cons a rest ih =>
    intro bs h
    simp only [List.mapM_cons, Bind.bind, Option.bind] at h ⊢
    cases h1 : f1 a with
    | none => rw [h1] at h; cases h
    | some b =>
      rw [h1] at h
      rw [hf a b h1]
      cases h2 : rest.mapM f1 with
      | none => rw [h2] at h; cases h
      | some bs' =>
        rw [h2] at h
        rw [ih h2]
        exact h

private theorem observedIssueArgs_to_svex (u : SvexObsCorrUnpacked)
    {preW : Array Bit4} {svexPre : SvexEnv}
    (hPreM : ∀ cname pb, u.preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    (roles : List ObserverRole) (fetched : List FetchedEntry) (iOpt : Option Nat)
    {args : List (Option Addr × Int)}
    (h : observedIssueArgs roles fetched iOpt preW = some args) :
    svexObservedIssueArgs roles fetched iOpt svexPre = some args := by
  unfold observedIssueArgs at h
  unfold svexObservedIssueArgs
  refine option_mapM_to_svex _ _ (fun role x h1 => ?_) roles h
  cases role with
  | imm _ => exact h1
  | idxI => exact h1
  | bank b =>
    dsimp only at h1 ⊢
    cases hf : fetched.find? (fun f => f.bank == b) with
    | none => rw [hf] at h1; cases h1
    | some f =>
      rw [hf] at h1
      dsimp only at h1 ⊢
      cases ha : f.addr with
      | none => rw [ha] at h1; cases h1
      | some addr =>
        rw [ha] at h1
        by_cases hlt : f.laneIdx < observerLanes.size
        · have hltS : f.laneIdx < svexObserverLanes.size := u.hLaneSz ▸ hlt
          rw [Array.getElem?_eq_getElem hlt] at h1
          rw [Array.getElem?_eq_getElem hltS]
          dsimp only at h1 ⊢
          rcases Option.map_eq_some_iff.mp h1 with ⟨v, hv, rfl⟩
          rw [laneWord_pre_to_svex hPreM (u.hLanes f.laneIdx hltS hlt) false hv]
          rfl
        · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h1
          cases h1

private theorem hwRecoverDestOfMask_to_svex (u : SvexObsCorrUnpacked)
    {preW : Array Bit4} {svexPre : SvexEnv}
    (hPreM : ∀ cname pb, u.preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    (mask : Nat) {dst : Addr}
    (h : hwRecoverDestOfMask mask preW = some dst) :
    svexRecoverDestOfMask mask svexPre = some dst := by
  unfold hwRecoverDestOfMask at h
  unfold svexRecoverDestOfMask
  cases hsel : selectedDestLanes mask with
  | nil => rw [hsel] at h; cases h
  | cons laneIdx rest =>
    rw [hsel] at h
    cases rest with
    | cons _ _ => cases h
    | nil =>
      dsimp only at h ⊢
      by_cases hlt : laneIdx < observerLanes.size
      · have hltS : laneIdx < svexObserverLanes.size := u.hLaneSz ▸ hlt
        rw [Array.getElem?_eq_getElem hlt] at h
        rw [Array.getElem?_eq_getElem hltS]
        exact laneAddress_to_svex hPreM (u.hLanes laneIdx hltS hlt) true h
      · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h
        cases h

private theorem hwRecoverPhysicalDestination_to_svex (u : SvexObsCorrUnpacked)
    {preW : Array Bit4} {svexPre : SvexEnv}
    (hPreM : ∀ cname pb, u.preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    (pc ell i j k pos : Nat) (op : Op) {dst : Addr}
    (h : hwRecoverPhysicalDestination pc ell i j k pos op preW = some dst) :
    svexRecoverPhysicalDestination pc ell i j k pos op svexPre = some dst :=
  hwRecoverDestOfMask_to_svex u hPreM _ h

/-! ### Helper Predicates on `Event` Lists -/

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

private theorem laneRowsToEvents_valid {isWrite : Bool} {owner : Option Nat} {rows : List ActiveRow}
    (h : noInvalidEvs (laneRowsToEvents isWrite owner rows)) :
    ∀ r ∈ rows, r.unobsEn = false ∧ r.addr.isSome = true ∧ r.val.isSome = true := by
  intro r hr
  have hev := h _ (List.mem_map_of_mem hr)
  cases hu : r.unobsEn
  · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hev
    cases owner with
    | none => exact False.elim hev
    | some _ =>
      cases ha : r.addr with
      | none => rw [ha] at hev; exact False.elim hev
      | some _ =>
        cases hv : r.val with
        | none => rw [ha, hv] at hev; exact False.elim hev
        | some _ => exact ⟨rfl, rfl, rfl⟩
  · simp [hu] at hev

private theorem romKind_beq_iff' (x1 x2 : RomKind) : (x1 == x2) = true ↔ x1 = x2 := by
  cases x1 <;> cases x2 <;> decide

private theorem bank_beq_iff' (x1 x2 : Bank) : (x1 == x2) = true ↔ x1 = x2 := by
  cases x1 <;> cases x2 <;> decide

private theorem addr_beq_iff' (x1 x2 : Addr) : (x1 == x2) = true ↔ x1 = x2 := by
  cases x1 <;> cases x2 <;>
    simp [BEq.beq, instBEqAddr.beq,
          show ∀ u w : RomKind, (instBEqRomKind.beq u w = true) ↔ u = w from romKind_beq_iff',
          show ∀ u w : Bank, (instBEqBank.beq u w = true) ↔ u = w from bank_beq_iff']

private theorem optionAddr_beq_iff' (x1 x2 : Option Addr) : (instBEqOption.beq x1 x2 = true) ↔ x1 = x2 := by
  cases x1 with
  | none => cases x2 <;> simp [instBEqOption.beq]
  | some u =>
    cases x2 with
    | none => simp [instBEqOption.beq]
    | some w =>
      change (u == w) = true ↔ some u = some w
      rw [addr_beq_iff', Option.some.injEq]

private theorem optionInt_beq_iff' (x1 x2 : Option Int) : (instBEqOption.beq x1 x2 = true) ↔ x1 = x2 := by
  cases x1 <;> cases x2 <;> simp [instBEqOption.beq, BEq.beq]

private theorem activeRow_beq_iff' (x1 x2 : ActiveRow) : (x1 == x2) = true ↔ x1 = x2 := by
  cases x1; cases x2
  simp [BEq.beq, instBEqActiveRow.beq, optionAddr_beq_iff', optionInt_beq_iff']

private theorem removeFirst_mem_iff' (row r : ActiveRow) (l : List ActiveRow) (hl : row ∈ l) :
    (r = row ∨ r ∈ removeFirst row l) ↔ r ∈ l := by
  induction l with
  | nil => cases hl
  | cons x xs ihx =>
    unfold removeFirst
    by_cases hrx : row = x
    · subst hrx
      have heq : (row == row) = true := (activeRow_beq_iff' row row).mpr rfl
      simp [heq]
    · have hne : (row == x) = false := by
        cases hb : (row == x)
        · rfl
        · exact absurd ((activeRow_beq_iff' row x).mp hb) hrx
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      have hxs : row ∈ xs := by
        rcases List.mem_cons.mp hl with h1 | h2
        · exact absurd h1 hrx
        · exact h2
      have hih := ihx hxs
      constructor
      · rintro (rfl | hrx' | hrm)
        · exact Or.inr hxs
        · exact Or.inl hrx'
        · exact Or.inr (hih.mp (Or.inr hrm))
      · rintro (rfl | hrm)
        · exact Or.inr (Or.inl rfl)
        · rcases hih.mpr hrm with rfl | hrm'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hrm')

private theorem orderPhysicalReads_mem_iff' (roles : List ObserverRole) (active : List ActiveRow) (r : ActiveRow) :
    r ∈ orderPhysicalReads roles active ↔ r ∈ active := by
  induction roles generalizing active with
  | nil => rfl
  | cons role rs ih =>
    unfold orderPhysicalReads
    dsimp only
    cases hf : active.find? (fun row => row.bank == observerRoleBank role) with
    | none => exact ih active
    | some row =>
      have hrm : row ∈ active := List.mem_of_find?_eq_some hf
      simp only [List.mem_cons, ih (removeFirst row active)]
      exact removeFirst_mem_iff' row r active hrm

private theorem list_flatMap_congr' {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem opt6_bind_to_svex_exact
    (f1 f2 : Nat → Nat → Nat → Nat → Nat → Nat → Op → Option Addr)
    (hf : ∀ pc ell i j k pos op {dst}, f1 pc ell i j k pos op = some dst → f2 pc ell i j k pos op = some dst)
    (pcOpt ellOpt iOpt jOpt kOpt posOpt : Option Nat) (dec : Option (Op × List ObserverRole)) {dst : Addr}
    (h : (do let pc ← pcOpt; let ell ← ellOpt; let i ← iOpt; let j ← jOpt; let k ← kOpt; let pos ← posOpt
             let __x ← dec
             issueClassesToEvents.match_1 (fun _ => Option Addr) __x (fun op _ => f1 pc ell i j k pos op)) = some dst) :
    (do let pc ← pcOpt; let ell ← ellOpt; let i ← iOpt; let j ← jOpt; let k ← kOpt; let pos ← posOpt
        let __x ← dec
        svexIssueClassesToEvents.match_1 (fun _ => Option Addr) __x (fun op _ => f2 pc ell i j k pos op)) = some dst := by
  cases pcOpt with | none => cases h | some pc =>
  cases ellOpt with | none => cases h | some ell =>
  cases iOpt with | none => cases h | some i =>
  cases jOpt with | none => cases h | some j =>
  cases kOpt with | none => cases h | some k =>
  cases posOpt with | none => cases h | some pos =>
  cases dec with | none => cases h | some pr =>
  rcases pr with ⟨op, _⟩
  dsimp only [Bind.bind, Monad.toBind, Option.bind] at h ⊢
  exact hf pc ell i j k pos op h

private theorem svexIssueClassesToEvents_inner_eq
    (argsL argsS : List ObserverRole → Option (List (Option Addr × Int)))
    (authL authS : IssueClass → Op → List (Option Addr × Int) → Bool)
    (hArgs : ∀ roles a, argsL roles = some a → argsS roles = some a)
    (hAuth : ∀ cls op a, authL cls op a = true → authS cls op a = true)
    (classes : List IssueClass) (owner : Option Nat)
    (decOpt : Option (Op × List ObserverRole))
    (dstL dstS : Option Addr)
    (hDst : ∀ dst, dstL = some dst → dstS = some dst)
    (hNoInv : noInvalidEvs (if classes.isEmpty = true then [] else List.flatMap (fun cls =>
      issueClassesToEvents.match_5 (fun _ _ _ => List Event) owner decOpt dstL
        (fun o op roles dst =>
          if (!classRecognizesOp cls op) = true then [Event.invalid "unexpected-engine"]
          else
            issueClassesToEvents.match_3 (fun _ => List Event)
              (argsL roles)
              (fun _ => [Event.invalid "missing-physical-fetch"])
              (fun args =>
                if authL cls op args = true then [Event.issue o op args dst]
                else [Event.invalid "physical-issue-payload-mismatch"]))
        (fun _ _ _ => [Event.invalid "unobserved-issue"])) classes)) :
    (∀ x ∈ classes, match x with | .unobserved _ => False | _ => True) ∧
    (if classes.isEmpty = true then [] else List.flatMap (fun cls =>
      svexIssueClassesToEvents.match_5 (fun _ _ _ => List Event) owner decOpt dstS
        (fun o op roles dst =>
          if (!classRecognizesOp cls op) = true then [Event.invalid "unexpected-engine"]
          else
            svexIssueClassesToEvents.match_3 (fun _ => List Event)
              (argsS roles)
              (fun _ => [Event.invalid "missing-physical-fetch"])
              (fun args =>
                if authS cls op args = true then [Event.issue o op args dst]
                else [Event.invalid "physical-issue-payload-mismatch"]))
        (fun _ _ _ => [Event.invalid "unobserved-issue"])) classes) =
    (if classes.isEmpty = true then [] else List.flatMap (fun cls =>
      issueClassesToEvents.match_5 (fun _ _ _ => List Event) owner decOpt dstL
        (fun o op roles dst =>
          if (!classRecognizesOp cls op) = true then [Event.invalid "unexpected-engine"]
          else
            issueClassesToEvents.match_3 (fun _ => List Event)
              (argsL roles)
              (fun _ => [Event.invalid "missing-physical-fetch"])
              (fun args =>
                if authL cls op args = true then [Event.issue o op args dst]
                else [Event.invalid "physical-issue-payload-mismatch"]))
        (fun _ _ _ => [Event.invalid "unobserved-issue"])) classes) := by
  cases classes with
  | nil => exact ⟨fun _ hc => (nomatch hc), rfl⟩
  | cons c cs =>
    dsimp only [List.isEmpty] at hNoInv ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hNoInv ⊢
    cases owner with
    | none =>
      have hfirst := fun e he => hNoInv e (List.mem_flatMap.mpr ⟨c, List.mem_cons_self, he⟩)
      exact False.elim (hfirst _ List.mem_cons_self)
    | some o =>
      cases decOpt with
      | none =>
        have hfirst := fun e he => hNoInv e (List.mem_flatMap.mpr ⟨c, List.mem_cons_self, he⟩)
        exact False.elim (hfirst _ List.mem_cons_self)
      | some pr =>
        rcases pr with ⟨op, roles⟩
        cases dstL with
        | none =>
          have hfirst := fun e he => hNoInv e (List.mem_flatMap.mpr ⟨c, List.mem_cons_self, he⟩)
          exact False.elim (hfirst _ List.mem_cons_self)
        | some dst =>
          rw [hDst dst rfl]
          refine ⟨?_, ?_⟩
          · intro x hx
            have hxi := fun e he => hNoInv e (List.mem_flatMap.mpr ⟨x, hx, he⟩)
            dsimp only at hxi
            cases hrec : classRecognizesOp x op
            · simp only [hrec, Bool.not_false, ↓reduceIte] at hxi
              exact False.elim (hxi _ List.mem_cons_self)
            · cases x with
              | unobserved _ => cases hrec
              | _ => trivial
          · apply list_flatMap_congr'
            intro x hx
            have hxi := fun e he => hNoInv e (List.mem_flatMap.mpr ⟨x, hx, he⟩)
            dsimp only at hxi ⊢
            cases hrec : classRecognizesOp x op
            · simp only [hrec, Bool.not_false, ↓reduceIte] at hxi
              exact False.elim (hxi _ List.mem_cons_self)
            · simp only [hrec, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hxi ⊢
              cases hargs : argsL roles with
              | none => rw [hargs] at hxi; exact False.elim (hxi _ List.mem_cons_self)
              | some args =>
                rw [hargs] at hxi
                rw [hArgs roles args hargs]
                dsimp only at hxi ⊢
                cases hauth : authL x op args
                · simp only [hauth, Bool.false_eq_true, ↓reduceIte] at hxi
                  exact False.elim (hxi _ List.mem_cons_self)
                · rw [hAuth x op args hauth]

private theorem svexIssueClassesToEvents_eq (u : SvexObsCorrUnpacked)
    {preW postW : Array Bit4} {svexPre svexPost : SvexEnv}
    (hPreM : ∀ cname pb, u.preCMap.get? cname = some pb → evalProbeBit preW pb ≤ (svexPre cname).bit 0)
    (hPostM : ∀ cname pb, u.postCMap.get? cname = some pb → evalProbeBit postW pb ≤ (svexPost cname).bit 0)
    (classes : List IssueClass) (owner : Option Nat)
    (pcOpt ellOpt iOpt jOpt kOpt posOpt : Option Nat) (fetched : List FetchedEntry)
    (hNoInv : noInvalidEvs (issueClassesToEvents classes owner pcOpt ellOpt iOpt jOpt kOpt posOpt fetched preW postW)) :
    (∀ c ∈ classes, match c with | .unobserved _ => False | _ => True) ∧
    svexIssueClassesToEvents classes owner pcOpt ellOpt iOpt jOpt kOpt posOpt fetched svexPre svexPost =
      issueClassesToEvents classes owner pcOpt ellOpt iOpt jOpt kOpt posOpt fetched preW postW :=
  svexIssueClassesToEvents_inner_eq
    (fun roles => observedIssueArgs roles fetched iOpt preW)
    (fun roles => svexObservedIssueArgs roles fetched iOpt svexPre)
    (fun cls op args => authenticateIssuePayload cls op args preW postW)
    (fun cls op args => svexAuthenticateIssuePayload cls op args svexPre svexPost)
    (fun roles _ h1 => observedIssueArgs_to_svex u hPreM roles fetched iOpt h1)
    (fun cls op args h1 => authenticateIssuePayload_to_svex u hPreM hPostM cls op args h1)
    classes owner
    (pcOpt.bind hwDecodePc)
    (do let pc ← pcOpt; let ell ← ellOpt; let i ← iOpt; let j ← jOpt; let k ← kOpt; let pos ← posOpt
        let __x ← pcOpt.bind hwDecodePc
        issueClassesToEvents.match_1 (fun _ => Option Addr) __x (fun op _ =>
          hwRecoverPhysicalDestination pc ell i j k pos op preW))
    (do let pc ← pcOpt; let ell ← ellOpt; let i ← iOpt; let j ← jOpt; let k ← kOpt; let pos ← posOpt
        let __x ← pcOpt.bind hwDecodePc
        svexIssueClassesToEvents.match_1 (fun _ => Option Addr) __x (fun op _ =>
          svexRecoverPhysicalDestination pc ell i j k pos op svexPre))
    (fun _ h => opt6_bind_to_svex_exact
      (fun pc ell i j k pos op => hwRecoverPhysicalDestination pc ell i j k pos op preW)
      (fun pc ell i j k pos op => svexRecoverPhysicalDestination pc ell i j k pos op svexPre)
      (fun pc ell i j k pos op {_} h1 => hwRecoverPhysicalDestination_to_svex u hPreM pc ell i j k pos op h1)
      pcOpt ellOpt iOpt jOpt kOpt posOpt (pcOpt.bind hwDecodePc) h)
    hNoInv

private theorem roles_match_eq (d : Option (Op × List ObserverRole)) :
    observeSvexBoardEdge.match_1 (fun _ => List ObserverRole) d (fun _ rs => rs) (fun _ => []) =
    observeBoardEdge.match_1 (fun _ => List ObserverRole) d (fun _ rs => rs) (fun _ => []) := by
  cases d with
  | none => rfl
  | some p => cases p; rfl

private theorem append8_congr' {α : Type} {a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 g1 g2 h1 h2 : List α}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2)
    (he : e1 = e2) (hf : f1 = f2) (hg : g1 = g2) (hh : h1 = h2) :
    a1 ++ b1 ++ c1 ++ d1 ++ e1 ++ f1 ++ g1 ++ h1 =
    a2 ++ b2 ++ c2 ++ d2 ++ e2 ++ f2 ++ g2 ++ h2 := by
  subst ha hb hc hd he hf hg hh; rfl

/-! ## 2. Pure-Kernel Single-Edge Observer Equality (`observeSvexBoardEdge = observeBoardEdge`) -/

/-- **Pure-Kernel Asserted-Reset Observer Transfer (`observeSvexBoardEdge_reset_of_bounds`)**:
    Depends ONLY on `[propext, Classical.choice, Quot.sound]`. -/
theorem observeSvexBoardEdge_reset_of_bounds
    (hObsCorr : checkSvexObserverCorrespondence = true)
    (preW postW : Array Bit4) (svexPre svexPost : SvexEnv)
    (hPreBnd  : ∀ p ∈ svexPreContacts.toList, evalProbeBit preW p.2 ≤ (svexPre p.1).bit 0)
    (hPostBnd : ∀ p ∈ svexPostContacts.toList, evalProbeBit postW p.2 ≤ (svexPost p.1).bit 0)
    (edge : Nat) (ghost : ObserverGhost)
    (hRst : controlSample ":rst" preW = some 0)
    (hPermit : controlSample ":permit" preW = some 1)
    (hDone : controlSample ":done" preW = some 0)
    (hTx : observedUartTx postW = some true)
    (hSilent : all47LanesSilent preW = true)
    (hNoIssues : observedIssueClasses preW postW = [])
    (hStrobes : checkTerminalAliases physicalStrobeFields preW postW = true) :
    observeSvexBoardEdge svexPre svexPost edge ghost =
      ({ uartTx := some true, events := [.reset] }, ObserverGhost.empty) := by
  rcases unpack_svexObsCorr hObsCorr with ⟨u⟩
  have hPreM := buildUniqueMap_get?_bound svexPreContacts u.preCMap u.hPreMap preW svexPre hPreBnd
  have hPostM := buildUniqueMap_get?_bound svexPostContacts u.postCMap u.hPostMap postW svexPost hPostBnd
  exact observeSvexBoardEdge_reset_record svexPre svexPost edge ghost
    (controlSample_pre_to_svex u hPreM ":rst" rfl hRst)
    (controlSample_pre_to_svex u hPreM ":permit" rfl hPermit)
    (controlSample_pre_to_svex u hPreM ":done" rfl hDone)
    (observedUartTx_to_svex u hPostM hTx)
    (svexActivePhysicalRows_nil_of_silent u hPreM false hSilent)
    (svexActivePhysicalRows_nil_of_silent u hPreM true hSilent)
    ((svexObservedIssueClasses_eq u hPreM hPostM (by rw [hNoIssues]; intro _ h; cases h)).trans hNoIssues)
    (checkTerminalAliases_to_svex u hPreM hPostM physicalStrobeFields (by decide +kernel) hStrobes)

/-- **Pure-Kernel Active-Edge Observer Equality (`observeSvexBoardEdge_eq_observeBoardEdge`)**:
    Depends ONLY on `[propext, Classical.choice, Quot.sound]`.
    Whenever `(preW, postW)` bounds `(svexPre, svexPost)` across all 3,379 `PRE` and 1,808 `POST`
    contacts, all sampled control contacts are binary on `(preW, postW)`, `observedUartTx postW` is
    binary, and `observeBoardEdge preW postW edge ghost` emits zero `.invalid` events,
    `observeSvexBoardEdge svexPre svexPost edge ghost` equals `observeBoardEdge preW postW edge ghost`! -/
theorem observeSvexBoardEdge_eq_observeBoardEdge
    (hObsCorr : checkSvexObserverCorrespondence = true)
    (preW postW : Array Bit4) (svexPre svexPost : SvexEnv)
    (hPreBnd  : ∀ p ∈ svexPreContacts.toList, evalProbeBit preW p.2 ≤ (svexPre p.1).bit 0)
    (hPostBnd : ∀ p ∈ svexPostContacts.toList, evalProbeBit postW p.2 ≤ (svexPost p.1).bit 0)
    (edge : Nat) (ghost : ObserverGhost)
    (hDone  : (controlSample ":done" preW).isSome = true)
    (hResp  : controlSample ":done" preW = some 1 → (controlSample ":respond" preW).isSome = true)
    (hBPre  : (controlSample ":busy" preW).isSome = true)
    (hBPost : (controlSample ":busy" postW).isSome = true)
    (hPc    : (controlSample ":pc" preW).isSome = true)
    (hAge   : (controlSample ":age" preW).isSome = true)
    (hEll   : (controlSample ":ell" preW).isSome = true)
    (hI     : (controlSample ":i" preW).isSome = true)
    (hJ     : (controlSample ":j" preW).isSome = true)
    (hK     : (controlSample ":k" preW).isSome = true)
    (hPos   : (controlSample ":pos" preW).isSome = true)
    (hTx    : (observedUartTx postW).isSome = true)
    (hNoInv : ∀ e ∈ (observeBoardEdge preW postW edge ghost).1.events,
      match e with | .invalid _ => False | _ => True) :
    observeSvexBoardEdge svexPre svexPost edge ghost =
      observeBoardEdge preW postW edge ghost := by
  rcases unpack_svexObsCorr hObsCorr with ⟨u⟩
  have hPreM := buildUniqueMap_get?_bound svexPreContacts u.preCMap u.hPreMap preW svexPre hPreBnd
  have hPostM := buildUniqueMap_get?_bound svexPostContacts u.postCMap u.hPostMap postW svexPost hPostBnd
  change noInvalidEvs (observeBoardEdge preW postW edge ghost).1.events at hNoInv
  unfold observeBoardEdge at hNoInv ⊢
  unfold observeSvexBoardEdge
  dsimp only at hNoInv ⊢
  rw [noInvalidEvs_append, noInvalidEvs_append, noInvalidEvs_append,
      noInvalidEvs_append, noInvalidEvs_append, noInvalidEvs_append,
      noInvalidEvs_append] at hNoInv
  rcases hNoInv with ⟨⟨⟨⟨⟨⟨⟨hRstNI, hClrNI⟩, hReadNI⟩, hIssNI⟩, hWriteNI⟩, hWinNI⟩, hTapeNI⟩, hStrNI⟩
  have hRstEq : svexControlSample ":rst" svexPre = controlSample ":rst" preW := by
    cases hr : controlSample ":rst" preW with
    | none => rw [hr] at hRstNI; exact False.elim (hRstNI _ List.mem_cons_self)
    | some v => exact controlSample_pre_to_svex u hPreM ":rst" rfl hr
  have hPermEq : svexControlSample ":permit" svexPre = controlSample ":permit" preW := by
    cases hp : controlSample ":permit" preW with
    | none => rw [hp] at hClrNI; exact False.elim (hClrNI _ List.mem_cons_self)
    | some v => exact controlSample_pre_to_svex u hPreM ":permit" rfl hp
  have hCtrlPreEq : ∀ name, (name == ":uart") = false → (controlSample name preW).isSome = true →
      svexControlSample name svexPre = controlSample name preW := by
    intro name hNU h
    rcases Option.isSome_iff_exists.mp h with ⟨v, hv⟩
    rw [hv, controlSample_pre_to_svex u hPreM name hNU hv]
  have hDoneEq := hCtrlPreEq ":done" rfl hDone
  have hBPreEq := hCtrlPreEq ":busy" rfl hBPre
  have hBPostEq : svexControlSample ":busy" svexPost = controlSample ":busy" postW := by
    rcases Option.isSome_iff_exists.mp hBPost with ⟨v, hv⟩
    rw [hv, controlSample_post_to_svex u hPostM ":busy" rfl hv]
  have hPcEq  := hCtrlPreEq ":pc" rfl hPc
  have hAgeEq := hCtrlPreEq ":age" rfl hAge
  have hEllEq := hCtrlPreEq ":ell" rfl hEll
  have hIEq   := hCtrlPreEq ":i" rfl hI
  have hJEq   := hCtrlPreEq ":j" rfl hJ
  have hKEq   := hCtrlPreEq ":k" rfl hK
  have hPosEq := hCtrlPreEq ":pos" rfl hPos
  have hTxEq : svexObservedUartTx svexPost = observedUartTx postW := by
    rcases Option.isSome_iff_exists.mp hTx with ⟨b, hb⟩
    rw [hb, observedUartTx_to_svex u hPostM hb]
  have hReadsEq : svexActivePhysicalRows false svexPre svexPost = activePhysicalRows false preW postW := by
    apply svexActivePhysicalRows_eq u hPreM hPostM false
    intro r hr
    exact laneRowsToEvents_valid hReadNI r ((orderPhysicalReads_mem_iff' _ _ r).mpr hr)
  have hWritesEq : svexActivePhysicalRows true svexPre svexPost = activePhysicalRows true preW postW := by
    apply svexActivePhysicalRows_eq u hPreM hPostM true
    intro r hr
    by_cases ht : r.bank == ":tape"
    · exact laneRowsToEvents_valid hTapeNI r (List.mem_filter.mpr ⟨hr, ht⟩)
    · have hnt : (r.bank != ":tape") = true := by simp [bne, ht]
      exact laneRowsToEvents_valid hWriteNI r (List.mem_filter.mpr ⟨hr, hnt⟩)
  have hIss := svexIssueClassesToEvents_eq u hPreM hPostM (observedIssueClasses preW postW)
    ghost.owner (controlSample ":pc" preW) (controlSample ":ell" preW)
    (controlSample ":i" preW) (controlSample ":j" preW) (controlSample ":k" preW)
    (controlSample ":pos" preW) ghost.fetched hIssNI
  have hClsEq : svexObservedIssueClasses svexPre svexPost = observedIssueClasses preW postW :=
    svexObservedIssueClasses_eq u hPreM hPostM hIss.1
  have hIssEq :
      svexIssueClassesToEvents (svexObservedIssueClasses svexPre svexPost) ghost.owner
        (svexControlSample ":pc" svexPre) (svexControlSample ":ell" svexPre)
        (svexControlSample ":i" svexPre) (svexControlSample ":j" svexPre)
        (svexControlSample ":k" svexPre) (svexControlSample ":pos" svexPre)
        ghost.fetched svexPre svexPost =
      issueClassesToEvents (observedIssueClasses preW postW) ghost.owner
        (controlSample ":pc" preW) (controlSample ":ell" preW)
        (controlSample ":i" preW) (controlSample ":j" preW)
        (controlSample ":k" preW) (controlSample ":pos" preW)
        ghost.fetched preW postW := by
    rw [hClsEq, hPcEq, hEllEq, hIEq, hJEq, hKEq, hPosEq]
    exact hIss.2
  have hStrL : checkTerminalAliases physicalStrobeFields preW postW = true := by
    cases hs : checkTerminalAliases physicalStrobeFields preW postW
    · rw [hs] at hStrNI; exact False.elim (hStrNI _ List.mem_cons_self)
    · rfl
  have hStrS : svexCheckTerminalAliases physicalStrobeFields svexPre svexPost = true :=
    checkTerminalAliases_to_svex u hPreM hPostM physicalStrobeFields (by decide +kernel) hStrL
  refine Prod.ext ?_ ?_
  · rw [hTxEq]
    apply congrArg (EdgeRecord.mk _)
    refine append8_congr'
      (by rw [hRstEq]
          cases controlSample ":rst" preW with
          | none => rfl
          | some v => cases v with | zero => rfl | succ k => cases k <;> rfl)
      (by rw [hPermEq]
          cases controlSample ":permit" preW with
          | none => rfl
          | some v => cases v with | zero => rfl | succ k => cases k <;> rfl)
      (by rw [hPcEq, roles_match_eq, hReadsEq])
      hIssEq
      (by rw [hWritesEq])
      ?_
      (by rw [hDoneEq, hWritesEq])
      (by rw [hStrL, hStrS])
    rw [hDoneEq, hWritesEq]
    cases hd1 : (controlSample ":done" preW == some 1)
    · rfl
    · have hdEq : controlSample ":done" preW = some 1 := beq_iff_eq.mp hd1
      have hREq := hCtrlPreEq ":respond" rfl (hResp hdEq)
      rw [hREq]
      simp only [hd1, Bool.true_and] at hWinNI ⊢
      cases hcond : (!(List.filter (fun r => r.bank == ":tape") (activePhysicalRows true preW postW)).isEmpty ||
                     controlSample ":respond" preW == some 1)
      · rfl
      · simp only [hcond, ↓reduceIte] at hWinNI ⊢
        cases hg : ghost.owner with
        | none => rfl
        | some o =>
          rw [hg] at hWinNI
          cases hw : controlSample ":winner" preW with
          | none => rw [hw] at hWinNI; exact False.elim (hWinNI _ List.mem_cons_self)
          | some w => rw [controlSample_pre_to_svex u hPreM ":winner" rfl hw]
  · rw [hRstEq, hPermEq, hDoneEq, hBPreEq, hBPostEq, hAgeEq, hPcEq, roles_match_eq, hReadsEq]


end Stories260k.Proof.SvexObserverTransfer
