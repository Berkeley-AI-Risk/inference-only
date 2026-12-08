/-
  Lean 4 counterpart of `evidence/stories260k-fit14/sources/native-asserted-reset.lisp`
  and `powerup-rx.lisp`, proved DIRECTLY on the full flattened 16,102-wire
  `stories260k_service` netlist imported from pinned `stories260k.vg`!

  Establishes for EVERY arbitrary 4-state cold power-up state `powerup`
  (`StateShape serviceNetlist powerup`) and BOTH `rx : Bool`:
  1. `s14_asserted_reset_tx_idle`:
     `uart_tx_d = 1` (idle) on both pre-edge and post-edge snapshots.
  2. `s14_asserted_reset_all_47_lanes_silent`:
     ALL 47 monitored observer lanes have `read_enable = 0` AND `write_enable = 0`.
  3. `s14_asserted_reset_emits_reset_record`:
     the observed edge record is EXACTLY `{ uartTx := some true, events := [.reset] }`.
  4. `s14_pu_first_rx_gives_identical_reset_state`:
     `uart_rx_d` connects ONLY to `fixed_uart_rx.serial_meta_q_s0.D` (a `DFFPE` whose
     `PRESET = n6_6 = ~service_rst_n`), so during asserted reset (`service_rst_n = 0`),
     `rx = false` and `rx = true` produce the EXACT SAME next `CircuitState` for EVERY
     arbitrary `powerup` state!
-/

import Stories260k.Bit4
import Stories260k.Netlist
import Stories260k.Observer
import Stories260k.Generated.ServiceNetlist
import Stories260k.Generated.RomData
import Stories260k.Generated.ObserverContacts
import Stories260k.Proof.Monotonicity

namespace Stories260k.Proof.AssertedReset

open Stories260k
open Stories260k.Primitives
open Stories260k.Netlist
open Stories260k.Observer
open Stories260k.Spec
open Stories260k.Generated.Service
open Stories260k.Generated.RomData
open Stories260k.Generated.ObserverContacts
open Stories260k.Proof.Monotonicity

private theorem bit4_beq_eq {a b : Bit4} : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem dffKind_beq_eq {a b : DffKind} : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

/-- Primary input vector for `stories260k_service` given `(rst, rx)`. -/
def serviceInputs (rst rx : Bool) : Array (WireId × Bit4) :=
  #[ (wire_service_rst_n, Bit4.ofBool rst),
     (wire_uart_rx_d, Bit4.ofBool rx),
     (wire_core_clk, .zero) ]

/-- `serviceNetlist` has well-formed DSP pin widths (pure kernel check on the 3 DSPs). -/
private theorem serviceNetlist_dsp_wf_bool :
    serviceNetlist.dsps.all (fun d => d.a.size == d.wa && d.b.size == d.wb) = true := by
  decide +kernel

theorem serviceNetlist_dsp_wf : NetlistDspWellFormed serviceNetlist := by
  intro i hi
  have h := Array.all_eq_true.mp serviceNetlist_dsp_wf_bool i hi
  simpa [Bool.and_eq_true, beq_iff_eq] using h

/-- Concrete 4-state evaluation from `allXState serviceNetlist` under asserted reset
    (`service_rst_n = 0`) for BOTH `rx = false` and `rx = true`:
    - `pre` `service_rst_n = 0`,
    - `pre` `uart_tx_d = 1`,
    - `post` `uart_tx_d = 1`,
    - ALL 47 observer lanes have `re = 0` and `we = 0` on `pre`. -/
private def checkAllXReset (rx : Bool) : Bool :=
  let (_st1, preW, postW) := evalObservedRise serviceNetlist serviceRoms (allXState serviceNetlist) (serviceInputs false rx)
  preW.getD wire_service_rst_n .x == .zero &&
  preW.getD wire_uart_tx_d .x == .one &&
  postW.getD wire_uart_tx_d .x == .one &&
  all47LanesSilent preW

private theorem allX_reset_holds (rx : Bool) : checkAllXReset rx = true := by
  cases rx <;> native_decide

/-- **Asserted Reset Serial-TX Idle Theorem (arbitrary 4-state power-up)**:
    On the full flattened 16,102-wire `stories260k_service` netlist, for EVERY arbitrary
    well-shaped 4-state cold power-up state `powerup` and BOTH `rx : Bool`, asserting
    `service_rst_n = 0` forces `uart_tx_d = 1` (idle) on BOTH pre-edge and post-edge! -/
theorem s14_asserted_reset_tx_idle (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup)
    (rx : Bool) :
    let r := evalObservedRise serviceNetlist serviceRoms powerup (serviceInputs false rx)
    r.2.1.getD wire_uart_tx_d .x = .one ∧ r.2.2.getD wire_uart_tx_d .x = .one := by
  have h := allX_reset_holds rx
  simp only [checkAllXReset, Bool.and_eq_true, bit4_beq_eq] at h
  rcases h with ⟨⟨⟨_, hpreTx⟩, hpostTx⟩, _⟩
  exact ⟨allX_pre_wire_forces_all_powerups serviceNetlist serviceNetlist_dsp_wf serviceRoms
           (serviceInputs false rx) wire_uart_tx_d true hpreTx powerup hsh,
         allX_post_wire_forces_all_powerups serviceNetlist serviceNetlist_dsp_wf serviceRoms
           (serviceInputs false rx) wire_uart_tx_d true hpostTx powerup hsh⟩

/-- **Asserted Reset 47-Lane Silence Theorem (arbitrary 4-state power-up)**:
    For EVERY arbitrary well-shaped 4-state cold power-up state `powerup` and BOTH
    `rx : Bool`, ALL 47 monitored observer lanes have `re = 0` and `we = 0` on asserted reset! -/
theorem s14_asserted_reset_all_47_lanes_silent (powerup : CircuitState)
    (hsh : StateShape serviceNetlist powerup) (rx : Bool) :
    all47LanesSilent (evalObservedRise serviceNetlist serviceRoms powerup (serviceInputs false rx)).2.1 = true := by
  have h := allX_reset_holds rx
  simp only [checkAllXReset, Bool.and_eq_true] at h
  have hallXSilent := h.2
  have hmonoPre := (evalObservedRise_mono serviceNetlist serviceNetlist_dsp_wf serviceRoms
    (allXState_le serviceNetlist powerup hsh) hsh (serviceInputs false rx)).2.1
  unfold all47LanesSilent at hallXSilent ⊢
  rw [Array.all_eq_true] at hallXSilent ⊢
  intro i hi
  have hiX := hallXSilent i hi
  simp only [Bool.and_eq_true, bit4_beq_eq] at hiX ⊢
  have hreLe := evalProbeBit_mono hmonoPre observerLanes[i].re
  have hweLe := evalProbeBit_mono hmonoPre observerLanes[i].we
  rw [hiX.1] at hreLe
  rw [hiX.2] at hweLe
  exact ⟨Bit4.eq_of_zero_le hreLe, Bit4.eq_of_zero_le hweLe⟩

private theorem observeResetAwareEdge_of_reset (pre post : Array Bit4)
    (hRst : pre.getD wire_service_rst_n .x = .zero)
    (hTx : post.getD wire_uart_tx_d .x = .one)
    (hSilent : all47LanesSilent pre = true) :
    observeResetAwareEdge pre post = { uartTx := some true, events := [.reset] } := by
  unfold observeResetAwareEdge observedUartTx observedResetAsserted
  rw [hRst, hTx, hSilent]
  rfl

/-- **Asserted Reset Record Theorem (Lean counterpart of
    `s14-asserted-reset-emits-the-authenticated-record-at-every-clock`)**:
    For EVERY arbitrary 4-state `powerup` state and BOTH `rx : Bool`, one asserted
    reset edge emits the exact record `{ uartTx := some true, events := [.reset] }`. -/
theorem s14_asserted_reset_emits_reset_record (powerup : CircuitState)
    (hsh : StateShape serviceNetlist powerup) (rx : Bool) :
    let r := evalObservedRise serviceNetlist serviceRoms powerup (serviceInputs false rx)
    observeResetAwareEdge r.2.1 r.2.2 = { uartTx := some true, events := [.reset] } := by
  have h := allX_reset_holds rx
  simp only [checkAllXReset, Bool.and_eq_true, bit4_beq_eq] at h
  have hRst : (evalObservedRise serviceNetlist serviceRoms powerup (serviceInputs false rx)).2.1.getD wire_service_rst_n .x = .zero :=
    allX_pre_wire_forces_all_powerups serviceNetlist serviceNetlist_dsp_wf serviceRoms
      (serviceInputs false rx) wire_service_rst_n false h.1.1.1 powerup hsh
  have hTx := (s14_asserted_reset_tx_idle powerup hsh rx).2
  have hSilent := s14_asserted_reset_all_47_lanes_silent powerup hsh rx
  exact observeResetAwareEdge_of_reset _ _ hRst hTx hSilent

/-! ## Full 47-Lane + Payload Observer Asserted-Reset Record Theorem -/

private def checkBoardResetWires (preW postW : Array Bit4) : Bool :=
  controlSample ":rst" preW == some 0 &&
  controlSample ":permit" preW == some 1 &&
  controlSample ":done" preW == some 0 &&
  controlSample ":fast" preW == some 0 &&
  controlSample ":general" preW == some 0 &&
  controlSample ":trained" preW == some 0 &&
  controlSample ":divider" postW == some 0 &&
  controlSample ":root" postW == some 0 &&
  postW.getD wire_uart_tx_d .x == .one &&
  all47LanesSilent preW &&
  physicalStrobeFields.all fun (name, isPost) =>
    let snap := if isPost then postW else preW
    match findContact physicalIssuePins name, findContact physicalIssuePins ("formal/" ++ name) with
    | some bs1, some bs2 =>
      evalProbeWord snap bs1 == evalProbeWord snap bs2 && (evalProbeWord snap bs1).isSome
    | _, _ => false

private theorem allX_board_reset_holds (rx : Bool) :
    let rX := evalObservedRise serviceNetlist serviceRoms (allXState serviceNetlist) (serviceInputs false rx)
    checkBoardResetWires rX.2.1 rX.2.2 = true := by
  cases rx <;> native_decide

private theorem evalProbeWord_mono {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    (bits : Array ProbeBit) {v : Nat} (h : evalProbeWord w1 bits = some v) :
    evalProbeWord w2 bits = some v := by
  unfold evalProbeWord at h ⊢
  have hArr : Bit4.arrayLe (bits.map (evalProbeBit w1)) (bits.map (evalProbeBit w2)) := by
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [Array.getElem_map]
    exact evalProbeBit_mono hw (bits[i]'(by simpa using h1))
  exact bitsToOptionNat_mono hArr h

private theorem controlSample_mono {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    (name : String) {v : Nat} (h : controlSample name w1 = some v) :
    controlSample name w2 = some v := by
  unfold controlSample at h ⊢
  cases hc : findContact controlContacts name with
  | none => rw [hc] at h; cases h
  | some bits => rw [hc] at h; exact evalProbeWord_mono hw bits h

private theorem activePhysicalRows_nil_of_silent (writep : Bool) (pre post : Array Bit4)
    (h : all47LanesSilent pre = true) :
    activePhysicalRows writep pre post = [] := by
  unfold all47LanesSilent at h
  have hall : ∀ lane ∈ observerLanes.toList,
      evalProbeBit pre lane.re = .zero ∧ evalProbeBit pre lane.we = .zero := by
    intro lane hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
    have hiA : i < observerLanes.size := by simpa using hi
    have h1 := Array.all_eq_true.mp h i hiA
    simp only [Bool.and_eq_true, bit4_beq_eq] at h1
    simpa using h1
  unfold activePhysicalRows
  have haux : ∀ (idx : Nat) (ls : List LaneContact),
      (∀ lane ∈ ls, evalProbeBit pre lane.re = .zero ∧ evalProbeBit pre lane.we = .zero) →
      activePhysicalRowsAux writep pre post idx ls = [] := by
    intro idx ls
    induction ls generalizing idx with
    | nil => intro _; rfl
    | cons l rest ih =>
      intro hl
      unfold activePhysicalRowsAux
      have h1 := hl l (by simp)
      cases writep
      · simp only [Bool.false_eq_true, ↓reduceIte, h1.1]; exact ih (idx + 1) (fun x hx => hl x (by simp [hx]))
      · simp only [↓reduceIte, h1.2]; exact ih (idx + 1) (fun x hx => hl x (by simp [hx]))
  exact haux 0 observerLanes.toList hall

private theorem checkBoardResetWires_sound (preX postX preW postW : Array Bit4)
    (h : checkBoardResetWires preX postX = true)
    (hPre : Bit4.arrayLe preX preW) (hPost : Bit4.arrayLe postX postW)
    (hSilent : all47LanesSilent preW = true) (hTxBit : postW.getD wire_uart_tx_d .x = .one)
    (edge : Nat) (ghost : ObserverGhost) :
    observeBoardEdge preW postW edge ghost =
      ({ uartTx := some true, events := [.reset] }, ObserverGhost.empty) := by
  unfold checkBoardResetWires at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hRst, hPerm⟩, hDone⟩, hFast⟩, hGen⟩, hTrn⟩, hDiv⟩, hRoot⟩, _⟩, _⟩, hStr⟩
  have hRst' := controlSample_mono hPre ":rst" hRst
  have hPerm' := controlSample_mono hPre ":permit" hPerm
  have hDone' := controlSample_mono hPre ":done" hDone
  have hFast' := controlSample_mono hPre ":fast" hFast
  have hGen' := controlSample_mono hPre ":general" hGen
  have hTrn' := controlSample_mono hPre ":trained" hTrn
  have hDiv' := controlSample_mono hPost ":divider" hDiv
  have hRoot' := controlSample_mono hPost ":root" hRoot
  have hTx' : observedUartTx postW = some true := by
    unfold observedUartTx; rw [hTxBit]; rfl
  have hNoReads := activePhysicalRows_nil_of_silent false preW postW hSilent
  have hNoWrites := activePhysicalRows_nil_of_silent true preW postW hSilent
  have hNoIssues : observedIssueClasses preW postW = [] := by
    unfold observedIssueClasses sampledStrobe slowLaunchStrobe
    rw [hFast', hGen', hTrn', hDiv', hRoot']
    simp
  have hStrobes : checkTerminalAliases physicalStrobeFields preW postW = true := by
    unfold checkTerminalAliases
    rw [List.all_eq_true] at hStr ⊢
    intro ⟨name, isPost⟩ hmem
    have h1 := hStr (name, isPost) hmem
    dsimp only at h1 ⊢
    unfold issuedPinWord issuedConnectedWord
    cases hc1 : findContact physicalIssuePins name with
    | none => rw [hc1] at h1; cases h1
    | some bs1 =>
      rw [hc1] at h1
      cases hc2 : findContact physicalIssuePins ("formal/" ++ name) with
      | none => rw [hc2] at h1; cases h1
      | some bs2 =>
        rw [hc2] at h1
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        rcases Option.isSome_iff_exists.mp h1.2 with ⟨v, hv⟩
        have hv2 : evalProbeWord (if isPost then postX else preX) bs2 = some v := h1.1.symm.trans hv
        have hw : Bit4.arrayLe (if isPost then postX else preX) (if isPost then postW else preW) := by
          cases isPost with
          | false => exact hPre
          | true => exact hPost
        dsimp only
        rw [evalProbeWord_mono hw bs1 hv, evalProbeWord_mono hw bs2 hv2]
        simp
  exact observeBoardEdge_reset_record preW postW edge ghost hRst' hPerm' hDone' hTx' hNoReads hNoWrites hNoIssues hStrobes

/-- **Full 47-Lane + Payload Observer Asserted-Reset Record Theorem**:
    For EVERY arbitrary 4-state cold `powerup` state, BOTH `rx : Bool`, ANY `edge : Nat`,
    and ANY prior observer `ghost`, an asserted-reset rising edge emits the exact record
    `({ uartTx := some true, events := [.reset] }, ObserverGhost.empty)`! -/
theorem s14_asserted_reset_emits_board_record (powerup : CircuitState)
    (hsh : StateShape serviceNetlist powerup) (rx : Bool) (edge : Nat) (ghost : ObserverGhost) :
    let r := evalObservedRise serviceNetlist serviceRoms powerup (serviceInputs false rx)
    observeBoardEdge r.2.1 r.2.2 edge ghost =
      ({ uartTx := some true, events := [.reset] }, ObserverGhost.empty) := by
  have hmono := evalObservedRise_mono serviceNetlist serviceNetlist_dsp_wf serviceRoms
    (allXState_le serviceNetlist powerup hsh) hsh (serviceInputs false rx)
  exact checkBoardResetWires_sound _ _ _ _ (allX_board_reset_holds rx) hmono.2.1 hmono.2.2
    (s14_asserted_reset_all_47_lanes_silent powerup hsh rx)
    (s14_asserted_reset_tx_idle powerup hsh rx).2 edge ghost

/-! ## Generic Structural Isolation & First-RX Independence (PowerupRx counterpart) -/

/-- Check that a wire `wid` is NOT read by any combinational cell. -/
def combCellAvoids (wid : WireId) : CombCell → Bool
  | .vcc _ | .gnd _ | .mult27Rd _ _ | .multAluRd _ _ => true
  | .buf _ inp | .inv _ inp => inp != wid
  | .lut2 _ _ i0 i1 => i0 != wid && i1 != wid
  | .lut3 _ _ i0 i1 i2 => i0 != wid && i1 != wid && i2 != wid
  | .lut4 _ _ i0 i1 i2 i3 => i0 != wid && i1 != wid && i2 != wid && i3 != wid
  | .mux2 _ i0 i1 s0 => i0 != wid && i1 != wid && s0 != wid
  | .alu _ _ _ i0 i1 i3 cin => i0 != wid && i1 != wid && i3 != wid && cin != wid
  | .mult12 _ a b => a.all (· != wid) && b.all (· != wid)
  | .ram16Rd _ _ rad => rad.all (· != wid)

/-- Generic structural check that wire `rxW` connects ONLY to `metaIdx`'s `.D` pin
    (where `metaIdx` is a `.dffpe` flip-flop) and nowhere else in `net`. -/
def checkRxOnlyFeedsDffD (net : Netlist) (rxW : WireId) (metaIdx : Nat) : Bool :=
  net.combCells.all (combCellAvoids rxW) &&
  net.ram16s.all (fun r => r.wre != rxW && r.wad.all (· != rxW) && r.di.all (· != rxW)) &&
  net.proms.all (fun p => p.ce != rxW && p.rst != rxW && p.ad.all (· != rxW)) &&
  net.sdpbs.all (fun s => s.cea != rxW && s.ceb != rxW && s.rst != rxW &&
                          s.ada.all (· != rxW) && s.adb.all (· != rxW) && s.di.all (· != rxW)) &&
  net.sdpx9bs.all (fun s => s.cea != rxW && s.ceb != rxW && s.rst != rxW &&
                            s.ada.all (· != rxW) && s.adb.all (· != rxW) && s.di.all (· != rxW)) &&
  net.dsps.all (fun d => d.ce != rxW && d.rst != rxW &&
                         d.a.all (· != rxW) && d.b.all (· != rxW)) &&
  (Array.ofFn (n := net.dffs.size) fun i =>
    let dff := net.dffs[i]
    if i.val == metaIdx then
      dff.kind == .dffpe && dff.ce != rxW && dff.ctrl != rxW
    else
      dff.d != rxW && dff.ce != rxW && dff.ctrl != rxW).all id

/-- Wires agree everywhere except at one excluded wire index `excl`. -/
def WiresAgreeExcept (excl : WireId) (w1 w2 : Array Bit4) : Prop :=
  w1.size = w2.size ∧ ∀ i (h1 : i < w1.size) (h2 : i < w2.size), i ≠ excl → w1[i] = w2[i]

theorem wiresAgreeExcept_getD {excl : WireId} {w1 w2 : Array Bit4}
    (h : WiresAgreeExcept excl w1 w2) {i : WireId} (hne : i ≠ excl) :
    w1.getD i .x = w2.getD i .x := by
  rcases h with ⟨hsz, hget⟩
  simp only [Array.getD]
  split
  · rename_i h1
    have h2 : i < w2.size := hsz ▸ h1
    simp only [h2, ↓reduceDIte]
    exact hget i h1 h2 hne
  · rename_i h1
    have h2 : ¬ i < w2.size := hsz ▸ h1
    simp only [h2, ↓reduceDIte]

theorem wiresAgreeExcept_set! {excl : WireId} {w1 w2 : Array Bit4}
    (h : WiresAgreeExcept excl w1 w2) (idx : WireId) (v : Bit4) :
    WiresAgreeExcept excl (w1.set! idx v) (w2.set! idx v) := by
  rcases h with ⟨hsz, hget⟩
  refine ⟨by simp [hsz], fun j hj1 hj2 hne => ?_⟩
  simp only [Array.size_set!] at hj1 hj2
  by_cases hi : idx < w1.size
  · have hi' : idx < w2.size := hsz ▸ hi
    simp only [Array.set!, Array.setIfInBounds, hi, hi', ↓reduceDIte]
    by_cases hji : j = idx
    · subst hji; simp only [Array.getElem_set_self]
    · rw [Array.getElem_set_ne hi hj1 (Ne.symm hji), Array.getElem_set_ne hi' hj2 (Ne.symm hji)]
      exact hget j hj1 hj2 hne
  · have hi' : ¬ idx < w2.size := hsz ▸ hi
    simp only [Array.set!, Array.setIfInBounds, hi, hi', ↓reduceDIte]
    exact hget j hj1 hj2 hne

theorem wiresAgreeExcept_set!_at_excl {excl : WireId} {w1 w2 : Array Bit4}
    (h : WiresAgreeExcept excl w1 w2) (v1 v2 : Bit4) :
    WiresAgreeExcept excl (w1.set! excl v1) (w2.set! excl v2) := by
  rcases h with ⟨hsz, hget⟩
  refine ⟨by simp [hsz], fun j hj1 hj2 hne => ?_⟩
  simp only [Array.size_set!] at hj1 hj2
  by_cases hi : excl < w1.size
  · have hi' : excl < w2.size := hsz ▸ hi
    simp only [Array.set!, Array.setIfInBounds, hi, hi', ↓reduceDIte]
    rw [Array.getElem_set_ne hi hj1 (Ne.symm hne), Array.getElem_set_ne hi' hj2 (Ne.symm hne)]
    exact hget j hj1 hj2 hne
  · have hi' : ¬ excl < w2.size := hsz ▸ hi
    simp only [Array.set!, Array.setIfInBounds, hi, hi', ↓reduceDIte]
    exact hget j hj1 hj2 hne

theorem wiresAgreeExcept_getWires {excl : WireId} {w1 w2 : Array Bit4}
    (h : WiresAgreeExcept excl w1 w2) (ids : Array WireId) (hav : ids.all (· != excl) = true) :
    getWires w1 ids = getWires w2 ids := by
  unfold getWires
  apply Array.ext
  · simp
  · intro i h1 h2
    have hi : i < ids.size := by simpa using h1
    simp only [Array.getElem_map]
    rw [Array.all_eq_true] at hav
    have hne : ids[i] ≠ excl := by
      have := hav i hi
      simpa [bne_iff_ne] using this
    exact wiresAgreeExcept_getD h hne

theorem wiresAgreeExcept_setWiresAux {excl : WireId} {w1 w2 : Array Bit4}
    (h : WiresAgreeExcept excl w1 w2) (ids : Array WireId) (vals : Array Bit4) (i rem : Nat) :
    WiresAgreeExcept excl (setWiresAux w1 ids vals i rem) (setWiresAux w2 ids vals i rem) := by
  induction rem generalizing w1 w2 i with
  | zero => exact h
  | succ rem ih =>
    simp only [setWiresAux]
    have hsz : w1.size = w2.size := h.1
    rw [← hsz]
    split
    · exact ih (wiresAgreeExcept_set! h _ _) (i + 1)
    · exact ih h (i + 1)

theorem wiresAgreeExcept_evalCombCell {excl : WireId} (st : CircuitState) {w1 w2 : Array Bit4}
    (h : WiresAgreeExcept excl w1 w2) (cell : CombCell) (hav : combCellAvoids excl cell = true) :
    WiresAgreeExcept excl (evalCombCell st w1 cell) (evalCombCell st w2 cell) := by
  have hsz : w1.size = w2.size := h.1
  cases cell with
  | vcc out =>
    simp only [evalCombCell, ← hsz]; split
    · exact wiresAgreeExcept_set! h out .one
    · exact h
  | gnd out =>
    simp only [evalCombCell, ← hsz]; split
    · exact wiresAgreeExcept_set! h out .zero
    · exact h
  | buf out inp =>
    simp only [combCellAvoids, bne_iff_ne] at hav
    simp only [evalCombCell, ← hsz, wiresAgreeExcept_getD h hav]; split
    · exact wiresAgreeExcept_set! h out _
    · exact h
  | inv out inp =>
    simp only [combCellAvoids, bne_iff_ne] at hav
    simp only [evalCombCell, ← hsz, wiresAgreeExcept_getD h hav]; split
    · exact wiresAgreeExcept_set! h out _
    · exact h
  | lut2 init out i0 i1 =>
    simp only [combCellAvoids, Bool.and_eq_true, bne_iff_ne] at hav
    simp only [evalCombCell, ← hsz, wiresAgreeExcept_getD h hav.1, wiresAgreeExcept_getD h hav.2]; split
    · exact wiresAgreeExcept_set! h out _
    · exact h
  | lut3 init out i0 i1 i2 =>
    simp only [combCellAvoids, Bool.and_eq_true, bne_iff_ne] at hav
    simp only [evalCombCell, ← hsz, wiresAgreeExcept_getD h hav.1.1,
               wiresAgreeExcept_getD h hav.1.2, wiresAgreeExcept_getD h hav.2]; split
    · exact wiresAgreeExcept_set! h out _
    · exact h
  | lut4 init out i0 i1 i2 i3 =>
    simp only [combCellAvoids, Bool.and_eq_true, bne_iff_ne] at hav
    simp only [evalCombCell, ← hsz, wiresAgreeExcept_getD h hav.1.1.1,
               wiresAgreeExcept_getD h hav.1.1.2, wiresAgreeExcept_getD h hav.1.2,
               wiresAgreeExcept_getD h hav.2]; split
    · exact wiresAgreeExcept_set! h out _
    · exact h
  | mux2 out i0 i1 s0 =>
    simp only [combCellAvoids, Bool.and_eq_true, bne_iff_ne] at hav
    simp only [evalCombCell, ← hsz, wiresAgreeExcept_getD h hav.1.1,
               wiresAgreeExcept_getD h hav.1.2, wiresAgreeExcept_getD h hav.2]; split
    · exact wiresAgreeExcept_set! h out _
    · exact h
  | alu mode sum cout i0 i1 i3 cin =>
    simp only [combCellAvoids, Bool.and_eq_true, bne_iff_ne] at hav
    simp only [evalCombCell, wiresAgreeExcept_getD h hav.1.1.1, wiresAgreeExcept_getD h hav.1.1.2,
               wiresAgreeExcept_getD h hav.1.2, wiresAgreeExcept_getD h hav.2]
    have hstep : ∀ {u1 u2 : Array Bit4} (_ : WiresAgreeExcept excl u1 u2) (idx : WireId) (v : Bit4),
        WiresAgreeExcept excl (if idx < u1.size then u1.set! idx v else u1)
                              (if idx < u2.size then u2.set! idx v else u2) := by
      intro u1 u2 hu idx v
      rw [← hu.1]; split
      · exact wiresAgreeExcept_set! hu idx v
      · exact hu
    exact hstep (hstep h sum _) cout _
  | mult12 dout a b =>
    simp only [combCellAvoids, Bool.and_eq_true] at hav
    simp only [evalCombCell, wiresAgreeExcept_getWires h a hav.1, wiresAgreeExcept_getWires h b hav.2]
    exact wiresAgreeExcept_setWiresAux h dout _ 0 _
  | ram16Rd ramIdx dout rad =>
    simp only [combCellAvoids] at hav
    simp only [evalCombCell, wiresAgreeExcept_getWires h rad hav]
    exact wiresAgreeExcept_setWiresAux h dout _ 0 _
  | mult27Rd dspIdx dout =>
    simp only [evalCombCell]
    exact wiresAgreeExcept_setWiresAux h dout _ 0 _
  | multAluRd dspIdx dout =>
    simp only [evalCombCell]
    exact wiresAgreeExcept_setWiresAux h dout _ 0 _

theorem wiresAgreeExcept_evalCombAll (net : Netlist) (st : CircuitState) {excl : WireId}
    {w1 w2 : Array Bit4} (h : WiresAgreeExcept excl w1 w2)
    (hav : net.combCells.all (combCellAvoids excl) = true) :
    WiresAgreeExcept excl (evalCombAll net st w1) (evalCombAll net st w2) := by
  unfold evalCombAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  rw [Array.all_eq_true] at hav
  have havL : ∀ c ∈ net.combCells.toList, combCellAvoids excl c = true := by
    intro c hc
    rw [Array.mem_toList_iff] at hc
    rcases Array.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
    exact hav i hi
  generalize net.combCells.toList = cs at havL ⊢
  induction cs generalizing w1 w2 with
  | nil => exact h
  | cons c cs ih =>
    simp only [List.foldl_cons]
    exact ih (wiresAgreeExcept_evalCombCell st h c (havL c (by simp))) (fun x hx => havL x (by simp [hx]))

theorem wiresAgreeExcept_seedDffsAux (net : Netlist) (st : CircuitState) {excl : WireId}
    {w1 w2 : Array Bit4} (h : WiresAgreeExcept excl w1 w2) (i rem : Nat) :
    WiresAgreeExcept excl (seedDffsAux net st w1 i rem) (seedDffsAux net st w2 i rem) := by
  induction rem generalizing w1 w2 i with
  | zero => exact h
  | succ rem ih =>
    simp only [seedDffsAux]
    rw [← h.1]; split
    · exact ih (wiresAgreeExcept_set! h _ _) (i + 1)
    · exact ih h (i + 1)

theorem wiresAgreeExcept_seedPromsAux (net : Netlist) (st : CircuitState) {excl : WireId}
    {w1 w2 : Array Bit4} (h : WiresAgreeExcept excl w1 w2) (i rem : Nat) :
    WiresAgreeExcept excl (seedPromsAux net st w1 i rem) (seedPromsAux net st w2 i rem) := by
  induction rem generalizing w1 w2 i with
  | zero => exact h
  | succ rem ih =>
    simp only [seedPromsAux]
    exact ih (wiresAgreeExcept_setWiresAux h _ _ 0 _) (i + 1)

theorem wiresAgreeExcept_seedSdpbsAux (net : Netlist) (st : CircuitState) {excl : WireId}
    {w1 w2 : Array Bit4} (h : WiresAgreeExcept excl w1 w2) (i rem : Nat) :
    WiresAgreeExcept excl (seedSdpbsAux net st w1 i rem) (seedSdpbsAux net st w2 i rem) := by
  induction rem generalizing w1 w2 i with
  | zero => exact h
  | succ rem ih =>
    simp only [seedSdpbsAux]
    exact ih (wiresAgreeExcept_setWiresAux h _ _ 0 _) (i + 1)

theorem wiresAgreeExcept_seedSdpx9bsAux (net : Netlist) (st : CircuitState) {excl : WireId}
    {w1 w2 : Array Bit4} (h : WiresAgreeExcept excl w1 w2) (i rem : Nat) :
    WiresAgreeExcept excl (seedSdpx9bsAux net st w1 i rem) (seedSdpx9bsAux net st w2 i rem) := by
  induction rem generalizing w1 w2 i with
  | zero => exact h
  | succ rem ih =>
    simp only [seedSdpx9bsAux]
    exact ih (wiresAgreeExcept_setWiresAux h _ _ 0 _) (i + 1)

/-- Generic theorem: whenever an input wire `rxW` feeds ONLY a single `.dffpe` flip-flop's `.D`
    pin, and that flip-flop's async `PRESET` wire is `.one` under `in0`, then `in0` and `in1`
    (which agree on all seeded wires except `rxW`) produce the **EXACT SAME next `CircuitState`**! -/
theorem rx_independent_reset_state_generic
    (net : Netlist) (roms : Array (Array Nat))
    (rxW : WireId) (metaIdx : Nat)
    (in0 in1 : Array (WireId × Bit4))
    (powerup : CircuitState)
    (hIso : checkRxOnlyFeedsDffD net rxW metaIdx = true)
    (hSeed0 : WiresAgreeExcept rxW (seedInputs (Bit4.allX net.numWires) in0)
                                   (seedInputs (Bit4.allX net.numWires) in1))
    (hMetaCtrl0 : (evalCombWithInputs net powerup in0).2.getD
        (net.dffs.getD metaIdx default).ctrl .x = .one) :
    (evalObservedRise net roms powerup in0).1 =
    (evalObservedRise net roms powerup in1).1 := by
  simp only [checkRxOnlyFeedsDffD, Bool.and_eq_true] at hIso
  rcases hIso with ⟨⟨⟨⟨⟨⟨hComb, hRam⟩, hProm⟩, hSdpb⟩, hSdpx⟩, hDsp⟩, hDffs⟩
  have hCtrl : ∀ i (hi : i < net.dffs.size), net.dffs[i].ctrl ≠ rxW := by
    intro i hi
    rw [Array.all_eq_true] at hDffs
    have hdi := hDffs i (by simpa using hi)
    simp only [Array.getElem_ofFn, id_eq] at hdi
    split at hdi <;> simp_all [Bool.and_eq_true, bne_iff_ne]
  have hw0 : WiresAgreeExcept rxW
      (evalCombAll net powerup (seedDffs net powerup (seedInputs (Bit4.allX net.numWires) in0)))
      (evalCombAll net powerup (seedDffs net powerup (seedInputs (Bit4.allX net.numWires) in1))) :=
    wiresAgreeExcept_evalCombAll net powerup (wiresAgreeExcept_seedDffsAux net powerup hSeed0 0 _) hComb
  have fin_getElem! : ∀ {α : Type} [Inhabited α] (a : Array α) (i : Fin a.size),
      a[i]! = a[i.val] := fun a i => getElem!_pos a i.val i.isLt
  have hAsyncEq :
      applyAsyncPass net powerup
        (evalCombAll net powerup (seedDffs net powerup (seedInputs (Bit4.allX net.numWires) in0))) =
      applyAsyncPass net powerup
        (evalCombAll net powerup (seedDffs net powerup (seedInputs (Bit4.allX net.numWires) in1))) := by
    unfold applyAsyncPass
    dsimp only
    congr 1
    apply congrArg Array.ofFn
    funext i
    rw [fin_getElem! net.dffs i]
    have hc := wiresAgreeExcept_getD hw0 (hCtrl i.val i.isLt)
    cases net.dffs[i.val].kind <;> simp [hc]
  have hLowEq : (evalCombWithInputs net powerup in0).1 =
                (evalCombWithInputs net powerup in1).1 := hAsyncEq
  have hPreAgree : WiresAgreeExcept rxW
      (evalCombWithInputs net powerup in0).2
      (evalCombWithInputs net powerup in1).2 := by
    unfold evalCombWithInputs; dsimp only
    rw [hAsyncEq]
    apply wiresAgreeExcept_evalCombAll net _ _ hComb
    apply wiresAgreeExcept_seedSdpx9bsAux
    apply wiresAgreeExcept_seedSdpbsAux
    apply wiresAgreeExcept_seedPromsAux
    apply wiresAgreeExcept_seedDffsAux
    exact hSeed0
  have hStepEq : ∀ (st : CircuitState) (pre0 pre1 : Array Bit4),
      WiresAgreeExcept rxW pre0 pre1 →
      pre0.getD (net.dffs.getD metaIdx default).ctrl .x = .one →
      stepSeqEdge net roms st pre0 false = stepSeqEdge net roms st pre1 false := by
    intro st pre0 pre1 hPre hMC
    unfold stepSeqEdge
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    · -- dffs
      apply congrArg Array.ofFn; funext i
      rw [fin_getElem! net.dffs i]
      rw [Array.all_eq_true] at hDffs
      have hdi := hDffs i.val (by simp)
      simp only [Array.getElem_ofFn, id_eq] at hdi
      by_cases hmeta : i.val = metaIdx
      · have hbeq : (i.val == metaIdx) = true := beq_iff_eq.mpr hmeta
        simp only [hbeq, ↓reduceIte, Bool.and_eq_true, dffKind_beq_eq, bne_iff_ne, Fin.getElem_fin] at hdi
        have hctrl0 : pre0.getD net.dffs[i.val].ctrl .x = .one := by
          have hiLt := i.isLt
          rw [hmeta] at hiLt
          simpa [Array.getD, hiLt, hmeta] using hMC
        have hctrl1 : pre1.getD net.dffs[i.val].ctrl .x = .one := by
          rw [← wiresAgreeExcept_getD hPre hdi.2, hctrl0]
        rw [hdi.1.1, hctrl0, hctrl1]
        split <;> rfl
      · have hnb : (i.val == metaIdx) = false := beq_false_of_ne hmeta
        simp only [hnb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, Fin.getElem_fin] at hdi
        rw [wiresAgreeExcept_getD hPre hdi.1.1,
            wiresAgreeExcept_getD hPre hdi.1.2,
            wiresAgreeExcept_getD hPre hdi.2]
    · -- ram16s
      apply congrArg Array.ofFn; funext i
      rw [fin_getElem! net.ram16s i]
      rw [Array.all_eq_true] at hRam
      have hri := hRam i.val i.isLt
      simp only [Bool.and_eq_true, bne_iff_ne] at hri
      rw [wiresAgreeExcept_getD hPre hri.1.1,
          wiresAgreeExcept_getWires hPre _ hri.1.2,
          wiresAgreeExcept_getWires hPre _ hri.2]
    · -- proms
      apply congrArg Array.ofFn; funext i
      rw [fin_getElem! net.proms i]
      rw [Array.all_eq_true] at hProm
      have hpi := hProm i.val i.isLt
      simp only [Bool.and_eq_true, bne_iff_ne] at hpi
      rw [wiresAgreeExcept_getD hPre hpi.1.1,
          wiresAgreeExcept_getD hPre hpi.1.2,
          wiresAgreeExcept_getWires hPre _ hpi.2]
    · -- sdpbs
      apply congrArg Array.ofFn; funext i
      rw [fin_getElem! net.sdpbs i]
      rw [Array.all_eq_true] at hSdpb
      have hsi := hSdpb i.val i.isLt
      simp only [Bool.and_eq_true, bne_iff_ne] at hsi
      rw [wiresAgreeExcept_getD hPre hsi.1.1.1.1.1,
          wiresAgreeExcept_getD hPre hsi.1.1.1.1.2,
          wiresAgreeExcept_getD hPre hsi.1.1.1.2,
          wiresAgreeExcept_getWires hPre _ hsi.1.1.2,
          wiresAgreeExcept_getWires hPre _ hsi.1.2,
          wiresAgreeExcept_getWires hPre _ hsi.2]
    · -- sdpx9bs
      apply congrArg Array.ofFn; funext i
      rw [fin_getElem! net.sdpx9bs i]
      rw [Array.all_eq_true] at hSdpx
      have hsi := hSdpx i.val i.isLt
      simp only [Bool.and_eq_true, bne_iff_ne] at hsi
      rw [wiresAgreeExcept_getD hPre hsi.1.1.1.1.1,
          wiresAgreeExcept_getD hPre hsi.1.1.1.1.2,
          wiresAgreeExcept_getD hPre hsi.1.1.1.2,
          wiresAgreeExcept_getWires hPre _ hsi.1.1.2,
          wiresAgreeExcept_getWires hPre _ hsi.1.2,
          wiresAgreeExcept_getWires hPre _ hsi.2]
    · -- dsps
      apply congrArg Array.ofFn; funext i
      rw [fin_getElem! net.dsps i]
      rw [Array.all_eq_true] at hDsp
      have hdi := hDsp i.val i.isLt
      simp only [Bool.and_eq_true, bne_iff_ne] at hdi
      rw [wiresAgreeExcept_getD hPre hdi.1.1.1,
          wiresAgreeExcept_getD hPre hdi.1.1.2,
          wiresAgreeExcept_getWires hPre _ hdi.1.2,
          wiresAgreeExcept_getWires hPre _ hdi.2]
  have hHighEq :
      stepSeqEdge net roms (evalCombWithInputs net powerup in0).1 (evalCombWithInputs net powerup in0).2 false =
      stepSeqEdge net roms (evalCombWithInputs net powerup in1).1 (evalCombWithInputs net powerup in1).2 false := by
    rw [hLowEq]
    exact hStepEq _ _ _ hPreAgree hMetaCtrl0
  have hPostAsync : ∀ (st : CircuitState),
      (evalCombWithInputs net st in0).1 = (evalCombWithInputs net st in1).1 := by
    intro st
    unfold evalCombWithInputs; dsimp only
    have hw0' : WiresAgreeExcept rxW
        (evalCombAll net st (seedDffs net st (seedInputs (Bit4.allX net.numWires) in0)))
        (evalCombAll net st (seedDffs net st (seedInputs (Bit4.allX net.numWires) in1))) :=
      wiresAgreeExcept_evalCombAll net st (wiresAgreeExcept_seedDffsAux net st hSeed0 0 _) hComb
    unfold applyAsyncPass; dsimp only
    congr 1
    apply congrArg Array.ofFn; funext i
    rw [fin_getElem! net.dffs i]
    have hc := wiresAgreeExcept_getD hw0' (hCtrl i.val i.isLt)
    cases net.dffs[i.val].kind <;> simp [hc]
  unfold evalObservedRise
  dsimp only
  rw [hHighEq]
  exact hPostAsync _

/-- Check on the exact imported `serviceNetlist` that `wire_uart_rx_d` connects ONLY
    to `dffIdx_rx_serial_meta_q`'s `.D` pin (and that flip-flop is `.dffpe`). -/
theorem service_rx_only_feeds_serial_meta_d :
    checkRxOnlyFeedsDffD serviceNetlist wire_uart_rx_d dffIdx_rx_serial_meta_q = true := by
  native_decide

/-- Moreover, on asserted reset (`service_rst_n = 0`) from `allXState`, the `PRESET` wire
    (`n6_6`) of `serial_meta_q_s0` is forced to `.one`, and `serial_meta_q_s0` itself is
    forced to `.one` regardless of `rx`! -/
private def checkMetaPresetDuringReset (rx : Bool) : Bool :=
  let r := evalObservedRise serviceNetlist serviceRoms (allXState serviceNetlist) (serviceInputs false rx)
  let ctrlWire := (serviceNetlist.dffs.getD dffIdx_rx_serial_meta_q default).ctrl
  r.2.1.getD ctrlWire .x == .one && r.1.dffs.getD dffIdx_rx_serial_meta_q .x == .one

theorem service_serial_meta_preset_during_reset (rx : Bool) :
    checkMetaPresetDuringReset rx = true := by
  cases rx <;> native_decide

private theorem seedInputs_three_agree_except_second (n : Nat) (w0 w1 w2 : WireId) (v0 v2 : Bit4) :
    WiresAgreeExcept w1
      (seedInputs (Bit4.allX n) #[(w0, v0), (w1, .zero), (w2, v2)])
      (seedInputs (Bit4.allX n) #[(w0, v0), (w1, .one),  (w2, v2)]) := by
  have h1 : WiresAgreeExcept w1
      (if w0 < (Bit4.allX n).size then (Bit4.allX n).set! w0 v0 else Bit4.allX n)
      (if w0 < (Bit4.allX n).size then (Bit4.allX n).set! w0 v0 else Bit4.allX n) :=
    ⟨rfl, fun _ _ _ _ => rfl⟩
  have h2 : ∀ {a b : Array Bit4}, WiresAgreeExcept w1 a b →
      WiresAgreeExcept w1
        (if w1 < a.size then a.set! w1 .zero else a)
        (if w1 < b.size then b.set! w1 .one  else b) := by
    intro a b hab
    rw [← hab.1]; split
    · exact wiresAgreeExcept_set!_at_excl hab .zero .one
    · exact hab
  have h3 : ∀ {a b : Array Bit4}, WiresAgreeExcept w1 a b →
      WiresAgreeExcept w1
        (if w2 < a.size then a.set! w2 v2 else a)
        (if w2 < b.size then b.set! w2 v2 else b) := by
    intro a b hab
    rw [← hab.1]; split
    · exact wiresAgreeExcept_set! hab w2 v2
    · exact hab
  have hfinal := h3 (h2 h1)
  unfold seedInputs
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact hfinal

/-- **First-RX Independence Theorem (Lean counterpart of `powerup-rx.lisp`)**:
    On the full 16,102-wire `stories260k_service` netlist, for EVERY arbitrary 4-state
    cold power-up state `powerup` and ANY `rx : Bool`, one asserted reset edge `(false, rx)`
    produces the **EXACT SAME next `CircuitState`** as `(false, true)` — AND therefore
    EVERY subsequent clock cycle of any finite pin history is 100% IDENTICAL! -/
theorem s14_pu_first_rx_gives_identical_reset_state
    (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup) (rx : Bool) :
    (evalObservedRise serviceNetlist serviceRoms powerup (serviceInputs false rx)).1 =
    (evalObservedRise serviceNetlist serviceRoms powerup (serviceInputs false true)).1 := by
  cases rx
  · have hm := service_serial_meta_preset_during_reset false
    simp only [checkMetaPresetDuringReset, Bool.and_eq_true, bit4_beq_eq] at hm
    have hMetaCtrl0 :
        (evalCombWithInputs serviceNetlist powerup (serviceInputs false false)).2.getD
          (serviceNetlist.dffs.getD dffIdx_rx_serial_meta_q default).ctrl .x = .one :=
      allX_pre_wire_forces_all_powerups serviceNetlist serviceNetlist_dsp_wf serviceRoms
        (serviceInputs false false) _ true hm.1 powerup hsh
    exact rx_independent_reset_state_generic serviceNetlist serviceRoms
      wire_uart_rx_d dffIdx_rx_serial_meta_q
      (serviceInputs false false) (serviceInputs false true) powerup
      service_rx_only_feeds_serial_meta_d
      (seedInputs_three_agree_except_second serviceNetlist.numWires wire_service_rst_n wire_uart_rx_d wire_core_clk .zero .zero)
      hMetaCtrl0
  · rfl

end Stories260k.Proof.AssertedReset
