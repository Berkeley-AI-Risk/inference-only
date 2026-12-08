/-
  Complete, unconditional single-cycle hardware-to-specification refinement for the
  full 16,102-wire `stories260k_service` netlist (`stories260k.vg`):
    - `core_service_reset_establishes`: one asserted-reset rising edge from ANY
      4-state cold power-up state with 2-state `dff 279` establishes `CoreServiceRel`
      at `(tpReset, ObserverGhost.empty)`.
    - `core_service_step_refines`: every rising edge (`rst = false` or `rst = true`,
      any `rx : Bool`, any `edge : Nat`) preserves `CoreServiceRel`, drives the exact
      `tpTxPin` serial output, and emits 47-lane + issue-payload `observeBoardEdge`
      events satisfying `tpV2EffectsOk` against `Spec.tpCycle`.
-/

import Stories260k.Proof.ServiceRefinement
import Stories260k.Proof.CoreStepBridge

namespace Stories260k.Proof.CoreRefinement

set_option linter.unusedSimpArgs false

open Stories260k Stories260k.Primitives Stories260k.Netlist Stories260k.Spec
open Stories260k.Generated.Service Stories260k.Generated.ObserverContacts Stories260k.Generated.RomData
open Stories260k.Observer
open Stories260k.Proof.Monotonicity Stories260k.Proof.AssertedReset
open Stories260k.Proof.ConeEngine Stories260k.Proof.ArithCommon Stories260k.Proof.ArithCones
open Stories260k.Proof.ServiceCones Stories260k.Proof.ServiceWrapper Stories260k.Proof.ServiceRefinement
open Stories260k.Proof.RomBinding
open Stories260k.Proof.CoreControlCones Stories260k.Proof.CoreControl
open Stories260k.Proof.CorePlan Stories260k.Proof.CoreRanges
open Stories260k.Proof.CoreDatapathCones Stories260k.Proof.CoreDatapathMux
open Stories260k.Proof.CoreDatapathOps Stories260k.Proof.CoreDatapathSimple
open Stories260k.Proof.CoreDatapathDiv Stories260k.Proof.CoreDatapathMem
open Stories260k.Proof.MulUnit Stories260k.Proof.DivUnit Stories260k.Proof.RootUnit
open Stories260k.Proof.ExpUnit
open Stories260k.Proof.CoreObserverCommon Stories260k.Proof.CoreObserverReads
open Stories260k.Proof.CoreObserver Stories260k.Proof.CoreStepBridge

/-! ## 1. State-Shape Preservation (`stepSeqEdge_shape`, `evalObservedRise_shape`) -/

theorem stepSeqEdge_shape (net : Netlist) (hwf : NetlistDspWellFormed net)
    (roms : Array (Array Nat)) {st : CircuitState} (hsh : StateShape net st)
    (preW : Array Bit4) :
    StateShape net (stepSeqEdge net roms st preW false) := by
  have fin_getElem! : ∀ {α : Type} [Inhabited α] (a : Array α) (i : Fin a.size),
      a[i]! = a[i.val] := fun a i => getElem!_pos a i.val i.isLt
  rcases hsh with ⟨_, hRamSz, hRamEl, hPromSz, hPromEl, hSdpbSz, hSdpbEl, hSdpxSz, hSdpxEl, hDspSz, hDspEl⟩
  unfold StateShape stepSeqEdge
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨by simp, by simp, ?_, by simp, ?_, by simp, ?_, by simp, ?_, by simp, ?_⟩
  · intro i h1
    have h2 : i < net.ram16s.size := by simpa using h1
    simp only [Array.getElem_ofFn, fin_getElem! net.ram16s ⟨i, h2⟩]
    have hi : i < st.ram16s.size := hRamSz ▸ h2
    have hprev : (st.ram16s.getD i (Bit4.allX 64)).size = 64 := by
      simp only [Array.getD, hi, ↓reduceDIte]; exact hRamEl i hi
    exact ram16Write_size _ hprev _ _ _
  · intro i h1 h2
    simp only [Array.getElem_ofFn, fin_getElem! net.proms ⟨i, h2⟩]
    have hi : i < st.promBps.size := hPromSz ▸ h2
    have hprev : (st.promBps.getD i (Bit4.allX net.proms[i].bitWidth)).size = net.proms[i].bitWidth := by
      simp only [Array.getD, hi, ↓reduceDIte]; exact hPromEl i hi h2
    exact promNext_size _ _ _ hprev _ _ _
  · intro i h1 h2
    simp only [Array.getElem_ofFn, fin_getElem! net.sdpbs ⟨i, h2⟩]
    have hi : i < st.sdpbs.size := hSdpbSz ▸ h2
    have hprev := hSdpbEl i hi h2
    have hm : (st.sdpbs.getD i (sdpbAllX net.sdpbs[i].bitWidth)).mem.size = 16384 := by
      simp only [Array.getD, hi, ↓reduceDIte]; exact hprev.1
    have hbp : (st.sdpbs.getD i (sdpbAllX net.sdpbs[i].bitWidth)).bpReg.size = net.sdpbs[i].bitWidth := by
      simp only [Array.getD, hi, ↓reduceDIte]; exact hprev.2
    exact ⟨sdpbNext_mem_size _ _ hm _ _ _ _ _ _, sdpbNext_bp_size _ _ hbp _ _ _ _ _ _⟩
  · intro i h1
    have h2 : i < net.sdpx9bs.size := by simpa using h1
    simp only [Array.getElem_ofFn, fin_getElem! net.sdpx9bs ⟨i, h2⟩]
    have hi : i < st.sdpx9bs.size := hSdpxSz ▸ h2
    have hprev := hSdpxEl i hi
    have hm : (st.sdpx9bs.getD i sdpx9bAllX).mem.size = 18432 := by
      simp only [Array.getD, hi, ↓reduceDIte]; exact hprev.1
    have hbp : (st.sdpx9bs.getD i sdpx9bAllX).bpReg.size = 9 := by
      simp only [Array.getD, hi, ↓reduceDIte]; exact hprev.2
    exact ⟨sdpx9bNext_mem_size _ hm _ _ _ _ _ _, sdpx9bNext_bp_size _ hbp _ _ _ _ _ _⟩
  · intro i h1 h2
    simp only [Array.getElem_ofFn, fin_getElem! net.dsps ⟨i, h2⟩]
    have hi : i < st.dsps.size := hDspSz ▸ h2
    have hprev := hDspEl i hi h2
    have ha : (st.dsps.getD i (dspAllX net.dsps[i].wa net.dsps[i].wb)).regA.size = net.dsps[i].wa := by
      simp only [Array.getD, hi, ↓reduceDIte]; exact hprev.1
    have hb : (st.dsps.getD i (dspAllX net.dsps[i].wa net.dsps[i].wb)).regB.size = net.dsps[i].wb := by
      simp only [Array.getD, hi, ↓reduceDIte]; exact hprev.2
    have hwfI := hwf i h2
    exact dspNext_sizes _ _ _ ha hb _ _ _ _ (by simp [getWires, hwfI.1]) (by simp [getWires, hwfI.2])

theorem evalObservedRise_shape (net : Netlist) (hwf : NetlistDspWellFormed net)
    (roms : Array (Array Nat)) {st : CircuitState} (hsh : StateShape net st)
    (inputs : Array (WireId × Bit4)) :
    StateShape net (evalObservedRise net roms st inputs).1 := by
  unfold evalObservedRise
  dsimp only
  have h1 : StateShape net (evalCombWithInputs net st inputs).1 := by
    unfold evalCombWithInputs; exact applyAsyncPass_shape net hsh _
  have h2 := stepSeqEdge_shape net hwf roms h1 (evalCombWithInputs net st inputs).2
  unfold evalCombWithInputs
  exact applyAsyncPass_shape net h2 _

/-! ## 2. Full Hardware-to-Spec Simulation Relation (`CoreServiceRel`) -/

/-- `tape_ram` (`st.sdpx9bs[0]`) bypass register matches `(tv, tk)`. -/
def TapeBpHw (st : CircuitState) (tv : BitVec 9) (tk : Bool) : Prop :=
  tk = true → ∀ b < 9, (st.sdpx9bs.getD 0 sdpx9bAllX).bpReg.getD b .x = Bit4.ofBool (tv.getLsbD b)

/-- Persistent KV-cache validity maintained across idle periods between `STEP` requests. -/
def IdleKvInv (cached : Nat) (ram : RamState) (written : Addr → Bool) : Prop :=
  ∀ e < 5, ∀ p < cached, ∀ m < 32,
    written (.idx3 .kc e p m) = true ∧ fitsSigned 16 (ram (.idx3 .kc e p m)) ∧
    written (.idx3 .vc e p m) = true ∧ fitsSigned 16 (ram (.idx3 .vc e p m))

/-- Concrete witness state of all hardware sub-units tracked by `CoreServiceRel`. -/
structure CoreServiceWitness where
  r         : RxRegs
  sv        : SvcTxRegs
  c         : CoreCtrlRegs
  e         : ExpRegs
  rt        : RootRegs
  dv        : DivRegs
  ml        : MulRegs
  written   : Addr → Bool
  lat       : CoreReadLatches
  simpleVal : BitVec 64
  simpleK   : Bool
  wromBank  : BitVec 4

/-- Full simulation invariant between the 16,102-wire `serviceNetlist` `CircuitState`,
    abstract `Spec.ServiceState`, and `ObserverGhost`. -/
structure CoreServiceInv (st : CircuitState) (sp : ServiceState) (ghost : ObserverGhost)
    (w : CoreServiceWitness) : Prop where
  hRxHw     : RxHwState st w.r
  hSvcHw    : SvcTxHwState st w.sv
  hCtrlHw   : CoreCtrlHwState st w.c
  hExpHw    : ExpHwState st w.e
  hRootHw   : RootHwState st w.rt
  hDivHw    : DivHwState st w.dv
  hMulHw    : MulHwState st w.ml
  hMemHw    : CoreMemHwState st sp.ram w.written w.lat w.simpleVal w.simpleK w.wromBank
  hTapeBp   : TapeBpHw st w.lat.tape w.lat.tapeK
  hRxRef    : RxRefines w.r sp.rx
  hSvcRef   : SvcTxRefines w.sv (st.sdpx9bs.getD 0 sdpx9bAllX) sp
  hCtrlGood : CoreCtrlGood w.c sp.tape.length
  hPlan     : sp.plan = cursorPlan w.c
  hIndex    : sp.index = cursorIndex w.c
  hAge      : sp.age = w.c.age.toNat
  hTxIdle   : sp.tx.isSome = true → w.c.busy = false
  hTapeLt   : sp.tape.all (· < 512) = true
  hTokLt    : w.lat.token.toNat < 512
  hBusyTxn  : w.c.busy = true → w.c.age ≠ 0#7 → sp.txn = some (curTx w.c sp.ram sp.tape)
  hExecBusy : w.c.busy = true →
    CoreExecInv w.c.pc.toNat w.c.pos.toNat w.c.ell.toNat w.c.ii.toNat w.c.jj.toNat w.c.kk.toNat sp.ram w.written
  hExecIdle : w.c.busy = false →
    w.c.age = 0#7 ∧ BankWidthInv sp.ram w.written ∧ IdleKvInv sp.cached sp.ram w.written
  hLatInv   : LatchesInv w.c sp.ram sp.tape w.lat w.wromBank
  hExpInv   : ExpStateInv w.c (curTx w.c sp.ram sp.tape) w.e
  hRootInv  : RootStateInv w.c (curTx w.c sp.ram sp.tape) w.rt
  hDivInv   : DivStateInv w.c (curTx w.c sp.ram sp.tape) w.dv
  hMulInv   : MulStateInv w.c (curTx w.c sp.ram sp.tape) w.ml
  hSimpInv  : SimpleStateInv w.c (curTx w.c sp.ram sp.tape) w.simpleVal w.simpleK
  hGhostOwn : w.c.busy = true → ghost.owner = some sp.owner
  hGhostIdl : w.c.busy = false → ghost = ObserverGhost.empty
  hGhostFet : w.c.busy = true → (w.c.age = 1#7 ∨ w.c.age = 2#7) →
    GhostFetchedInv w.c w.lat.token (dpArg0Spec w.c.pc w.lat) ghost.fetched
  hGhostNoLate : w.c.busy = true → w.c.age = 1#7 →
    (w.c.pc = 1#8 → ghost.fetched.find? (fun f => f.bank == ":weights") = none) ∧
    (isLutPc w.c.pc = true → ghost.fetched.find? (fun f => f.bank == ":exp") = none)

def CoreServiceRel (st : CircuitState) (sp : ServiceState) (ghost : ObserverGhost) : Prop :=
  ∃ w : CoreServiceWitness, CoreServiceInv st sp ghost w

/-! ## 3. Reset Establishment (`core_service_reset_establishes`) -/

private def checkDffZero (st : CircuitState) (idx : Nat) : Bool :=
  st.dffs.getD idx .x == .zero

private def checkDffArrZero (st : CircuitState) (idxs : Array Nat) : Bool :=
  idxs.all fun idx => st.dffs.getD idx .x == .zero

private def checkCoreReset (st : CircuitState) : Bool :=
  checkDffZero st ctrl_busy_dff &&
  checkDffZero st ctrl_fault_dff &&
  checkDffArrZero st ctrl_pc_dffs &&
  checkDffArrZero st ctrl_age_dffs &&
  checkDffArrZero st ctrl_pos_dffs &&
  checkDffArrZero st ctrl_lastq_dffs &&
  checkDffArrZero st ctrl_ell_dffs &&
  checkDffArrZero st ctrl_ii_dffs &&
  checkDffArrZero st ctrl_jj_dffs &&
  checkDffArrZero st ctrl_kk_dffs &&
  checkDffZero st exp_valid_dff &&
  checkDffZero st exp_range_dff &&
  checkDffZero st root_busy_dff &&
  checkDffZero st root_valid_dff &&
  checkDffArrZero st root_iter_dffs &&
  checkDffArrZero st root_rad_dffs &&
  checkDffArrZero st root_rem_dffs &&
  checkDffArrZero st root_root_dffs &&
  checkDffArrZero st root_res_dffs &&
  checkDffZero st div_busy_dff &&
  checkDffZero st div_neg_dff &&
  checkDffZero st div_dbz_dff &&
  checkDffZero st div_valid_dff &&
  checkDffZero st div_fault_dff &&
  checkDffArrZero st div_iter_dffs &&
  checkDffArrZero st div_divisor_dffs &&
  checkDffArrZero st div_divid_dffs &&
  checkDffArrZero st div_quot_dffs &&
  checkDffArrZero st div_rem_dffs &&
  checkDffArrZero st div_res_dffs

private theorem allX_core_reset_holds (rx : Bool) :
    checkCoreReset (evalObservedRise serviceNetlist serviceRoms (allXState serviceNetlist) (svcInputs false rx)).1 = true := by
  cases rx <;> native_decide

private theorem bit4_beq_zero {a : Bit4} (h : (a == .zero) = true) : a = .zero := by
  cases a <;> first | rfl | exact absurd h (by decide)

private theorem dffZero_of_check_mono {s1 s2 : CircuitState} (hle : StateLe s1 s2)
    (idx : Nat) (h : checkDffZero s1 idx = true) :
    s2.dffs.getD idx .x = Bit4.ofBool false := by
  have h0 : s1.dffs.getD idx .x = .zero := bit4_beq_zero h
  have hle' := arrayLe_getD hle.1 idx
  rw [h0] at hle'
  exact Bit4.eq_of_zero_le hle'

private theorem dffArrZero_of_check_mono {s1 s2 : CircuitState} (hle : StateLe s1 s2)
    (idxs : Array Nat) {n : Nat} (hsz : idxs.size = n) (h : checkDffArrZero s1 idxs = true) :
    dffBitsEq s2 idxs (0#n) := by
  intro k hk
  have hk' : k < idxs.size := by omega
  have h1 := Array.all_eq_true.mp h k hk'
  have hget : idxs.getD k 0 = idxs[k]'hk' := by simp [Array.getD, hk']
  have h0 : s1.dffs.getD (idxs.getD k 0) .x = .zero := by rw [hget]; exact bit4_beq_zero h1
  have hle' := arrayLe_getD hle.1 (idxs.getD k 0)
  rw [h0] at hle'
  have hz : (0#n).getLsbD k = false := by simp
  rw [hz]
  exact Bit4.eq_of_zero_le hle'

private theorem core_units_reset_establishes (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup)
    (rx : Bool) :
    let st1 := (evalObservedRise serviceNetlist serviceRoms powerup (svcInputs false rx)).1
    CoreCtrlHwState st1 coreCtrlReset ∧
    ExpHwState st1 expReset ∧
    RootHwState st1 rootReset ∧
    DivHwState st1 divReset := by
  have hmono := (evalObservedRise_mono serviceNetlist serviceNetlist_dsp_wf serviceRoms
    (allXState_le serviceNetlist powerup hsh) hsh (svcInputs false rx)).1
  have h := allX_core_reset_holds rx
  unfold checkCoreReset at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩,
    h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩
  refine ⟨⟨dffZero_of_check_mono hmono _ h1, dffZero_of_check_mono hmono _ h2,
           dffArrZero_of_check_mono hmono _ rfl h3, dffArrZero_of_check_mono hmono _ rfl h4,
           dffArrZero_of_check_mono hmono _ rfl h5, dffArrZero_of_check_mono hmono _ rfl h6,
           dffArrZero_of_check_mono hmono _ rfl h7, dffArrZero_of_check_mono hmono _ rfl h8,
           dffArrZero_of_check_mono hmono _ rfl h9, dffArrZero_of_check_mono hmono _ rfl h10⟩,
          ⟨dffZero_of_check_mono hmono _ h11, ofDual_x _ _, dffZero_of_check_mono hmono _ h12,
           fun hc => nomatch hc⟩,
          ⟨dffZero_of_check_mono hmono _ h13, dffZero_of_check_mono hmono _ h14,
           dffArrZero_of_check_mono hmono _ rfl h15, dffArrZero_of_check_mono hmono _ rfl h16,
           dffArrZero_of_check_mono hmono _ rfl h17, dffArrZero_of_check_mono hmono _ rfl h18,
           dffArrZero_of_check_mono hmono _ rfl h19⟩,
          ⟨dffZero_of_check_mono hmono _ h20, dffZero_of_check_mono hmono _ h21,
           dffZero_of_check_mono hmono _ h22, dffZero_of_check_mono hmono _ h23,
           dffZero_of_check_mono hmono _ h24, dffArrZero_of_check_mono hmono _ rfl h25,
           dffArrZero_of_check_mono hmono _ rfl h26, dffArrZero_of_check_mono hmono _ rfl h27,
           dffArrZero_of_check_mono hmono _ rfl h28, dffArrZero_of_check_mono hmono _ rfl h29,
           dffArrZero_of_check_mono hmono _ rfl h30⟩⟩

private def checkDff279Spec (net : Netlist) : Bool :=
  decide (279 < net.dffs.size) &&
  let d := net.dffs.getD 279 default
  d.kind == .dffre && d.negEdge == false && d.ce == 5271 && d.ctrl == 1241

private theorem dff279_spec_valid : checkDff279Spec serviceNetlist = true := by native_decide

private theorem array_getD_of_lt {α : Type} (a : Array α) (i : Nat) (d : α) (h : i < a.size) :
    a.getD i d = a[i]'h := by
  simp [Array.getD, h]

private theorem seedInputs_serviceInputs_eq_svcInputs (w : Array Bit4) (rst rx : Bool) :
    seedInputs w (AssertedReset.serviceInputs rst rx) = seedInputs w (svcInputs rst rx) := by
  unfold seedInputs AssertedReset.serviceInputs svcInputs wire_service_rst_n wire_uart_rx_d wire_core_clk
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil]
  have hset : ∀ (a : Array Bit4) (k : Nat) (v : Bit4),
      (if k < a.size then a.set! k v else a) = a.setIfInBounds k v := by
    intro a k v; simp only [Array.set!, Array.setIfInBounds]; split <;> rfl
  have hget : ∀ (a : Array Bit4) (k : Nat) (v : Bit4) (j : Nat) (hj : j < (a.setIfInBounds k v).size),
      (a.setIfInBounds k v)[j]'hj = if j = k then v else a[j]'(by simpa using hj) := by
    intro a k v j hj
    simp only [Array.setIfInBounds]
    split
    · rename_i hk
      by_cases hjk : j = k
      · subst hjk; simp
      · simp only [hjk, ↓reduceIte]
        exact Array.getElem_set_ne hk (by simpa using hj) (Ne.symm hjk)
    · rename_i hk
      have hjk : j ≠ k := fun h => hk (h ▸ (by simpa using hj))
      simp [hjk]
  simp only [hset]
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [hget]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · by_cases hi1' : i = 1
      · subst hi1'; simp
      · by_cases hi2' : i = 2
        · subst hi2'; simp
        · simp [hi0, hi1', hi2']

private theorem evalCombWithInputs_serviceInputs_eq_svcInputs (net : Netlist) (st : CircuitState)
    (rst rx : Bool) :
    evalCombWithInputs net st (AssertedReset.serviceInputs rst rx) = evalCombWithInputs net st (svcInputs rst rx) := by
  unfold evalCombWithInputs
  rw [seedInputs_serviceInputs_eq_svcInputs]

theorem evalObservedRise_serviceInputs_eq_svcInputs (net : Netlist) (roms : Array (Array Nat))
    (st : CircuitState) (rst rx : Bool) :
    evalObservedRise net roms st (AssertedReset.serviceInputs rst rx) = evalObservedRise net roms st (svcInputs rst rx) := by
  unfold evalObservedRise
  rw [evalCombWithInputs_serviceInputs_eq_svcInputs]
  dsimp only
  rw [evalCombWithInputs_serviceInputs_eq_svcInputs]

private theorem applyAsyncPass_dff_of_dffre (net : Netlist) (st : CircuitState) (w : Array Bit4)
    (idx : Nat) (hlt : idx < net.dffs.size) (hkind : (net.dffs[idx]'hlt).kind = .dffre) :
    (applyAsyncPass net st w).dffs.getD idx .x = st.dffs.getD idx .x := by
  unfold applyAsyncPass
  rw [array_getD_of_lt _ _ _ (by simp [hlt])]
  simp only [Array.getElem_ofFn]
  have hget : net.dffs[(⟨idx, hlt⟩ : Fin net.dffs.size)]! = net.dffs[idx]'hlt := getElem!_pos net.dffs idx hlt
  rw [hget, hkind]

private theorem evalObservedRise_dff_preserved_of_dffre (net : Netlist) (roms : Array (Array Nat))
    (powerup : CircuitState) (inputs : Array (WireId × Bit4))
    (idx : Nat) (hlt : idx < net.dffs.size)
    (hk : (net.dffs[idx]'hlt).kind = .dffre)
    (hneg : (net.dffs[idx]'hlt).negEdge = false)
    (b1 : Bool) (hinit : powerup.dffs.getD idx .x = Bit4.ofBool b1)
    (hce0 : (evalObservedRise net roms powerup inputs).2.1.getD (net.dffs[idx]'hlt).ce .x = .zero)
    (hctrl0 : (evalObservedRise net roms powerup inputs).2.1.getD (net.dffs[idx]'hlt).ctrl .x = .zero) :
    (evalObservedRise net roms powerup inputs).1.dffs.getD idx .x = Bit4.ofBool b1 := by
  unfold evalObservedRise at hce0 hctrl0 ⊢
  dsimp only at hce0 hctrl0 ⊢
  have hlow : (evalCombWithInputs net powerup inputs).1.dffs.getD idx .x = Bit4.ofBool b1 := by
    unfold evalCombWithInputs
    exact (applyAsyncPass_dff_of_dffre net powerup _ idx hlt hk).trans hinit
  have hpost : (evalCombWithInputs net
      (stepSeqEdge net roms (evalCombWithInputs net powerup inputs).1
        (evalCombWithInputs net powerup inputs).2 false) inputs).1.dffs.getD idx .x =
      (stepSeqEdge net roms (evalCombWithInputs net powerup inputs).1
        (evalCombWithInputs net powerup inputs).2 false).dffs.getD idx .x := by
    unfold evalCombWithInputs
    exact applyAsyncPass_dff_of_dffre net _ _ idx hlt hk
  rw [hpost]
  unfold stepSeqEdge
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [array_getD_of_lt _ _ _ (by simp [hlt])]
  have hget : net.dffs[(⟨idx, hlt⟩ : Fin net.dffs.size)]! = net.dffs[idx]'hlt := getElem!_pos net.dffs idx hlt
  simp only [Array.getElem_ofFn, hget, hneg, beq_self_eq_true, ↓reduceIte,
             hk, hlow, hce0, hctrl0]
  cases b1 <;> rfl

private theorem dff279_preserved_on_reset (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup)
    (b1 : Bool) (h279 : powerup.dffs.getD 279 .x = Bit4.ofBool b1) (rx : Bool) :
    (evalObservedRise serviceNetlist serviceRoms powerup (svcInputs false rx)).1.dffs.getD 279 .x =
      Bit4.ofBool b1 := by
  have hchk : ∀ (net : Netlist), checkDff279Spec net = true →
      ∃ (hlt : 279 < net.dffs.size),
        (net.dffs[279]'hlt).kind = .dffre ∧
        (net.dffs[279]'hlt).negEdge = false ∧
        (net.dffs[279]'hlt).ce = 5271 ∧
        (net.dffs[279]'hlt).ctrl = 1241 := by
    intro net h
    unfold checkDff279Spec at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨hlt, ⟨⟨⟨hk, hneg⟩, hce⟩, hctrl⟩⟩
    have hget : net.dffs.getD 279 default = net.dffs[279]'hlt := by simp [Array.getD, hlt]
    rw [hget] at hk hneg hce hctrl
    have hk' : (net.dffs[279]'hlt).kind = .dffre := by
      cases hkd : (net.dffs[279]'hlt).kind <;> rw [hkd] at hk <;> first | rfl | cases hk
    exact ⟨hlt, hk', hneg, hce, hctrl⟩
  rcases hchk serviceNetlist dff279_spec_valid with ⟨hlt, hk, hneg, hce, hctrl⟩
  have h5271 : (evalObservedRise serviceNetlist serviceRoms powerup (svcInputs false rx)).2.1.getD 5271 .x = .zero := by
    rw [← evalObservedRise_serviceInputs_eq_svcInputs]
    have hsil := s14_asserted_reset_all_47_lanes_silent powerup hsh rx
    unfold all47LanesSilent at hsil
    have h4 := Array.all_eq_true.mp hsil 4 (by rw [observerLanes_size]; omega)
    simp only [Bool.and_eq_true] at h4
    have hre4 : (observerLanes[4]'(by rw [observerLanes_size]; omega)).re = .wire 5271 := rfl
    rw [hre4, evalProbeBit_wire] at h4
    exact bit4_beq_zero h4.1
  have h1241 : (evalObservedRise serviceNetlist serviceRoms powerup (svcInputs false rx)).2.1.getD 1241 .x = .zero := by
    have hpreEq : ∀ (net : Netlist) (roms : Array (Array Nat)) (st : CircuitState) (inp : Array (WireId × Bit4)),
        (evalObservedRise net roms st inp).2.1 =
          evalCombAll net (evalCombWithInputs net st inp).1 (seedAll net (evalCombWithInputs net st inp).1 inp) := by
      intro net roms st inp
      unfold evalObservedRise evalCombWithInputs seedAll
      rfl
    rw [hpreEq]
    exact wire_1241_zero _ false rx
  exact evalObservedRise_dff_preserved_of_dffre serviceNetlist serviceRoms powerup (svcInputs false rx)
    279 hlt hk hneg b1 h279 (by rw [hce]; exact h5271) (by rw [hctrl]; exact h1241)

/-- **Unconditional Reset Establishment**:
    One asserted-reset rising edge `(false, rx)` from ANY arbitrary 4-state cold power-up state
    with 2-state `dff 279` establishes `CoreServiceRel` at `(tpReset, ObserverGhost.empty)`! -/
theorem core_service_reset_establishes (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup)
    (b1 : Bool) (h279 : powerup.dffs.getD 279 .x = Bit4.ofBool b1) (rx : Bool) :
    CoreServiceRel (evalObservedRise serviceNetlist serviceRoms powerup (svcInputs false rx)).1
      tpReset ObserverGhost.empty := by
  let st1 := (evalObservedRise serviceNetlist serviceRoms powerup (svcInputs false rx)).1
  have hsh1 : StateShape serviceNetlist st1 :=
    evalObservedRise_shape serviceNetlist serviceNetlist_dsp_wf serviceRoms hsh (svcInputs false rx)
  have hRxSvc := rxSvcTx_reset_establishes powerup hsh rx
  have hCore := core_units_reset_establishes powerup hsh rx
  have h279' := dff279_preserved_on_reset powerup hsh b1 h279 rx
  have hSdpx0 : 0 < serviceNetlist.sdpx9bs.size := by native_decide
  have hSdpxSz := hsh1.2.2.2.2.2.2.2.2.1 0 (by rw [hsh1.2.2.2.2.2.2.2.1]; exact hSdpx0)
  have hSdpxGet : st1.sdpx9bs.getD 0 sdpx9bAllX = st1.sdpx9bs[0]'(by rw [hsh1.2.2.2.2.2.2.2.1]; exact hSdpx0) := by
    simp [Array.getD, hsh1.2.2.2.2.2.2.2.1, hSdpx0]
  have hSdpxMem : (st1.sdpx9bs.getD 0 sdpx9bAllX).mem.size = 18432 := by rw [hSdpxGet]; exact hSdpxSz.1
  have hSdpxBp : (st1.sdpx9bs.getD 0 sdpx9bAllX).bpReg.size = 9 := by rw [hSdpxGet]; exact hSdpxSz.2
  refine ⟨⟨rxReset, svcTxReset, coreCtrlReset, expReset, rootReset, divReset, mulCold,
           fun _ => false, coldReadLatches b1, 0#64, false, 0#4⟩, ?_⟩
  exact {
    hRxHw     := hRxSvc.1
    hSvcHw    := hRxSvc.2
    hCtrlHw   := hCore.1
    hExpHw    := hCore.2.1
    hRootHw   := hCore.2.2.1
    hDivHw    := hCore.2.2.2
    hMulHw    := mul_cold_establishes st1
    hMemHw    := core_mem_reset_establishes st1 b1 h279'
    hTapeBp   := fun h => nomatch h
    hRxRef    := rxReset_refines
    hSvcRef   := svcTxReset_refines _ hSdpxMem hSdpxBp
    hCtrlGood := coreCtrlGood_reset 0
    hPlan     := rfl
    hIndex    := rfl
    hAge      := rfl
    hTxIdle   := fun h => nomatch h
    hTapeLt   := rfl
    hTokLt    := by simp [coldReadLatches]
    hBusyTxn  := fun h => nomatch h
    hExecBusy := fun h => nomatch h
    hExecIdle := fun _ => ⟨rfl, bankWidthInv_empty, fun _ _ _ hp => by simp [tpReset] at hp⟩
    hLatInv   := fun h => nomatch h
    hExpInv   := expStateInv_reset _
    hRootInv  := rootStateInv_reset _
    hDivInv   := divStateInv_reset _
    hMulInv   := mulStateInv_cold _
    hSimpInv  := simpleStateInv_cold _
    hGhostOwn := fun h => nomatch h
    hGhostIdl := fun _ => rfl
    hGhostFet := fun h => nomatch h
    hGhostNoLate := fun h => nomatch h
  }

/-! ## 4. Hardware Wire-Projection Helpers -/

private theorem wireBitsEq_of_dffBitsEq_range {n : Nat} (specs : Array DffPinSpec)
    (hval : checkDffSpecs serviceNetlist specs = true)
    (idxs wids : Array Nat) (off : Nat) (bv : BitVec n)
    (hmatch : (Array.ofFn (n := n) fun k =>
      decide (off + k.val < specs.size) &&
      ((specs.getD (off + k.val) default).idx == idxs.getD k.val 0) &&
      ((specs.getD (off + k.val) default).q == wids.getD k.val 0)).all id = true)
    (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (hdff : dffBitsEq st idxs bv) :
    wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) wids bv := by
  intro k hk
  have h1 := Array.all_eq_true.mp hmatch k (by simpa using hk)
  simp only [Array.getElem_ofFn, id_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  rcases h1 with ⟨⟨hlt, hidx⟩, hq⟩
  have hspec := dffSpec_q_wire specs hval (off + k) hlt st hsh rst rx
  have hget : specs[off + k]'hlt = specs.getD (off + k) default := by simp [Array.getD, hlt]
  rw [hget, hidx, hq] at hspec
  exact hspec.trans (hdff k hk)

private theorem wireBitsDual_of_dffBitsDual_range {n : Nat} (specs : Array DffPinSpec)
    (hval : checkDffSpecs serviceNetlist specs = true)
    (idxs wids : Array Nat) (off : Nat) (bv : BitVec n) (kn : Bool)
    (hmatch : (Array.ofFn (n := n) fun k =>
      decide (off + k.val < specs.size) &&
      ((specs.getD (off + k.val) default).idx == idxs.getD k.val 0) &&
      ((specs.getD (off + k.val) default).q == wids.getD k.val 0)).all id = true)
    (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (hdff : dffBitsDual st idxs bv kn) :
    wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) wids bv kn := by
  intro k hk
  have h1 := Array.all_eq_true.mp hmatch k (by simpa using hk)
  simp only [Array.getElem_ofFn, id_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  rcases h1 with ⟨⟨hlt, hidx⟩, hq⟩
  have hspec := dffSpec_q_wire specs hval (off + k) hlt st hsh rst rx
  have hget : specs[off + k]'hlt = specs.getD (off + k) default := by simp [Array.getD, hlt]
  rw [hget, hidx, hq] at hspec
  rw [hspec]
  exact hdff k hk

private theorem ctrl_q_wires (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (c : CoreCtrlRegs) (hctrl : CoreCtrlHwState st c) :
    let W := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))
    W.getD 93 .x = Bit4.ofBool c.busy ∧
    W.getD 2541 .x = Bit4.ofBool c.fault ∧
    wireBitsEq W ctrlPcWires c.pc ∧
    wireBitsEq W ctrlAgeWires c.age ∧
    wireBitsEq W #[951, 952, 947, 5174, 940, 936, 932] c.pos ∧
    wireBitsEq W #[282, 283, 284] c.ell ∧
    wireBitsEq W ctrlIiWires c.ii := by
  intro W
  rcases hctrl with ⟨hb, hf, hpc, hage, hpos, _, hell, hii, _, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (dffSpec_q_wire coreCtrlDffs coreCtrlDffs_valid 0 (by decide) st hsh rst rx).trans hb
  · exact (dffSpec_q_wire coreCtrlDffs coreCtrlDffs_valid 1 (by decide) st hsh rst rx).trans hf
  · exact wireBitsEq_of_dffBitsEq_range coreCtrlDffs coreCtrlDffs_valid ctrl_pc_dffs ctrlPcWires 2 c.pc (by native_decide) st hsh rst rx hpc
  · exact wireBitsEq_of_dffBitsEq_range coreCtrlDffs coreCtrlDffs_valid ctrl_age_dffs ctrlAgeWires 10 c.age (by native_decide) st hsh rst rx hage
  · exact wireBitsEq_of_dffBitsEq_range coreCtrlDffs coreCtrlDffs_valid ctrl_pos_dffs #[951, 952, 947, 5174, 940, 936, 932] 17 c.pos (by native_decide) st hsh rst rx hpos
  · exact wireBitsEq_of_dffBitsEq_range coreCtrlDffs coreCtrlDffs_valid ctrl_ell_dffs #[282, 283, 284] 31 c.ell (by native_decide) st hsh rst rx hell
  · exact wireBitsEq_of_dffBitsEq_range coreCtrlDffs coreCtrlDffs_valid ctrl_ii_dffs ctrlIiWires 34 c.ii (by native_decide) st hsh rst rx hii

private theorem root_q_wires (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (rt : RootRegs) (hroot : RootHwState st rt) :
    let W := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))
    W.getD 2532 .x = Bit4.ofBool rt.busy ∧
    W.getD 2533 .x = Bit4.ofBool rt.valid ∧
    wireBitsEq W rootResWires rt.res ∧
    wireBitsEq W rootRadQWiresObs rt.rad := by
  intro W
  rcases hroot with ⟨hb, hv, _, hrad, _, _, hres⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (dffSpec_q_wire rootDffs rootDffs_valid 0 (by native_decide) st hsh rst rx).trans hb
  · exact (dffSpec_q_wire rootDffs rootDffs_valid 1 (by native_decide) st hsh rst rx).trans hv
  · exact wireBitsEq_of_dffBitsEq_range rootDffs rootDffs_valid root_res_dffs rootResWires 121 rt.res (by native_decide) st hsh rst rx hres
  · exact wireBitsEq_of_dffBitsEq_range rootDffs rootDffs_valid root_rad_dffs rootRadQWiresObs 7 rt.rad (by native_decide) st hsh rst rx hrad

private theorem div_q_wires (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (dv : DivRegs) (hdiv : DivHwState st dv) :
    let W := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))
    W.getD 3866 .x = Bit4.ofBool dv.busy ∧
    W.getD 6347 .x = Bit4.ofBool dv.neg ∧
    W.getD 7119 .x = Bit4.ofBool dv.dbz ∧
    W.getD 3865 .x = Bit4.ofBool dv.valid ∧
    W.getD 3867 .x = Bit4.ofBool dv.fault ∧
    wireBitsEq W divQuotWires dv.res ∧
    wireBitsEq W divDivisQWiresObs dv.divis ∧
    wireBitsEq W divDividQWiresObs dv.divid := by
  intro W
  rcases hdiv with ⟨hb, hn, hdbz, hv, hf, _, hdivis, hdivid, _, _, hres⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (dffSpec_q_wire divCtrlDffs divCtrlDffs_valid 0 (by decide) st hsh rst rx).trans hb
  · exact (dffSpec_q_wire divCtrlDffs divCtrlDffs_valid 1 (by decide) st hsh rst rx).trans hn
  · exact (dffSpec_q_wire divDivisorDffs divDivisorDffs_valid 0 (by decide) st hsh rst rx).trans hdbz
  · exact (dffSpec_q_wire divCtrlDffs divCtrlDffs_valid 2 (by decide) st hsh rst rx).trans hv
  · exact (dffSpec_q_wire divCtrlDffs divCtrlDffs_valid 3 (by decide) st hsh rst rx).trans hf
  · exact wireBitsEq_of_dffBitsEq_range divOutDffs divOutDffs_valid div_res_dffs divQuotWires 0 dv.res (by native_decide) st hsh rst rx hres
  · exact wireBitsEq_of_dffBitsEq_range divDivisorDffs divDivisorDffs_valid div_divisor_dffs divDivisQWiresObs 1 dv.divis (by native_decide) st hsh rst rx hdivis
  · exact wireBitsEq_of_dffBitsEq_range divDividendDffs divDividendDffs_valid div_divid_dffs divDividQWiresObs 0 dv.divid (by native_decide) st hsh rst rx hdivid

private theorem mul_q_wires (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (ml : MulRegs) (hmul : MulHwState st ml) :
    let W := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))
    wireBitsDual W mulAccQWires ml.acc ml.accKnown ∧
    wireBitsDual W macValWires ml.mac ml.macKnown := by
  intro W
  rcases hmul with ⟨hacc, _, hmac, _, _⟩
  exact ⟨wireBitsDual_of_dffBitsDual_range mulDffs mulDffs_valid mul_acc_dffs mulAccQWires 0 ml.acc ml.accKnown (by native_decide) st hsh rst rx hacc,
         wireBitsDual_of_dffBitsDual_range mulDffs mulDffs_valid mul_mac_dffs macValWires 128 ml.mac ml.macKnown (by native_decide) st hsh rst rx hmac⟩

private theorem tapeBpHw_to_wireBitsDual (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (tv : BitVec 9) (tk : Bool) (h : TapeBpHw st tv tk) :
    wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) tapeRdWires tv tk := by
  cases tk
  · exact wireBitsDual_false _ _ _
  · apply wireBitsDual_of_eq
    intro k hk
    exact (sdpx9b0_dout_eq st hsh rst rx k hk).trans (h rfl k hk)

/-! ## 5. Pure-Lean Arithmetic & Schedule Helper Lemmas -/

private theorem active_coreStepOk (c : CoreCtrlRegs) (ram : RamState) (written : Addr → Bool) (tape : List Nat)
    (htape : tape.all (· < 512) = true)
    (hg : CoreCtrlGood c tape.length) (_hbusy : c.busy = true)
    (hinv : CoreExecInv c.pc.toNat c.pos.toNat c.ell.toNat c.ii.toNat c.jj.toNat c.kk.toNat ram written) :
    CoreStepOk c.pc.toNat written (curTx c ram tape) := by
  have hpcBv : BitVec.ofNat 8 c.pc.toNat = c.pc := BitVec.eq_of_toNat_eq (by simp)
  have hposBv : BitVec.ofNat 7 c.pos.toNat = c.pos := BitVec.eq_of_toNat_eq (by simp)
  have hstep := coreExecInv_step c.pc.toNat c.pos.toNat c.lastQ.toNat c.ell.toNat c.ii.toNat c.jj.toNat c.kk.toNat
    ram written tape htape hg.2.1 c.pos.isLt hg.2.2.1
    (by rw [hpcBv]; exact hg.2.2.2.1)
    (by rw [hpcBv, hposBv]; exact hg.2.2.2.2.1)
    (by rw [hpcBv]; exact hg.2.2.2.2.2.1)
    hinv
  exact hstep.1

private theorem coreCtrlGood_bvBounds {c : CoreCtrlRegs} {len : Nat} (hg : CoreCtrlGood c len) :
    c.pc < 104#8 ∧ c.ell < 5#3 ∧
    c.ii.zeroExtend 10 < pcNi c.pc ∧
    c.jj.zeroExtend 10 < pcNj c.pc c.pos ∧
    c.kk.zeroExtend 10 < pcNk c.pc := by
  rcases hg with ⟨_, hpc, hell, hii, hjj, hkk, _, _⟩
  refine ⟨BitVec.lt_def.mpr hpc, BitVec.lt_def.mpr hell, ?_, ?_, ?_⟩
  · rw [BitVec.lt_def, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.ii.isLt; omega)]; exact hii
  · rw [BitVec.lt_def, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.jj.isLt; omega)]; exact hjj
  · rw [BitVec.lt_def, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.kk.isLt; omega)]; exact hkk

private theorem tape_getD_lt512 {tape : List Nat} (ht : tape.all (· < 512) = true) (pos : Nat) :
    tape.getD pos 0 < 512 := by
  unfold List.getD
  cases h : tape[pos]? with
  | none => decide
  | some v =>
    have hmem : v ∈ tape := List.mem_of_getElem? h
    exact decide_eq_true_eq.mp (List.all_eq_true.mp ht v hmem)

private theorem isMulOnlyPc_eq_isMulPc (pc : BitVec 8) (hpc : pc < 104#8) :
    isMulOnlyPc pc = isMulPc pc := by
  have hall : ∀ p : Fin 104, isMulOnlyPc (BitVec.ofNat 8 p.val) = isMulPc (BitVec.ofNat 8 p.val) := by native_decide
  have hbv : BitVec.ofNat 8 pc.toNat = pc := BitVec.eq_of_toNat_eq (by simp)
  have h := hall ⟨pc.toNat, hpc⟩
  rw [hbv] at h

private theorem isFastPc_eq_simple (pc : BitVec 8) (hpc : pc < 104#8) :
    CoreControl.isFastPc pc = CoreDatapathSimple.isFastPc pc := by
  have hall : ∀ p : Fin 104, CoreControl.isFastPc (BitVec.ofNat 8 p.val) = CoreDatapathSimple.isFastPc (BitVec.ofNat 8 p.val) := by native_decide
  have hbv : BitVec.ofNat 8 pc.toNat = pc := BitVec.eq_of_toNat_eq (by simp)
  have h := hall ⟨pc.toNat, hpc⟩
  rw [hbv] at h

private theorem argVal_eq_getD (i : Nat) (args : List (Option Addr × Int)) :
    argVal i args = (args.getD i (none, 0)).2 := by
  induction i generalizing args with
  | zero => cases args <;> rfl
  | succ i ih => cases args with | nil => rfl | cons _ rest => simp [argVal, ih]

private theorem curTx_div_bounds (c : CoreCtrlRegs) (ram : RamState) (written : Addr → Bool) (tape : List Nat)
    (hdiv : isDivPc c.pc = true) (hStepOk : CoreStepOk c.pc.toNat written (curTx c ram tape)) :
    let tx := curTx c ram tape
    (argVal 0 tx.args).natAbs < 2 ^ 63 ∧ 0 < argVal 1 tx.args ∧ argVal 1 tx.args < 2 ^ 63 ∧
    tx.val = tpRound (argVal 0 tx.args) (argVal 1 tx.args) := by
  have hpcLt : c.pc.toNat < 104 := by revert hdiv; generalize c.pc = p; revert p; decide
  have hall : ∀ p : Fin 104, isDivPc (BitVec.ofNat 8 p.val) = true → (pcInstr p.val).op = .div := by native_decide
  have hbv : BitVec.ofNat 8 c.pc.toNat = c.pc := BitVec.eq_of_toNat_eq (by simp)
  have hop : (pcInstr c.pc.toNat).op = .div := hall ⟨c.pc.toNat, hpcLt⟩ (by simpa [hbv] using hdiv)
  have htxOp : (curTx c ram tape).op = .div := (curTx_op c ram tape).trans hop
  have hok := hStepOk.2.2
  rw [htxOp] at hok
  have hval : (curTx c ram tape).val = tpRound (argVal 0 (curTx c ram tape).args) (argVal 1 (curTx c ram tape).args) := by
    unfold curTx tpTransaction; dsimp only; rw [hop]; simp only [tpValue, argVal_eq_getD]
  exact ⟨hok.1, hok.2.1, hok.2.2.1, hval⟩

private theorem curTx_root_bounds (c : CoreCtrlRegs) (ram : RamState) (written : Addr → Bool) (tape : List Nat)
    (hroot : isRootPc c.pc = true) (hStepOk : CoreStepOk c.pc.toNat written (curTx c ram tape)) :
    let tx := curTx c ram tape
    0 ≤ argVal 0 tx.args ∧ argVal 0 tx.args < 35184372088832 ∧
    tx.val = tpIsqrt (argVal 0 tx.args) := by
  have hpcLt : c.pc.toNat < 104 := by revert hroot; generalize c.pc = p; revert p; decide
  have hall : ∀ p : Fin 104, isRootPc (BitVec.ofNat 8 p.val) = true → (pcInstr p.val).op = .isqrt := by native_decide
  have hbv : BitVec.ofNat 8 c.pc.toNat = c.pc := BitVec.eq_of_toNat_eq (by simp)
  have hop : (pcInstr c.pc.toNat).op = .isqrt := hall ⟨c.pc.toNat, hpcLt⟩ (by simpa [hbv] using hroot)
  have htxOp : (curTx c ram tape).op = .isqrt := (curTx_op c ram tape).trans hop
  have hok := hStepOk.2.2
  rw [htxOp] at hok
  have hval : (curTx c ram tape).val = tpIsqrt (argVal 0 (curTx c ram tape).args) := by
    unfold curTx tpTransaction; dsimp only; rw [hop]; simp only [tpValue, argVal_eq_getD]
  exact ⟨hok.1, hok.2, hval⟩

private theorem curTx_exp_bounds (c : CoreCtrlRegs) (ram : RamState) (written : Addr → Bool) (tape : List Nat)
    (hlut : isLutPc c.pc = true) (hStepOk : CoreStepOk c.pc.toNat written (curTx c ram tape)) :
    let tx := curTx c ram tape
    fitsSigned 64 (argVal 0 tx.args) ∧
    tx.val = netlistRomFn .exp 0 0 (max 0 (min 4096 (argVal 0 tx.args))).toNat ∧
    tx.val = argVal 1 tx.args ∧
    1 ≤ tx.val ∧ tx.val ≤ 1073741824 := by
  have hpcLt : c.pc.toNat < 104 := by revert hlut; generalize c.pc = p; revert p; decide
  have hall : ∀ p : Fin 104, isLutPc (BitVec.ofNat 8 p.val) = true → (pcInstr p.val).op = .lut ∧ (pcInstr p.val).args.length = 1 := by native_decide
  have hbv : BitVec.ofNat 8 c.pc.toNat = c.pc := BitVec.eq_of_toNat_eq (by simp)
  rcases hall ⟨c.pc.toNat, hpcLt⟩ (by simpa [hbv] using hlut) with ⟨hop, hlen1⟩
  have htxOp : (curTx c ram tape).op = .lut := (curTx_op c ram tape).trans hop
  have hok := hStepOk.2.2
  rw [htxOp] at hok
  have hval : (curTx c ram tape).val = netlistRomFn .exp 0 0 (max 0 (min 4096 (argVal 0 (curTx c ram tape).args))).toNat ∧
      (curTx c ram tape).val = argVal 1 (curTx c ram tape).args := by
    unfold curTx tpTransaction; dsimp only; rw [hop]
    cases hargs : tpEvalArgs (pcInstr c.pc.toNat).args (ctrlEnv c) ram netlistRomFn tape with
    | nil =>
      have := congrArg List.length hargs; simp [tpEvalArgs, hlen1] at this
    | cons a0 rest =>
      cases rest with
      | cons _ _ =>
        have := congrArg List.length hargs; simp [tpEvalArgs, hlen1] at this
      | nil =>
        simp [argVal, tpRead]
  exact ⟨hok.1, hval.1, hval.2, hok.2.1, hok.2.2⟩

private theorem curTx_mul_bounds (c : CoreCtrlRegs) (ram : RamState) (written : Addr → Bool) (tape : List Nat)
    (hmul : isMultiplyPc c.pc = true) (hStepOk : CoreStepOk c.pc.toNat written (curTx c ram tape)) :
    let tx := curTx c ram tape
    let genA := if isMulPc c.pc then argVal 0 tx.args else argVal 1 tx.args
    let genB := if isMulPc c.pc then argVal 1 tx.args else argVal 2 tx.args
    fitsSigned 47 genA ∧ fitsSigned 33 genB ∧
    (isW10Pc c.pc = true → fitsSigned 10 genA ∧ fitsSigned 16 genB) ∧
    tx.val = if isMulPc c.pc then genA * genB else if isMsubPc c.pc then argVal 0 tx.args - genA * genB else argVal 0 tx.args + genA * genB := by
  have hpcLt : c.pc.toNat < 104 := by revert hmul; generalize c.pc = p; revert p; decide
  have hall : ∀ p : Fin 104, isMultiplyPc (BitVec.ofNat 8 p.val) = true →
      (isMulPc (BitVec.ofNat 8 p.val) = true ∧ (pcInstr p.val).op = .mul ∧ isW10Pc (BitVec.ofNat 8 p.val) = false) ∨
      (isMulPc (BitVec.ofNat 8 p.val) = false ∧ isMsubPc (BitVec.ofNat 8 p.val) = true ∧ (pcInstr p.val).op = .msub ∧ isW10Pc (BitVec.ofNat 8 p.val) = false) ∨
      (isMulPc (BitVec.ofNat 8 p.val) = false ∧ isMsubPc (BitVec.ofNat 8 p.val) = false ∧ (pcInstr p.val).op = .mac) := by
    native_decide
  have hbv : BitVec.ofNat 8 c.pc.toNat = c.pc := BitVec.eq_of_toNat_eq (by simp)
  have hcases := hall ⟨c.pc.toNat, hpcLt⟩ (by simpa [hbv] using hmul)
  simp only [hbv] at hcases
  have hok := hStepOk.2.2
  rcases hcases with ⟨hm, hop, hnw⟩ | ⟨hnm, hms, hop, hnw⟩ | ⟨hnm, hnms, hop⟩
  · have htxOp : (curTx c ram tape).op = .mul := (curTx_op c ram tape).trans hop
    rw [htxOp] at hok
    have hval : (curTx c ram tape).val = argVal 0 (curTx c ram tape).args * argVal 1 (curTx c ram tape).args := by
      unfold curTx tpTransaction; dsimp only; rw [hop]; simp only [tpValue, argVal_eq_getD]
    simp only [hm, ↓reduceIte, hnw]
    exact ⟨hok.1, hok.2.1, (fun h => by cases h), hval⟩
  · have htxOp : (curTx c ram tape).op = .msub := (curTx_op c ram tape).trans hop
    rw [htxOp] at hok
    have hval : (curTx c ram tape).val = argVal 0 (curTx c ram tape).args - argVal 1 (curTx c ram tape).args * argVal 2 (curTx c ram tape).args := by
      unfold curTx tpTransaction; dsimp only; rw [hop]; simp only [tpValue, argVal_eq_getD]
    simp only [hnm, hms, Bool.false_eq_true, ↓reduceIte, hnw]
    exact ⟨hok.2.1, hok.2.2.1, (fun h => False.elim h), hval⟩
  · have htxOp : (curTx c ram tape).op = .mac := (curTx_op c ram tape).trans hop
    rw [htxOp] at hok
    have hval : (curTx c ram tape).val = argVal 0 (curTx c ram tape).args + argVal 1 (curTx c ram tape).args * argVal 2 (curTx c ram tape).args := by
      unfold curTx tpTransaction; dsimp only; rw [hop]; simp only [tpValue, argVal_eq_getD]
    simp only [hnm, hnms, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hok.2.1, hok.2.2.1, fun hw => hok.2.2.2.2 (by simpa [hbv] using hw), hval⟩

private theorem svcCombEval_permit_start_indep (s : SvcTxRegs) (rv : Bool) (rb : BitVec 8)
    (cb cd : Bool) (cw : BitVec 9) :
    (svcCombEval s rv rb cb cd cw).permit = (svcCombEval s rv rb cb false 0#9).permit ∧
    (svcCombEval s rv rb cb cd cw).start = (svcCombEval s rv rb cb false 0#9).start ∧
    (svcCombEval s rv rb cb cd cw).appendOk = (svcCombEval s rv rb cb false 0#9).appendOk :=
  ⟨rfl, rfl, rfl⟩

private theorem isLutPc_cases {pc : BitVec 8} (h : isLutPc pc = true) : pc = 48#8 ∨ pc = 76#8 := by
  unfold isLutPc at h; simp only [Bool.or_eq_true, beq_iff_eq] at h; exact h

private theorem dpArg0Spec_lut_eq_a (pc : BitVec 8) (hlut : isLutPc pc = true) (lat : CoreReadLatches) :
    dpArg0Spec pc lat = lat.a ∧ dpArg0KnownSpec pc lat = lat.aK := by
  rcases isLutPc_cases hlut with rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem bitVec_ofInt_truncate_64 {n : Nat} (hn : n ≤ 64) (v : Int) :
    (BitVec.ofInt 64 v).truncate n = BitVec.ofInt n v :=
  (bitVec_ofInt_truncate_eq hn v).symm

private theorem find?_none_of_len1 {xs : List FetchedEntry} {b1 b2 : String} {e : FetchedEntry}
    (hlen : xs.length = 1) (hfind : xs.find? (fun f => f.bank == b1) = some e) (hne : b1 ≠ b2) :
    xs.find? (fun f => f.bank == b2) = none := by
  cases xs with
  | nil => simp at hlen
  | cons x rest =>
    cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.find?] at hfind ⊢
      cases h1 : (x.bank == b1)
      · rw [h1] at hfind; cases hfind
      · have hxb : x.bank = b1 := beq_iff_eq.mp h1
        have h2 : (x.bank == b2) = false := beq_false_of_ne (hxb ▸ hne)
        simp [h2]

private theorem find?_append_left {α : Type} (p : α → Bool) {xs ys : List α} {a : α}
    (h : xs.find? p = some a) : (xs ++ ys).find? p = some a := by
  rw [List.find?_append, h]; rfl

private theorem find?_append_right {α : Type} (p : α → Bool) {xs ys : List α}
    (h : xs.find? p = none) : (xs ++ ys).find? p = ys.find? p := by
  rw [List.find?_append, h]; rfl

private theorem coreReadLaneAddr_weight_emb (c : CoreCtrlRegs) (tok : BitVec 10) (wbank : BitVec 4)
    (hpc1 : c.pc = 1#8) :
    coreReadLaneAddr c tok (27 + wbank.toNat) = .rom .emb 0 tok.toNat c.ii.toNat := by
  have hlt : wbank.toNat < 16 := wbank.isLt
  have hlo : 27 ≤ 27 + wbank.toNat := by omega
  have hhi : 27 + wbank.toNat < 43 := by omega
  unfold coreReadLaneAddr
  split <;> first | omega | simp [hpc1]

/-! ## 6. Hardware Post-Reset Single-Cycle Step (`core_hw_step_rstHigh`) -/

/-- Bundled hardware outputs and next-state equivalences for ONE rising edge with `rst = true`. -/
private structure CoreHwStepResult (st1 : CircuitState) (preW postW : Array Bit4)
    (sp : ServiceState) (w : CoreServiceWitness) (rx : Bool) : Prop where
  hsh1       : StateShape serviceNetlist st1
  hRxHw'     : RxHwState st1 (rxStep rx w.r)
  hSvcHw'    : let out0 := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy false 0#9
               let live := w.c.busy && out0.permit && !w.c.fault
               let coreDone := live && pcIsFinalAge w.c.pc w.c.age && (w.c.pc == 103#8) && (w.c.ii == 511#9)
               let winner9 := (BitVec.ofInt 10 (sp.ram (.scalar .winner))).truncate 9
               SvcTxHwState st1 (svcTxStep w.sv w.r.byteValid w.r.byteOut w.c.busy coreDone winner9)
  hCtrlHw'   : let out0 := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy false 0#9
               CoreCtrlHwState st1
                 (coreCtrlStep out0.permit out0.start w.sv.length w.sv.cached
                   w.rt.busy w.rt.valid w.e.valid w.dv.valid w.dv.busy w.dv.fault w.c)
  hExpHw'    : let out0 := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy false 0#9
               let e' := expStep out0.permit w.c.toStatus (dpArg0Spec w.c.pc w.lat) w.e
               ExpHwState st1 e' ∧ ExpGood e'
  hRootHw'   : let out0 := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy false 0#9
               RootHwState st1 (rootStep out0.permit w.c.toStatus ((dpArg0Spec w.c.pc w.lat).extractLsb' 0 45) w.rt)
  hDivHw'    : let out0 := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy false 0#9
               DivHwState st1 (divStep out0.permit w.c.toStatus (dpArg0Spec w.c.pc w.lat) (dpArg1Spec w.c.pc w.c.ii w.lat) w.dv)
  hMulHw'    : let out0 := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy false 0#9
               let arg0 := dpArg0Spec w.c.pc w.lat
               let arg1 := dpArg1Spec w.c.pc w.c.ii w.lat
               let arg2 := dpArg2Spec w.c.pc w.c.ii w.lat
               let mulAIn : BitVec 47 := (if isMulPc w.c.pc then arg0 else arg1).truncate 47
               let mulBIn : BitVec 33 := (if isMulPc w.c.pc then arg1 else arg2).truncate 33
               MulHwState st1 (mulStep out0.permit w.c.toStatus arg0 mulAIn mulBIn (arg1.truncate 10) (arg2.truncate 16) w.ml)
  hMemHw'    : let out0 := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy false 0#9
               let live := w.c.busy && out0.permit && !w.c.fault
               let store := live && pcIsFinalAge w.c.pc w.c.age
               let issueFast := live && (w.c.age == 2#7) && CoreControl.isFastPc w.c.pc
               let wread := live && ((w.c.pc == 1#8 && w.c.age == 1#7) || (w.c.pc != 1#8 && isWeightPc w.c.pc && w.c.age == 0#7))
               let tapeRead := live && (w.c.age == 0#7) && (w.c.pc == 0#8)
               let tapeNext := if tapeRead then BitVec.ofNat 9 (sp.tape.getD w.c.pos.toNat 0) else w.lat.tape
               let tapeKNext := if tapeRead then true else w.lat.tapeK
               let simpleD := dpSimpleSpec w.c.pc (dpArg0Spec w.c.pc w.lat) (dpArg1Spec w.c.pc w.c.ii w.lat)
                                w.lat.weightQ w.e.endpt (w.e.romVal.truncate 31) w.c.ii w.lat.winner
               let tx := curTx w.c sp.ram sp.tape
               let ram' := if store then RamState.write sp.ram (corePcDst w.c) tx.val else sp.ram
               let written' := if store then markWritten w.written (corePcDst w.c) else w.written
               let lat' := nextCoreReadLatches w.c out0.permit sp.ram w.written w.lat tapeNext tapeKNext
               let simpleVal' := if issueFast then simpleD else w.simpleVal
               let simpleK' := if issueFast then true else w.simpleK
               let wromBank' := if wread then (weightAddrSpec w.c w.lat.token).extractLsb' 14 4 else w.wromBank
               CoreMemHwState st1 ram' written' lat' simpleVal' simpleK' wromBank'
  hTapeRam'  : let out0 := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy false 0#9
               let live := w.c.busy && out0.permit && !w.c.fault
               let coreDone := live && pcIsFinalAge w.c.pc w.c.age && (w.c.pc == 103#8) && (w.c.ii == 511#9)
               let winner9 := (BitVec.ofInt 10 (sp.ram (.scalar .winner))).truncate 9
               let out := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy coreDone winner9
               let tapeRead := live && (w.c.age == 0#7) && (w.c.pc == 0#8)
               let tapeNext := if tapeRead then BitVec.ofNat 9 (sp.tape.getD w.c.pos.toNat 0) else w.lat.tape
               let tapeKNext := if tapeRead then true else w.lat.tapeK
               TapeRamRefines (st1.sdpx9bs.getD 0 sdpx9bAllX)
                 (if out.tapeWe then sp.tape ++ [out.tapeWData.toNat] else sp.tape) ∧
               TapeBpHw st1 tapeNext tapeKNext
  -- Pre-edge boundary wires for observer
  hPreWires  : let out0 := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy false 0#9
               let live := w.c.busy && out0.permit && !w.c.fault
               let coreDone := live && pcIsFinalAge w.c.pc w.c.age && (w.c.pc == 103#8) && (w.c.ii == 511#9)
               let winner9 := (BitVec.ofInt 10 (sp.ram (.scalar .winner))).truncate 9
               let out := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy coreDone winner9
               let issue := live && (w.c.age == 2#7)
               let store := live && pcIsFinalAge w.c.pc w.c.age
               preW.getD 1 .x = .one ∧
               preW.getD 7 .x = Bit4.ofBool out.permit ∧
               preW.getD 6 .x = Bit4.ofBool coreDone ∧
               preW.getD 4 .x = Bit4.ofBool out.respond ∧
               preW.getD 35 .x = Bit4.ofBool out.tapeWe ∧
               preW.getD 278 .x = .zero ∧
               preW.getD 1241 .x = .zero ∧
               wireBitsEq preW #[32, 29, 26, 23, 20, 17, 14, 11, 8] out.tapeWData ∧
               preW.getD 5439 .x = Bit4.ofBool (issue && CoreControl.isFastPc w.c.pc) ∧
               preW.getD 1187 .x = Bit4.ofBool (issue && isMultiplyPc w.c.pc && !isW10Pc w.c.pc) ∧
               preW.getD 764  .x = Bit4.ofBool (issue && isMultiplyPc w.c.pc && isW10Pc w.c.pc) ∧
               preW.getD 766  .x = Bit4.ofBool (issue && isMultiplyPc w.c.pc) ∧
               preW.getD 5181 .x = Bit4.ofBool (issue && isMultiplyPc w.c.pc && isMulPc w.c.pc) ∧
               preW.getD 5399 .x = Bit4.ofBool (!isMsubPc w.c.pc) ∧
               preW.getD 2530 .x = Bit4.ofBool (isMsubPc w.c.pc) ∧
               preW.getD 7906 .x = .one ∧
               preW.getD 7879 .x = Bit4.ofBool (!out.permit || (out.permit && w.c.busy && !w.c.fault && (w.c.age == 2#7) && isRootPc w.c.pc && !w.rt.busy && !w.rt.valid) || w.rt.busy) ∧
               preW.getD 7387 .x = .one ∧
               preW.getD 6431 .x = Bit4.ofBool (!out.permit || (w.c.busy && out.permit && !w.c.fault && (w.c.age == 2#7) && isDivPc w.c.pc && !w.dv.busy && !w.dv.valid)) ∧
               preW.getD 7334 .x = Bit4.ofBool (!out.permit || (w.c.busy && out.permit && !w.c.fault && (w.c.age == 2#7) && isDivPc w.c.pc && !w.dv.busy && !w.dv.valid) || w.dv.busy) ∧
               (coreDone = true → wireBitsEq preW dpWinnerOutWires winner9) ∧
               (store = true → wireBitsEq preW resultWires (BitVec.ofInt 64 (curTx w.c sp.ram sp.tape).val)) ∧
               (w.c.busy = true → (w.c.age = 1#7 ∨ w.c.age = 2#7) →
                 wireBitsEq preW dpArg0Wires (dpArg0Spec w.c.pc w.lat) ∧
                 wireBitsEq preW dpArg1Wires (dpArg1Spec w.c.pc w.c.ii w.lat)) ∧
               (live = true → w.c.age = 1#7 → isLutPc w.c.pc = true →
                 preW.getD 2160 .x = Bit4.ofBool ((dpArg0Spec w.c.pc w.lat).getLsbD 12 && ((dpArg0Spec w.c.pc w.lat).extractLsb' 0 12 != 0#12)) ∧
                 preW.getD 2161 .x = Bit4.ofBool ((dpArg0Spec w.c.pc w.lat).extractLsb' 13 50 == 0#50)) ∧
               (live = true → w.c.age = 2#7 → CoreControl.isFastPc w.c.pc = true →
                 wireBitsEq preW simpleDWires
                   (dpSimpleSpec w.c.pc (dpArg0Spec w.c.pc w.lat) (dpArg1Spec w.c.pc w.c.ii w.lat)
                     w.lat.weightQ w.e.endpt (w.e.romVal.truncate 31) w.c.ii w.lat.winner)) ∧
               (live = true → w.c.age = 2#7 → isMultiplyPc w.c.pc = true → isW10Pc w.c.pc = false →
                 let aIn : BitVec 47 := (if isMulPc w.c.pc then dpArg0Spec w.c.pc w.lat else dpArg1Spec w.c.pc w.c.ii w.lat).truncate 47
                 let bIn : BitVec 33 := (if isMulPc w.c.pc then dpArg1Spec w.c.pc w.c.ii w.lat else dpArg2Spec w.c.pc w.c.ii w.lat).truncate 33
                 wireBitsEq preW dpMulALoWires (aIn.extractLsb' 0 26) ∧
                 wireBitsEq preW dpMulAHiWires (aIn.extractLsb' 26 21) ∧
                 wireBitsEq preW dpMulBWires bIn) ∧
               (live = true → w.c.age = 2#7 → isW10Pc w.c.pc = true →
                 wireBitsEq preW dpW10BWires ((dpArg2Spec w.c.pc w.c.ii w.lat).extractLsb' 0 16)) ∧
               (live = true → w.c.age = 2#7 → isRootPc w.c.pc = true →
                 wireBitsEq preW dpRootRadDWires (0#1 ++ (dpArg0Spec w.c.pc w.lat).extractLsb' 0 45)) ∧
               (live = true → w.c.age = 2#7 → isDivPc w.c.pc = true →
                 let a0 := dpArg0Spec w.c.pc w.lat
                 let a1 := dpArg1Spec w.c.pc w.c.ii w.lat
                 wireBitsEq preW dpDivDivisorDWires a1 ∧
                 preW.getD 6597 .x = Bit4.ofBool (a1 == 0#64) ∧
                 wireBitsEq preW dpDivDividendDWires (if a0.getLsbD 63 then -a0 else a0) ∧
                 preW.getD 7336 .x = Bit4.ofBool (a0.getLsbD 63)) ∧
               CoreReadLatchesHw preW w.lat

private theorem laneRowsToEvents_nil (isWrite : Bool) (owner : Option Nat) :
    laneRowsToEvents isWrite owner [] = [] := rfl

private theorem expectedBankLane_exp_indep (e : Bool) (wb : BitVec 4) (b : String) (hne : b ≠ ":exp") :
    expectedBankLane e wb true b = expectedBankLane e wb false b := by
  unfold expectedBankLane
  split <;> first | rfl | exact absurd rfl hne

private theorem coreReadLaneAddr_eq_of_fields (c1 c2 : CoreCtrlRegs) (tok1 tok2 : BitVec 10)
    (hpc : c1.pc = c2.pc) (hpos : c1.pos = c2.pos) (hell : c1.ell = c2.ell)
    (hii : c1.ii = c2.ii) (hjj : c1.jj = c2.jj) (hkk : c1.kk = c2.kk)
    (htok : tok1 = tok2) (k : Nat) :
    coreReadLaneAddr c1 tok1 k = coreReadLaneAddr c2 tok2 k := by
  unfold coreReadLaneAddr xRaSpec nRaSpec qRaSpec kRaSpec vRaSpec outRaSpec
         maxRaSpec sumRaSpec attRaSpec gateRaSpec upRaSpec logitRaSpec
  rw [hpc, hpos, hell, hii, hjj, hkk, htok]

set_option maxRecDepth 2000 in
private theorem age0Match_adapt (c : CoreCtrlRegs) (ram : RamState) (tape : List Nat)
    (tok : BitVec 10) (lat : CoreReadLatches) (wbank : BitVec 4) (a : BitVec 7)
    (h : Age0LatchesMatch { c with age := a } ram tape lat wbank) :
    ∀ (k : Nat), k < 47 →
      coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) ((weightAddrSpec c tok).extractLsb' 14 4) false = true →
      match k with
      | 0  => lat.tokenK = true ∧ lat.token = BitVec.ofInt 10 (ram (.scalar .token))
      | 1  => lat.ssK = true ∧ lat.ss = BitVec.ofInt 48 (ram (.scalar .ss))
      | 2  => lat.denK = true ∧ lat.den = BitVec.ofInt 48 (ram (.scalar .den))
      | 3  => lat.aK = true ∧ lat.a = BitVec.ofInt 64 (ram (.scalar .a))
      | 4  => lat.bK = true ∧ lat.b = BitVec.ofInt 64 (ram (.scalar .b))
      | 5  => lat.cK = true ∧ lat.c = BitVec.ofInt 64 (ram (.scalar .c))
      | 6  => lat.eK = true ∧ lat.e = BitVec.ofInt 32 (ram (.scalar .e))
      | 7  => lat.bestK = true ∧ lat.best = BitVec.ofInt 48 (ram (.scalar .best))
      | 8  => lat.winnerK = true ∧ lat.winner = BitVec.ofInt 10 (ram (.scalar .winner))
      | 9  => lat.xK = true ∧ lat.x = BitVec.ofInt 16 (ram (.idx1 .x (xRaSpec c).toNat))
      | 10 => lat.nK = true ∧ lat.n = BitVec.ofInt 16 (ram (.idx1 .n (nRaSpec c).toNat))
      | 11 => lat.qK = true ∧ lat.q = BitVec.ofInt 40 (ram (.idx1 .q (qRaSpec c).toNat))
      | 12 => lat.kK = true ∧ lat.k = BitVec.ofInt 40 (ram (.idx1 .k (kRaSpec c).toNat))
      | 13 => lat.vK = true ∧ lat.v = BitVec.ofInt 40 (ram (.idx1 .v (vRaSpec c).toNat))
      | 14 => lat.outK = true ∧ lat.out = BitVec.ofInt 40 (ram (.idx1 .out (outRaSpec c).toNat))
      | 15 => lat.scoreK = true ∧ lat.score = BitVec.ofInt 40 (ram (.idx2 .score (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat))
      | 16 => lat.probK = true ∧ lat.prob = BitVec.ofInt 32 (ram (.idx2 .prob (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat))
      | 17 => lat.maxK = true ∧ lat.max_ = BitVec.ofInt 48 (ram (.idx1 .max (maxRaSpec c).toNat))
      | 18 => lat.sumK = true ∧ lat.sum_ = BitVec.ofInt 40 (ram (.idx1 .sum (sumRaSpec c).toNat))
      | 19 => lat.attK = true ∧ lat.att = BitVec.ofInt 56 (ram (.idx1 .att (attRaSpec c).toNat))
      | 20 => lat.gateK = true ∧ lat.gate = BitVec.ofInt 40 (ram (.idx1 .gate (gateRaSpec c).toNat))
      | 21 => lat.upK = true ∧ lat.up = BitVec.ofInt 40 (ram (.idx1 .up (upRaSpec c).toNat))
      | 22 => lat.logitK = true ∧ lat.logit = BitVec.ofInt 40 (ram (.idx1 .logit (logitRaSpec c).toNat))
      | 23 => lat.kc0K = true ∧ lat.kc0 = BitVec.ofInt 16 (ram (.idx3 .kc c.ell.toNat (c.jj.truncate 7).toNat (((c.ii.extractLsb' 1 2) ++ c.kk).toNat)))
      | 24 => lat.kc1K = true ∧ lat.kc1 = BitVec.ofInt 16 (ram (.idx3 .kc c.ell.toNat (c.jj.truncate 7).toNat (((c.ii.extractLsb' 1 2) ++ c.kk).toNat)))
      | 25 => lat.vc0K = true ∧ lat.vc0 = BitVec.ofInt 16 (ram (.idx3 .vc c.ell.toNat (c.jj.truncate 7).toNat (((c.ii.extractLsb' 1 2) ++ c.kk).toNat)))
      | 26 => lat.vc1K = true ∧ lat.vc1 = BitVec.ofInt 16 (ram (.idx3 .vc c.ell.toNat (c.jj.truncate 7).toNat (((c.ii.extractLsb' 1 2) ++ c.kk).toNat)))
      | 43 => lat.rotaryK = true ∧ lat.rotary = BitVec.ofInt 16 (decodeRotaryWord (rotaryRaSpec c).toNat)
      | 46 => lat.tapeK = true ∧ lat.tape = BitVec.ofNat 9 (tape.getD c.pos.toNat 0)
      | _ => True := by
  intro k hk hre
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
  | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 43 | 46 => exact h.1 _ hk hre
  | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 44 | 45 => trivial
  | _ + 47 => omega

set_option maxHeartbeats 800000 in
private theorem core_hw_step_rstHigh (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (sp : ServiceState) (ghost : ObserverGhost) (w : CoreServiceWitness)
    (hinv : CoreServiceInv st sp ghost w) (rx : Bool) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let st1 := stepSeqEdge serviceNetlist serviceRoms st preW false
    let postW := evalCombAll serviceNetlist st1 (seedAll serviceNetlist st1 (svcInputs true rx))
    CoreHwStepResult st1 preW postW sp w rx := by
  intro preW st1 postW
  have hsh1 : StateShape serviceNetlist st1 :=
    stepSeqEdge_shape serviceNetlist serviceNetlist_dsp_wf serviceRoms hsh preW
  have hBnd := coreCtrlGood_bvBounds hinv.hCtrlGood
  rcases hBnd with ⟨hpcLt, hellLt, hiiLt, hjjLt, hkkLt⟩
  have hfault : w.c.fault = false := hinv.hCtrlGood.1
  have hCtrlW := ctrl_q_wires st hsh true rx w.c hinv.hCtrlHw
  rcases hCtrlW with ⟨h93, h2541, hPcW, hAgeW, hPosW, hEllW, hIiW⟩
  have hRootW := root_q_wires st hsh true rx w.rt hinv.hRootHw
  rcases hRootW with ⟨h2532, h2533, hRootResW, _⟩
  have hDivW := div_q_wires st hsh true rx w.dv hinv.hDivHw
  rcases hDivW with ⟨h3866, _, _, h3865, h3867, hDivQuotW, _, _⟩
  have hMulW := mul_q_wires st hsh true rx w.ml hinv.hMulHw
  rcases hMulW with ⟨_, hMacW⟩
  -- 1. Stage-1 service boundary (`permit`, `!permit`, `start`)
  have hPermStart := service_permit_start_equiv st hsh rx w.sv hinv.hSvcHw w.r.byteValid w.r.byteOut
    hinv.hRxHw.2.2.1 hinv.hRxHw.2.2.2.2.2.2.2 w.c.busy h93
  rcases hPermStart with ⟨_, hpermit, h56, hstart, h278, _, _, _, _, _, _, _⟩
  let out0 := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy false 0#9
  let permit := out0.permit
  let start := out0.start
  let live := w.c.busy && permit && !w.c.fault
  let store := live && pcIsFinalAge w.c.pc w.c.age
  let coreDone := live && pcIsFinalAge w.c.pc w.c.age && (w.c.pc == 103#8) && (w.c.ii == 511#9)
  let winner9 := (BitVec.ofInt 10 (sp.ram (.scalar .winner))).truncate 9
  let out := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy coreDone winner9
  let tx := curTx w.c sp.ram sp.tape
  let arg0 := dpArg0Spec w.c.pc w.lat
  let arg1 := dpArg1Spec w.c.pc w.c.ii w.lat
  let arg2 := dpArg2Spec w.c.pc w.c.ii w.lat
  -- 2. Read latches + combinational operands
  have hLatAll := core_mem_read_latches_hw st hsh true rx sp.ram w.written w.lat w.simpleVal w.simpleK w.wromBank
    hinv.hMemHw (tapeBpHw_to_wireBitsDual st hsh true rx w.lat.tape w.lat.tapeK hinv.hTapeBp)
  rcases hLatAll with ⟨hLatHw, hSimpQW, hWinQW⟩
  have hStepOkBusy : w.c.busy = true → CoreStepOk w.c.pc.toNat w.written tx := fun hb =>
    active_coreStepOk w.c sp.ram w.written sp.tape hinv.hTapeLt hinv.hCtrlGood hb (hinv.hExecBusy hb)
  have hFinalEll : w.c.busy = true → w.c.pc = 94#8 → w.c.ell = 0#3 := fun hb h94 =>
    ((hinv.hCtrlGood.2.2.2.2.2.2.2 hb).2.2.2.2.2 (by rw [h94]; decide)).1
  have hAge0Match : w.c.busy = true → (w.c.age = 1#7 ∨ w.c.age = 2#7) →
      Age0LatchesMatch w.c sp.ram sp.tape w.lat w.wromBank := by
    intro hb h12; rcases h12 with h1 | h2
    · exact (hinv.hLatInv hb).1 h1
    · exact ((hinv.hLatInv hb).2 h2).1
  have hAge1Match : w.c.busy = true → w.c.age = 2#7 → Age1WeightMatch w.c w.lat w.wromBank :=
    fun hb h2 => ((hinv.hLatInv hb).2 h2).2
  have hOps12 : w.c.busy = true → (w.c.age = 1#7 ∨ w.c.age = 2#7) →
      dpArg0KnownSpec w.c.pc w.lat = true ∧ dpArg1KnownSpec w.c.pc w.lat = true ∧
      dpArg2KnownSpec w.c.pc w.lat = true ∧
      arg0 = BitVec.ofInt 64 (argVal 0 tx.args) ∧
      (isLutPc w.c.pc = false → arg1 = BitVec.ofInt 64 (argVal 1 tx.args)) ∧
      (w.c.pc ≠ 1#8 → arg2 = BitVec.ofInt 64 (argVal 2 tx.args)) ∧
      (w.c.pc = 102#8 → w.lat.winnerK = true ∧ w.lat.winner = BitVec.ofInt 10 (argVal 3 tx.args) ∧
        w.lat.winner.signExtend 64 = BitVec.ofInt 64 (argVal 3 tx.args)) ∧
      (w.c.pc = 1#8 → w.lat.tokenK = true ∧ w.lat.token = BitVec.ofInt 10 (sp.ram (.scalar .token)) ∧
        w.lat.token.toNat = (sp.ram (.scalar .token)).toNat ∧ w.lat.token.toNat < 512) := by
    intro hb h12
    exact latches_operands_eq w.c sp.ram w.written sp.tape w.lat w.wromBank
      hpcLt hellLt hiiLt hjjLt hkkLt (hFinalEll hb) (fun _ => tape_getD_lt512 hinv.hTapeLt _)
      (hinv.hExecBusy hb).1 (hStepOkBusy hb) (hAge0Match hb h12)
  have hArg01W : w.c.busy = true → (w.c.age = 1#7 ∨ w.c.age = 2#7) →
      wireBitsEq preW dpArg0Wires arg0 ∧ wireBitsEq preW dpArg1Wires arg1 := by
    intro hb h12
    have ho := hOps12 hb h12
    exact ⟨core_arg0_equiv st true rx w.c.pc hpcLt w.lat ho.1 hPcW hLatHw,
           core_arg1_equiv st true rx w.c.pc hpcLt w.c.ii w.lat ho.2.1 hPcW hIiW hLatHw⟩
  -- 3. Exp clamp & Exp unit step
  have hExpClamp : live = true → w.c.age = 1#7 → isLutPc w.c.pc = true →
      preW.getD 2160 .x = Bit4.ofBool (arg0.getLsbD 12 && (arg0.extractLsb' 0 12 != 0#12)) ∧
      preW.getD 2161 .x = Bit4.ofBool (arg0.extractLsb' 13 50 == 0#50) := by
    intro hlv h1 hlut
    have hb : w.c.busy = true := by cases h : w.c.busy; simp [live, h] at hlv; rfl
    have ha0W := (hArg01W hb (Or.inl h1)).1
    have hLutA := dpArg0Spec_lut_eq_a w.c.pc hlut w.lat
    have haK : w.lat.aK = true := by rw [← hLutA.2]; exact (hOps12 hb (Or.inl h1)).1
    have hAW : wireBitsEq preW aRdWires arg0 := by
      intro k hk
      have hd := hLatHw.2.2.2.2.1 k hk
      rw [haK, ← hLutA.1] at hd
      exact eq_of_ofDual_le hd
    exact core_exp_clamp_equiv st true rx w.c.pc hlut arg0 hPcW ha0W hAW
  let expArgK : Bool := w.c.busy && permit && !w.c.fault && (w.c.age == 1#7) && isLutPc w.c.pc
  have hExpStep := exp_step_equiv st hsh rx permit w.c.toStatus w.e arg0 expArgK
    hinv.hCtrlHw.toStatus hinv.hExpHw hinv.hExpInv.1 hpermit
    (by cases hk : expArgK
        · exact wireBitsDual_false _ _ _
        · apply wireBitsDual_of_eq
          simp only [expArgK, Bool.and_eq_true, beq_iff_eq] at hk
          have ha0W := (hArg01W hk.1.1.1.1 (Or.inl hk.1.2)).1
          have hwEq : arg0Lo12Wires = dpArg0Wires.extract 0 12 := by native_decide
          rw [hwEq]; intro k hk12; exact eq_of_ofDual_le (wireBitsDual_slice (wireBitsDual_of_eq ha0W) 0 12 (by omega) k hk12))
    (by cases hk : expArgK
        · exact ofDual_x _ _
        · simp only [expArgK, Bool.and_eq_true, beq_iff_eq] at hk
          have ha0W := (hArg01W hk.1.1.1.1 (Or.inl hk.1.2)).1
          have h12 := ha0W 12 (by omega)
          have hw : dpArg0Wires.getD 12 0 = 660 := by decide
          rw [hw] at h12; rw [h12]; exact Bit4.le_refl _)
    (by cases hk : expArgK
        · exact ofDual_x _ _
        · simp only [expArgK, Bool.and_eq_true, beq_iff_eq] at hk
          have ha0W := (hArg01W hk.1.1.1.1 (Or.inl hk.1.2)).1
          have h63 := ha0W 63 (by omega)
          have hw : dpArg0Wires.getD 63 0 = 2159 := by decide
          rw [hw] at h63; rw [h63]; exact Bit4.le_refl _)
    (by cases hk : expArgK
        · exact ofDual_x _ _
        · simp only [expArgK, Bool.and_eq_true, beq_iff_eq] at hk
          have hlv : live = true := by simp [live, hk.1.1.1.1, hk.1.1.1.2, hfault]
          rw [(hExpClamp hlv hk.1.2 hk.2).1]; exact Bit4.le_refl _)
    (by cases hk : expArgK
        · exact ofDual_x _ _
        · simp only [expArgK, Bool.and_eq_true, beq_iff_eq] at hk
          have hlv : live = true := by simp [live, hk.1.1.1.1, hk.1.1.1.2, hfault]
          rw [(hExpClamp hlv hk.1.2 hk.2).2]; exact Bit4.le_refl _)
    (fun h => h)
  rcases hExpStep with ⟨hExpHw', hExpGood', h2534, hExpValidW⟩
  -- 4. Root unit step + load wires + observer wires
  let rootArgK : Bool := permit && w.c.busy && !w.c.fault && (w.c.age == 2#7) && isRootPc w.c.pc && !w.rt.busy && !w.rt.valid
  have hRootStep := root_step_equiv serviceRoms st hsh rx permit w.c.toStatus w.rt (arg0.extractLsb' 0 45) rootArgK
    hinv.hCtrlHw.toStatus hinv.hRootHw hpermit
    (by cases hk : rootArgK
        · exact wireBitsDual_false _ _ _
        · apply wireBitsDual_of_eq
          simp only [rootArgK, Bool.and_eq_true, beq_iff_eq] at hk
          have ha0W := (hArg01W hk.1.1.1.1.1.2 (Or.inr hk.1.1.1.2)).1
          have hwEq : arg0Lo45Wires = dpArg0Wires.extract 0 45 := by native_decide
          rw [hwEq]; intro k hk45; exact eq_of_ofDual_le (wireBitsDual_slice (wireBitsDual_of_eq ha0W) 0 45 (by omega) k hk45))
    (fun h => h)
  have hRootObs := root_observer_wires st hsh rx permit w.c.toStatus w.rt hinv.hCtrlHw.toStatus hinv.hRootHw hpermit
  have hRootLoad : live = true → w.c.age = 2#7 → isRootPc w.c.pc = true →
      wireBitsEq preW dpRootRadDWires (0#1 ++ arg0.extractLsb' 0 45) := by
    intro hlv h2 hrt
    simp only [live, Bool.and_eq_true] at hlv
    have hpermT : permit = true := hlv.1.2
    have hbT : w.c.busy = true := hlv.1.1
    have hrv := (rootStateInv_ready_valid hinv.hRootInv hbT hrt).1 h2
    have ha0W := (hArg01W hbT (Or.inr h2)).1
    exact core_root_load_equiv st rx w.c.pc w.c.age (arg0.extractLsb' 0 45) hrt h2 hsh
      (by rw [hpermit]; exact congrArg Bit4.ofBool hpermT) (by rw [h93, hbT]) (by rw [h2541, hfault])
      (by rw [h2532, hrv.1]) (by rw [h2533, hrv.2]) hPcW hAgeW
      (fun k hk => eq_of_ofDual_le (wireBitsDual_slice (wireBitsDual_of_eq ha0W) 0 45 (by omega) k hk))
  -- 5. Div unit control wires → div load wires → div unit step
  let divArgK : Bool := w.c.busy && permit && !w.c.fault && (w.c.age == 2#7) && isDivPc w.c.pc && !w.dv.busy && !w.dv.valid
  have hDiv2159 : ofDual (arg0.getLsbD 63) divArgK ≤ preW.getD 2159 .x := by
    cases hk : divArgK
    · exact ofDual_x _ _
    · simp only [divArgK, Bool.and_eq_true, beq_iff_eq] at hk
      have ha0W := (hArg01W hk.1.1.1.1.1.1 (Or.inr hk.1.1.1.2)).1
      have h63 := ha0W 63 (by omega)
      have hw : dpArg0Wires.getD 63 0 = 2159 := by decide
      rw [hw] at h63; rw [h63]; exact Bit4.le_refl _
  have hDivCtrl := div_ctrl_step_equiv serviceRoms st hsh rx permit w.c.toStatus w.dv
    (arg0.getLsbD 63) divArgK hinv.hCtrlHw.toStatus hinv.hDivHw hpermit hDiv2159 (fun h => h)
  rcases hDivCtrl with ⟨_, _, _, _, _, h6220, h7387, h6431, h7334, _⟩
  have hDivLoad : live = true → w.c.age = 2#7 → isDivPc w.c.pc = true →
      wireBitsEq preW dpDivDivisorDWires arg1 ∧
      preW.getD 6597 .x = Bit4.ofBool (arg1 == 0#64) ∧
      wireBitsEq preW dpDivDividendDWires (if arg0.getLsbD 63 then -arg0 else arg0) ∧
      preW.getD 7336 .x = Bit4.ofBool (arg0.getLsbD 63) := by
    intro hlv h2 hdv
    simp only [live, Bool.and_eq_true] at hlv
    have hbT : w.c.busy = true := hlv.1.1
    have hpermT : permit = true := hlv.1.2
    have hdvBnd := curTx_div_bounds w.c sp.ram w.written sp.tape hdv (hStepOkBusy hbT)
    have hrv := (divStateInv_ready_valid hinv.hDivInv hbT hdv ⟨hdvBnd.1, hdvBnd.2.1, hdvBnd.2.2.1⟩).1 h2
    have hreqT : (w.c.toStatus.busy && permit && !w.c.toStatus.fault && (w.c.toStatus.age == 2#7) &&
        isDivPc w.c.toStatus.pc && !w.dv.busy && !w.dv.valid) = true := by
      simp [CoreCtrlRegs.toStatus, hbT, hpermT, hfault, h2, hdv, hrv.1, hrv.2.1]
    have ha01 := hArg01W hbT (Or.inr h2)
    have hk1 := (hOps12 hbT (Or.inr h2)).2.1
    exact core_div_load_equiv st true rx w.c.pc hdv w.c.ii w.lat hk1
      (by rw [hpermit]; exact congrArg Bit4.ofBool hpermT) (by rw [h6220, hreqT]) (by rw [h6431, hreqT]; simp)
      hPcW ha01.1 ha01.2 hLatHw
  have hDivStep := div_step_equiv serviceRoms st hsh rx permit w.c.toStatus w.dv arg0 arg1 divArgK
    hinv.hCtrlHw.toStatus hinv.hDivHw hpermit hDiv2159 (fun h => h)
    (fun hreq => by
      have hlv : live = true := by
        simp only [Bool.and_eq_true, CoreCtrlRegs.toStatus] at hreq
        simp [live, hreq.1.1.1.1.1.1, hreq.1.1.1.1.1.2, hfault]
      simp only [Bool.and_eq_true, beq_iff_eq, CoreCtrlRegs.toStatus] at hreq
      have hEqW : divDivisorDWires = dpDivDivisorDWires := by native_decide
      rw [hEqW]; exact (hDivLoad hlv hreq.1.1.1.2 hreq.1.1.2).1)
    (fun hreq => by
      have hlv : live = true := by
        simp only [Bool.and_eq_true, CoreCtrlRegs.toStatus] at hreq
        simp [live, hreq.1.1.1.1.1.1, hreq.1.1.1.1.1.2, hfault]
      simp only [Bool.and_eq_true, beq_iff_eq, CoreCtrlRegs.toStatus] at hreq
      exact (hDivLoad hlv hreq.1.1.1.2 hreq.1.1.2).2.1)
    (fun hreq => by
      have hlv : live = true := by
        simp only [Bool.and_eq_true, CoreCtrlRegs.toStatus] at hreq
        simp [live, hreq.1.1.1.1.1.1, hreq.1.1.1.1.1.2, hfault]
      simp only [Bool.and_eq_true, beq_iff_eq, CoreCtrlRegs.toStatus] at hreq
      have hEqW : divDividendDWires = dpDivDividendDWires := by native_decide
      rw [hEqW]; exact (hDivLoad hlv hreq.1.1.1.2 hreq.1.1.2).2.2.1)
  rcases hDivStep with ⟨hDivHw', _, _, _, _⟩
  -- 6. Mul unit inputs & step
  let mulAIn : BitVec 47 := (if isMulPc w.c.pc then arg0 else arg1).truncate 47
  let mulBIn : BitVec 33 := (if isMulPc w.c.pc then arg1 else arg2).truncate 33
  have hMulGenIn : live = true → w.c.age = 2#7 → isMultiplyPc w.c.pc = true → isW10Pc w.c.pc = false →
      wireBitsEq preW dpMulALoWires (mulAIn.extractLsb' 0 26) ∧
      wireBitsEq preW dpMulAHiWires (mulAIn.extractLsb' 26 21) ∧
      wireBitsEq preW dpMulBWires mulBIn := by
    intro hlv h2 hmul hnw10
    have hbT : w.c.busy = true := by cases h : w.c.busy; simp [live, h] at hlv; rfl
    have ha01 := hArg01W hbT (Or.inr h2)
    have hk2 := (hOps12 hbT (Or.inr h2)).2.2.1
    have hm := core_mulInputs_equiv st true rx w.c.pc hpcLt w.c.ii w.lat hmul hnw10 ha01.1 ha01.2 (fun _ => hk2) hPcW hIiW hLatHw
    rwa [isMulOnlyPc_eq_isMulPc w.c.pc hpcLt] at hm
  have hW10In : live = true → w.c.age = 2#7 → isW10Pc w.c.pc = true →
      wireBitsEq preW dpW10BWires (arg2.extractLsb' 0 16) := by
    intro hlv h2 _
    have hbT : w.c.busy = true := by cases h : w.c.busy; simp [live, h] at hlv; rfl
    have hk2 := (hOps12 hbT (Or.inr h2)).2.2.1
    exact core_w10B_equiv st true rx w.c.pc hpcLt w.c.ii w.lat hk2 hPcW hIiW hLatHw
  let mulArg0K : Bool := w.c.busy && permit && !w.c.fault && (w.c.age == 2#7) && (isMacPc w.c.pc || isMsubPc w.c.pc)
  let mulGenK  : Bool := w.c.busy && permit && !w.c.fault && (w.c.age == 2#7) && isMultiplyPc w.c.pc && !isW10Pc w.c.pc
  let mulW10K  : Bool := w.c.busy && permit && !w.c.fault && (w.c.age == 2#7) && isW10Pc w.c.pc
  have hMulStep := mul_step_equiv serviceRoms st hsh rx permit w.c.toStatus w.ml
    arg0 mulArg0K mulAIn mulBIn mulGenK (arg1.truncate 10) (arg2.truncate 16) mulW10K
    hinv.hCtrlHw.toStatus hinv.hMulHw hpermit
    (by cases hk : mulArg0K
        · exact wireBitsDual_false _ _ _
        · apply wireBitsDual_of_eq
          simp only [mulArg0K, Bool.and_eq_true, beq_iff_eq] at hk
          have hwEq : arg0Wires = dpArg0Wires := by native_decide
          rw [hwEq]; exact (hArg01W hk.1.1.1.1 (Or.inr hk.1.2)).1)
    (fun hk => by
      simp only [mulGenK, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
      have hlv : live = true := by simp [live, hk.1.1.1.1.1, hk.1.1.1.1.2, hfault]
      have hwEq : mulALo26Wires = dpMulALoWires := by native_decide
      rw [hwEq]; exact (hMulGenIn hlv hk.1.1.2 hk.1.2 hk.2).1)
    (fun hk => by
      simp only [mulGenK, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
      have hlv : live = true := by simp [live, hk.1.1.1.1.1, hk.1.1.1.1.2, hfault]
      have hwEq : mulAHi21Wires = dpMulAHiWires := by native_decide
      rw [hwEq]; exact (hMulGenIn hlv hk.1.1.2 hk.1.2 hk.2).2.1)
    (fun hk => by
      simp only [mulGenK, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
      have hlv : live = true := by simp [live, hk.1.1.1.1.1, hk.1.1.1.1.2, hfault]
      have hwEq : mulB33Wires = dpMulBWires := by native_decide
      rw [hwEq]; exact (hMulGenIn hlv hk.1.1.2 hk.1.2 hk.2).2.2)
    (fun hk => by
      simp only [mulW10K, Bool.and_eq_true, beq_iff_eq] at hk
      have ha1W := (hArg01W hk.1.1.1.1 (Or.inr hk.1.2)).2
      have hwEq : w10Coeff10Wires = dpArg1Wires.extract 0 10 := by native_decide
      rw [hwEq]; intro b hb
      have hs := wireBitsDual_slice (wireBitsDual_of_eq ha1W) 0 10 (by omega) b hb
      have htr : arg1.extractLsb' 0 10 = arg1.truncate 10 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      rw [htr] at hs; exact eq_of_ofDual_le hs)
    (fun hk => by
      simp only [mulW10K, Bool.and_eq_true, beq_iff_eq] at hk
      have hlv : live = true := by simp [live, hk.1.1.1.1, hk.1.1.1.2, hfault]
      have hwEq : w10Act16Wires = dpW10BWires := by native_decide
      have htr : arg2.extractLsb' 0 16 = arg2.truncate 16 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      rw [hwEq, ← htr]; exact hW10In hlv hk.1.2 hk.2)
    (fun h => h) (fun h => h) (fun h => h)
    (fun h => by
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', CoreCtrlRegs.toStatus] at h
      exact ((hinv.hMulInv h.1.1.1.1.1 h.1.2).1 h.1.1.2).2.2.1 h.2 |>.1)
    (fun h => by
      simp only [Bool.and_eq_true, beq_iff_eq, CoreCtrlRegs.toStatus] at h
      have hmulPc : isMultiplyPc w.c.pc = true := by
        have hall : ∀ p : Fin 104, isW10Pc (BitVec.ofNat 8 p.val) = true → isMultiplyPc (BitVec.ofNat 8 p.val) = true := by native_decide
        have hbv : BitVec.ofNat 8 w.c.pc.toNat = w.c.pc := BitVec.eq_of_toNat_eq (by simp)
        simpa [hbv] using hall ⟨w.c.pc.toNat, hpcLt⟩ (by simpa [hbv] using h.2)
      exact ((hinv.hMulInv h.1.1.1.1 hmulPc).1 h.1.2).2.2.2 h.2 |>.1)
    (fun h => by
      simp only [Bool.and_eq_true, beq_iff_eq, CoreCtrlRegs.toStatus] at h
      have h4 := (hinv.hMulInv h.1.1.1.1 h.2).2.1 h.1.2
      exact ⟨h4.1, h4.2.2.1⟩)
  rcases hMulStep with ⟨hMulHw', h1187, h1241, h764, _, h766, h5181, h5399, h2530⟩
  -- 7. Simple datapath & Result mux
  let simpleD := dpSimpleSpec w.c.pc arg0 arg1 w.lat.weightQ w.e.endpt (w.e.romVal.truncate 31) w.c.ii w.lat.winner
  have hSimpleDW : live = true → w.c.age = 2#7 → CoreControl.isFastPc w.c.pc = true →
      wireBitsEq preW simpleDWires simpleD := by
    intro hlv h2 hfastC
    have hbT : w.c.busy = true := by cases h : w.c.busy; simp [live, h] at hlv; rfl
    have hfast : CoreDatapathSimple.isFastPc w.c.pc = true := by rwa [← isFastPc_eq_simple w.c.pc hpcLt]
    have ho := hOps12 hbT (Or.inr h2)
    let expRom' : BitVec 31 := if isLutPc w.c.pc && !w.e.endpt then w.e.romVal.truncate 31 else 0#31
    have hExpLe : expRom' ≤ 1073741824#31 := by
      dsimp only [expRom']
      cases hlut : isLutPc w.c.pc
      · simp
      · cases hend : w.e.endpt
        · simp only [Bool.not_false, Bool.and_true, ↓reduceIte]
          have hbnd := ((hinv.hExpInv.2.2 hbT hlut h2).2.2 hend).2
          rw [BitVec.le_def, BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
          exact hbnd
        · simp
    have hSimpEq : dpSimpleSpec w.c.pc arg0 arg1 w.lat.weightQ w.e.endpt expRom' w.c.ii w.lat.winner = simpleD := by
      dsimp only [simpleD, dpSimpleSpec, expRom']
      cases hlut : isLutPc w.c.pc
      · have hne : (w.c.pc == 48#8 || w.c.pc == 76#8) = false := hlut
        simp [hne]
      · cases hend : w.e.endpt <;> simp
    rw [← hSimpEq]
    exact core_simple_d_equiv st true rx w.c.pc hfast w.c.ii w.lat w.e.endpt expRom'
      hExpLe ho.1 ho.2.1 (fun h1 => (hAge1Match hbT h2 (beq_iff_eq.mp h1)).1)
      (fun h102 => (ho.2.2.2.2.2.2.1 (beq_iff_eq.mp h102)).1) hPcW hIiW hLatHw
      (by cases hlut : isLutPc w.c.pc
          · exact ofDual_x _ _
          · have hvT : w.e.valid = true := by rw [hinv.hExpInv.2.1, hbT, hlut, h2]; rfl
            rw [(hExpValidW hvT).2.1]; exact Bit4.le_refl _)
      (by cases hlut : isLutPc w.c.pc
          · exact ofDual_x _ _
          · have hvT : w.e.valid = true := by rw [hinv.hExpInv.2.1, hbT, hlut, h2]; rfl
            rw [(hExpValidW hvT).1]; exact Bit4.le_refl _)
      (by cases hlut : isLutPc w.c.pc
          · exact wireBitsDual_false _ _ _
          · cases hend : w.e.endpt
            · simp only [Bool.not_false, Bool.and_true]
              have hvT : w.e.valid = true := by rw [hinv.hExpInv.2.1, hbT, hlut, h2]; rfl
              have hew := (hExpValidW hvT).2.2 hend
              have hwEq : dpExpOutWires = expPromOutWires.extract 0 31 := by native_decide
              have hrom'Eq : expRom' = w.e.romVal.truncate 31 := by simp [expRom', hlut, hend]
              rw [hwEq, hrom'Eq]; apply wireBitsDual_of_eq; intro k hk
              have hs := wireBitsDual_slice (wireBitsDual_of_eq hew) 0 31 (by omega) k hk
              have htr : w.e.romVal.extractLsb' 0 31 = w.e.romVal.truncate 31 := by
                apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
              rw [htr] at hs; exact eq_of_ofDual_le hs
            · simp only [Bool.not_true, Bool.and_false]; exact wireBitsDual_false _ _ _)
  have hResultW : store = true → wireBitsEq preW resultWires (BitVec.ofInt 64 tx.val) := by
    intro hst
    simp only [store, live, Bool.and_eq_true] at hst
    rcases hst with ⟨⟨⟨hbT, _⟩, _⟩, hfa⟩
    have hdp := dpResultSpec_at_finalAge w.c tx w.rt w.dv w.ml w.simpleVal w.simpleK hbT hpcLt hfa
      hinv.hRootInv hinv.hDivInv hinv.hMulInv hinv.hSimpInv
      (fun hdv => let b := curTx_div_bounds w.c sp.ram w.written sp.tape hdv (hStepOkBusy hbT); ⟨b.1, b.2.1, b.2.2.1⟩)
    rw [← hdp.2]
    exact core_result_equiv st true rx w.c.pc hpcLt w.ml.mac w.dv.res w.simpleVal w.rt.res
      w.ml.macKnown true w.simpleK true hdp.1 hPcW hMacW
      (wireBitsDual_of_eq hDivQuotW) (wireBitsDual_of_eq hRootResW) hSimpQW
  -- 8. Core controller step
  have hStartNotBusy : (start && w.c.busy) = false := by
    cases hb : w.c.busy
    · simp
    · simp [start, out0, svcCombEval, hb]
  have hCtrlStep := core_ctrl_step_equiv serviceRoms st hsh rx permit start w.sv.length w.sv.cached
    w.rt.busy w.rt.valid w.e.valid w.dv.valid w.dv.busy w.dv.fault w.c hinv.hCtrlHw
    hinv.hSvcHw.2.2.2.1 hinv.hSvcHw.2.2.2.2.1 hpermit h56 hstart h2532 h2533 h2534 h3865 h3866 h3867
    hpcLt hellLt hiiLt hjjLt hkkLt hStartNotBusy
  rcases hCtrlStep with ⟨hCtrlHw', h6, h5188⟩
  -- 9. UART RX + Service wrapper/TX step + `tape_ram` step
  have hRxHw' : RxHwState st1 (rxStep rx w.r) := service_rx_step_equiv st hsh rx w.r hinv.hRxHw
  have hWinNeeded : coreDone = true → w.written (.scalar .winner) = true := by
    intro hcd
    simp only [coreDone, live, Bool.and_eq_true, beq_iff_eq] at hcd
    have hex := (hinv.hExecBusy hcd.1.1.1.1.1).2.hbest102 (Or.inr (by rw [hcd.1.2]; rfl))
    exact hex.2.2.1
  have hNoClearDone : coreDone = true → out.permit = true := by
    intro hcd
    simp only [coreDone, live, Bool.and_eq_true] at hcd
    exact hcd.1.1.1.1.2
  have hWinW : coreDone = true → wireBitsEq preW dpWinnerOutWires winner9 := by
    intro hcd k hk
    have hw := hWinQW k hk
    rw [hWinNeeded hcd] at hw
    exact eq_of_ofDual_le hw
  have hSvcStep := @service_svcTx_step_equiv_3state serviceRoms st hsh rx w.sv hinv.hSvcHw w.r.byteValid w.r.byteOut
    hinv.hRxHw.2.2.1 hinv.hRxHw.2.2.2.2.2.2.2 w.c.busy coreDone winner9 (w.written (.scalar .winner))
    h93 h6
    (hWinQW 0 (by omega)) (hWinQW 1 (by omega)) (hWinQW 2 (by omega)) (hWinQW 3 (by omega))
    (hWinQW 4 (by omega)) (hWinQW 5 (by omega)) (hWinQW 6 (by omega)) (hWinQW 7 (by omega))
    (hWinQW 8 (by omega)) hWinNeeded hNoClearDone
  rcases hSvcStep with ⟨hSvcHw', _, h4, _, _, _, h35, _, h182, _,
    hw32, hw29, hw26, hw23, hw20, hw17, hw14, hw11, hw8, _, _, _, _, _, _, _⟩
  have hTapeWDataEq : wireBitsEq preW #[32, 29, 26, 23, 20, 17, 14, 11, 8] out.tapeWData := by
    intro k hk
    match k with
    | 0 => exact hw32 | 1 => exact hw29 | 2 => exact hw26 | 3 => exact hw23 | 4 => exact hw20
    | 5 => exact hw17 | 6 => exact hw14 | 7 => exact hw11 | 8 => exact hw8 | _ + 9 => omega
  have hTapeWaEq := tape_wa_wireBitsEq st hsh rx w.sv.length hinv.hSvcHw.2.2.2.1
  -- `tape_ram` step via `sdpx9b0_step_eq` + `tapeRam_sdpx9bNext_refines`
  let tapeRead := live && (w.c.age == 0#7) && (w.c.pc == 0#8)
  let tapeNext := if tapeRead then BitVec.ofNat 9 (sp.tape.getD w.c.pos.toNat 0) else w.lat.tape
  let tapeKNext := if tapeRead then true else w.lat.tapeK
  have hTapeRam' : TapeRamRefines (st1.sdpx9bs.getD 0 sdpx9bAllX)
      (if out.tapeWe then sp.tape ++ [out.tapeWData.toNat] else sp.tape) ∧
      TapeBpHw st1 tapeNext tapeKNext := by
    have hsb := sdpx9b0_step_eq st preW
    have hAda : getWires preW #[182, 182, 182, 180, 179, 185, 188, 191, 194, 197, 98, 182, 182, 182] =
        #[.zero, .zero, .zero,
          Bit4.ofBool (w.sv.length.getLsbD 0), Bit4.ofBool (w.sv.length.getLsbD 1),
          Bit4.ofBool (w.sv.length.getLsbD 2), Bit4.ofBool (w.sv.length.getLsbD 3),
          Bit4.ofBool (w.sv.length.getLsbD 4), Bit4.ofBool (w.sv.length.getLsbD 5),
          Bit4.ofBool (w.sv.length.getLsbD 6), Bit4.ofBool (w.sv.length.getLsbD 7),
          .zero, .zero, .zero] := by
      unfold getWires
      apply Array.ext
      · simp
      · intro i hi1 hi2
        have hi : i < 14 := by simpa using hi2
        simp only [Array.getElem_map]
        match i with
        | 0 | 1 | 2 | 11 | 12 | 13 => exact h182
        | 3 => exact hTapeWaEq 0 (by omega)
        | 4 => exact hTapeWaEq 1 (by omega)
        | 5 => exact hTapeWaEq 2 (by omega)
        | 6 => exact hTapeWaEq 3 (by omega)
        | 7 => exact hTapeWaEq 4 (by omega)
        | 8 => exact hTapeWaEq 5 (by omega)
        | 9 => exact hTapeWaEq 6 (by omega)
        | 10 => exact hTapeWaEq 7 (by omega)
        | _ + 14 => omega
    have hAdb : getWires preW #[182, 182, 182, 951, 952, 947, 5174, 940, 936, 932, 182, 182, 182, 182] =
        #[.zero, .zero, .zero,
          Bit4.ofBool (w.c.pos.getLsbD 0), Bit4.ofBool (w.c.pos.getLsbD 1),
          Bit4.ofBool (w.c.pos.getLsbD 2), Bit4.ofBool (w.c.pos.getLsbD 3),
          Bit4.ofBool (w.c.pos.getLsbD 4), Bit4.ofBool (w.c.pos.getLsbD 5),
          Bit4.ofBool (w.c.pos.getLsbD 6), .zero, .zero, .zero, .zero] := by
      unfold getWires
      apply Array.ext
      · simp
      · intro i hi1 hi2
        have hi : i < 14 := by simpa using hi2
        simp only [Array.getElem_map]
        match i with
        | 0 | 1 | 2 | 10 | 11 | 12 | 13 => exact h182
        | 3 => exact hPosW 0 (by omega)
        | 4 => exact hPosW 1 (by omega)
        | 5 => exact hPosW 2 (by omega)
        | 6 => exact hPosW 3 (by omega)
        | 7 => exact hPosW 4 (by omega)
        | 8 => exact hPosW 5 (by omega)
        | 9 => exact hPosW 6 (by omega)
        | _ + 14 => omega
    have hDi : getWires preW #[32, 29, 26, 23, 20, 17, 14, 11, 8] =
        #[Bit4.ofBool (out.tapeWData.getLsbD 0), Bit4.ofBool (out.tapeWData.getLsbD 1),
          Bit4.ofBool (out.tapeWData.getLsbD 2), Bit4.ofBool (out.tapeWData.getLsbD 3),
          Bit4.ofBool (out.tapeWData.getLsbD 4), Bit4.ofBool (out.tapeWData.getLsbD 5),
          Bit4.ofBool (out.tapeWData.getLsbD 6), Bit4.ofBool (out.tapeWData.getLsbD 7),
          Bit4.ofBool (out.tapeWData.getLsbD 8)] := by
      unfold getWires
      apply Array.ext
      · simp
      · intro i hi1 hi2
        have hi : i < 9 := by simpa using hi2
        simp only [Array.getElem_map]
        match i with
        | 0 => exact hw32
        | 1 => exact hw29
        | 2 => exact hw26
        | 3 => exact hw23
        | 4 => exact hw20
        | 5 => exact hw17
        | 6 => exact hw14
        | 7 => exact hw11
        | 8 => exact hw8
        | _ + 9 => omega
    have hWAddr : out.tapeWe = true → w.sv.length.toNat = sp.tape.length ∧ sp.tape.length < 129 := by
      intro hwe
      refine ⟨hinv.hSvcRef.2.2.1, ?_⟩
      cases hcd : coreDone
      · have happ : out.appendOk = true := by
          unfold out svcCombEval at hwe ⊢
          simp only [hcd, Bool.or_false] at hwe; exact hwe
        have hlt128 : w.sv.length < 128#8 := by
          unfold out svcCombEval at happ
          simp only [Bool.and_eq_true, decide_eq_true_eq] at happ; exact happ.2
        have : w.sv.length.toNat < 128 := BitVec.lt_def.mp hlt128
        rw [hinv.hSvcRef.2.2.1] at this; omega
      · have hbT : w.c.busy = true := by
          simp only [coreDone, live, Bool.and_eq_true] at hcd; exact hcd.1.1.1.1.1
        have hle128 := (hinv.hCtrlGood.2.2.2.2.2.2.2 hbT).2.1
        omega
    have hRAddr : tapeRead = true → w.c.pos.toNat < sp.tape.length := by
      intro hrd
      simp only [tapeRead, live, Bool.and_eq_true] at hrd
      have hbG := hinv.hCtrlGood.2.2.2.2.2.2.2 hrd.1.1.1.1
      omega
    have hRef := tapeRam_sdpx9bNext_refines (st.sdpx9bs.getD 0 sdpx9bAllX) sp.tape hinv.hSvcRef.1
      out.tapeWe tapeRead w.sv.length w.c.pos out.tapeWData hWAddr hRAddr
    rw [h35, h5188, h182, hAda, hAdb, hDi] at hsb
    refine ⟨by rw [hsb]; exact hRef.1, ?_⟩
    cases htr : tapeRead
    · simp only [tapeNext, tapeKNext, htr, Bool.false_eq_true, ↓reduceIte]
      intro hk b hb
      have htr' : (w.c.busy && permit && !w.c.fault && (w.c.age == 0#7) && (w.c.pc == 0#8)) = false := htr
      rw [hsb]; simp only [sdpx9bNext, htr', Bit4.ofBool]
      exact hinv.hTapeBp hk b hb
    · simp only [tapeNext, tapeKNext, htr, ↓reduceIte]
      intro _ b hb
      rw [hsb, hRef.2 htr b hb]
      apply congrArg Bit4.ofBool
      rw [BitVec.getLsbD_ofNat, decide_eq_true hb, Bool.true_and]
  -- 10. Core memory step (`core_mem_step_equiv`)
  have hMemHw' := core_mem_step_equiv st hsh rx permit w.c sp.ram w.written w.lat w.simpleVal w.simpleK w.wromBank
    tx.val (BitVec.ofInt 64 tx.val) simpleD true tapeNext tapeKNext
    hinv.hCtrlHw hinv.hMemHw hpermit hpcLt hellLt hiiLt hjjLt hkkLt
    (fun hbRd => by
      simp only [Bool.and_eq_true, beq_iff_eq] at hbRd
      have hre4 : coreReadLaneRe 4 w.c.pc 0#7 (w.c.ell.getLsbD 2) ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4) false = true :=
        hbRd.2
      exact age0_readLane_written w.c sp.ram w.written sp.tape w.lat.token _
        hpcLt hellLt hiiLt hjjLt hkkLt (hFinalEll hbRd.1.1.1.1) (hStepOkBusy hbRd.1.1.1.1) 4 (by omega) hre4)
    (fun hnt => by
      simp only [Bool.and_eq_true, beq_iff_eq] at hnt
      exact ((hOps12 hnt.1.1.1.1 (Or.inl hnt.1.2)).2.2.2.2.2.2.2 hnt.2).1)
    (fun _ => hinv.hTokLt)
    (fun hst => ⟨hResultW hst, bitVec_ofInt_truncate_eq (addrBits_corePcDst_le64 w.c) tx.val⟩)
    (fun hsf => by
      have hlv : live = true := by
        simp only [Bool.and_eq_true] at hsf
        simp [live, hsf.1.1.1.1, hsf.1.1.1.2, hfault]
      have hage2 : w.c.age = 2#7 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hsf
        exact hsf.1.2
      have hfastC : CoreControl.isFastPc w.c.pc = true := by
        have h1 := (Bool.and_eq_true _ _).mp hsf
        exact h1.2
      exact wireBitsDual_of_eq (hSimpleDW hlv hage2 hfastC))
  -- 11. Lane enable wire 5439 for `hPreWires`
  have hEn := core_lane_en_equiv serviceRoms st hsh rx permit w.c hinv.hCtrlHw hpermit hpcLt hellLt hiiLt hjjLt hkkLt
  have hSeed1 : preW.getD 1 .x = .one := (service_seed_wires st hsh true rx).2.1
  exact {
    hsh1      := hsh1
    hRxHw'    := hRxHw'
    hSvcHw'   := hSvcHw'
    hCtrlHw'  := hCtrlHw'
    hExpHw'   := ⟨hExpHw', hExpGood'⟩
    hRootHw'  := hRootStep
    hDivHw'   := hDivHw'
    hMulHw'   := hMulHw'
    hMemHw'   := hMemHw'
    hTapeRam' := hTapeRam'
    hPreWires := ⟨hSeed1, hpermit, h6, h4, h35, h278, h1241, hTapeWDataEq,
      hEn.1, h1187, h764, h766, h5181, h5399, h2530, hRootObs.1, hRootObs.2,
      h7387, h6431, h7334, hWinW, hResultW, hArg01W, hExpClamp, hSimpleDW,
      hMulGenIn, hW10In, hRootLoad, hDivLoad, hLatHw⟩
  }

/-! ## 7. Post-Reset Board Observer Verification (`core_observer_step_rstHigh`) -/

private theorem controlSample_of_ctrl (st : CircuitState) (hsh : StateShape serviceNetlist st) (rx : Bool)
    (c : CoreCtrlRegs) (hctrl : CoreCtrlHwState st c) :
    let W := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    controlSample ":busy" W = some (if c.busy then 1 else 0) ∧
    controlSample ":pc" W = some c.pc.toNat ∧
    controlSample ":age" W = some c.age.toNat ∧
    controlSample ":ell" W = some c.ell.toNat ∧
    controlSample ":i" W = some c.ii.toNat := by
  intro W
  rcases ctrl_q_wires st hsh true rx c hctrl with ⟨h93, _, hPcW, hAgeW, _, hEllW, hIiW⟩
  exact ⟨controlSample_bit W ":busy" 93 c.busy (by decide) h93,
         controlSample_word W ":pc" ctrlPcWires c.pc rfl (by native_decide) hPcW,
         controlSample_word W ":age" ctrlAgeWires c.age rfl (by native_decide) hAgeW,
         controlSample_word W ":ell" #[282, 283, 284] c.ell rfl (by native_decide) hEllW,
         controlSample_word W ":i" ctrlIiWires c.ii rfl (by native_decide) hIiW⟩

private theorem controlSample_jkpos_of_ctrl (st : CircuitState) (hsh : StateShape serviceNetlist st) (rx : Bool)
    (c : CoreCtrlRegs) (hctrl : CoreCtrlHwState st c) :
    let W := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    controlSample ":j" W = some c.jj.toNat ∧
    controlSample ":k" W = some c.kk.toNat ∧
    controlSample ":pos" W = some c.pos.toNat := by
  intro W
  rcases hctrl with ⟨_, _, _, _, hpos, _, _, _, hjj, hkk⟩
  have hJjW := wireBitsEq_of_dffBitsEq_range coreCtrlDffs coreCtrlDffs_valid ctrl_jj_dffs
    #[1995, 1993, 1991, 1989, 1987, 1985, 1983, 1961] 43 c.jj (by native_decide) st hsh true rx hjj
  have hKkW := wireBitsEq_of_dffBitsEq_range coreCtrlDffs coreCtrlDffs_valid ctrl_kk_dffs
    #[2066, 2065, 2067] 51 c.kk (by native_decide) st hsh true rx hkk
  have hPosW := wireBitsEq_of_dffBitsEq_range coreCtrlDffs coreCtrlDffs_valid ctrl_pos_dffs
    #[951, 952, 947, 5174, 940, 936, 932] 17 c.pos (by native_decide) st hsh true rx hpos
  exact ⟨controlSample_word W ":j" #[1995, 1993, 1991, 1989, 1987, 1985, 1983, 1961] c.jj rfl (by native_decide) hJjW,
         controlSample_word W ":k" #[2066, 2065, 2067] c.kk rfl (by native_decide) hKkW,
         controlSample_word W ":pos" #[951, 952, 947, 5174, 940, 936, 932] c.pos rfl (by native_decide) hPosW⟩

set_option maxHeartbeats 800000 in
/-- **Complete Post-Reset Observer Step Theorem**:
    Computes the exact `(EdgeRecord, ObserverGhost)` returned by `observeBoardEdge preW postW edge ghost`
    on ANY `rst = true` edge from `CoreServiceInv`, proving:
    1. `rec.uartTx = some (!sv'.txBusy || sv'.txShift.getLsbD 0)`
    2. `rec.events` matches `tpCycle` (via `tpV2EffectsOk`) in EVERY mode (idle, clear, append,
       active `age = 0`, `age = 1`, `age = 2`, final-age write, `coreDone`, silent middle age)
    3. `ghost'` preserves `hGhostOwn`, `hGhostIdl`, and `hGhostFet`! -/
private theorem core_observer_step_rstHigh (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (sp : ServiceState) (ghost : ObserverGhost) (w : CoreServiceWitness)
    (hinv : CoreServiceInv st sp ghost w) (rx : Bool) (edge : Nat)
    (hw : CoreHwStepResult
      (stepSeqEdge serviceNetlist serviceRoms st (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) false)
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      (evalCombAll serviceNetlist
        (stepSeqEdge serviceNetlist serviceRoms st (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) false)
        (seedAll serviceNetlist
          (stepSeqEdge serviceNetlist serviceRoms st (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) false)
          (svcInputs true rx)))
      sp w rx) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let st1 := stepSeqEdge serviceNetlist serviceRoms st preW false
    let postW := evalCombAll serviceNetlist st1 (seedAll serviceNetlist st1 (svcInputs true rx))
    let out0 := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy false 0#9
    let permit := out0.permit
    let live := w.c.busy && permit && !w.c.fault
    let coreDone := live && pcIsFinalAge w.c.pc w.c.age && (w.c.pc == 103#8) && (w.c.ii == 511#9)
    let winner9 := (BitVec.ofInt 10 (sp.ram (.scalar .winner))).truncate 9
    let out := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy coreDone winner9
    let sv' := svcTxStep w.sv w.r.byteValid w.r.byteOut w.c.busy coreDone winner9
    let c' := coreCtrlStep permit out0.start w.sv.length w.sv.cached w.rt.busy w.rt.valid w.e.valid w.dv.valid w.dv.busy w.dv.fault w.c
    let tapeRead := live && (w.c.age == 0#7) && (w.c.pc == 0#8)
    let tapeNext := if tapeRead then BitVec.ofNat 9 (sp.tape.getD w.c.pos.toNat 0) else w.lat.tape
    let tapeKNext := if tapeRead then true else w.lat.tapeK
    let lat' := nextCoreReadLatches w.c permit sp.ram w.written w.lat tapeNext tapeKNext
    let tx := curTx w.c sp.ram sp.tape
    let indexed := tx.op == .embed || tx.op == .lut
    let obs := observeBoardEdge preW postW edge ghost
    obs.1.uartTx = some (!sv'.txBusy || sv'.txShift.getLsbD 0) ∧
    (if !permit then
       obs.1.events = [.invalidate edge] ∧ obs.2 = ObserverGhost.empty
     else if w.c.busy then
       (if w.c.age == 0#7 then
          tpV2EffectsOk (tpReads (if indexed then tx.args.dropLast else tx.args) sp.owner) obs.1.events = true
        else if w.c.age == 1#7 && indexed then
          obs.1.events = tpReads (match tx.args.getLast? with | some x => [x] | none => []) sp.owner
        else if w.c.age == 2#7 then
          obs.1.events = [.issue sp.owner tx.op tx.args tx.dst]
        else if pcIsFinalAge w.c.pc w.c.age then
          if coreDone then
            obs.1.events = [.write sp.owner tx.dst tx.val,
                            .read sp.owner (.scalar .winner) (Int.ofNat winner9.toNat),
                            .write sp.owner (.idx1 .tape sp.tape.length) (Int.ofNat winner9.toNat)]
          else
            obs.1.events = [.write sp.owner tx.dst tx.val]
        else
          obs.1.events = []) ∧
       (if coreDone then obs.2 = ObserverGhost.empty
        else obs.2.owner = some sp.owner ∧
             ((c'.age = 1#7 ∨ c'.age = 2#7) →
               c'.busy = true → c'.pc = w.c.pc → c'.pos = w.c.pos → c'.ell = w.c.ell →
               c'.ii = w.c.ii → c'.jj = w.c.jj → c'.kk = w.c.kk →
               GhostFetchedInv c' lat'.token (dpArg0Spec c'.pc lat') obs.2.fetched) ∧
             (w.c.age = 0#7 →
               (w.c.pc = 1#8 → obs.2.fetched.find? (fun f => f.bank == ":weights") = none) ∧
               (isLutPc w.c.pc = true → obs.2.fetched.find? (fun f => f.bank == ":exp") = none)))
     else
       (if out.tapeWe then
          obs.1.events = [.write edge (.idx1 .tape sp.tape.length) (Int.ofNat out.tapeWData.toNat)]
        else
          obs.1.events = []) ∧
       (if c'.busy then obs.2 = { owner := some edge, fetched := [] }
        else obs.2 = ObserverGhost.empty)) := by
  intro preW st1 postW out0 permit live coreDone winner9 out sv' c' tapeRead tapeNext tapeKNext lat' tx indexed obs
  have hBnd := coreCtrlGood_bvBounds hinv.hCtrlGood
  rcases hBnd with ⟨hpcLt, hellLt, hiiLt, hjjLt, hkkLt⟩
  have hfault : w.c.fault = false := hinv.hCtrlGood.1
  rcases hw.hPreWires with ⟨h1, h7, h6, h4, h35, h278, h1241, hTapeWd,
    h5439, h1187, h764, h766, h5181, h5399, h2530, h7906, h7879,
    h7387, h6431, h7334, hWinW, hResultW, hArg01W, hExpClamp, hSimpleDW,
    hMulGenIn, hW10In, hRootLoad, hDivLoad, hLatHw⟩
  -- Control contacts on preW and postW
  have hPreCtrl := controlSample_of_ctrl st hsh rx w.c hinv.hCtrlHw
  have hPreJKP  := controlSample_jkpos_of_ctrl st hsh rx w.c hinv.hCtrlHw
  have hPostCtrl := controlSample_of_ctrl st1 hw.hsh1 rx c' hw.hCtrlHw'
  have hTxObs := observedUartTx_of_svcTxHw st1 hw.hsh1 rx sv' hw.hSvcHw'
  have hRstC := controlSample_bit preW ":rst" 1 true (by decide) h1
  have hPermC := controlSample_bit preW ":permit" 7 out.permit (by decide) h7
  have hDoneC := controlSample_bit preW ":done" 6 coreDone (by decide) h6
  have hRespC := controlSample_bit preW ":respond" 4 out.respond (by decide) h4
  have hWinC : coreDone = true → controlSample ":winner" preW = some winner9.toNat := fun hcd =>
    controlSample_word preW ":winner" dpWinnerOutWires winner9 rfl (by native_decide) (hWinW hcd)
  have hStrobes := physicalStrobeFields_ok preW postW _ _ _ h5439 h1187 h764
  -- Write rows (`coreWrites` + `tapeWrites`)
  have hStepOkBusy : w.c.busy = true → CoreStepOk w.c.pc.toNat w.written tx := fun hb =>
    active_coreStepOk w.c sp.ram w.written sp.tape hinv.hTapeLt hinv.hCtrlGood hb (hinv.hExecBusy hb)
  have hFinalEll : w.c.busy = true → w.c.pc = 94#8 → w.c.ell = 0#3 := fun hb h94 =>
    ((hinv.hCtrlGood.2.2.2.2.2.2.2 hb).2.2.2.2.2 (by rw [h94]; decide)).1
  have hWriteRows := activePhysicalRows_write_eq st hsh rx out.permit out.tapeWe w.sv.length out.tapeWData w.c tx.val
    hinv.hCtrlHw hinv.hSvcHw.2.2.2.1 h7 h35 hTapeWd hpcLt hellLt hiiLt hjjLt hkkLt
    (fun hst => by
      have hbT : w.c.busy = true := by cases h : w.c.busy; simp [h] at hst; rfl
      refine ⟨hResultW hst, bankValOk_implies_fitsSigned_dst w.c tx.val ?_⟩
      have hdst := curTx_dst w.c sp.ram sp.tape hpcLt hellLt hiiLt hjjLt hkkLt
      rw [← hdst]; exact (hStepOkBusy hbT).2.1)
    postW
  -- Issue classes
  let issue := live && (w.c.age == 2#7)
  have hPreRoot := root_q_wires st hsh true rx w.rt hinv.hRootHw
  have hPostRoot := root_q_wires st1 hw.hsh1 true rx _ hw.hRootHw'
  have hPreDiv := div_q_wires st hsh true rx w.dv hinv.hDivHw
  have hPostDiv := div_q_wires st1 hw.hsh1 true rx _ hw.hDivHw'
  have hDivLaunch : (!w.dv.busy && (divStep permit w.c.toStatus (dpArg0Spec w.c.pc w.lat) (dpArg1Spec w.c.pc w.c.ii w.lat) w.dv).busy) =
      (issue && isDivPc w.c.pc) := by
    cases hp : permit
    · simp [divStep, hp, issue, live]
    · cases hb : w.c.busy
      · have hd := hinv.hDivInv; unfold DivStateInv at hd; simp [hb] at hd
        simp [divStep, CoreCtrlRegs.toStatus, hp, hb, hd.1, hd.2.1, issue, live]
      · cases hdv : isDivPc w.c.pc
        · have hd := hinv.hDivInv; unfold DivStateInv at hd; simp [hb, hdv] at hd
          simp [divStep, CoreCtrlRegs.toStatus, hp, hb, hdv, hd.1, hd.2.1, issue, live]
        · have hdvBnd := curTx_div_bounds w.c sp.ram w.written sp.tape hdv (hStepOkBusy hb)
          have hrv := divStateInv_ready_valid hinv.hDivInv hb hdv ⟨hdvBnd.1, hdvBnd.2.1, hdvBnd.2.2.1⟩
          by_cases h2 : w.c.age = 2#7
          · rcases hrv.1 h2 with ⟨hdb, hdv', _⟩
            simp [divStep, CoreCtrlRegs.toStatus, hp, hb, hfault, h2, hdv, hdb, hdv', issue, live]
          · have hne2 : (w.c.age == 2#7) = false := beq_false_of_ne h2
            by_cases hlt3 : w.c.age.toNat < 3
            · have hd := hinv.hDivInv; unfold DivStateInv at hd
              simp [hb, hdv, show ¬ (3 ≤ w.c.age.toNat) by omega] at hd
              simp [divStep, CoreCtrlRegs.toStatus, hp, hb, hfault, hne2, hdv, hd.1, hd.2.1, issue, live]
            · by_cases hlt67 : w.c.age.toNat < 67
              · rcases hrv.2.2 (by omega) hlt67 with ⟨hdb, _, _⟩
                simp [hdb, hne2, issue, live]
              · have hd := hinv.hDivInv; unfold DivStateInv at hd
                simp [hb, hdv, show 3 ≤ w.c.age.toNat by omega, show ¬ (w.c.age.toNat < 67) by omega] at hd
                simp [divStep, CoreCtrlRegs.toStatus, hp, hb, hfault, hne2, hdv, hd.1, hd.2.1, issue, live]
  have hRootLaunch : (!w.rt.busy && (rootStep permit w.c.toStatus ((dpArg0Spec w.c.pc w.lat).extractLsb' 0 45) w.rt).busy) =
      (issue && isRootPc w.c.pc) := by
    cases hp : permit
    · simp [rootStep, hp, issue, live]
    · cases hb : w.c.busy
      · have hr := hinv.hRootInv; unfold RootStateInv at hr; simp [hb] at hr
        simp [rootStep, CoreCtrlRegs.toStatus, hp, hb, hr.1, hr.2, issue, live]
      · cases hrt : isRootPc w.c.pc
        · have hr := hinv.hRootInv; unfold RootStateInv at hr; simp [hb, hrt] at hr
          simp [rootStep, CoreCtrlRegs.toStatus, hp, hb, hrt, hr.1, hr.2, issue, live]
        · have hrv := rootStateInv_ready_valid hinv.hRootInv hb hrt
          by_cases h2 : w.c.age = 2#7
          · rcases hrv.1 h2 with ⟨hrb, hrv'⟩
            simp [rootStep, CoreCtrlRegs.toStatus, hp, hb, hfault, h2, hrt, hrb, hrv', issue, live]
          · have hne2 : (w.c.age == 2#7) = false := beq_false_of_ne h2
            by_cases hlt3 : w.c.age.toNat < 3
            · have hr := hinv.hRootInv; unfold RootStateInv at hr
              simp [hb, hrt, show ¬ (3 ≤ w.c.age.toNat) by omega] at hr
              simp [rootStep, CoreCtrlRegs.toStatus, hp, hb, hfault, hne2, hrt, hr.1, hr.2, issue, live]
            · by_cases hlt26 : w.c.age.toNat < 26
              · rcases hrv.2.2 (by omega) hlt26 with ⟨hrb, _⟩
                simp [hrb, hne2, issue, live]
              · have hr := hinv.hRootInv; unfold RootStateInv at hr
                simp [hb, hrt, show 3 ≤ w.c.age.toNat by omega, show ¬ (w.c.age.toNat < 26) by omega] at hr
                simp [rootStep, CoreCtrlRegs.toStatus, hp, hb, hfault, hne2, hrt, hr.1, hr.2, issue, live]
  have hClasses := observedIssueClasses_eq preW postW issue w.c.pc hpcLt
    w.dv.busy _ w.rt.busy _ h5439 h1187 h764 hPreDiv.1 hPostDiv.1 hPreRoot.1 hPostRoot.1
    hDivLaunch hRootLaunch
  -- Read enables across all 47 lanes
  let expArgK : Bool := w.c.busy && permit && !w.c.fault && (w.c.age == 1#7) && isLutPc w.c.pc
  have hTokW : wireBitsDual preW tokenOperandWires w.lat.token w.lat.tokenK := hLatHw.2.1
  have hAllRe := all47_read_enables_eq st hsh rx permit w.c w.e w.lat.token w.lat.tokenK
    (dpArg0Spec w.c.pc w.lat) expArgK hinv.hCtrlHw hinv.hExpHw h7 hTokW
    (fun hnt => by
      simp only [Bool.and_eq_true, beq_iff_eq] at hnt
      have h0 := (hinv.hLatInv hnt.1.1.1.1).1 hnt.1.2
      have hre0 : coreReadLaneRe 0 w.c.pc 0#7 (w.c.ell.getLsbD 2) ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4) false = true := by
        simp [coreReadLaneRe, hnt.2]
      exact (h0.1 0 (by omega) hre0).1)
    (by cases hk : expArgK
        · exact wireBitsDual_false _ _ _
        · apply wireBitsDual_of_eq
          simp only [expArgK, Bool.and_eq_true, beq_iff_eq] at hk
          have ha0W := (hArg01W hk.1.1.1.1 (Or.inl hk.1.2)).1
          have hwEq : arg0Lo12Wires = dpArg0Wires.extract 0 12 := by native_decide
          rw [hwEq]; intro k hk12; exact eq_of_ofDual_le (wireBitsDual_slice (wireBitsDual_of_eq ha0W) 0 12 (by omega) k hk12))
    (by cases hk : expArgK
        · exact ofDual_x _ _
        · simp only [expArgK, Bool.and_eq_true, beq_iff_eq] at hk
          have ha0W := (hArg01W hk.1.1.1.1 (Or.inl hk.1.2)).1
          have h12 := ha0W 12 (by omega); have hw : dpArg0Wires.getD 12 0 = 660 := by decide
          rw [hw] at h12; rw [h12]; exact Bit4.le_refl _)
    (by cases hk : expArgK
        · exact ofDual_x _ _
        · simp only [expArgK, Bool.and_eq_true, beq_iff_eq] at hk
          have ha0W := (hArg01W hk.1.1.1.1 (Or.inl hk.1.2)).1
          have h63 := ha0W 63 (by omega); have hw : dpArg0Wires.getD 63 0 = 2159 := by decide
          rw [hw] at h63; rw [h63]; exact Bit4.le_refl _)
    (by cases hk : expArgK
        · exact ofDual_x _ _
        · simp only [expArgK, Bool.and_eq_true, beq_iff_eq] at hk
          have hlv : live = true := by simp [live, hk.1.1.1.1, hk.1.1.1.2, hfault]
          rw [(hExpClamp hlv hk.1.2 hk.2).1]; exact Bit4.le_refl _)
    (by cases hk : expArgK
        · exact ofDual_x _ _
        · simp only [expArgK, Bool.and_eq_true, beq_iff_eq] at hk
          have hlv : live = true := by simp [live, hk.1.1.1.1, hk.1.1.1.2, hfault]
          rw [(hExpClamp hlv hk.1.2 hk.2).2]; exact Bit4.le_refl _)
    (fun h => h) hpcLt hellLt hiiLt hjjLt hkkLt (fun _ => hinv.hTokLt)
  -- Assemble `observeBoardEdge_postReset_aux`
  have hObsAux := observeBoardEdge_postReset_aux preW postW edge ghost out.permit coreDone out.respond
    w.c.busy c'.busy (!sv'.txBusy || sv'.txShift.getLsbD 0) w.c hpcLt hellLt
    (orderPhysicalReads (rolesOfInstr (pcInstr w.c.pc.toNat)) (activePhysicalRows false preW postW))
    (if w.c.busy && out.permit && !w.c.fault && pcIsFinalAge w.c.pc w.c.age then
       [{ bank := addrExprBankName (pcInstr w.c.pc.toNat).dst
          laneIdx := coreDstLaneIdx w.c.pc (w.c.ell.getLsbD 2)
          addr := some (corePcDst w.c)
          val := some tx.val }] else [])
    (if out.tapeWe then
       [{ bank := ":tape", laneIdx := 46,
          addr := some (.idx1 .tape w.sv.length.toNat),
          val := some (Int.ofNat out.tapeWData.toNat) }] else [])
    (if issue then [pcIssueClass w.c.pc] else [])
    winner9 hRstC hPermC hDoneC hRespC hPreCtrl.1 hPostCtrl.1
    hPreCtrl.2.1 hPreCtrl.2.2.1 hPreCtrl.2.2.2.1 hPreCtrl.2.2.2.2
    hPreJKP.1 hPreJKP.2.1 hPreJKP.2.2 hWinC hTxObs
    rfl hWriteRows.1 hWriteRows.2 hClasses hStrobes _ rfl
  rcases hObsAux with ⟨hObsRec, hObsGhost⟩
  -- Part 1: `obs.1.uartTx`
  refine ⟨by rw [hObsRec], ?_⟩
  -- Helper: `out.permit = permit`
  have hPermEq : out.permit = permit := rfl
  -- Part 2: case split on `permit`, `w.c.busy`, and `w.c.age`
  cases hp : permit
  · -- `permit = false` (CLEAR): `live = false`, `coreDone = false`, `issue = false`, `tapeWe = false`!
    have hlvF : live = false := by simp [live, hp]
    have hcdF : coreDone = false := by simp [coreDone, hlvF]
    have hisF : issue = false := by simp [issue, hlvF]
    have htwF : out.tapeWe = false := by
      have hpF : out.permit = false := hp
      unfold out svcCombEval at hpF ⊢
      have hcl : (w.r.byteValid && !w.sv.sending && w.sv.rxIndex == 4#3 &&
          (w.sv.checksum == w.r.byteOut && w.sv.highByte &&& 240#8 == 0#8 && decide (w.sv.opcode ≤ 2#8)) &&
          w.sv.opcode == 2#8 && (w.sv.highByte &&& 15#8 == 0#8 && w.sv.lowByte == 0#8)) = true := by
        cases h : (w.r.byteValid && !w.sv.sending && w.sv.rxIndex == 4#3 &&
          (w.sv.checksum == w.r.byteOut && w.sv.highByte &&& 240#8 == 0#8 && decide (w.sv.opcode ≤ 2#8)) &&
          w.sv.opcode == 2#8 && (w.sv.highByte &&& 15#8 == 0#8 && w.sv.lowByte == 0#8))
        · simp [h] at hpF
        · rfl
      have hop2 : w.sv.opcode = 2#8 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcl; exact hcl.1.2
      simp [hcdF, hop2]
    have hNoReads : activePhysicalRows false preW postW = [] :=
      activePhysicalRows_read_silent preW postW live w.c _ _ hAllRe (Or.inl hlvF)
    rw [hObsRec, hObsGhost]
    simp [hPermEq, hp, hcdF, hisF, htwF, hNoReads, orderPhysicalReads_nil,
          laneRowsToEvents, issueClassesToEvents_nil]
  · -- `permit = true`
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hb : w.c.busy
    · -- Idle (`w.c.busy = false`): `live = false`, `coreDone = false`, `issue = false`
      have hlvF : live = false := by simp [live, hb]
      have hcdF : coreDone = false := by simp [coreDone, hlvF]
      have hisF : issue = false := by simp [issue, hlvF]
      have hNoReads : activePhysicalRows false preW postW = [] :=
        activePhysicalRows_read_silent preW postW live w.c _ _ hAllRe (Or.inl hlvF)
      have hGhost0 : ghost = ObserverGhost.empty := hinv.hGhostIdl hb
      have hAge0 : w.c.age = 0#7 := (hinv.hExecIdle hb).1
      rw [hObsRec, hObsGhost]
      simp only [hPermEq, hp, hb, hcdF, hisF, hNoReads, orderPhysicalReads_nil,
                 laneRowsToEvents, issueClassesToEvents_nil, hGhost0, hAge0,
                 Bool.false_and, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_or,
                 Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.map_nil,
                 beq_self_eq_true, hinv.hSvcRef.2.2.1]
      constructor
      · cases htw : out.tapeWe <;> simp [htw]
      · cases hcb' : c'.busy <;> rfl
    · -- Active (`w.c.busy = true`, `permit = true`, `live = true`)
      have hlvT : live = true := by simp [live, hb, hp, hfault]
      have hp0 : (svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy false 0#9).permit = true := hp
      have hOwn : ghost.owner = some sp.owner := hinv.hGhostOwn hb
      have hAppF : out.appendOk = false := by
        unfold out svcCombEval; simp [hb]
      have hTapeWeEq : out.tapeWe = coreDone := by
        unfold out svcCombEval; simp [hb]
      have hDstEq : corePcDst w.c = tx.dst :=
        (curTx_dst w.c sp.ram sp.tape hpcLt hellLt hiiLt hjjLt hkkLt).symm
      have hOps12 : w.c.busy = true → (w.c.age = 1#7 ∨ w.c.age = 2#7) →
          dpArg0KnownSpec w.c.pc w.lat = true ∧ dpArg1KnownSpec w.c.pc w.lat = true ∧
          dpArg2KnownSpec w.c.pc w.lat = true ∧
          dpArg0Spec w.c.pc w.lat = BitVec.ofInt 64 (argVal 0 tx.args) ∧
          (isLutPc w.c.pc = false → dpArg1Spec w.c.pc w.c.ii w.lat = BitVec.ofInt 64 (argVal 1 tx.args)) ∧
          (w.c.pc ≠ 1#8 → dpArg2Spec w.c.pc w.c.ii w.lat = BitVec.ofInt 64 (argVal 2 tx.args)) ∧
          (w.c.pc = 102#8 → w.lat.winnerK = true ∧ w.lat.winner = BitVec.ofInt 10 (argVal 3 tx.args) ∧
            w.lat.winner.signExtend 64 = BitVec.ofInt 64 (argVal 3 tx.args)) ∧
          (w.c.pc = 1#8 → w.lat.tokenK = true ∧ w.lat.token = BitVec.ofInt 10 (sp.ram (.scalar .token)) ∧
            w.lat.token.toNat = (sp.ram (.scalar .token)).toNat ∧ w.lat.token.toNat < 512) := by
        intro hb' h12
        have hAgeM : Age0LatchesMatch w.c sp.ram sp.tape w.lat w.wromBank := by
          rcases h12 with h1' | h2'
          · exact (hinv.hLatInv hb').1 h1'
          · exact ((hinv.hLatInv hb').2 h2').1
        exact latches_operands_eq w.c sp.ram w.written sp.tape w.lat w.wromBank
          hpcLt hellLt hiiLt hjjLt hkkLt (hFinalEll hb') (fun _ => tape_getD_lt512 hinv.hTapeLt _)
          (hinv.hExecBusy hb').1 (hStepOkBusy hb') hAgeM
      have hPostLatAll := core_mem_read_latches_hw st1 hw.hsh1 true rx
        (if live && pcIsFinalAge w.c.pc w.c.age then RamState.write sp.ram (corePcDst w.c) tx.val else sp.ram)
        (if live && pcIsFinalAge w.c.pc w.c.age then markWritten w.written (corePcDst w.c) else w.written)
        lat' _ _ _ hw.hMemHw' (tapeBpHw_to_wireBitsDual st1 hw.hsh1 true rx tapeNext tapeKNext hw.hTapeRam'.2)
      have hPostLatHw : CoreReadLatchesHw postW lat' := hPostLatAll.1
      -- Helper for `c.age ≠ 0 ∧ c.age ≠ 1`: silent reads
      have hSil2 : w.c.age ≠ 0#7 → w.c.age ≠ 1#7 → activePhysicalRows false preW postW = [] :=
        fun h0 h1 => activePhysicalRows_read_silent preW postW live w.c _ _ hAllRe (Or.inr ⟨h0, h1⟩)
      -- Split on `w.c.age`
      by_cases hage0 : w.c.age = 0#7
      · -- **`age = 0`**: fetch read batch!
        have hfaF : pcIsFinalAge w.c.pc w.c.age = false := by
          unfold pcIsFinalAge; rw [hage0]; split <;> rfl
        have hcdF : coreDone = false := by simp [coreDone, hfaF]
        have hisF : issue = false := by simp [issue, hage0]
        have htwF : out.tapeWe = false := by rw [hTapeWeEq, hcdF]
        have hAge0Post : Age0LatchesMatch { w.c with age := 1#7 } sp.ram sp.tape lat'
            (if (w.c.pc != 1#8) && isWeightPc w.c.pc then (weightAddrSpec w.c w.lat.token).extractLsb' 14 4 else w.wromBank) := by
          have h0 := nextCoreReadLatches_age0_establishes w.c sp.ram w.written sp.tape w.lat w.wromBank
            hb hfault hage0 hpcLt hellLt hiiLt hjjLt hkkLt (hFinalEll hb) (hStepOkBusy hb)
          have htrEq : tapeRead = (w.c.pc == 0#8) := by simp [tapeRead, hlvT, hage0]
          simpa [lat', tapeNext, tapeKNext, hp, htrEq] using h0
        have hRe0 : ∀ (k : Nat) (hk : k < 47),
            evalProbeBit preW (observerLanes[k]'(by rw [observerLanes_size]; omega)).re =
              Bit4.ofBool (coreReadLaneRe k w.c.pc 0#7 (w.c.ell.getLsbD 2) ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4) false) := by
          intro k hk
          have h1 := hAllRe k hk
          simp only [hb, hp, hfault, hage0, Bool.not_false, Bool.true_and, Bool.and_true] at h1
          have hne : coreReadLaneRe k w.c.pc 0#7 (w.c.ell.getLsbD 2) ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4) (expIsEndpt (dpArg0Spec w.c.pc w.lat)) =
              coreReadLaneRe k w.c.pc 0#7 (w.c.ell.getLsbD 2) ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4) false := by
            match k with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
            | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35
            | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 => rfl
            | _ + 47 => omega
          rwa [hne] at h1
        have hAddr0 := age0_laneAddress_eq st hsh rx permit w.c w.lat.token w.lat.tokenK hinv.hCtrlHw h7 hTokW
          hpcLt hellLt hiiLt hjjLt hkkLt (fun _ => hinv.hTokLt) (hFinalEll hb) ⟨hb, hp, hfault⟩ hage0
        have hWord0 : ∀ (k : Nat) (hk : k < 47),
            coreReadLaneRe k w.c.pc 0#7 (w.c.ell.getLsbD 2) ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4) false = true →
            laneWord (observerLanes[k]'(by rw [observerLanes_size]; omega)) false postW =
              some (tpRead (coreReadLaneAddr w.c w.lat.token k) sp.ram netlistRomFn sp.tape) := by
          have hWromRd : (weightAddrSpec w.c w.lat.token).extractLsb' 14 4 = (weightAddrSpec w.c w.lat.token).extractLsb' 14 4 →
              isWeightPc w.c.pc = true → w.c.pc ≠ 1#8 →
              wireBitsEq postW (weightBankRdWires ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4).toNat)
                (BitVec.ofInt 10 (decodeWeightWord (weightAddrSpec w.c w.lat.token).toNat)) := by
            intro _ hisW hne1
            have hwreadT : (live && ((w.c.pc == 1#8 && w.c.age == 1#7) || (w.c.pc != 1#8 && isWeightPc w.c.pc && w.c.age == 0#7))) = true := by
              simp [hlvT, hage0, hisW, bne, beq_false_of_ne hne1]
            have hwbEq : (if live && ((w.c.pc == 1#8 && w.c.age == 1#7) || (w.c.pc != 1#8 && isWeightPc w.c.pc && w.c.age == 0#7)) then
                (weightAddrSpec w.c w.lat.token).extractLsb' 14 4 else w.wromBank) =
                (weightAddrSpec w.c w.lat.token).extractLsb' 14 4 := by rw [hwreadT]; rfl
            have hwQ := hAge0Post.2.2.2 hisW hne1
            have hMemW := hw.hMemHw'.hWeight
            rw [hwbEq] at hMemW
            have hwSame : weightAddrSpec w.c lat'.token = weightAddrSpec w.c w.lat.token := by
              have hne1b : (w.c.pc == 1#8) = false := beq_false_of_ne hne1
              have htokSame : lat'.token = w.lat.token := by simp [lat', nextCoreReadLatches, hne1b]
              rw [htokSame]
            rw [hwSame] at hwQ
            rw [hwQ.1, hwQ.2.1] at hMemW
            exact weightBankRdWires_q_eq st1 hw.hsh1 true rx _ _ hMemW
          exact laneWord_eq_of_readLatches postW w.c sp.ram sp.tape w.lat.token _ lat' hPostLatHw hWromRd
            hpcLt hellLt hiiLt hjjLt hkkLt (fun _ => hinv.hTokLt) (hFinalEll hb)
            (fun _ => by have := hinv.hCtrlGood.2.2.2.2.2.2.2 hb; omega)
            (fun _ => tape_getD_lt512 hinv.hTapeLt _)
            (fun k hk hre => by
              have hwr := age0_readLane_written w.c sp.ram w.written sp.tape w.lat.token _
                hpcLt hellLt hiiLt hjjLt hkkLt (hFinalEll hb) (hStepOkBusy hb) k hk hre
              have hva : validRamAddr (coreReadLaneAddr w.c w.lat.token k) = true := by
                match k with
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
                | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 => rfl
                | _ + 27 => omega
              exact bankValOk_implies_fitsSigned_addr _ _ hva ((hinv.hExecBusy hb).1 _ hwr))
            (age0Match_adapt w.c sp.ram sp.tape w.lat.token lat' _ 1#7 hAge0Post) rfl
        have hRead0 := activePhysicalRows_read_age0 preW postW sp.owner w.c sp.ram sp.tape w.lat.token
          hpcLt hellLt hiiLt hjjLt hkkLt (hFinalEll hb) hRe0 hAddr0 hWord0
        have hfa0F : pcIsFinalAge w.c.pc 0#7 = false := by rw [← hage0]; exact hfaF
        rw [hObsRec, hObsGhost]
        simp only [hPermEq, hp, hb, hfault, hfaF, hcdF, hisF, htwF, hOwn, hage0, hfa0F, beq_self_eq_true,
                   Bool.true_and, Bool.and_false, Bool.false_and, Bool.not_true, Bool.not_false,
                   Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
                   issueClassesToEvents_nil, laneRowsToEvents_nil]
        refine ⟨hRead0.2.1, trivial, ?_, ?_⟩
        · intro _ _ hpcEq hposEq hellEq hiiEq hjjEq hkkEq
          intro b hbRole hExcl
          have hNotEmbW : ¬ (w.c.pc = 1#8 ∧ b = ":weights") := fun h => hExcl (by
            have hage0ne2 : (w.c.age == 2#7) = false := by rw [hage0]; rfl
            simp [c', coreCtrlStep, hp, hb, hfault, hfaF, hage0, hage0ne2]) (Or.inl (by rw [hpcEq]; exact h))
          have hNotLutE : ¬ (isLutPc w.c.pc = true ∧ b = ":exp") := fun h => hExcl (by
            have hage0ne2 : (w.c.age == 2#7) = false := by rw [hage0]; rfl
            simp [c', coreCtrlStep, hp, hb, hfault, hfaF, hage0, hage0ne2]) (Or.inr (by rw [hpcEq]; exact h))
          have hInAge0 : b ∈ age0ArgBanks w.c.pc.toNat ∧ b ≠ ":exp" := by
            have hall : ∀ p : Fin 104, ∀ s : String,
                (.bank s) ∈ rolesOfInstr (pcInstr p.val) →
                ¬ (BitVec.ofNat 8 p.val = 1#8 ∧ s = ":weights") →
                ¬ (isLutPc (BitVec.ofNat 8 p.val) = true ∧ s = ":exp") →
                s ∈ age0ArgBanks p.val ∧ s ≠ ":exp" := by
              intro ⟨p, hp'⟩ s hs h1 h2
              unfold rolesOfInstr at hs
              cases hop : (pcInstr p).op
              all_goals try (
                rw [hop] at hs
                rcases List.mem_map.mp hs with ⟨op, hopMem, hopEq⟩
                cases op with
                | addr ae =>
                  injection hopEq with hsEq; subst hsEq
                  have hne : addrExprBankName ae ≠ ":exp" := by
                    have hneAll : ∀ q : Fin 104, ((pcInstr q.val).args.all fun | .addr ae' => addrExprBankName ae' != ":exp" | _ => true) = true := by native_decide
                    simpa [bne_iff_ne] using List.all_eq_true.mp (hneAll ⟨p, hp'⟩) (.addr ae) hopMem
                  exact ⟨List.mem_filterMap.mpr ⟨.addr ae, hopMem, rfl⟩, hne⟩
                | imm _ => cases hopEq
                | idx e => cases e <;> cases hopEq)
              · -- `.embed`
                rw [hop] at hs
                rcases List.mem_append.mp hs with hL | hR
                · rcases List.mem_map.mp hL with ⟨op, hopMem, hopEq⟩
                  cases op with
                  | addr ae =>
                    injection hopEq with hsEq; subst hsEq
                    have hneAll : ∀ q : Fin 104, ((pcInstr q.val).args.all fun | .addr ae' => addrExprBankName ae' != ":exp" | _ => true) = true := by native_decide
                    exact ⟨List.mem_filterMap.mpr ⟨.addr ae, hopMem, rfl⟩,
                           by simpa [bne_iff_ne] using List.all_eq_true.mp (hneAll ⟨p, hp'⟩) (.addr ae) hopMem⟩
                  | imm _ => cases hopEq
                  | idx e => cases e <;> cases hopEq
                · simp only [List.mem_singleton, ObserverRole.bank.injEq] at hR
                  have hp1 : p = 1 := by
                    have hall1 : ∀ q : Fin 104, (pcInstr q.val).op = .embed → q.val = 1 := by native_decide
                    exact hall1 ⟨p, hp'⟩ hop
                  exact absurd ⟨by subst hp1; rfl, hR⟩ h1
              · -- `.lut`
                rw [hop] at hs
                rcases List.mem_append.mp hs with hL | hR
                · rcases List.mem_map.mp hL with ⟨op, hopMem, hopEq⟩
                  cases op with
                  | addr ae =>
                    injection hopEq with hsEq; subst hsEq
                    have hneAll : ∀ q : Fin 104, ((pcInstr q.val).args.all fun | .addr ae' => addrExprBankName ae' != ":exp" | _ => true) = true := by native_decide
                    exact ⟨List.mem_filterMap.mpr ⟨.addr ae, hopMem, rfl⟩,
                           by simpa [bne_iff_ne] using List.all_eq_true.mp (hneAll ⟨p, hp'⟩) (.addr ae) hopMem⟩
                  | imm _ => cases hopEq
                  | idx e => cases e <;> cases hopEq
                · simp only [List.mem_singleton, ObserverRole.bank.injEq] at hR
                  have hlutP : isLutPc (BitVec.ofNat 8 p) = true := by
                    have hallL : ∀ q : Fin 104, (pcInstr q.val).op = .lut → isLutPc (BitVec.ofNat 8 q.val) = true := by native_decide
                    exact hallL ⟨p, hp'⟩ hop
                  exact absurd ⟨hlutP, hR⟩ h2
            have hbv : BitVec.ofNat 8 w.c.pc.toNat = w.c.pc := BitVec.eq_of_toNat_eq (by simp)
            rw [hpcEq] at hbRole
            exact hall ⟨w.c.pc.toNat, hpcLt⟩ b hbRole (by simpa [hbv] using hNotEmbW) (by simpa [hbv] using hNotLutE)
          have hFind := hRead0.2.2 b hInAge0.1
          have hneExpB : (b == ":exp") = false := beq_false_of_ne hInAge0.2
          have hLaneEq : expectedBankLane (c'.ell.getLsbD 2) ((weightAddrSpec c' lat'.token).extractLsb' 14 4) (expIsEndpt (dpArg0Spec c'.pc lat')) b =
              expectedBankLane (w.c.ell.getLsbD 2) ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4) false b := by
            rw [hellEq, hpcEq]
            have hIndep : expectedBankLane (w.c.ell.getLsbD 2) ((weightAddrSpec c' lat'.token).extractLsb' 14 4) (expIsEndpt (dpArg0Spec w.c.pc lat')) b =
                expectedBankLane (w.c.ell.getLsbD 2) ((weightAddrSpec c' lat'.token).extractLsb' 14 4) false b := by
              cases expIsEndpt (dpArg0Spec w.c.pc lat')
              · rfl
              · exact expectedBankLane_exp_indep _ _ b hInAge0.2
            rw [hIndep]
            by_cases hpc1 : w.c.pc = 1#8
            · have htokB : b = ":token" := by
                have h1 := hInAge0.1; have hpc1n : w.c.pc.toNat = 1 := by rw [hpc1]; rfl
                simp [hpc1n, age0ArgBanks, pcInstr] at h1; exact h1
              subst htokB; rfl
            · have hne1b : (w.c.pc == 1#8) = false := beq_false_of_ne hpc1
              have htokSame : lat'.token = w.lat.token := by simp [lat', nextCoreReadLatches, hne1b]
              have hwSame' : weightAddrSpec c' lat'.token = weightAddrSpec w.c w.lat.token := by
                unfold weightAddrSpec; rw [htokSame, hpcEq, hellEq, hiiEq, hjjEq]
              rw [hwSame']
          have hAddrEq : coreReadLaneAddr c' lat'.token (expectedBankLane (w.c.ell.getLsbD 2) ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4) false b) =
              coreReadLaneAddr w.c w.lat.token (expectedBankLane (w.c.ell.getLsbD 2) ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4) false b) := by
            by_cases hpc1 : w.c.pc = 1#8
            · have htokB : b = ":token" := by
                have h1 := hInAge0.1; have hpc1n : w.c.pc.toNat = 1 := by rw [hpc1]; rfl
                simp [hpc1n, age0ArgBanks, pcInstr] at h1; exact h1
              subst htokB; rfl
            · have hne1b : (w.c.pc == 1#8) = false := beq_false_of_ne hpc1
              have htokSame : lat'.token = w.lat.token := by simp [lat', nextCoreReadLatches, hne1b]
              exact coreReadLaneAddr_eq_of_fields c' w.c lat'.token w.lat.token hpcEq hposEq hellEq hiiEq hjjEq hkkEq htokSame _
          dsimp only [GhostFetchedInv]
          rw [hneExpB]; simp only [Bool.false_eq_true, ↓reduceIte, hLaneEq, hAddrEq]
          exact hFind
        · intro _
          constructor
          · intro hpc1
            have hpc1n : w.c.pc.toNat = 1 := by rw [hpc1]; rfl
            have hlen : (orderPhysicalReads (rolesOfInstr (pcInstr w.c.pc.toNat)) (activePhysicalRows false preW postW)).length = 1 := by
              have h1 := congrArg List.length hRead0.1
              unfold laneRowsToEvents at h1
              rw [List.length_map] at h1
              rw [h1, hpc1n]
              simp [tpTransaction, pcInstr, tpEvalArgs, tpEvalAddr, tpEvalIdx, ctrlEnv, tpReads, firstReads, List.dropLast]
            have hfind := hRead0.2.2 ":token" (by rw [hpc1n]; decide)
            exact find?_none_of_len1 (by simpa [List.length_map] using hlen) hfind (by decide)
          · intro hlut
            have hcases : w.c.pc = 48#8 ∨ w.c.pc = 76#8 := isLutPc_cases hlut
            have hlen : (orderPhysicalReads (rolesOfInstr (pcInstr w.c.pc.toNat)) (activePhysicalRows false preW postW)).length = 1 := by
              have h1 := congrArg List.length hRead0.1
              unfold laneRowsToEvents at h1
              rw [List.length_map] at h1
              rw [h1]
              rcases hcases with h | h <;> (have hn : w.c.pc.toNat = _ := congrArg BitVec.toNat h; rw [hn]; simp [tpTransaction, pcInstr, tpEvalArgs, tpEvalAddr, tpReads, firstReads, List.dropLast])
            have hfind := hRead0.2.2 ":a" (by
              rcases hcases with h | h <;> (have hn : w.c.pc.toNat = _ := congrArg BitVec.toNat h; rw [hn]; decide))
            exact find?_none_of_len1 (by simpa [List.length_map] using hlen) hfind (by decide)
      · by_cases hage1 : w.c.age = 1#7
        · -- **`age = 1`**: indexed read (`pc = 1` or `isLutPc`) or silent!
          have hfaF : pcIsFinalAge w.c.pc w.c.age = false := by
            unfold pcIsFinalAge; rw [hage1]; split <;> rfl
          have hcdF : coreDone = false := by simp [coreDone, hfaF]
          have hisF : issue = false := by simp [issue, hage1]
          have htwF : out.tapeWe = false := by rw [hTapeWeEq, hcdF]
          have hAge1Post := nextCoreReadLatches_age1_preserves w.c sp.ram w.written sp.tape w.lat w.wromBank
            hb hfault hage1 ((hinv.hLatInv hb).1 hage1)
          have htrF : tapeRead = false := by simp [tapeRead, hage1]
          have hLat1Eq : lat' = nextCoreReadLatches w.c true sp.ram w.written w.lat w.lat.tape w.lat.tapeK := by
            simp [lat', tapeNext, tapeKNext, htrF, hp]
          have hWrom1 := core_weight_addr_equiv serviceRoms st hsh rx permit w.c w.lat.token w.lat.tokenK
            hinv.hCtrlHw h7 hTokW
            (fun hnt => by
              simp only [Bool.and_eq_true, beq_iff_eq] at hnt
              exact ((hinv.hLatInv hb).1 hage1 |>.1 0 (by omega) (by simp [coreReadLaneRe, hnt.2])).1)
            hpcLt hellLt hiiLt hjjLt (fun _ => hinv.hTokLt)
          have hRead1 := activePhysicalRows_read_age1 preW postW w.c w.lat.token (dpArg0Spec w.c.pc w.lat)
            hpcLt hellLt hiiLt hjjLt (fun _ => hinv.hTokLt) hage1
            (fun k hk => by
              have h := hAllRe k hk
              simp only [hb, hp, hfault, hage1, Bool.not_false, Bool.true_and, Bool.and_true] at h
              exact h)
            (fun hpc1 => by
              have hwr : (live && ((w.c.pc == 1#8 && w.c.age == 1#7) || (w.c.pc != 1#8 && isWeightPc w.c.pc && w.c.age == 0#7))) = true := by
                simp [hlvT, hpc1, hage1]
              intro b hb'; have h := hWrom1.2.2.1 b hb'; rw [hwr] at h; exact eq_of_ofDual_le h)
            (fun hpc1 => by
              have hwr : (live && ((w.c.pc == 1#8 && w.c.age == 1#7) || (w.c.pc != 1#8 && isWeightPc w.c.pc && w.c.age == 0#7))) = true := by
                simp [hlvT, hpc1, hage1]
              have hwbEq : (if live && ((w.c.pc == 1#8 && w.c.age == 1#7) || (w.c.pc != 1#8 && isWeightPc w.c.pc && w.c.age == 0#7)) then
                  (weightAddrSpec w.c w.lat.token).extractLsb' 14 4 else w.wromBank) =
                  (weightAddrSpec w.c w.lat.token).extractLsb' 14 4 := by rw [hwr]; rfl
              have hMemW := hw.hMemHw'.hWeight; rw [hwbEq] at hMemW
              have hw1 := hAge1Post.2 hpc1
              rw [← hLat1Eq] at hw1
              have htokSame : lat'.token = w.lat.token := by simp [lat', nextCoreReadLatches, hage1]
              rw [htokSame] at hw1
              rw [hw1.1, hw1.2.1] at hMemW
              exact weightBankRdWires_q_eq st1 hw.hsh1 true rx _ _ hMemW)
            (fun hlut hendF => by
              have hExpObs := exp_observer_wires st hsh rx permit w.c.toStatus w.e (dpArg0Spec w.c.pc w.lat) expArgK
                hinv.hCtrlHw.toStatus hinv.hExpHw h7
                (by have hkT : expArgK = true := by simp [expArgK, hb, hp, hfault, hage1, hlut]
                    rw [hkT]; apply wireBitsDual_of_eq
                    have ha0W := (hArg01W hb (Or.inl hage1)).1
                    have hwEq : arg0Lo12Wires = dpArg0Wires.extract 0 12 := by native_decide
                    rw [hwEq]; intro k hk12; exact eq_of_ofDual_le (wireBitsDual_slice (wireBitsDual_of_eq ha0W) 0 12 (by omega) k hk12))
                (by have hkT : expArgK = true := by simp [expArgK, hb, hp, hfault, hage1, hlut]
                    rw [hkT]; have ha0W := (hArg01W hb (Or.inl hage1)).1
                    have h12 := ha0W 12 (by omega); have hw : dpArg0Wires.getD 12 0 = 660 := by decide
                    rw [hw] at h12; rw [h12]; exact Bit4.le_refl _)
                (by have hkT : expArgK = true := by simp [expArgK, hb, hp, hfault, hage1, hlut]
                    rw [hkT]; have ha0W := (hArg01W hb (Or.inl hage1)).1
                    have h63 := ha0W 63 (by omega); have hw : dpArg0Wires.getD 63 0 = 2159 := by decide
                    rw [hw] at h63; rw [h63]; exact Bit4.le_refl _)
                (by have hkT : expArgK = true := by simp [expArgK, hb, hp, hfault, hage1, hlut]
                    rw [hkT]; rw [(hExpClamp hlvT hage1 hlut).1]; exact Bit4.le_refl _)
                (by have hkT : expArgK = true := by simp [expArgK, hb, hp, hfault, hage1, hlut]
                    rw [hkT]; rw [(hExpClamp hlvT hage1 hlut).2]; exact Bit4.le_refl _)
                (fun h => h)
              have hfire : (w.c.toStatus.busy && permit && !w.c.toStatus.fault && (w.c.toStatus.age == 1#7) &&
                  isLutPc w.c.toStatus.pc && !expIsEndpt (dpArg0Spec w.c.pc w.lat)) = true := by
                simp [CoreCtrlRegs.toStatus, hb, hp, hfault, hage1, hlut, hendF]
              intro b hb'; have h := hExpObs.2.2 b hb'; rw [hfire] at h; exact eq_of_ofDual_le h)
            (fun hlut hendF => by
              have he' := expProm_out_wires st1 hw.hsh1 true rx _ _ hw.hExpHw'.1.2.2.2
              have hromK : (expStep permit w.c.toStatus (dpArg0Spec w.c.pc w.lat) w.e).romKnown = true := by
                simp [expStep, CoreCtrlRegs.toStatus, hp, hb, hfault, hage1, hlut, hendF]
              have hromV : (expStep permit w.c.toStatus (dpArg0Spec w.c.pc w.lat) w.e).romVal =
                  BitVec.ofNat 32 (decodeExpWord (expClampIdx12 (dpArg0Spec w.c.pc w.lat)).toNat).toNat := by
                simp [expStep, CoreCtrlRegs.toStatus, hp, hb, hfault, hage1, hlut, hendF]
              rw [hromK, hromV] at he'
              exact fun b hb' => eq_of_ofDual_le (he' b hb'))
          have hAge1Ne0 : (w.c.age == 0#7) = false := by rw [hage1]; rfl
          have htokSame : lat'.token = w.lat.token := by simp [lat', nextCoreReadLatches, hage1]
          have hArg0Same : dpArg0Spec w.c.pc lat' = dpArg0Spec w.c.pc w.lat := by
            rw [hLat1Eq]; unfold dpArg0Spec nextCoreReadLatches; simp [hage1]
          have hGhost1 := hinv.hGhostFet hb (Or.inl hage1)
          have hfa1F : pcIsFinalAge w.c.pc 1#7 = false := by rw [← hage1]; exact hfaF
          have h1ne0 : (1#7 == 0#7) = false := rfl
          rw [hObsRec, hObsGhost]
          simp only [hPermEq, hp, hb, hfault, hAge1Ne0, hfaF, hcdF, hisF, htwF, hOwn, hage1, hfa1F, h1ne0,
                     beq_self_eq_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.not_true,
                     Bool.not_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append,
                     List.append_nil, issueClassesToEvents_nil, hRead1, laneRowsToEvents_nil]
          constructor
          · by_cases hpc1 : w.c.pc = 1#8
            · have hopE : tx.op = .embed := by
                have h := curTx_op w.c sp.ram sp.tape; rw [hpc1] at h; exact h
              have hindT : indexed = true := by simp [indexed, hopE]
              have htokEq := (latches_operands_eq w.c sp.ram w.written sp.tape w.lat w.wromBank
                hpcLt hellLt hiiLt hjjLt hkkLt (hFinalEll hb) (fun _ => tape_getD_lt512 hinv.hTapeLt _)
                (hinv.hExecBusy hb).1 (hStepOkBusy hb) ((hinv.hLatInv hb).1 hage1)).2.2.2.2.2.2.2 hpc1
              have hpc1n : w.c.pc.toNat = 1 := by rw [hpc1]; rfl
              simp only [hpc1, beq_self_eq_true, ↓reduceIte, hindT, orderPhysicalReads_singleton,
                         laneRowsToEvents, List.map_cons, List.map_nil]
              change [Event.read sp.owner (.rom .emb 0 w.lat.token.toNat w.c.ii.toNat) (netlistRomFn .emb 0 w.lat.token.toNat w.c.ii.toNat)] = _
              unfold tx curTx; rw [hpc1n]
              simp [pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, ctrlEnv, tpReads, tpRead, htokEq.2.2.1]
            · have hpc1F : (w.c.pc == 1#8) = false := beq_false_of_ne hpc1
              by_cases hlut : isLutPc w.c.pc = true
              · have hopL : tx.op = .lut := by
                  rcases isLutPc_cases hlut with h | h <;> (have := curTx_op w.c sp.ram sp.tape; rw [h] at this; exact this)
                have hindT : indexed = true := by simp [indexed, hopL]
                have ha0Eq : (dpArg0Spec w.c.pc w.lat).toInt = sp.ram (.scalar .a) := by
                  have ho := (hOps12 hb (Or.inl hage1)).2.2.2.1
                  have hok := (curTx_exp_bounds w.c sp.ram w.written sp.tape hlut (hStepOkBusy hb)).1
                  have ha0Int : (dpArg0Spec w.c.pc w.lat).toInt = argVal 0 tx.args := by
                    rw [ho]; exact bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) _ hok
                  have harg0A : argVal 0 tx.args = sp.ram (.scalar .a) := by
                    rcases isLutPc_cases hlut with h | h <;> (have hn : w.c.pc.toNat = _ := congrArg BitVec.toNat h; simp [tx, curTx, hn, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpRead, argVal])
                  rw [ha0Int, harg0A]
                simp only [hpc1F, hlut, Bool.false_eq_true, ↓reduceIte, hindT, orderPhysicalReads_singleton,
                           laneRowsToEvents, List.map_cons, List.map_nil]
                change [Event.read sp.owner (.rom .exp 0 0 (max 0 (min 4096 (dpArg0Spec w.c.pc w.lat).toInt)).toNat)
                        (netlistRomFn .exp 0 0 (max 0 (min 4096 (dpArg0Spec w.c.pc w.lat).toInt)).toNat)] = _
                rw [ha0Eq]
                rcases isLutPc_cases hlut with h | h <;> (have hn : w.c.pc.toNat = _ := congrArg BitVec.toNat h; simp [tx, curTx, hn, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpRead, tpReads])
              · have hlutF : isLutPc w.c.pc = false := Bool.eq_false_iff.mpr hlut
                have hindF : indexed = false := by
                  have hall : ∀ p : Fin 104, ((pcInstr p.val).op == .embed || (pcInstr p.val).op == .lut) =
                      ((BitVec.ofNat 8 p.val == 1#8) || isLutPc (BitVec.ofNat 8 p.val)) := by native_decide
                  have hbv : BitVec.ofNat 8 w.c.pc.toNat = w.c.pc := BitVec.eq_of_toNat_eq (by simp)
                  have h1 := hall ⟨w.c.pc.toNat, hpcLt⟩
                  simp only [hbv, ← curTx_op w.c sp.ram sp.tape, hpc1F, hlutF] at h1
                  exact h1
                simp [hpc1F, hlutF, hindF, orderPhysicalReads_nil, laneRowsToEvents]
          · refine ⟨trivial, ?_, fun h => by cases h⟩
            intro _ _ hpcEq hposEq hellEq hiiEq hjjEq hkkEq b hbRole _
            have hWSpecEq : weightAddrSpec c' lat'.token = weightAddrSpec w.c w.lat.token := by
              unfold weightAddrSpec; rw [hpcEq, hellEq, hiiEq, hjjEq, htokSame]
            have hReadAddrEq : ∀ k, coreReadLaneAddr c' lat'.token k = coreReadLaneAddr w.c w.lat.token k :=
              coreReadLaneAddr_eq_of_fields c' w.c lat'.token w.lat.token hpcEq hposEq hellEq hiiEq hjjEq hkkEq htokSame
            have hArg0Eq' : dpArg0Spec c'.pc lat' = dpArg0Spec w.c.pc w.lat := by
              rw [hpcEq, hArg0Same]
            by_cases hEmbW : w.c.pc = 1#8 ∧ b = ":weights"
            · rcases hEmbW with ⟨hpc1, hbW⟩
              subst hbW
              have hNone := (hinv.hGhostNoLate hb hage1).1 hpc1
              dsimp only [GhostFetchedInv]
              rw [find?_append_right _ hNone]
              have hAddrW : coreReadLaneAddr c' lat'.token (27 + ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4).toNat) =
                  .rom .emb 0 w.lat.token.toNat w.c.ii.toNat := by
                rw [htokSame, coreReadLaneAddr_weight_emb c' w.lat.token _ (hpcEq.trans hpc1), hiiEq]
              simp only [hpc1, beq_self_eq_true, ↓reduceIte, orderPhysicalReads_singleton,
                         List.map_cons, List.map_nil, List.find?, hWSpecEq, hArg0Eq', hellEq,
                         expectedBankLane]
              rw [← hpc1, hAddrW]; rfl
            · by_cases hLutE : isLutPc w.c.pc = true ∧ b = ":exp"
              · rcases hLutE with ⟨hlut, hbE⟩
                subst hbE
                have hpc1F : (w.c.pc == 1#8) = false := by
                  have hne : w.c.pc ≠ 1#8 := fun h => by rw [h] at hlut; cases hlut
                  exact beq_false_of_ne hne
                have hNone := (hinv.hGhostNoLate hb hage1).2 hlut
                dsimp only [GhostFetchedInv]
                rw [find?_append_right _ hNone]
                simp only [hpc1F, hlut, Bool.false_eq_true, ↓reduceIte, orderPhysicalReads_singleton,
                           List.map_cons, List.map_nil, List.find?, hWSpecEq, hArg0Eq', hellEq]
                have hLaneE : expectedBankLane (w.c.ell.getLsbD 2) ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4)
                    (expIsEndpt (dpArg0Spec w.c.pc w.lat)) ":exp" =
                    if expIsEndpt (dpArg0Spec w.c.pc w.lat) then 45 else 44 := by
                  unfold expectedBankLane; simp
                rw [hLaneE]; rfl
              · have hPrev := hGhost1 b (by rwa [← hpcEq]) (fun _ h => by rcases h with h | h; exact hEmbW h; exact hLutE h)
                have hLeft := find?_append_left (fun f : FetchedEntry => f.bank == b)
                  (ys := (orderPhysicalReads (rolesOfInstr (pcInstr w.c.pc.toNat))
                    (if w.c.pc == 1#8 then
                      [{ bank := ":weights", laneIdx := 27 + ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4).toNat,
                         addr := some (.rom .emb 0 w.lat.token.toNat w.c.ii.toNat),
                         val := some (netlistRomFn .emb 0 w.lat.token.toNat w.c.ii.toNat) }]
                     else if isLutPc w.c.pc then
                      [{ bank := ":exp", laneIdx := if expIsEndpt (dpArg0Spec w.c.pc w.lat) then 45 else 44,
                         addr := some (.rom .exp 0 0 (max 0 (min 4096 (dpArg0Spec w.c.pc w.lat).toInt)).toNat),
                         val := some (netlistRomFn .exp 0 0 (max 0 (min 4096 (dpArg0Spec w.c.pc w.lat).toInt)).toNat) }]
                     else [])).map fun r => { bank := r.bank, laneIdx := r.laneIdx, addr := r.addr : FetchedEntry })
                  hPrev
                dsimp only at hPrev ⊢
                rw [hellEq, hWSpecEq, hArg0Eq']
                simpa [hReadAddrEq] using hLeft
        · by_cases hage2 : w.c.age = 2#7
          · -- **`age = 2`**: issue event (`authenticateIssuePayload_eq` + `observedIssueArgs_eq` + `recoverPhysicalDestination_eq`)!
            have hfaF : pcIsFinalAge w.c.pc w.c.age = false := by
              unfold pcIsFinalAge; rw [hage2]; split <;> rfl
            have hcdF : coreDone = false := by simp [coreDone, hfaF]
            have hisT : issue = true := by simp [issue, hlvT, hage2]
            have htwF : out.tapeWe = false := by rw [hTapeWeEq, hcdF]
            have hNoReads := hSil2 hage0 hage1
            have ho := hOps12 hb (Or.inr hage2)
            have ha01 := hArg01W hb (Or.inr hage2)
            have hDstRec := hwRecoverPhysicalDestination_eq st hsh rx w.c hinv.hCtrlHw hpcLt hellLt hiiLt hjjLt hkkLt
            rw [hDstEq] at hDstRec
            -- `observedIssueArgs_eq`
            have hAge0_2 := (hinv.hLatInv hb).2 hage2
            have hArgsEq : observedIssueArgs (rolesOfInstr (pcInstr w.c.pc.toNat)) ghost.fetched (some w.c.ii.toNat) preW =
                some tx.args := by
              have hWromRdPre : (weightAddrSpec w.c w.lat.token).extractLsb' 14 4 = (weightAddrSpec w.c w.lat.token).extractLsb' 14 4 →
                  isWeightPc w.c.pc = true → w.c.pc ≠ 1#8 →
                  wireBitsEq preW (weightBankRdWires ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4).toNat)
                    (BitVec.ofInt 10 (decodeWeightWord (weightAddrSpec w.c w.lat.token).toNat)) := by
                intro _ hisW hne1
                have hw0 := hAge0_2.1.2.2.2 hisW hne1
                have hMemW := hinv.hMemHw.hWeight
                rw [hw0.2.2, hw0.1, hw0.2.1] at hMemW
                exact weightBankRdWires_q_eq st hsh true rx _ _ hMemW
              have hWord0Pre := laneWord_eq_of_readLatches preW w.c sp.ram sp.tape w.lat.token _ w.lat hLatHw hWromRdPre
                hpcLt hellLt hiiLt hjjLt hkkLt (fun _ => hinv.hTokLt) (hFinalEll hb)
                (fun _ => by have := hinv.hCtrlGood.2.2.2.2.2.2.2 hb; omega)
                (fun _ => tape_getD_lt512 hinv.hTapeLt _)
                (fun k hk hre => by
                  have hwr := age0_readLane_written w.c sp.ram w.written sp.tape w.lat.token _
                    hpcLt hellLt hiiLt hjjLt hkkLt (hFinalEll hb) (hStepOkBusy hb) k hk hre
                  have hva : validRamAddr (coreReadLaneAddr w.c w.lat.token k) = true := by
                    match k with
                    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
                    | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 => rfl
                    | _ + 27 => omega
                  exact bankValOk_implies_fitsSigned_addr _ _ hva ((hinv.hExecBusy hb).1 _ hwr))
                (age0Match_adapt w.c sp.ram sp.tape w.lat.token w.lat w.wromBank w.c.age
                  (by have hcEq : { w.c with age := w.c.age } = w.c := by cases w.c; rfl
                      rw [hcEq]; exact hAge0_2.1)) rfl
              exact observedIssueArgs_eq preW w.c sp.ram sp.tape w.lat.token (dpArg0Spec w.c.pc w.lat) ghost.fetched
                hpcLt hellLt hiiLt hjjLt hkkLt (hFinalEll hb) hage2 (hinv.hGhostFet hb (Or.inr hage2))
                (fun h1 => (ho.2.2.2.2.2.2.2 h1).2.2.1.symm)
                (fun hlut => by
                  have hok := (curTx_exp_bounds w.c sp.ram w.written sp.tape hlut (hStepOkBusy hb)).1
                  have hInt : (dpArg0Spec w.c.pc w.lat).toInt = argVal 0 tx.args := by
                    rw [ho.2.2.2.1]; exact bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) _ hok
                  have hA : argVal 0 tx.args = sp.ram (.scalar .a) := by
                    rcases isLutPc_cases hlut with h | h <;> (have hn : w.c.pc.toNat = _ := congrArg BitVec.toNat h; simp [tx, curTx, hn, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpRead, argVal])
                  rw [hInt, hA])
                (fun b hbM => by
                  have hreB : coreReadLaneRe (expectedBankLane (w.c.ell.getLsbD 2) ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4) (expIsEndpt (dpArg0Spec w.c.pc w.lat)) b)
                      w.c.pc 0#7 (w.c.ell.getLsbD 2) ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4) false = true := by
                    have hneExp : b ≠ ":exp" := by
                      have hall : ∀ p : Fin 104, !(age0ArgBanks p.val).contains ":exp" = true := by native_decide
                      have h1 := hall ⟨w.c.pc.toNat, hpcLt⟩
                      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
                      intro heq; subst heq; exact h1 (decide_eq_true hbM)
                    have hsame : expectedBankLane (w.c.ell.getLsbD 2) ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4) (expIsEndpt (dpArg0Spec w.c.pc w.lat)) b =
                        expectedBankLane (w.c.ell.getLsbD 2) ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4) false b := by
                      cases expIsEndpt (dpArg0Spec w.c.pc w.lat)
                      · rfl
                      · exact expectedBankLane_exp_indep _ _ b hneExp
                    rw [hsame]
                    have hall : ∀ (p : Fin 104) (e : Bool) (wb : Fin 16),
                        (age0ArgBanks p.val).all (fun s =>
                          coreReadLaneRe (expectedBankLane e (BitVec.ofNat 4 wb.val) false s) (BitVec.ofNat 8 p.val) 0#7 e (BitVec.ofNat 4 wb.val) false) = true := by
                      native_decide
                    have hbvP : BitVec.ofNat 8 w.c.pc.toNat = w.c.pc := BitVec.eq_of_toNat_eq (by simp)
                    have hbvW : BitVec.ofNat 4 ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4).toNat = (weightAddrSpec w.c w.lat.token).extractLsb' 14 4 :=
                      BitVec.eq_of_toNat_eq (by simp)
                    have h1 := List.all_eq_true.mp (hall ⟨w.c.pc.toNat, hpcLt⟩ (w.c.ell.getLsbD 2)
                      ⟨((weightAddrSpec w.c w.lat.token).extractLsb' 14 4).toNat, ((weightAddrSpec w.c w.lat.token).extractLsb' 14 4).isLt⟩) b hbM
                    dsimp only at h1
                    rw [hbvP, hbvW] at h1
                    exact h1
                  exact hWord0Pre _ (expectedBankLane_lt47 _ _ _ _) hreB)
                (fun hpc1 => by
                  have hw1 := hAge0_2.2 hpc1
                  have hMemW := hinv.hMemHw.hWeight
                  rw [hw1.2.2, hw1.1, hw1.2.1] at hMemW
                  have hq := weightBankRdWires_q_eq st hsh true rx _ _ hMemW
                  have hlw := weight_laneWord_eq preW _ _ hq
                  have hflat := (weightAddrSpec_toNat_eq w.c w.lat.token hpcLt hellLt hiiLt hjjLt
                    (fun _ => hinv.hTokLt) (fun h => absurd (hpc1.symm.trans h) (by decide))).1 hpc1
                  rw [hflat] at hlw; exact hlw)
                (fun hlut => by
                  have hvT : w.e.valid = true := by rw [hinv.hExpInv.2.1, hb, hlut, hage2]; rfl
                  have hev := hinv.hExpInv.2.2 hb hlut hage2
                  have ha0Eq : BitVec.ofInt 64 (argVal 0 tx.args) = dpArg0Spec w.c.pc w.lat := ho.2.2.2.1.symm
                  have hendEq : w.e.endpt = expIsEndpt (dpArg0Spec w.c.pc w.lat) := by rw [← ha0Eq]; exact hev.2.1
                  have hcl := expClamp_toNat_spec (dpArg0Spec w.c.pc w.lat)
                  have htxVal : tx.val = netlistRomFn .exp 0 0 (max 0 (min 4096 (dpArg0Spec w.c.pc w.lat).toInt)).toNat := by
                    have hok := curTx_exp_bounds w.c sp.ram w.written sp.tape hlut (hStepOkBusy hb)
                    have hInt : (dpArg0Spec w.c.pc w.lat).toInt = argVal 0 tx.args := by
                      rw [ho.2.2.2.1]; exact bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) _ hok.1
                    rw [hInt]; exact hok.2.1
                  cases hend : expIsEndpt (dpArg0Spec w.c.pc w.lat)
                  · simp only [hend, Bool.false_eq_true, ↓reduceIte]
                    have hendF : w.e.endpt = false := hendEq.trans hend
                    have hExpW := expProm_out_wires st hsh true rx w.e.romVal w.e.romKnown hinv.hExpHw.2.2.2
                    have hromK : w.e.romKnown = true := ((hinv.hExpInv.1.2 hvT).2 hendF).1
                    rw [hromK] at hExpW
                    have hlw := lane44_word_eq preW w.e.romVal (fun b hb' => eq_of_ofDual_le (hExpW b hb'))
                    rw [hlw]; apply congrArg Option.some
                    have hbnd := (hev.2.2 hendF).2
                    have htrEq : (w.e.romVal.truncate 31).toNat = w.e.romVal.toNat := by
                      rw [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                    have hrv := (hev.2.2 hendF).1
                    have hnn : 0 ≤ tx.val := by
                      have h1 := (curTx_exp_bounds w.c sp.ram w.written sp.tape hlut (hStepOkBusy hb)).2.2.2.1
                      change 1 ≤ tx.val at h1; omega
                    have rv_eq_tx : Int.ofNat w.e.romVal.toNat = tx.val := by
                      rw [hrv]; exact Int.toNat_of_nonneg hnn
                    rw [htrEq, rv_eq_tx, htxVal]
                  · simp only [hend, ↓reduceIte]
                    have hExp4096 : netlistRomFn .exp 0 0 4096 = 121 := by native_decide
                    rw [lane45_word_eq, hcl.1 hend, hExp4096])
            -- `authenticateIssuePayload_eq`
            have hAuth : authenticateIssuePayload (pcIssueClass w.c.pc) tx.op tx.args preW postW = true := by
              have hPostMul := mul_q_wires st1 hw.hsh1 true rx _ hw.hMulHw'
              refine authenticateIssuePayload_eq preW postW w.c.pc hpcLt tx w.written (curTx_op w.c sp.ram sp.tape)
                (hStepOkBusy hb) (dpArg0Spec w.c.pc w.lat) (dpArg1Spec w.c.pc w.c.ii w.lat)
                ho.2.2.2.1
                (fun har => ho.2.2.2.2.1 (by
                  have hall : ∀ p : Fin 104, opArity (pcInstr p.val).op ≥ 2 → isLutPc (BitVec.ofNat 8 p.val) = false := by native_decide
                  have hbv : BitVec.ofNat 8 w.c.pc.toNat = w.c.pc := BitVec.eq_of_toNat_eq (by simp)
                  rw [curTx_op] at har
                  simpa [hbv] using hall ⟨w.c.pc.toNat, hpcLt⟩ har))
                ha01.1 ha01.2 ?_ ?_ ?_ ?_ ?_
              · -- `.fast`
                intro hcls
                have hfastC : CoreControl.isFastPc w.c.pc = true := (pcIssueClass_partition w.c.pc hpcLt).2.1.mpr hcls
                have hfastS : CoreDatapathSimple.isFastPc w.c.pc = true := by rwa [← isFastPc_eq_simple w.c.pc hpcLt]
                let simpBv := dpSimpleSpec w.c.pc (dpArg0Spec w.c.pc w.lat) (dpArg1Spec w.c.pc w.c.ii w.lat)
                                w.lat.weightQ w.e.endpt (w.e.romVal.truncate 31) w.c.ii w.lat.winner
                have hSimpleDW' := hSimpleDW hlvT hage2 hfastC
                have hIssueFastT : (live && (w.c.age == 2#7) && CoreControl.isFastPc w.c.pc) = true := by
                  simp [hlvT, hage2, hfastC]
                have hSimpQWPost : wireBitsEq postW simpleQWiresObs simpBv := by
                  have hm : SimpleValHw st1
                      (if w.c.busy && permit && !w.c.fault && (w.c.age == 2#7) && CoreControl.isFastPc w.c.pc then simpBv else w.simpleVal)
                      (if w.c.busy && permit && !w.c.fault && (w.c.age == 2#7) && CoreControl.isFastPc w.c.pc then true else w.simpleK) :=
                    hw.hMemHw'.hSimple
                  have hcondT : (w.c.busy && permit && !w.c.fault && (w.c.age == 2#7) && CoreControl.isFastPc w.c.pc) = true := by
                    simp [hb, hp, hfault, hage2, hfastC]
                  rw [hcondT] at hm
                  simp only [↓reduceIte] at hm
                  have hdual : dffBitsDual st1 (simpleValDffs.map (·.idx)) simpBv true := by
                    intro k hk
                    have hsz : simpleValDffs.size = 64 := by native_decide
                    have hget : (simpleValDffs.map (·.idx)).getD k 0 = (simpleValDffs.getD k default).idx := by
                      simp [Array.getD, hsz, hk]
                    rw [hget]
                    exact hm k hk
                  exact simpleQ_wires_eq st1 hw.hsh1 true rx simpBv hdual
                refine ⟨simpBv, ?_, hSimpleDW', hSimpQWPost, ?_, ?_⟩
                · exact dpSimpleSpec_toNat_eq_fastExpected w.c.pc hfastS w.c.ii w.lat.weightQ w.e.endpt
                    (w.e.romVal.truncate 31) w.lat.winner tx w.written (curTx_op w.c sp.ram sp.tape) (hStepOkBusy hb)
                    (dpArg0Spec w.c.pc w.lat) (dpArg1Spec w.c.pc w.c.ii w.lat) ho.2.2.2.1
                    (fun har => ho.2.2.2.2.1 (by
                      have hall : ∀ p : Fin 104, opArity (pcInstr p.val).op ≥ 2 → isLutPc (BitVec.ofNat 8 p.val) = false := by native_decide
                      have hbv : BitVec.ofNat 8 w.c.pc.toNat = w.c.pc := BitVec.eq_of_toNat_eq (by simp)
                      rw [curTx_op] at har; simpa [hbv] using hall ⟨w.c.pc.toNat, hpcLt⟩ har))
                    (fun h1 => by
                      have hemb := embed_weightQ_eq w.c sp.ram w.written sp.tape w.lat w.wromBank h1 hellLt hiiLt hjjLt
                        (hStepOkBusy hb) hAge0_2.1 hAge0_2.2
                      have hf10 : fitsSigned 10 tx.val := by
                        rw [hemb.2.2.2.2]; have hdec := decodeWeightWord_bounds (weightAddrSpec w.c w.lat.token).toNat
                        -- actually `w.lat.weightQ = BitVec.ofInt 10 tx.val` and `signExtend 64 = ofInt 64 tx.val`, wait:
                        have hse := congrArg BitVec.toInt hemb.2.2.1
                        rw [BitVec.toInt_signExtend, show min 64 10 = 10 by decide] at hse
                        have hf64 := (hStepOkBusy hb).2.2; rw [(curTx_op w.c sp.ram sp.tape), h1] at hf64
                        -- `tx.val = argVal 2 tx.args`
                        have hto64 : (BitVec.ofInt 64 tx.val).toInt = tx.val :=
                          bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) _ hf64.2.2
                        rw [hto64] at hse
                        have h10l := BitVec.le_toInt w.lat.weightQ; have h10u := BitVec.toInt_lt (x := w.lat.weightQ)
                        have hbmod : w.lat.weightQ.toInt.bmod (2 ^ 10) = w.lat.weightQ.toInt := by
                          rw [Int.bmod_def]
                          have h1024 : (↑(2 ^ 10 : Nat) : Int) = 1024 := rfl
                          rw [h1024]
                          by_cases h0 : 0 ≤ w.lat.weightQ.toInt
                          · rw [Int.emod_eq_of_lt h0 (by omega)]; split <;> omega
                          · have hm : w.lat.weightQ.toInt % (1024 : Int) = w.lat.weightQ.toInt + 1024 := by omega
                            rw [hm]; split <;> omega
                        rw [hbmod] at hse
                        rw [← hemb.2.2.2.2, ← hse]; unfold fitsSigned; omega
                      rw [hemb.2.1, ← hemb.2.2.2.1]; exact bitVec_toInt_ofInt_of_fitsSigned 10 (by omega) _ hf10)
                    (fun hlut => by
                      have hok := curTx_exp_bounds w.c sp.ram w.written sp.tape hlut (hStepOkBusy hb)
                      have hev := hinv.hExpInv.2.2 hb hlut hage2
                      refine ⟨?_, by rw [← hok.2.2.1]; exact hok.2.2.2.1, by rw [← hok.2.2.1]; exact hok.2.2.2.2⟩
                      have hv := hev.1
                      rw [hok.2.2.1] at hv
                      unfold expValueOf at hv
                      cases hend : w.e.endpt
                      · simp only [hend, Bool.false_eq_true, ↓reduceIte] at hv ⊢
                        have h1 := congrArg Int.toNat hv
                        have h2 : (Int.ofNat w.e.romVal.toNat % (2147483648 : Int)).toNat = w.e.romVal.toNat % 2147483648 := by
                          change ((w.e.romVal.toNat : Int) % (2147483648 : Nat)).toNat = w.e.romVal.toNat % 2147483648
                          rw [← Int.natCast_emod, Int.toNat_natCast]
                        rw [BitVec.truncate, BitVec.toNat_setWidth]
                        rw [← h2]; exact h1
                      · simp only [hend, ↓reduceIte] at hv ⊢
                        have := congrArg Int.toNat hv
                        simpa using this)
                    (fun h77 => by have hn : w.c.pc.toNat = 77 := by rw [h77]; rfl
                                   simp [tx, curTx, hn, pcInstr, tpTransaction, tpEvalArgs, argVal])
                    (fun h102 => by
                      have hn : w.c.pc.toNat = 102 := by rw [h102]; rfl
                      have ha2 : argVal 2 tx.args = Int.ofNat w.c.ii.toNat := by
                        simp [tx, curTx, hn, pcInstr, tpTransaction, tpEvalArgs, tpEvalIdx, ctrlEnv, argVal]
                      have hwin := ho.2.2.2.2.2.2.1 h102
                      have harg3 : argVal 3 tx.args = sp.ram (.scalar .winner) := by
                        simp [tx, curTx, hn, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpRead, argVal]
                      have hokW := (hinv.hExecBusy hb).2.hbest102 (Or.inl hn)
                      have hf10 : fitsSigned 10 (argVal 3 tx.args) := by rw [harg3]; unfold fitsSigned; omega
                      exact ⟨ha2, by rw [hwin.2.1]; exact bitVec_toInt_ofInt_of_fitsSigned 10 (by omega) _ hf10⟩)
                · intro hEmb
                  have h1 : w.c.pc = 1#8 := by
                    have hall : ∀ p : Fin 104, (pcInstr p.val).op = .embed → p.val = 1 := by native_decide
                    exact BitVec.eq_of_toNat_eq (hall ⟨w.c.pc.toNat, hpcLt⟩ ((curTx_op w.c sp.ram sp.tape).symm.trans hEmb))
                  have hemb := embed_weightQ_eq w.c sp.ram w.written sp.tape w.lat w.wromBank h1 hellLt hiiLt hjjLt
                    (hStepOkBusy hb) hAge0_2.1 hAge0_2.2
                  rw [← hemb.2.2.2.1]; have hok := (hStepOkBusy hb).2.2; rw [hEmb] at hok; exact hok.2.2
                · intro hLut
                  have hlutPc : isLutPc w.c.pc = true := by
                    have hall : ∀ p : Fin 104, (pcInstr p.val).op = .lut → isLutPc (BitVec.ofNat 8 p.val) = true := by native_decide
                    have hbv : BitVec.ofNat 8 w.c.pc.toNat = w.c.pc := BitVec.eq_of_toNat_eq (by simp)
                    simpa [hbv] using hall ⟨w.c.pc.toNat, hpcLt⟩ ((curTx_op w.c sp.ram sp.tape).symm.trans hLut)
                  have hok := curTx_exp_bounds w.c sp.ram w.written sp.tape hlutPc (hStepOkBusy hb)
                  rw [← hok.2.2.1]; exact ⟨hok.2.2.2.1, hok.2.2.2.2⟩
              · -- `.general`
                intro hcls
                have hgen := (pcIssueClass_partition w.c.pc hpcLt).2.2.1.mpr hcls
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hgen
                have hOpFlags : (tx.op == .mul) = isMulPc w.c.pc ∧ (tx.op == .msub) = isMsubPc w.c.pc := by
                  have hall : ∀ p : Fin 104, ((pcInstr p.val).op == .mul) = isMulPc (BitVec.ofNat 8 p.val) ∧
                      ((pcInstr p.val).op == .msub) = isMsubPc (BitVec.ofNat 8 p.val) := by native_decide
                  have hbv : BitVec.ofNat 8 w.c.pc.toNat = w.c.pc := BitVec.eq_of_toNat_eq (by simp)
                  rw [curTx_op]; simpa [hbv] using hall ⟨w.c.pc.toNat, hpcLt⟩
                have hIsMulT : (issue && isMultiplyPc w.c.pc) = true := by simp [hisT, hgen.1]
                have hMulIn := hMulGenIn hlvT hage2 hgen.1 hgen.2
                have hne1 : w.c.pc ≠ 1#8 := fun h => by rw [h] at hgen; cases hgen.1
                have hnlut : isLutPc w.c.pc = false := by
                  have hall : ∀ p : Fin 104, isMultiplyPc (BitVec.ofNat 8 p.val) = true → isLutPc (BitVec.ofNat 8 p.val) = false := by native_decide
                  have hbv : BitVec.ofNat 8 w.c.pc.toNat = w.c.pc := BitVec.eq_of_toNat_eq (by simp)
                  simpa [hbv] using hall ⟨w.c.pc.toNat, hpcLt⟩ (by simpa [hbv] using hgen.1)
                have hAInEq : (if isMulPc w.c.pc then dpArg0Spec w.c.pc w.lat else dpArg1Spec w.c.pc w.c.ii w.lat).truncate 47 =
                    BitVec.ofInt 47 (if (tx.op == .mul) then argVal 0 tx.args else argVal 1 tx.args) := by
                  rw [hOpFlags.1, ho.2.2.2.1, ho.2.2.2.2.1 hnlut]
                  cases isMulPc w.c.pc <;> exact bitVec_ofInt_truncate_64 (by omega) _
                have hBInEq : (if isMulPc w.c.pc then dpArg1Spec w.c.pc w.c.ii w.lat else dpArg2Spec w.c.pc w.c.ii w.lat).truncate 33 =
                    BitVec.ofInt 33 (if (tx.op == .mul) then argVal 1 tx.args else argVal 2 tx.args) := by
                  rw [hOpFlags.1, ho.2.2.2.2.1 hnlut, ho.2.2.2.2.2.1 hne1]
                  cases isMulPc w.c.pc <;> exact bitVec_ofInt_truncate_64 (by omega) _
                have hAccPost : wireBitsEq postW mulAccQWires (if (tx.op == .mul) then 0#64 else dpArg0Spec w.c.pc w.lat) := by
                  have hAccD := hPostMul.1
                  have hstepAcc : ∀ (ma : BitVec 47) (mb : BitVec 33) (wc : BitVec 10) (wa : BitVec 16),
                      (mulStep permit w.c.toStatus (dpArg0Spec w.c.pc w.lat) ma mb wc wa w.ml).accKnown = true ∧
                      (mulStep permit w.c.toStatus (dpArg0Spec w.c.pc w.lat) ma mb wc wa w.ml).acc =
                        if (tx.op == .mul) then 0#64 else dpArg0Spec w.c.pc w.lat := by
                    intro ma mb wc wa
                    have hfire : (w.c.toStatus.busy && permit && !w.c.toStatus.fault && (w.c.toStatus.age == 2#7) && isMultiplyPc w.c.toStatus.pc) = true := by
                      simp [CoreCtrlRegs.toStatus, hb, hp, hfault, hage2, hgen.1]
                    unfold mulStep
                    dsimp only
                    rw [hfire]
                    simp only [↓reduceIte, CoreCtrlRegs.toStatus, hOpFlags.1]
                    exact ⟨trivial, rfl⟩
                  rw [(hstepAcc _ _ _ _).1, (hstepAcc _ _ _ _).2] at hAccD
                  exact fun b hb' => eq_of_ofDual_le (hAccD b hb')
                rw [hAInEq, hBInEq] at hMulIn
                refine ⟨by rw [bne, h5399, hOpFlags.2],
                        by rw [h2530, hOpFlags.2],
                        by rw [h766, hIsMulT]; rfl,
                        by rw [h5181, hOpFlags.1, hIsMulT]; simp,
                        h1241, hAccPost, hMulIn.1, hMulIn.2.1, hMulIn.2.2⟩
              · -- `.trained`
                intro hcls
                have htr := (pcIssueClass_partition w.c.pc hpcLt).2.2.2.1.mpr hcls
                simp only [Bool.and_eq_true] at htr
                have hnm : isMulPc w.c.pc = false ∧ isMsubPc w.c.pc = false := by
                  have hall : ∀ p : Fin 104, isW10Pc (BitVec.ofNat 8 p.val) = true →
                      isMulPc (BitVec.ofNat 8 p.val) = false ∧ isMsubPc (BitVec.ofNat 8 p.val) = false := by native_decide
                  have hbv : BitVec.ofNat 8 w.c.pc.toNat = w.c.pc := BitVec.eq_of_toNat_eq (by simp)
                  simpa [hbv] using hall ⟨w.c.pc.toNat, hpcLt⟩ (by simpa [hbv] using htr.2)
                have hne1 : w.c.pc ≠ 1#8 := fun h => by rw [h] at htr; cases htr.2
                have hIsMulT : (issue && isMultiplyPc w.c.pc) = true := by simp [hisT, htr.1]
                have hAccPost : wireBitsEq postW mulAccQWires (dpArg0Spec w.c.pc w.lat) := by
                  have hAccD := hPostMul.1
                  have hfire : (w.c.toStatus.busy && permit && !w.c.toStatus.fault && (w.c.toStatus.age == 2#7) && isMultiplyPc w.c.toStatus.pc) = true := by
                    simp [CoreCtrlRegs.toStatus, hb, hp, hfault, hage2, htr.1]
                  have hstepAcc : ∀ (ma : BitVec 47) (mb : BitVec 33) (wc : BitVec 10) (wa : BitVec 16),
                      (mulStep permit w.c.toStatus (dpArg0Spec w.c.pc w.lat) ma mb wc wa w.ml).accKnown = true ∧
                      (mulStep permit w.c.toStatus (dpArg0Spec w.c.pc w.lat) ma mb wc wa w.ml).acc = dpArg0Spec w.c.pc w.lat := by
                    intro ma mb wc wa
                    unfold mulStep
                    dsimp only
                    rw [hfire]
                    simp only [↓reduceIte, CoreCtrlRegs.toStatus, hnm.1, Bool.false_eq_true]
                    exact ⟨trivial, trivial⟩
                  rw [(hstepAcc _ _ _ _).1, (hstepAcc _ _ _ _).2] at hAccD
                  exact fun b hb' => eq_of_ofDual_le (hAccD b hb')
                have hw10 := hW10In hlvT hage2 htr.2
                have htr16 : (dpArg2Spec w.c.pc w.c.ii w.lat).extractLsb' 0 16 = BitVec.ofInt 16 (argVal 2 tx.args) := by
                  rw [ho.2.2.2.2.2.1 hne1]
                  have h1 : (BitVec.ofInt 64 (argVal 2 tx.args)).extractLsb' 0 16 = (BitVec.ofInt 64 (argVal 2 tx.args)).truncate 16 := by
                    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
                  rw [h1]; exact bitVec_ofInt_truncate_64 (by omega) _
                rw [htr16] at hw10
                have h5181' : preW.getD 5181 .x = Bit4.ofBool (w.c.busy && permit && !w.c.fault && (w.c.age == 2#7) && isMultiplyPc w.c.pc && isMulPc w.c.pc) := h5181
                refine ⟨by rw [h5399, hnm.2]; rfl, by rw [h2530, hnm.2]; rfl,
                        by rw [h766, hIsMulT]; rfl, by rw [h5181', hnm.1, Bool.and_false]; rfl,
                        hAccPost, hw10⟩
              · -- `.root`
                intro hcls
                have hrt := (pcIssueClass_partition w.c.pc hpcLt).2.2.2.2.2.mpr hcls
                have hrv := (rootStateInv_ready_valid hinv.hRootInv hb hrt).1 hage2
                have hRadPost : (rootStep permit w.c.toStatus ((dpArg0Spec w.c.pc w.lat).extractLsb' 0 45) w.rt).rad =
                    0#1 ++ (dpArg0Spec w.c.pc w.lat).extractLsb' 0 45 := by
                  unfold rootStep; simp [CoreCtrlRegs.toStatus, hp, hb, hfault, hage2, hrt, hrv.1, hrv.2]
                have h7879' : preW.getD 7879 .x = Bit4.ofBool (!permit || (permit && w.c.busy && !w.c.fault && (w.c.age == 2#7) && isRootPc w.c.pc && !w.rt.busy && !w.rt.valid) || w.rt.busy) := h7879
                refine ⟨by rw [h7879', hp, hb, hfault, hage2, hrt, hrv.1, hrv.2]; rfl, h7906, h278,
                        hRootLoad hlvT hage2 hrt, by rw [← hRadPost]; exact hPostRoot.2.2.2⟩
              · -- `.divider`
                intro hcls
                have hdv := (pcIssueClass_partition w.c.pc hpcLt).2.2.2.2.1.mpr hcls
                have hdvBnd := curTx_div_bounds w.c sp.ram w.written sp.tape hdv (hStepOkBusy hb)
                have hrv := (divStateInv_ready_valid hinv.hDivInv hb hdv ⟨hdvBnd.1, hdvBnd.2.1, hdvBnd.2.2.1⟩).1 hage2
                have hdl := hDivLoad hlvT hage2 hdv
                have hdStep :
                    (divStep permit w.c.toStatus (dpArg0Spec w.c.pc w.lat) (dpArg1Spec w.c.pc w.c.ii w.lat) w.dv).neg =
                      (dpArg0Spec w.c.pc w.lat).getLsbD 63 ∧
                    (divStep permit w.c.toStatus (dpArg0Spec w.c.pc w.lat) (dpArg1Spec w.c.pc w.c.ii w.lat) w.dv).dbz =
                      (dpArg1Spec w.c.pc w.c.ii w.lat == 0#64) ∧
                    (divStep permit w.c.toStatus (dpArg0Spec w.c.pc w.lat) (dpArg1Spec w.c.pc w.c.ii w.lat) w.dv).divid =
                      (if (dpArg0Spec w.c.pc w.lat).getLsbD 63 then -(dpArg0Spec w.c.pc w.lat) else dpArg0Spec w.c.pc w.lat) ∧
                    (divStep permit w.c.toStatus (dpArg0Spec w.c.pc w.lat) (dpArg1Spec w.c.pc w.c.ii w.lat) w.dv).divis =
                      dpArg1Spec w.c.pc w.c.ii w.lat := by
                  unfold divStep; simp [CoreCtrlRegs.toStatus, hp, hb, hfault, hage2, hdv, hrv.1, hrv.2.1]
                have h7334' : preW.getD 7334 .x = Bit4.ofBool (!permit || (w.c.busy && permit && !w.c.fault && (w.c.age == 2#7) && isDivPc w.c.pc && !w.dv.busy && !w.dv.valid) || w.dv.busy) := h7334
                have h6431' : preW.getD 6431 .x = Bit4.ofBool (!permit || (w.c.busy && permit && !w.c.fault && (w.c.age == 2#7) && isDivPc w.c.pc && !w.dv.busy && !w.dv.valid)) := h6431
                refine ⟨by rw [h7334', hp, hb, hfault, hage2, hdv, hrv.1, hrv.2.1]; rfl,
                        by rw [h6431', hp, hb, hfault, hage2, hdv, hrv.1, hrv.2.1]; rfl, h7387, h278,
                        hdl.2.2.2, by rw [hPostDiv.2.1, hdStep.1],
                        hdl.2.1, by rw [hPostDiv.2.2.1, hdStep.2.1],
                        hdl.2.2.1, by rw [← hdStep.2.2.1]; exact hPostDiv.2.2.2.2.2.2.2,
                        hdl.1, by rw [← hdStep.2.2.2]; exact hPostDiv.2.2.2.2.2.2.1⟩
            have hIssEv := issueClassesToEvents_single preW postW w.c sp.owner ghost.fetched tx hpcLt
              (curTx_op w.c sp.ram sp.tape) hDstRec hArgsEq hAuth
            have hAge2Ne0 : (w.c.age == 0#7) = false := by rw [hage2]; rfl
            have hAge2Ne1 : (w.c.age == 1#7) = false := by rw [hage2]; rfl
            have hfa2F : pcIsFinalAge w.c.pc 2#7 = false := by rw [← hage2]; exact hfaF
            have h2ne0 : (2#7 == 0#7) = false := rfl
            have h2ne1 : (2#7 == 1#7) = false := rfl
            rw [hObsRec, hObsGhost]
            simp only [hPermEq, hp, hb, hfault, hAge2Ne0, hAge2Ne1, hfaF, hcdF, hisT, htwF, hOwn, hage2,
                       hfa2F, h2ne0, h2ne1,
                       hNoReads, orderPhysicalReads_nil, laneRowsToEvents_nil, hIssEv,
                       beq_self_eq_true, Bool.true_and, Bool.and_false, Bool.false_and,
                       Bool.not_true, Bool.not_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                       List.nil_append, List.append_nil]
            refine ⟨trivial, trivial, ?_, fun h => by cases h⟩
            intro h12'
            -- `c'.age = 2 + 1 = 3` (since `hfaF` and `hage2`), contradicting `c'.age = 1 ∨ c'.age = 2`!
            have hc'Age3 : c'.age = 3#7 := by
              have hnb := core_noBad_holds w.c tx w.e w.rt w.dv hb hinv.hExpInv hinv.hRootInv hinv.hDivInv
                (fun hdv => let b := curTx_div_bounds w.c sp.ram w.written sp.tape hdv (hStepOkBusy hb); ⟨b.1, b.2.1, b.2.2.1⟩)
              dsimp only [c', coreCtrlStep]
              simp only [hp, hb, hfault, hfaF, Bool.not_true, Bool.not_false, Bool.true_and,
                         Bool.and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                         hnb.1, hnb.2, Bool.or_false]
              rw [hage2]; rfl
            rw [hc'Age3] at h12'; rcases h12' with h | h <;> cases h
          · -- **`age ≥ 3`**: final-age write (`coreDone` or normal write) OR middle silent cycle!
            have hNoReads := hSil2 hage0 hage1
            have hisF : issue = false := by simp [issue, beq_false_of_ne hage2]
            have hNe0 : (w.c.age == 0#7) = false := beq_false_of_ne hage0
            have hNe1 : (w.c.age == 1#7) = false := beq_false_of_ne hage1
            have hNe2 : (w.c.age == 2#7) = false := beq_false_of_ne hage2
            by_cases hfa : pcIsFinalAge w.c.pc w.c.age = true
            · -- Final-age write!
              cases hcd : coreDone
              · -- Normal write (`coreDone = false`)
                have htwF : out.tapeWe = false := by rw [hTapeWeEq, hcd]
                rw [hObsRec, hObsGhost]
                simp only [hPermEq, hp, hb, hfault, hNe0, hNe1, hNe2, hfa, hcd, hisF, htwF, hOwn,
                           hNoReads, orderPhysicalReads_nil, issueClassesToEvents_nil,
                           Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
                           Bool.not_true, Bool.not_false, Bool.false_or, Bool.false_eq_true,
                           ↓reduceIte, List.nil_append, List.append_nil, laneRowsToEvents,
                           List.map_cons, List.map_nil, hDstEq]
                refine ⟨trivial, trivial, ?_, fun h => absurd h hage0⟩
                intro h12'
                have hc'Age0 : c'.age = 0#7 := by
                  have hnb := core_noBad_holds w.c tx w.e w.rt w.dv hb hinv.hExpInv hinv.hRootInv hinv.hDivInv
                    (fun hdv => let b := curTx_div_bounds w.c sp.ram w.written sp.tape hdv (hStepOkBusy hb); ⟨b.1, b.2.1, b.2.2.1⟩)
                  have hnb2 := hnb.2
                  rw [hfa, Bool.true_and] at hnb2
                  dsimp only [c', coreCtrlStep]
                  simp only [hnb.1, hnb2, hp, hb, hfault, hfa, Bool.not_true, Bool.not_false, Bool.true_and,
                             Bool.and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                             Bool.or_false]
                rw [hc'Age0] at h12'; rcases h12' with h | h <;> cases h
              · -- `coreDone = true`: write + winner read + tape write!
                have htwT : out.tapeWe = true := by rw [hTapeWeEq, hcd]
                have hwdEq : out.tapeWData = winner9 := by unfold out svcCombEval; simp [hcd]
                rw [hObsRec, hObsGhost]
                simp only [hPermEq, hp, hb, hfault, hNe0, hNe1, hNe2, hfa, hcd, hisF, htwT, hwdEq, hOwn,
                           hNoReads, orderPhysicalReads_nil, issueClassesToEvents_nil,
                           Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
                           Bool.not_true, Bool.not_false, Bool.true_or, Bool.or_true, Bool.false_or,
                           Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
                           laneRowsToEvents, List.map_cons, List.map_nil, List.isEmpty_cons,
                           List.cons_append, hDstEq, hinv.hSvcRef.2.2.1]
                exact ⟨trivial, trivial⟩
            · -- Middle silent cycle (`3 ≤ age < finalAge`)
              have hfaF : pcIsFinalAge w.c.pc w.c.age = false := Bool.eq_false_iff.mpr hfa
              have hcdF : coreDone = false := by simp [coreDone, hfaF]
              have htwF : out.tapeWe = false := by rw [hTapeWeEq, hcdF]
              rw [hObsRec, hObsGhost]
              simp only [hPermEq, hp, hb, hfault, hNe0, hNe1, hNe2, hfaF, hcdF, hisF, htwF, hOwn,
                         hNoReads, orderPhysicalReads_nil, issueClassesToEvents_nil,
                         Bool.true_and, Bool.and_false, Bool.false_and, Bool.not_true, Bool.not_false,
                         Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append,
                         List.append_nil, laneRowsToEvents, List.map_nil]
              refine ⟨trivial, trivial, ?_, fun h => absurd h hage0⟩
              intro h12'
              have hAgeGe3 : 3 ≤ w.c.age.toNat := by
                have h0 : w.c.age.toNat ≠ 0 := fun h => hage0 (BitVec.eq_of_toNat_eq h)
                have h1 : w.c.age.toNat ≠ 1 := fun h => hage1 (BitVec.eq_of_toNat_eq h)
                have h2 : w.c.age.toNat ≠ 2 := fun h => hage2 (BitVec.eq_of_toNat_eq h)
                omega
              have hAgeLt : w.c.age.toNat < pcSlot w.c.pc := hinv.hCtrlGood.2.2.2.2.2.2.1
              have hAgeLt127 : w.c.age.toNat < 127 := by
                have hslot : pcSlot w.c.pc ≤ 128 := by unfold pcSlot; split <;> omega
                have hne127 : w.c.age.toNat ≠ 127 := by
                  intro h127; have : w.c.age = 127#7 := BitVec.eq_of_toNat_eq h127
                  unfold pcIsFinalAge at hfaF; split at hfaF
                  · rw [this] at hfaF; cases hfaF
                  · rename_i hns; have h8 : pcSlot w.c.pc = 8 := by unfold pcSlot; simp [pcIsSlow] at hns; simp [hns]
                    omega
                omega
              have hc'Age : c'.age = w.c.age + 1#7 := by
                have hnb := core_noBad_holds w.c tx w.e w.rt w.dv hb hinv.hExpInv hinv.hRootInv hinv.hDivInv
                  (fun hdv => let b := curTx_div_bounds w.c sp.ram w.written sp.tape hdv (hStepOkBusy hb); ⟨b.1, b.2.1, b.2.2.1⟩)
                dsimp only [c', coreCtrlStep]
                simp only [hp, hb, hfault, hfaF, Bool.not_true, Bool.not_false, Bool.true_and,
                           Bool.and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                           hnb.1, hnb.2, Bool.or_false]
              have hGe4 : c'.age.toNat = w.c.age.toNat + 1 := by
                rw [hc'Age, BitVec.toNat_add]; simp; omega
              rcases h12' with h | h <;> (rw [h] at hGe4; simp at hGe4; omega)

/-! ## 8. Master Single-Cycle Refinement Theorem (`core_service_step_refines`) -/

private theorem tpV2EffectsOk_refl_nonRead (evs : List Event) (h : tpV2ReadBatch evs = false) :
    tpV2EffectsOk evs evs = true := by
  rw [tpV2_mixed_and_non_read_effects_are_exact h]; exact beq_self_eq_true evs

private theorem tpV2EffectsOk_eq_self (evs : List Event) :
    tpV2EffectsOk evs evs = true := by
  cases h : tpV2ReadBatch evs
  · exact tpV2EffectsOk_refl_nonRead evs h
  · unfold tpV2EffectsOk; rw [h]; simp only [↓reduceIte]
    have haux : ∀ (xs seen : List Event), tpV2MatchReads xs xs seen = true := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons e rest ih => intro seen; simp [tpV2MatchReads, ih]
    exact haux evs []

private theorem tpEngine_cons (rom : RomFn) (s : ServiceState) (blk : Block) (rest : List Block)
    (h : s.plan = blk :: rest) :
    tpEngine rom s =
      let tx := if s.age == 0 then tpTransaction (tpDecode blk s.index) s.ram rom s.tape
                else s.txn.getD { op := .copy, args := [], dst := .scalar .a, val := 0 }
      let indexed := tx.op == .embed || tx.op == .lut
      let lastp := s.age == tpSlot tx.op - 1
      let endBlock := s.index + 1 == tpCount blk
      let done := lastp && endBlock && rest.isEmpty
      let events :=
        if s.age == 0 then tpReads (if indexed then tx.args.dropLast else tx.args) s.owner
        else if s.age == 1 && indexed then tpReads (match tx.args.getLast? with | some x => [x] | none => []) s.owner
        else if s.age == 2 then [.issue s.owner tx.op tx.args tx.dst]
        else if lastp then [.write s.owner tx.dst tx.val]
        else []
      let s1 := if s.age == 0 then { s with txn := some tx } else s
      if !lastp then ({ s1 with age := s.age + 1 }, events, none)
      else
        let ram' := s.ram.write tx.dst tx.val
        let s2 := { s1 with ram := ram', index := if endBlock then 0 else s.index + 1,
                            plan := if endBlock then rest else s.plan, age := 0 }
        if !done then (s2, events, none)
        else
          let ans := (tpRead (.scalar .winner) ram' rom s.tape).toNat
          let s3 := tpReply 0x81 ans { s2 with cached := s.tape.length, tape := s.tape ++ [ans] }
          let extra := [.read s.owner (.scalar .winner) (Int.ofNat ans),
                        .write s.owner (.idx1 .tape s.tape.length) (Int.ofNat ans)]
          (s3, events ++ extra, some (s.tape, ans)) := by
  rcases s with ⟨srx, stx, sp_, stp, sc, sram, spl, si, sa, so, stxn⟩
  dsimp only at h; subst h; rfl

set_option maxHeartbeats 1200000 in
/-- **Unconditional Single-Cycle Hardware-to-Spec Refinement Theorem**:
    For EVERY state `st` (`StateShape serviceNetlist st`) satisfying `CoreServiceRel st sp ghost`,
    EVERY input pins `(rst, rx) : Bool × Bool`, and EVERY cycle index `edge : Nat`,
    one rising edge of the full 16,102-wire `serviceNetlist` preserves `CoreServiceRel`,
    drives `obs.1.uartTx = some (tpTxPin cyc.1.tx)`, and emits 47-lane + issue-payload
    events satisfying `tpV2EffectsOk cyc.2.1 obs.1.events = true`! -/
theorem core_service_step_refines (st : CircuitState) (sp : ServiceState) (ghost : ObserverGhost)
    (pins : Bool × Bool) (edge : Nat)
    (hsh : StateShape serviceNetlist st)
    (hrel : CoreServiceRel st sp ghost) :
    let r := evalObservedRise serviceNetlist serviceRoms st (AssertedReset.serviceInputs pins.1 pins.2)
    let obs := observeBoardEdge r.2.1 r.2.2 edge ghost
    let cyc := tpCycle pins edge netlistRomFn sp
    CoreServiceRel r.1 cyc.1 obs.2 ∧
    obs.1.uartTx = some (tpTxPin cyc.1.tx) ∧
    tpV2EffectsOk cyc.2.1 obs.1.events = true := by
  rcases pins with ⟨rst, rx⟩
  rcases hrel with ⟨w, hinv⟩
  cases rst
  · -- **`rst = false`**: asserted reset!
    have hRec := s14_asserted_reset_emits_board_record st hsh rx edge ghost
    have hResetRel := core_service_reset_establishes st hsh (w.lat.b.getLsbD 1) hinv.hMemHw.hB279 rx
    rw [← evalObservedRise_serviceInputs_eq_svcInputs] at hResetRel
    dsimp only [tpCycle]
    simp only [Bool.not_false, ↓reduceIte]
    rw [hRec]
    exact ⟨hResetRel, rfl, rfl⟩
  · -- **`rst = true`**: normal post-reset rising edge!
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let st1 := stepSeqEdge serviceNetlist serviceRoms st preW false
    let postW := evalCombAll serviceNetlist st1 (seedAll serviceNetlist st1 (svcInputs true rx))
    have hsh1 : StateShape serviceNetlist st1 :=
      stepSeqEdge_shape serviceNetlist serviceNetlist_dsp_wf serviceRoms hsh preW
    have hEvalEq : evalObservedRise serviceNetlist serviceRoms st (AssertedReset.serviceInputs true rx) = (st1, preW, postW) := by
      rw [evalObservedRise_serviceInputs_eq_svcInputs]
      exact evalObservedRise_rstHigh_service serviceRoms st hsh rx hsh1
    have hw := core_hw_step_rstHigh st hsh sp ghost w hinv rx
    have hObs := core_observer_step_rstHigh st hsh sp ghost w hinv rx edge hw
    -- Shorthands matching `CoreHwStepResult`
    let out0 := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy false 0#9
    let permit := out0.permit
    let start := out0.start
    let live := w.c.busy && permit && !w.c.fault
    let store := live && pcIsFinalAge w.c.pc w.c.age
    let issueFast := live && (w.c.age == 2#7) && CoreControl.isFastPc w.c.pc
    let wread := live && ((w.c.pc == 1#8 && w.c.age == 1#7) || (w.c.pc != 1#8 && isWeightPc w.c.pc && w.c.age == 0#7))
    let tapeRead := live && (w.c.age == 0#7) && (w.c.pc == 0#8)
    let coreDone := live && pcIsFinalAge w.c.pc w.c.age && (w.c.pc == 103#8) && (w.c.ii == 511#9)
    let winner9 := (BitVec.ofInt 10 (sp.ram (.scalar .winner))).truncate 9
    let out := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy coreDone winner9
    let r' := rxStep rx w.r
    let sv' := svcTxStep w.sv w.r.byteValid w.r.byteOut w.c.busy coreDone winner9
    let c' := coreCtrlStep permit start w.sv.length w.sv.cached w.rt.busy w.rt.valid w.e.valid w.dv.valid w.dv.busy w.dv.fault w.c
    let arg0 := dpArg0Spec w.c.pc w.lat
    let arg1 := dpArg1Spec w.c.pc w.c.ii w.lat
    let arg2 := dpArg2Spec w.c.pc w.c.ii w.lat
    let mulAIn : BitVec 47 := (if isMulPc w.c.pc then arg0 else arg1).truncate 47
    let mulBIn : BitVec 33 := (if isMulPc w.c.pc then arg1 else arg2).truncate 33
    let e' := expStep permit w.c.toStatus arg0 w.e
    let rt' := rootStep permit w.c.toStatus (arg0.extractLsb' 0 45) w.rt
    let dv' := divStep permit w.c.toStatus arg0 arg1 w.dv
    let ml' := mulStep permit w.c.toStatus arg0 mulAIn mulBIn (arg1.truncate 10) (arg2.truncate 16) w.ml
    let tapeNext := if tapeRead then BitVec.ofNat 9 (sp.tape.getD w.c.pos.toNat 0) else w.lat.tape
    let tapeKNext := if tapeRead then true else w.lat.tapeK
    let simpleD := dpSimpleSpec w.c.pc arg0 arg1 w.lat.weightQ w.e.endpt (w.e.romVal.truncate 31) w.c.ii w.lat.winner
    let tx := curTx w.c sp.ram sp.tape
    let ram' := if store then RamState.write sp.ram (corePcDst w.c) tx.val else sp.ram
    let written' := if store then markWritten w.written (corePcDst w.c) else w.written
    let lat' := nextCoreReadLatches w.c permit sp.ram w.written w.lat tapeNext tapeKNext
    let simpleVal' := if issueFast then simpleD else w.simpleVal
    let simpleK' := if issueFast then true else w.simpleK
    let wromBank' := if wread then (weightAddrSpec w.c w.lat.token).extractLsb' 14 4 else w.wromBank
    let indexed := tx.op == .embed || tx.op == .lut
    have hRxRef' : RxRefines r' (tpRx rx sp.rx) := rxStep_refines rx hinv.hRxRef
    have hBnd := coreCtrlGood_bvBounds hinv.hCtrlGood
    rcases hBnd with ⟨hpcLt, hellLt, hiiLt, hjjLt, hkkLt⟩
    have hfault : w.c.fault = false := hinv.hCtrlGood.1
    have hTokLt' : lat'.token.toNat < 512 := by
      dsimp only [lat', nextCoreReadLatches]
      split
      · rename_i hfetch1
        simp only [Bool.and_eq_true, beq_iff_eq] at hfetch1
        have htokB := (hinv.hExecBusy hfetch1.1.1.1.1).2.htok (by rw [hfetch1.2]; decide)
        rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · exact hinv.hTokLt
    have hObsUart : (observeBoardEdge preW postW edge ghost).1.uartTx = some (!sv'.txBusy || sv'.txShift.getLsbD 0) := hObs.1
    have hObsRest :
        (if !permit then
           (observeBoardEdge preW postW edge ghost).1.events = [.invalidate edge] ∧
           (observeBoardEdge preW postW edge ghost).2 = ObserverGhost.empty
         else if w.c.busy then
           (if w.c.age == 0#7 then
              tpV2EffectsOk (tpReads (if indexed then tx.args.dropLast else tx.args) sp.owner) (observeBoardEdge preW postW edge ghost).1.events = true
            else if w.c.age == 1#7 && indexed then
              (observeBoardEdge preW postW edge ghost).1.events = tpReads (match tx.args.getLast? with | some x => [x] | none => []) sp.owner
            else if w.c.age == 2#7 then
              (observeBoardEdge preW postW edge ghost).1.events = [.issue sp.owner tx.op tx.args tx.dst]
            else if pcIsFinalAge w.c.pc w.c.age then
              if coreDone then
                (observeBoardEdge preW postW edge ghost).1.events = [.write sp.owner tx.dst tx.val,
                                .read sp.owner (.scalar .winner) (Int.ofNat winner9.toNat),
                                .write sp.owner (.idx1 .tape sp.tape.length) (Int.ofNat winner9.toNat)]
              else
                (observeBoardEdge preW postW edge ghost).1.events = [.write sp.owner tx.dst tx.val]
            else
              (observeBoardEdge preW postW edge ghost).1.events = []) ∧
           (if coreDone then (observeBoardEdge preW postW edge ghost).2 = ObserverGhost.empty
            else (observeBoardEdge preW postW edge ghost).2.owner = some sp.owner ∧
                 ((c'.age = 1#7 ∨ c'.age = 2#7) →
                   c'.busy = true → c'.pc = w.c.pc → c'.pos = w.c.pos → c'.ell = w.c.ell →
                   c'.ii = w.c.ii → c'.jj = w.c.jj → c'.kk = w.c.kk →
                   GhostFetchedInv c' lat'.token (dpArg0Spec c'.pc lat') (observeBoardEdge preW postW edge ghost).2.fetched) ∧
                 (w.c.age = 0#7 →
                   (w.c.pc = 1#8 → (observeBoardEdge preW postW edge ghost).2.fetched.find? (fun f => f.bank == ":weights") = none) ∧
                   (isLutPc w.c.pc = true → (observeBoardEdge preW postW edge ghost).2.fetched.find? (fun f => f.bank == ":exp") = none)))
         else
           (if out.tapeWe then
              (observeBoardEdge preW postW edge ghost).1.events = [.write edge (.idx1 .tape sp.tape.length) (Int.ofNat out.tapeWData.toNat)]
            else
              (observeBoardEdge preW postW edge ghost).1.events = []) ∧
           (if c'.busy then (observeBoardEdge preW postW edge ghost).2 = { owner := some edge, fetched := [] }
            else (observeBoardEdge preW postW edge ghost).2 = ObserverGhost.empty)) := hObs.2
    -- Rewrite `evalObservedRise` to `(st1, preW, postW)`
    dsimp only
    rw [hEvalEq]
    dsimp only [tpCycle]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- Split on `sp.tx`
    cases hTx : sp.tx with
    | some t =>
      -- **Case 1: TX sending (`sp.tx = some t`)**
      have hbF : w.c.busy = false := hinv.hTxIdle (by rw [hTx]; rfl)
      have hSendT : w.sv.sending = true := by have h := hinv.hSvcRef.2.1; rw [hTx] at h; exact h.1
      have hPermT : permit = true := by unfold permit out0 svcCombEval; simp [hSendT]
      have hStartF : start = false := by unfold start out0 svcCombEval; simp [hSendT]
      have hTapeWeF : out.tapeWe = false := by
        have hcdF : coreDone = false := by simp [coreDone, live, hbF]
        unfold out svcCombEval; simp [hSendT, hcdF]
      have hcdF : coreDone = false := by simp [coreDone, live, hbF]
      have hc'Eq : c' = w.c := by
        rcases hwc : w.c with ⟨cb, cf, cpc, cage, cpos, clq, cell, cii, cjj, ckk⟩
        rw [hwc] at hbF hfault
        dsimp only at hbF hfault; subst hbF; subst hfault
        simp [c', coreCtrlStep, hPermT, hStartF, hwc]
      have hSvcRef' : SvcTxRefines sv' (st1.sdpx9bs.getD 0 sdpx9bAllX)
          { sp with rx := tpRx rx sp.rx, tx := tpTxAdvance (some t) } := by
        have hsb' : TapeRamRefines (st1.sdpx9bs.getD 0 sdpx9bAllX) sp.tape := by
          have h := hw.hTapeRam'.1; rw [hTapeWeF] at h; exact h
        have hsv'Eq : sv' = svcTxStep w.sv w.r.byteValid w.r.byteOut w.c.busy false winner9 := by
          simp [sv', hcdF]
        rw [hsv'Eq]
        exact svcTxStep_refines_sending hinv.hSvcRef hTx hsb' w.r.byteValid w.r.byteOut w.c.busy winner9 _
      have hUartEq : (!sv'.txBusy || sv'.txShift.getLsbD 0) = tpTxPin (tpTxAdvance (some t)) :=
        txRefines_uartTx hSvcRef'.2.1
      simp only [hPermT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbF, hTapeWeF, hc'Eq] at hObsRest
      simp only [Option.isSome_some, ↓reduceIte]
      refine ⟨⟨⟨r', sv', c', e', rt', dv', ml', written', lat', simpleVal', simpleK', wromBank'⟩, ?_⟩,
              by rw [hObsUart, hUartEq], by rw [hObsRest.1]; rfl⟩
      have hstoreF : store = false := by simp [store, live, hbF]
      have hramEq : ram' = sp.ram := by simp [ram', hstoreF]
      have hwrEq : written' = w.written := by simp [written', hstoreF]
      exact {
        hRxHw     := hw.hRxHw'
        hSvcHw    := hw.hSvcHw'
        hCtrlHw   := hw.hCtrlHw'
        hExpHw    := hw.hExpHw'.1
        hRootHw   := hw.hRootHw'
        hDivHw    := hw.hDivHw'
        hMulHw    := hw.hMulHw'
        hMemHw    := by rw [← hramEq]; exact hw.hMemHw'
        hTapeBp   := hw.hTapeRam'.2
        hRxRef    := hRxRef'
        hSvcRef   := hSvcRef'
        hCtrlGood := by rw [hc'Eq]; exact hinv.hCtrlGood
        hPlan     := by rw [hc'Eq]; exact hinv.hPlan
        hIndex    := by rw [hc'Eq]; exact hinv.hIndex
        hAge      := by rw [hc'Eq]; exact hinv.hAge
        hTxIdle   := fun _ => by rw [hc'Eq]; exact hbF
        hTapeLt   := hinv.hTapeLt
        hTokLt    := hTokLt'
        hBusyTxn  := fun h => by rw [hc'Eq, hbF] at h; cases h
        hExecBusy := fun h => by rw [hc'Eq, hbF] at h; cases h
        hExecIdle := fun _ => by rw [hc'Eq, hwrEq]; exact hinv.hExecIdle hbF
        hLatInv   := fun h => by rw [hc'Eq, hbF] at h; cases h
        hExpInv   := expStateInv_step permit w.c c' tx _ arg0 w.e hinv.hExpInv hw.hExpHw'.2
                       (by simp [hPermT, hbF, hc'Eq, (hinv.hExecIdle hbF).1]) hfault
                       (fun h => by rw [hbF] at h; cases h) (fun h => by rw [hbF] at h; cases h)
        hRootInv  := rootStateInv_step permit w.c c' tx _ (arg0.extractLsb' 0 45) w.rt hinv.hRootInv hfault
                       (fun h => by rw [hbF] at h; cases h) (by simp [hPermT, hbF, hc'Eq, (hinv.hExecIdle hbF).1])
                       (fun h => by rw [hbF] at h; cases h) (fun h => by rw [hbF] at h; cases h)
        hDivInv   := divStateInv_step permit w.c c' tx _ arg0 arg1 w.dv hinv.hDivInv hfault
                       (fun h => by rw [hbF] at h; cases h) (by simp [hPermT, hbF, hc'Eq, (hinv.hExecIdle hbF).1])
                       (fun h => by rw [hbF] at h; cases h) (fun h => by rw [hbF] at h; cases h)
        hMulInv   := mulStateInv_step permit w.c c' tx _ arg0 mulAIn mulBIn (arg1.truncate 10) (arg2.truncate 16) w.ml
                       hinv.hMulInv hfault (fun h => by rw [hbF] at h; cases h)
                       (by simp [hPermT, hbF, hc'Eq, (hinv.hExecIdle hbF).1])
                       (fun h => by rw [hbF] at h; cases h) (fun h => by rw [hbF] at h; cases h)
        hSimpInv  := simpleStateInv_step permit w.c c' tx _ w.simpleVal simpleD w.simpleK true hinv.hSimpInv hfault
                       (fun h => by rw [hbF] at h; cases h) (by simp [hPermT, hbF, hc'Eq, (hinv.hExecIdle hbF).1])
                       (fun h => by rw [hbF] at h; cases h)
        hGhostOwn := fun h => by rw [hc'Eq, hbF] at h; cases h
        hGhostIdl := fun _ => hObsRest.2
        hGhostFet := fun h => by rw [hc'Eq, hbF] at h; cases h
        hGhostNoLate := fun h => by rw [hc'Eq, hbF] at h; cases h
      }
    | none =>
      -- **Case 2: TX idle (`sp.tx = none`)**
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have hDoneBusy : coreDone = true → w.c.busy = true := fun h => by
        simp only [coreDone, live, Bool.and_eq_true] at h; exact h.1.1.1.1.1
      have hCombSpec := svcComb_matches_spec hinv.hSvcRef hTx hinv.hRxRef w.c.busy coreDone winner9 hDoneBusy
      rcases hCombSpec with ⟨hPermSpec, hAppSpec, hStartSpec, hWDataSpec, hStartLenSpec⟩
      have hPermSpec0 : permit = !(tpKind (tpPacket sp.rx.byte sp.partial_).1 == some .clear && tpToken (tpPacket sp.rx.byte sp.partial_).1 == 0) :=
        hPermSpec
      cases hp : permit
      · -- **Case 2a: CLEAR (`permit = false`, `op = some .clear ∧ tok = 0`)**
        have hClearSpec : tpKind (tpPacket sp.rx.byte sp.partial_).1 = some .clear ∧
            tpToken (tpPacket sp.rx.byte sp.partial_).1 = 0 := by
          rw [hp] at hPermSpec0
          have h1 : (tpKind (tpPacket sp.rx.byte sp.partial_).1 == some .clear &&
              tpToken (tpPacket sp.rx.byte sp.partial_).1 == 0) = true := by
            cases h : (tpKind (tpPacket sp.rx.byte sp.partial_).1 == some .clear &&
                tpToken (tpPacket sp.rx.byte sp.partial_).1 == 0)
            · rw [h] at hPermSpec0; cases hPermSpec0
            · rfl
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          refine ⟨?_, h1.2⟩
          cases hk : tpKind (tpPacket sp.rx.byte sp.partial_).1 with
          | none => rw [hk] at h1; cases h1.1
          | some k =>
            have hclear : ∀ x : CmdKind, (some x == some CmdKind.clear) = true → x = CmdKind.clear := by
              intro x hx; cases x <;> first | rfl | cases hx
            rw [hk] at h1
            exact congrArg Option.some (hclear k h1.1)
        have hcdF : coreDone = false := by simp [coreDone, live, hp]
        have hc'Reset : c' = coreCtrlReset := by
          dsimp only [c', coreCtrlStep, coreCtrlReset]; simp [hp]
        have hrt'Reset : rt' = rootReset := by
          dsimp only [rt', rootStep, rootReset]; simp [hp]
        have hdv'Reset : dv' = divReset := by
          dsimp only [dv', divStep, divReset]; simp [hp]
        have hSdpxSz : (st1.sdpx9bs.getD 0 sdpx9bAllX).mem.size = 18432 ∧
            (st1.sdpx9bs.getD 0 sdpx9bAllX).bpReg.size = 9 := ⟨hw.hTapeRam'.1.1, hw.hTapeRam'.1.2.1⟩
        have hSvcRef' : SvcTxRefines sv' (st1.sdpx9bs.getD 0 sdpx9bAllX)
            (tpReply 0x82 0 { tpReset with rx := tpRx rx sp.rx }) := by
          have hsv'Eq : sv' = svcTxStep w.sv w.r.byteValid w.r.byteOut w.c.busy false winner9 := by simp [sv', hcdF]
          rw [hsv'Eq]
          exact svcTxStep_refines_clear hinv.hSvcRef hTx hSdpxSz.1 hSdpxSz.2
            w.r.byteValid w.r.byteOut w.c.busy winner9 _ hp
        have hUartEq : (!sv'.txBusy || sv'.txShift.getLsbD 0) = tpTxPin (tpReply 0x82 0 { tpReset with rx := tpRx rx sp.rx }).tx :=
          txRefines_uartTx hSvcRef'.2.1
        simp only [hp, Bool.not_false, ↓reduceIte] at hObsRest
        unfold tpDispatch
        simp only [hClearSpec.1, hClearSpec.2, beq_self_eq_true, ↓reduceIte]
        refine ⟨⟨⟨r', sv', coreCtrlReset, e', rootReset, divReset, mulCold,
                  fun _ => false, coldReadLatches (lat'.b.getLsbD 1), 0#64, false, 0#4⟩, ?_⟩,
                by rw [hObsUart, hUartEq], by rw [hObsRest.1]; exact tpV2EffectsOk_eq_self _⟩
        exact {
          hRxHw     := hw.hRxHw'
          hSvcHw    := hw.hSvcHw'
          hCtrlHw   := by rw [← hc'Reset]; exact hw.hCtrlHw'
          hExpHw    := hw.hExpHw'.1
          hRootHw   := by rw [← hrt'Reset]; exact hw.hRootHw'
          hDivHw    := by rw [← hdv'Reset]; exact hw.hDivHw'
          hMulHw    := mul_cold_establishes st1
          hMemHw    := core_mem_reset_establishes st1 (lat'.b.getLsbD 1) hw.hMemHw'.hB279
          hTapeBp   := fun h => nomatch h
          hRxRef    := hRxRef'
          hSvcRef   := hSvcRef'
          hCtrlGood := coreCtrlGood_reset 0
          hPlan     := rfl
          hIndex    := rfl
          hAge      := rfl
          hTxIdle   := fun _ => rfl
          hTapeLt   := rfl
          hTokLt    := by simp [coldReadLatches]
          hBusyTxn  := fun h => nomatch h
          hExecBusy := fun h => nomatch h
          hExecIdle := fun _ => ⟨rfl, bankWidthInv_empty, fun _ _ _ hp' _ _ => by simp [tpReset, tpReply] at hp'⟩
          hLatInv   := fun h => nomatch h
          hExpInv   := expStateInv_step permit w.c coreCtrlReset tx _ arg0 w.e hinv.hExpInv hw.hExpHw'.2
                         (by simp [hp, coreCtrlReset]) hfault (fun _ => hinv.hCtrlGood.2.2.2.2.2.2.1)
                         (fun _ h => by rw [hp] at h; cases h)
          hRootInv  := rootStateInv_reset _
          hDivInv   := divStateInv_reset _
          hMulInv   := mulStateInv_cold _
          hSimpInv  := simpleStateInv_cold _
          hGhostOwn := fun h => nomatch h
          hGhostIdl := fun _ => hObsRest.2
          hGhostFet := fun h => nomatch h
          hGhostNoLate := fun h => nomatch h
        }
      · -- **Case 2b: `permit = true` (NOT a valid CLEAR)**
        have hNotClear : ¬ (tpKind (tpPacket sp.rx.byte sp.partial_).1 = some .clear ∧
            tpToken (tpPacket sp.rx.byte sp.partial_).1 = 0) := by
          intro ⟨hk, ht⟩; rw [hk, ht] at hPermSpec0
          have : (some CmdKind.clear == some CmdKind.clear && (0 == 0)) = true := rfl
          rw [this, hp] at hPermSpec0; cases hPermSpec0
        cases hb : w.c.busy
        · -- **Case 2b-i: Idle (`w.c.busy = false`, `sp.plan = []`)**
          have hPlanNil : sp.plan = [] := by rw [hinv.hPlan]; simp [cursorPlan, hb]
          have hcdF : coreDone = false := by simp [coreDone, live, hb]
          have hstoreF : store = false := by simp [store, live, hb]
          have hisfF : issueFast = false := by simp [issueFast, live, hb]
          have hramEq : ram' = sp.ram := by simp [ram', hstoreF]
          have hwrEq : written' = w.written := by simp [written', hstoreF]
          have hTapeWeEq : out.tapeWe = out.appendOk := by unfold out svcCombEval; simp [hcdF]
          have hsv'Eq : sv' = svcTxStep w.sv w.r.byteValid w.r.byteOut false false winner9 := by
            simp [sv', hb, hcdF]
          have hSvcRef' : SvcTxRefines sv' (st1.sdpx9bs.getD 0 sdpx9bAllX)
              (tpDispatch netlistRomFn (tpPacket sp.rx.byte sp.partial_).1 edge
                { sp with rx := tpRx rx sp.rx, tx := none, partial_ := (tpPacket sp.rx.byte sp.partial_).2 }).1 := by
            have h0 := svcTxStep_refines_idle hinv.hSvcRef hTx hPlanNil hinv.hRxRef winner9
              (tpRx rx sp.rx) netlistRomFn edge
              (by simpa [permit, out0] using hp)
              (by have h1 : TapeRamRefines (st1.sdpx9bs.getD 0 sdpx9bAllX)
                    (if out.tapeWe then sp.tape ++ [out.tapeWData.toNat] else sp.tape) := hw.hTapeRam'.1
                  have htw : out.tapeWe = (svcCombEval w.sv w.r.byteValid w.r.byteOut false false winner9).appendOk := by
                    rw [hTapeWeEq]; unfold out; rw [hb, hcdF]
                  have hwd : out.tapeWData = (svcCombEval w.sv w.r.byteValid w.r.byteOut false false winner9).tapeWData := by
                    unfold out; rw [hb, hcdF]
                  rw [htw, hwd] at h1
                  exact h1)
            rw [← hsv'Eq, hTx] at h0
            generalize htp : tpPacket sp.rx.byte sp.partial_ = pp at h0 ⊢
            rcases pp with ⟨pkt, part'⟩
            dsimp only at h0 ⊢
            generalize hd : tpDispatch netlistRomFn pkt edge { sp with rx := tpRx rx sp.rx, tx := none, partial_ := part' } = dd at h0 ⊢
            rcases dd with ⟨sp', evs', com'⟩
            dsimp only at h0 ⊢
            exact h0
          simp only [hp, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hObsRest
          have hAge0 : w.c.age = 0#7 := (hinv.hExecIdle hb).1
          -- Split on `start = true` vs `start = false`
          by_cases hst : start = true
          · -- Idle → Busy (`STEP` accepted!)
            have hStepSpec : tpKind (tpPacket sp.rx.byte sp.partial_).1 = some .step ∧
                tpToken (tpPacket sp.rx.byte sp.partial_).1 = 0 ∧
                sp.tape.isEmpty = false ∧ sp.tape.length ≤ 128 := by
              have hStartSpec0 : (tpKind (tpPacket sp.rx.byte sp.partial_).1 == some .step && !w.c.busy &&
                  tpToken (tpPacket sp.rx.byte sp.partial_).1 == 0 && !sp.tape.isEmpty && decide (sp.tape.length ≤ 128)) = true := by
                rw [← hStartSpec]; exact hst
              simp only [hb, Bool.not_false, Bool.and_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
                         decide_eq_true_eq] at hStartSpec0
              have hstK : tpKind (tpPacket sp.rx.byte sp.partial_).1 = some .step := by
                cases hk : tpKind (tpPacket sp.rx.byte sp.partial_).1 with
                | none => rw [hk] at hStartSpec0; cases hStartSpec0.1.1.1
                | some k =>
                  have hstep : ∀ x : CmdKind, (some x == some CmdKind.step) = true → x = CmdKind.step := by
                    intro x hx; cases x <;> first | rfl | cases hx
                  rw [hk] at hStartSpec0; exact congrArg Option.some (hstep k hStartSpec0.1.1.1)
              exact ⟨hstK, hStartSpec0.1.1.2, hStartSpec0.1.2, hStartSpec0.2⟩
            have hAppF : out.appendOk = false := by rw [hAppSpec, hStepSpec.1]; rfl
            have hTapeWeF : out.tapeWe = false := by rw [hTapeWeEq, hAppF]
            have hCachedLt : sp.cached < sp.tape.length := by
              have hne : sp.tape.length > 0 := by cases ht : sp.tape with | nil => simp [ht] at hStepSpec | cons _ _ => simp
              rcases hinv.hSvcRef.2.2.2.2.1 with h0 | hlt <;> omega
            have hCachedEq : w.sv.cached.toNat = sp.cached := svcTxRefines_cached_eq hinv.hSvcRef hStepSpec.2.2.2
            have hLenEq : w.sv.length.toNat = sp.tape.length := hinv.hSvcRef.2.2.1
            have hc'Start : c' = CoreCtrlRegs.mk true false 0#8 0#7 (BitVec.ofNat 7 sp.cached)
                (BitVec.ofNat 7 (sp.tape.length - 1)) 0#3 0#9 0#8 0#3 := by
              have hposBv : w.sv.cached = BitVec.ofNat 7 sp.cached :=
                BitVec.eq_of_toNat_eq (by rw [hCachedEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
              have hlqBv : (w.sv.length - 1#8).truncate 7 = BitVec.ofNat 7 (sp.tape.length - 1) := by
                apply BitVec.eq_of_toNat_eq
                have hne : sp.tape.length > 0 := by omega
                have hle : sp.tape.length ≤ 128 := hStepSpec.2.2.2
                simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub, hLenEq,
                           BitVec.toNat_ofNat]
                omega
              simp [c', coreCtrlStep, hp, hb, hfault, hst, hposBv, hlqBv]
            have hPlanStart := cursorPlan_start sp.cached sp.tape.length hCachedLt hStepSpec.2.2.2
            have hExecStart := coreExecInv_start sp.cached sp.ram w.written (hinv.hExecIdle hb).2.1 (hinv.hExecIdle hb).2.2
            have hPosNat : c'.pos.toNat = sp.cached := by
              rw [hc'Start]; simp only [BitVec.toNat_ofNat]; omega
            have hBusyT' : c'.busy = true := by rw [hc'Start]
            rw [hTapeWeF, hBusyT'] at hObsRest
            simp only [Bool.false_eq_true, ↓reduceIte] at hObsRest
            dsimp only [tpDispatch] at hSvcRef' ⊢
            simp only [hStepSpec.1, hStepSpec.2.1, hStepSpec.2.2.1, hStepSpec.2.2.2,
                       hPlanNil, List.isEmpty_nil, Bool.not_true, Bool.not_false, beq_self_eq_true,
                       tpContext, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hSvcRef' ⊢
            have hUartEq : (!sv'.txBusy || sv'.txShift.getLsbD 0) = tpTxPin none := txRefines_uartTx hSvcRef'.2.1
            refine ⟨⟨⟨r', sv', c', e', rt', dv', ml', written', lat', simpleVal', simpleK', wromBank'⟩, ?_⟩, by rw [hObsUart, hUartEq], by rw [hObsRest.1]; rfl⟩
            exact {
              hRxHw     := hw.hRxHw'
              hSvcHw    := hw.hSvcHw'
              hCtrlHw   := hw.hCtrlHw'
              hExpHw    := hw.hExpHw'.1
              hRootHw   := hw.hRootHw'
              hDivHw    := hw.hDivHw'
              hMulHw    := hw.hMulHw'
              hMemHw    := by rw [← hramEq]; exact hw.hMemHw'
              hTapeBp   := hw.hTapeRam'.2
              hRxRef    := hRxRef'
              hSvcRef   := hSvcRef'
              hCtrlGood := by rw [hc'Start]; exact hPlanStart.1
              hPlan     := by rw [hc'Start]; exact hPlanStart.2.1.symm
              hIndex    := by rw [hc'Start]; exact hPlanStart.2.2.symm
              hAge      := by rw [hc'Start]; rfl
              hTxIdle   := fun h => by cases h
              hTapeLt   := hinv.hTapeLt
              hTokLt    := hTokLt'
              hBusyTxn  := fun _ hne => by rw [hc'Start] at hne; exact absurd rfl hne
              hExecBusy := fun _ => by
                rw [hwrEq, hPosNat, hc'Start]; exact hExecStart
              hExecIdle := fun h => by rw [hBusyT'] at h; cases h
              hLatInv   := fun _ => ⟨(fun h => by rw [hc'Start] at h; cases h), (fun h => by rw [hc'Start] at h; cases h)⟩
              hExpInv   := expStateInv_step permit w.c c' tx _ arg0 w.e hinv.hExpInv hw.hExpHw'.2
                             (by simp [hp, hb, hc'Start]) hfault (fun h => by rw [hb] at h; cases h)
                             (fun h => by rw [hb] at h; cases h)
              hRootInv  := rootStateInv_step permit w.c c' tx _ (arg0.extractLsb' 0 45) w.rt hinv.hRootInv hfault
                             (fun h => by rw [hb] at h; cases h) (by simp [hp, hb, hc'Start])
                             (fun h => by rw [hb] at h; cases h) (fun h => by rw [hb] at h; cases h)
              hDivInv   := divStateInv_step permit w.c c' tx _ arg0 arg1 w.dv hinv.hDivInv hfault
                             (fun h => by rw [hb] at h; cases h) (by simp [hp, hb, hc'Start])
                             (fun h => by rw [hb] at h; cases h) (fun h => by rw [hb] at h; cases h)
              hMulInv   := mulStateInv_step permit w.c c' tx _ arg0 mulAIn mulBIn (arg1.truncate 10) (arg2.truncate 16) w.ml
                             hinv.hMulInv hfault (fun h => by rw [hb] at h; cases h) (by simp [hp, hb, hc'Start])
                             (fun h => by rw [hb] at h; cases h) (fun h => by rw [hb] at h; cases h)
              hSimpInv  := simpleStateInv_step permit w.c c' tx _ w.simpleVal simpleD w.simpleK true hinv.hSimpInv hfault
                             (fun h => by rw [hb] at h; cases h) (by simp [hp, hb, hc'Start])
                             (fun h => by rw [hb] at h; cases h)
              hGhostOwn := fun _ => by rw [hObsRest.2]
              hGhostIdl := fun h => by rw [hBusyT'] at h; cases h
              hGhostFet := fun _ h12 => by rw [hc'Start] at h12; rcases h12 with h | h <;> cases h
              hGhostNoLate := fun _ h1 => by rw [hc'Start] at h1; cases h1
            }
          · -- Idle → Idle (`start = false`: none, malformed, append ok/err, step err, clear err)
            have hstF : start = false := Bool.eq_false_iff.mpr hst
            have hc'Eq : c' = w.c := by
              rcases hwc : w.c with ⟨cb, cf, cpc, cage, cpos, clq, cell, cii, cjj, ckk⟩
              rw [hwc] at hb hfault
              dsimp only at hb hfault; subst hb; subst hfault
              simp [c', coreCtrlStep, hp, hstF, hwc]
            have hBusyF' : c'.busy = false := by rw [hc'Eq]; exact hb
            rw [hBusyF'] at hObsRest; simp only [Bool.false_eq_true, ↓reduceIte] at hObsRest
            -- Show `tpDispatch` produces matching state `spNext` and events `evs`!
            have hDisp := by
              let d := tpDispatch netlistRomFn (tpPacket sp.rx.byte sp.partial_).1 edge
                { sp with rx := tpRx rx sp.rx, tx := none, partial_ := (tpPacket sp.rx.byte sp.partial_).2 }
              have hUartEq : (!sv'.txBusy || sv'.txShift.getLsbD 0) = tpTxPin d.1.tx := txRefines_uartTx hSvcRef'.2.1
              have hFields : d.1.rx = tpRx rx sp.rx ∧ d.1.ram = sp.ram ∧ d.1.cached = sp.cached ∧ d.1.plan = [] ∧
                  d.1.index = sp.index ∧ d.1.age = sp.age ∧
                  d.1.tape.all (· < 512) = true ∧
                  d.2.1 = (if out.tapeWe then [.write edge (.idx1 .tape sp.tape.length) (Int.ofNat out.tapeWData.toNat)] else []) := by
                dsimp only [d, tpDispatch]
                cases hop : tpKind (tpPacket sp.rx.byte sp.partial_).1 with
                | none =>
                  have happF : out.appendOk = false := by rw [hAppSpec, hop]; rfl
                  simp [hPlanNil, hTapeWeEq, happF, hinv.hTapeLt]
                | some k =>
                  cases k with
                  | malformed =>
                    have happF : out.appendOk = false := by rw [hAppSpec, hop]; rfl
                    simp [hPlanNil, hTapeWeEq, happF, hinv.hTapeLt, tpReply]
                  | clear =>
                    have htokNe0 : tpToken (tpPacket sp.rx.byte sp.partial_).1 ≠ 0 := fun h => hNotClear ⟨hop, h⟩
                    have htok0F : (tpToken (tpPacket sp.rx.byte sp.partial_).1 == 0) = false := beq_false_of_ne htokNe0
                    have happF : out.appendOk = false := by rw [hAppSpec, hop]; rfl
                    simp [hPlanNil, htok0F, hTapeWeEq, happF, hinv.hTapeLt, tpReply]
                  | step =>
                    have happF : out.appendOk = false := by rw [hAppSpec, hop]; rfl
                    have hcondF : (tpToken (tpPacket sp.rx.byte sp.partial_).1 == 0 && !sp.tape.isEmpty && decide (sp.tape.length ≤ tpContext)) = false := by
                      have hStartSpec0 : start = (tpKind (tpPacket sp.rx.byte sp.partial_).1 == some .step && !w.c.busy &&
                          tpToken (tpPacket sp.rx.byte sp.partial_).1 == 0 && !sp.tape.isEmpty && decide (sp.tape.length ≤ 128)) :=
                        hStartSpec
                      rw [hstF] at hStartSpec0
                      simp only [hb, Bool.not_false, Bool.and_true, hop, beq_self_eq_true, Bool.true_and] at hStartSpec0
                      exact hStartSpec0.symm
                    simp [hPlanNil, hcondF, hTapeWeEq, happF, hinv.hTapeLt, tpReply]
                  | append =>
                    by_cases hok : tpToken (tpPacket sp.rx.byte sp.partial_).1 < 512 ∧ sp.tape.length < tpContext
                    · have happT : out.appendOk = true := by
                        rw [hAppSpec, hop]
                        have hlen128 : sp.tape.length < 128 := hok.2
                        simp [hb, hok.1, hlen128]; rfl
                      have hwd : out.tapeWData.toNat = tpToken (tpPacket sp.rx.byte sp.partial_).1 := hWDataSpec happT
                      have hAll' : (sp.tape ++ [tpToken (tpPacket sp.rx.byte sp.partial_).1]).all (· < 512) = true := by
                        simp [List.all_append, hinv.hTapeLt, hok.1]
                      simp [hPlanNil, hok.1, hok.2, hTapeWeEq, happT, hwd, hAll', tpReply]
                    · have happF : out.appendOk = false := by
                        rw [hAppSpec, hop]
                        have hcf : (decide (tpToken (tpPacket sp.rx.byte sp.partial_).1 < 512) && decide (sp.tape.length < 128)) = false := by
                          by_cases h1 : tpToken (tpPacket sp.rx.byte sp.partial_).1 < 512
                          · have h2 : ¬ (sp.tape.length < 128) := fun h => hok ⟨h1, h⟩
                            simp [h2]
                          · simp [h1]
                        simp only [hb, Bool.not_false, Bool.and_true, beq_self_eq_true, Bool.true_and]
                        exact hcf
                      have hcf : (decide (tpToken (tpPacket sp.rx.byte sp.partial_).1 < 512) && decide (sp.tape.length < tpContext)) = false := by
                        by_cases h1 : tpToken (tpPacket sp.rx.byte sp.partial_).1 < 512
                        · have h2 : ¬ (sp.tape.length < tpContext) := fun h => hok ⟨h1, h⟩
                          simp [h2]
                        · simp [h1]
                      simp [hPlanNil, hcf, hTapeWeEq, happF, hinv.hTapeLt, tpReply]
              exact And.intro hUartEq hFields
            rcases hDisp with ⟨hUartEq, hDRx, hDRam, hDCached, hDPlan, hDIdx, hDAge, hDTapeLt, hDEvs⟩
            have hEvsEq : (observeBoardEdge preW postW edge ghost).1.events =
                (tpDispatch netlistRomFn (tpPacket sp.rx.byte sp.partial_).1 edge
                  { sp with rx := tpRx rx sp.rx, tx := none, partial_ := (tpPacket sp.rx.byte sp.partial_).2 }).2.1 := by
              rw [hDEvs]; cases htw : out.tapeWe <;> (rw [htw] at hObsRest; simpa using hObsRest.1)
            refine ⟨⟨⟨r', sv', c', e', rt', dv', ml', written', lat', simpleVal', simpleK', wromBank'⟩, ?_⟩, by rw [hObsUart, hUartEq], by rw [hEvsEq]; exact tpV2EffectsOk_eq_self _⟩
            exact {
              hRxHw     := hw.hRxHw'
              hSvcHw    := hw.hSvcHw'
              hCtrlHw   := hw.hCtrlHw'
              hExpHw    := hw.hExpHw'.1
              hRootHw   := hw.hRootHw'
              hDivHw    := hw.hDivHw'
              hMulHw    := hw.hMulHw'
              hMemHw    := by rw [hDRam, ← hramEq]; exact hw.hMemHw'
              hTapeBp   := hw.hTapeRam'.2
              hRxRef    := by rw [hDRx]; exact hRxRef'
              hSvcRef   := hSvcRef'
              hCtrlGood := by
                rw [hc'Eq]
                refine ⟨hfault, hinv.hCtrlGood.2.1, hinv.hCtrlGood.2.2.1, hinv.hCtrlGood.2.2.2.1,
                        hinv.hCtrlGood.2.2.2.2.1, hinv.hCtrlGood.2.2.2.2.2.1, hinv.hCtrlGood.2.2.2.2.2.2.1,
                        fun h => by rw [hb] at h; cases h⟩
              hPlan     := by rw [hDPlan, hc'Eq]; simp [cursorPlan, hb]
              hIndex    := by rw [hDIdx, hc'Eq]; exact hinv.hIndex
              hAge      := by rw [hDAge, hc'Eq]; exact hinv.hAge
              hTxIdle   := fun _ => hBusyF'
              hTapeLt   := hDTapeLt
              hTokLt    := hTokLt'
              hBusyTxn  := fun h => by rw [hBusyF'] at h; cases h
              hExecBusy := fun h => by rw [hBusyF'] at h; cases h
              hExecIdle := fun _ => by rw [hc'Eq, hDRam, hDCached, hwrEq]; exact hinv.hExecIdle hb
              hLatInv   := fun h => by rw [hBusyF'] at h; cases h
              hExpInv   := expStateInv_step permit w.c c' tx _ arg0 w.e hinv.hExpInv hw.hExpHw'.2
                             (by simp [hp, hb, hc'Eq, hAge0]) hfault (fun h => by rw [hb] at h; cases h)
                             (fun h => by rw [hb] at h; cases h)
              hRootInv  := rootStateInv_step permit w.c c' tx _ (arg0.extractLsb' 0 45) w.rt hinv.hRootInv hfault
                             (fun h => by rw [hb] at h; cases h) (by simp [hp, hb, hc'Eq, hAge0])
                             (fun h => by rw [hb] at h; cases h) (fun h => by rw [hb] at h; cases h)
              hDivInv   := divStateInv_step permit w.c c' tx _ arg0 arg1 w.dv hinv.hDivInv hfault
                             (fun h => by rw [hb] at h; cases h) (by simp [hp, hb, hc'Eq, hAge0])
                             (fun h => by rw [hb] at h; cases h) (fun h => by rw [hb] at h; cases h)
              hMulInv   := mulStateInv_step permit w.c c' tx _ arg0 mulAIn mulBIn (arg1.truncate 10) (arg2.truncate 16) w.ml
                             hinv.hMulInv hfault (fun h => by rw [hb] at h; cases h) (by simp [hp, hb, hc'Eq, hAge0])
                             (fun h => by rw [hb] at h; cases h) (fun h => by rw [hb] at h; cases h)
              hSimpInv  := simpleStateInv_step permit w.c c' tx _ w.simpleVal simpleD w.simpleK true hinv.hSimpInv hfault
                             (fun h => by rw [hb] at h; cases h) (by simp [hp, hb, hc'Eq, hAge0])
                             (fun h => by rw [hb] at h; cases h)
              hGhostOwn := fun h => by rw [hBusyF'] at h; cases h
              hGhostIdl := fun _ => hObsRest.2
              hGhostFet := fun h => by rw [hBusyF'] at h; cases h
              hGhostNoLate := fun h => by rw [hBusyF'] at h; cases h
            }
        · -- **Case 2b-ii: Active (`w.c.busy = true`, `permit = true`, `sp.tx = none`)**
          have hStartF : start = false := by unfold start out0 svcCombEval; simp [hb]
          have hlvT : live = true := by simp [live, hb, hp, hfault]
          rcases cursorPlan_cons hinv.hCtrlGood hb with ⟨restPlan, hPlanCons, hRestEmpty⟩
          have hPlanNe : sp.plan.isEmpty = false := by rw [hinv.hPlan, hPlanCons]; rfl
          let sp0 : ServiceState := { sp with rx := tpRx rx sp.rx, tx := none, partial_ := (tpPacket sp.rx.byte sp.partial_).2 }
          have hDispEng : tpDispatch netlistRomFn (tpPacket sp.rx.byte sp.partial_).1 edge sp0 =
              tpEngine netlistRomFn sp0 := by
            unfold tpDispatch; dsimp only [sp0]; rw [hPlanNe]; simp only [Bool.not_false]
            cases hop : tpKind (tpPacket sp.rx.byte sp.partial_).1 with
            | none => rfl
            | some k =>
              cases k with
              | clear =>
                have hne : tpToken (tpPacket sp.rx.byte sp.partial_).1 ≠ 0 := fun h => hNotClear ⟨hop, h⟩
                simp [beq_false_of_ne hne]
              | _ => rfl
          rw [hDispEng]
          -- Lockstep `coreCtrlStep_refines_tpEngine`
          have hLenBv : w.sv.length = BitVec.ofNat 8 sp.tape.length :=
            BitVec.eq_of_toNat_eq (by rw [hinv.hSvcRef.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (hinv.hCtrlGood.2.2.2.2.2.2.2 hb).2.1; omega)])
          have hStepOk := active_coreStepOk w.c sp.ram w.written sp.tape hinv.hTapeLt hinv.hCtrlGood hb (hinv.hExecBusy hb)
          have hNoBad := core_noBad_holds w.c tx w.e w.rt w.dv hb hinv.hExpInv hinv.hRootInv hinv.hDivInv
            (fun hdv => let b := curTx_div_bounds w.c sp.ram w.written sp.tape hdv hStepOk; ⟨b.1, b.2.1, b.2.2.1⟩)
          have hPlanRef := coreCtrlStep_refines_tpEngine w.c sp.tape.length w.sv.cached
            w.rt.busy w.rt.valid w.e.valid w.dv.valid w.dv.busy w.dv.fault hinv.hCtrlGood hb hNoBad
          have hc'EqPlan : c' = coreCtrlStep true false (BitVec.ofNat 8 sp.tape.length) w.sv.cached
              w.rt.busy w.rt.valid w.e.valid w.dv.valid w.dv.busy w.dv.fault w.c := by
            simp [c', hp, hStartF, hLenBv]
          rw [← hc'EqPlan] at hPlanRef
          rcases hPlanRef with ⟨hCtrlGood', hFinalEq, hDoneEq, hPlan', hIndex', hAge', hBusy'⟩
          -- Match `tx` inside `tpEngine`
          have hTxEng : (if sp.age == 0 then tpTransaction (tpDecode (pcBlock w.c.pc.toNat w.c.ell.toNat w.c.pos.toNat w.c.lastQ.toNat) sp.index) sp.ram netlistRomFn sp.tape
              else sp.txn.getD { op := .copy, args := [], dst := .scalar .a, val := 0 }) = tx := by
            by_cases h0 : w.c.age = 0#7
            · have hsp0 : sp.age = 0 := by rw [hinv.hAge, h0]; rfl
              simp only [hsp0, beq_self_eq_true, ↓reduceIte, hinv.hIndex]
              exact curTx_eq_tpDecode w.c sp.tape.length sp.ram sp.tape hinv.hCtrlGood hb
            · have hspNe0 : (sp.age == 0) = false := by
                have : sp.age ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by rw [← hinv.hAge, hz]; rfl))
                exact beq_false_of_ne this
              simp only [hspNe0, Bool.false_eq_true, ↓reduceIte, hinv.hBusyTxn hb h0, Option.getD_some]; rfl
          have hSlotEq : tpSlot tx.op = pcSlot w.c.pc := curTx_tpSlot w.c sp.ram sp.tape hpcLt
          have hLastpEq : (sp.age == tpSlot tx.op - 1) = pcIsFinalAge w.c.pc w.c.age := by
            rw [hinv.hAge, hSlotEq, hFinalEq]
          have hRestEq : (cursorPlan w.c).tail = restPlan := by rw [hPlanCons]; rfl
          have hDoneEngEq : ((sp.age == tpSlot tx.op - 1) && (sp.index + 1 == tpCount (pcBlock w.c.pc.toNat w.c.ell.toNat w.c.pos.toNat w.c.lastQ.toNat)) && restPlan.isEmpty) = coreDone := by
            rw [hinv.hAge, hSlotEq, hinv.hIndex, ← hRestEq, ← hDoneEq]
            simp [coreDone, hlvT]
          have hAge0Eq : (sp.age == 0) = (w.c.age == 0#7) := by
            rw [hinv.hAge]; cases h : (w.c.age == 0#7)
            · have hne : w.c.age.toNat ≠ 0 := fun hz => by have : w.c.age = 0#7 := BitVec.eq_of_toNat_eq hz; simp [this] at h
              exact beq_false_of_ne hne
            · have heq := beq_iff_eq.mp h; rw [heq]; rfl
          have hAge1Eq : (sp.age == 1) = (w.c.age == 1#7) := by
            rw [hinv.hAge]; cases h : (w.c.age == 1#7)
            · have hne : w.c.age.toNat ≠ 1 := fun hz => by have : w.c.age = 1#7 := BitVec.eq_of_toNat_eq hz; simp [this] at h
              exact beq_false_of_ne hne
            · have heq := beq_iff_eq.mp h; rw [heq]; rfl
          have hAge2Eq : (sp.age == 2) = (w.c.age == 2#7) := by
            rw [hinv.hAge]; cases h : (w.c.age == 2#7)
            · have hne : w.c.age.toNat ≠ 2 := fun hz => by have : w.c.age = 2#7 := BitVec.eq_of_toNat_eq hz; simp [this] at h
              exact beq_false_of_ne hne
            · have heq := beq_iff_eq.mp h; rw [heq]; rfl
          have hDstEq : corePcDst w.c = tx.dst := (curTx_dst w.c sp.ram sp.tape hpcLt hellLt hiiLt hjjLt hkkLt).symm
          -- Unfold `tpEngine` on `sp.plan = blk :: restPlan`
          have hPlanSp : sp.plan = pcBlock w.c.pc.toNat w.c.ell.toNat w.c.pos.toNat w.c.lastQ.toNat :: restPlan := by
            rw [hinv.hPlan, hPlanCons]
          simp only [hp, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hObsRest
          -- Helper for pipeline state preservation (`hc'Cond`)
          have hc'Cond :
              if !permit then c'.busy = false
              else if !w.c.busy then c'.age = 0#7
              else if pcIsFinalAge w.c.pc w.c.age then c'.age = 0#7
              else c'.busy = true ∧ c'.pc = w.c.pc ∧ c'.age = w.c.age + 1#7 ∧
                curTx c' ram' sp.tape = tx := by
            simp only [hp, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases hfa : pcIsFinalAge w.c.pc w.c.age
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hstoreF : store = false := by simp [store, hfa]
              have hramSame : ram' = sp.ram := by simp [ram', hstoreF]
              have hFields : c'.busy = true ∧ c'.pc = w.c.pc ∧ c'.age = w.c.age + 1#7 ∧
                  c'.pos = w.c.pos ∧ c'.ell = w.c.ell ∧ c'.ii = w.c.ii ∧ c'.jj = w.c.jj ∧ c'.kk = w.c.kk := by
                dsimp only [c', coreCtrlStep]
                simp only [hNoBad.1, hNoBad.2, hp, hb, hfault, hfa, Bool.not_true, Bool.not_false,
                           Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.or_false,
                           Bool.false_eq_true, ↓reduceIte, and_self]
              refine ⟨hFields.1, hFields.2.1, hFields.2.2.1, ?_⟩
              rw [hramSame]; unfold curTx ctrlEnv
              rw [hFields.2.1, hFields.2.2.2.1, hFields.2.2.2.2.1, hFields.2.2.2.2.2.1, hFields.2.2.2.2.2.2.1, hFields.2.2.2.2.2.2.2]
              rfl
            · simp only [↓reduceIte]
              have hnb2 := hNoBad.2
              rw [hfa, Bool.true_and] at hnb2
              dsimp only [c', coreCtrlStep]
              simp only [hNoBad.1, hnb2, hp, hb, hfault, hfa, Bool.not_true, Bool.not_false,
                         Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.or_false,
                         Bool.false_eq_true, ↓reduceIte]
          have hAgeLtSlot : w.c.busy = true → w.c.age.toNat < pcSlot w.c.pc := fun _ => hinv.hCtrlGood.2.2.2.2.2.2.1
          have hFinalEll : w.c.pc = 94#8 → w.c.ell = 0#3 := fun h94 =>
            ((hinv.hCtrlGood.2.2.2.2.2.2.2 hb).2.2.2.2.2 (by rw [h94]; decide)).1
          have hOps12 : (w.c.age = 1#7 ∨ w.c.age = 2#7) →
              arg0 = BitVec.ofInt 64 (argVal 0 tx.args) ∧
              (isLutPc w.c.pc = false → arg1 = BitVec.ofInt 64 (argVal 1 tx.args)) ∧
              (w.c.pc ≠ 1#8 → arg2 = BitVec.ofInt 64 (argVal 2 tx.args)) := by
            intro h12
            have hlat := match h12 with | Or.inl h1 => (hinv.hLatInv hb).1 h1 | Or.inr h2 => ((hinv.hLatInv hb).2 h2).1
            have ho := latches_operands_eq w.c sp.ram w.written sp.tape w.lat w.wromBank
              hpcLt hellLt hiiLt hjjLt hkkLt hFinalEll (fun _ => tape_getD_lt512 hinv.hTapeLt _)
              (hinv.hExecBusy hb).1 hStepOk hlat
            exact ⟨ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2.1⟩
          -- Pipeline invariants for next state (work for BOTH `coreDone = true` and `coreDone = false`!)
          have hExpInv' : ExpStateInv c' (curTx c' ram' sp.tape) e' :=
            expStateInv_step permit w.c c' tx _ arg0 w.e hinv.hExpInv hw.hExpHw'.2 hc'Cond hfault hAgeLtSlot
              (fun _ _ hlut h1 =>
                let hbnd := curTx_exp_bounds w.c sp.ram w.written sp.tape hlut hStepOk
                ⟨(hOps12 (Or.inl h1)).1, hbnd.1, hbnd.2.1⟩)
          have hRootInv' : RootStateInv c' (curTx c' ram' sp.tape) rt' :=
            rootStateInv_step permit w.c c' tx _ (arg0.extractLsb' 0 45) w.rt hinv.hRootInv hfault hAgeLtSlot hc'Cond
              (fun _ _ _ h2 => congrArg (fun x => x.extractLsb' 0 45) (hOps12 (Or.inr h2)).1)
              (fun _ _ hrt => curTx_root_bounds w.c sp.ram w.written sp.tape hrt hStepOk)
          have hDivInv' : DivStateInv c' (curTx c' ram' sp.tape) dv' :=
            divStateInv_step permit w.c c' tx _ arg0 arg1 w.dv hinv.hDivInv hfault hAgeLtSlot hc'Cond
              (fun _ _ hdv h2 =>
                have hnl : isLutPc w.c.pc = false := by
                  have hall : ∀ p : Fin 104, isDivPc (BitVec.ofNat 8 p.val) = true → isLutPc (BitVec.ofNat 8 p.val) = false := by native_decide
                  have hbv : BitVec.ofNat 8 w.c.pc.toNat = w.c.pc := BitVec.eq_of_toNat_eq (by simp)
                  simpa [hbv] using hall ⟨w.c.pc.toNat, hpcLt⟩ (by simpa [hbv] using hdv)
                ⟨(hOps12 (Or.inr h2)).1, (hOps12 (Or.inr h2)).2.1 hnl⟩)
              (fun _ _ hdv => curTx_div_bounds w.c sp.ram w.written sp.tape hdv hStepOk)
          have hMulInv' : MulStateInv c' (curTx c' ram' sp.tape) ml' :=
            mulStateInv_step permit w.c c' tx _ arg0 mulAIn mulBIn (arg1.truncate 10) (arg2.truncate 16) w.ml
              hinv.hMulInv hfault hAgeLtSlot hc'Cond
              (fun _ _ hmul h2 => by
                have hnl : isLutPc w.c.pc = false := by
                  have hall : ∀ p : Fin 104, isMultiplyPc (BitVec.ofNat 8 p.val) = true → isLutPc (BitVec.ofNat 8 p.val) = false := by native_decide
                  have hbv : BitVec.ofNat 8 w.c.pc.toNat = w.c.pc := BitVec.eq_of_toNat_eq (by simp)
                  simpa [hbv] using hall ⟨w.c.pc.toNat, hpcLt⟩ (by simpa [hbv] using hmul)
                have hne1 : w.c.pc ≠ 1#8 := fun h => by rw [h] at hmul; cases hmul
                have ho := hOps12 (Or.inr h2)
                refine ⟨ho.1, fun _ => ⟨?_, ?_⟩, fun hw10 => ⟨?_, ?_⟩⟩
                · dsimp only [mulAIn]; rw [ho.1, ho.2.1 hnl]
                  cases isMulPc w.c.pc <;> exact bitVec_ofInt_truncate_64 (by omega) _
                · dsimp only [mulBIn]; rw [ho.2.1 hnl, ho.2.2 hne1]
                  cases isMulPc w.c.pc <;> exact bitVec_ofInt_truncate_64 (by omega) _
                · have hnm : isMulPc w.c.pc = false := by
                    have hall : ∀ p : Fin 104, isW10Pc (BitVec.ofNat 8 p.val) = true → isMulPc (BitVec.ofNat 8 p.val) = false := by native_decide
                    have hbv : BitVec.ofNat 8 w.c.pc.toNat = w.c.pc := BitVec.eq_of_toNat_eq (by simp)
                    simpa [hbv] using hall ⟨w.c.pc.toNat, hpcLt⟩ (by simpa [hbv] using hw10)
                  simp only [hnm, Bool.false_eq_true, ↓reduceIte]
                  rw [ho.2.1 hnl]; exact bitVec_ofInt_truncate_64 (by omega) _
                · have hnm : isMulPc w.c.pc = false := by
                    have hall : ∀ p : Fin 104, isW10Pc (BitVec.ofNat 8 p.val) = true → isMulPc (BitVec.ofNat 8 p.val) = false := by native_decide
                    have hbv : BitVec.ofNat 8 w.c.pc.toNat = w.c.pc := BitVec.eq_of_toNat_eq (by simp)
                    simpa [hbv] using hall ⟨w.c.pc.toNat, hpcLt⟩ (by simpa [hbv] using hw10)
                  simp only [hnm, Bool.false_eq_true, ↓reduceIte]
                  rw [ho.2.2 hne1]; exact bitVec_ofInt_truncate_64 (by omega) _)
              (fun _ _ hmul => curTx_mul_bounds w.c sp.ram w.written sp.tape hmul hStepOk)
          have hSimpInv' : SimpleStateInv c' (curTx c' ram' sp.tape) simpleVal' simpleK' :=
            simpleStateInv_step permit w.c c' tx _ w.simpleVal simpleD w.simpleK true hinv.hSimpInv hfault hAgeLtSlot hc'Cond
              (fun _ _ hfast h2 => ⟨rfl, by
                have hlat2 := (hinv.hLatInv hb).2 h2
                exact dpSimpleSpec_eq_txVal w.c sp.ram w.written sp.tape w.lat w.wromBank w.e.endpt (w.e.romVal.truncate 31)
                  hfast hellLt hiiLt hjjLt hkkLt hFinalEll (fun _ => tape_getD_lt512 hinv.hTapeLt _)
                  (hinv.hExecBusy hb).1 hStepOk hlat2.1 hlat2.2
                  (fun hlut => (hinv.hExpInv.2.2 hb hlut h2).1)⟩)
          -- Split on `pcIsFinalAge w.c.pc w.c.age` and `coreDone`
          cases hfa : pcIsFinalAge w.c.pc w.c.age
          · -- **Non-final age (`!lastp`, `coreDone = false`, `c'.busy = true`)**
            have hcdF : coreDone = false := by simp [coreDone, hfa]
            have hstoreF : store = false := by simp [store, hfa]
            have hramEq : ram' = sp.ram := by simp [ram', hstoreF]
            have hwrEq : written' = w.written := by simp [written', hstoreF]
            have hTapeWeF : out.tapeWe = false := by unfold out svcCombEval; simp [hb, hcdF]
            have hFields : c'.busy = true ∧ c'.pc = w.c.pc ∧ c'.age = w.c.age + 1#7 ∧
                c'.pos = w.c.pos ∧ c'.ell = w.c.ell ∧ c'.ii = w.c.ii ∧ c'.jj = w.c.jj ∧ c'.kk = w.c.kk := by
              dsimp only [c', coreCtrlStep]
              simp only [hNoBad.1, hNoBad.2, hp, hb, hfault, hfa, Bool.not_true, Bool.not_false,
                         Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.or_false,
                         Bool.false_eq_true, ↓reduceIte, and_self]
            have hLastQSame : c'.lastQ = w.c.lastQ := by
              dsimp only [c', coreCtrlStep]
              simp only [hNoBad.1, hNoBad.2, hp, hb, hfault, hfa, Bool.not_true, Bool.not_false,
                         Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.or_false,
                         Bool.false_eq_true, ↓reduceIte]
            let spNext : ServiceState := { (if sp.age == 0 then { sp0 with txn := some tx } else sp0) with age := sp.age + 1 }
            have hSvcRef' : SvcTxRefines sv' (st1.sdpx9bs.getD 0 sdpx9bAllX) spNext := by
              have hsb' : TapeRamRefines (st1.sdpx9bs.getD 0 sdpx9bAllX) sp.tape := by
                have h := hw.hTapeRam'.1; rw [hTapeWeF] at h; exact h
              have hsv'Eq : sv' = svcTxStep w.sv w.r.byteValid w.r.byteOut true false winner9 := by simp [sv', hb, hcdF]
              rw [hsv'Eq]
              exact svcTxStep_refines_coreBusy hinv.hSvcRef hTx hinv.hRxRef winner9
                (by simpa [permit, out0, hb] using hp) hsb'
                (by dsimp only [spNext, sp0]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩)
            have hUartEq : (!sv'.txBusy || sv'.txShift.getLsbD 0) = tpTxPin spNext.tx :=
              txRefines_uartTx hSvcRef'.2.1
            have hPlanSame : cursorPlan c' = sp.plan := by
              rw [hPlan', ← hFinalEq, hfa, hRestEq, hPlanSp]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            have hIdxSame : cursorIndex c' = sp.index := by
              rw [hIndex', ← hFinalEq, hfa]; simp only [Bool.not_false, ↓reduceIte, hinv.hIndex]
            have hAgeNext : c'.age.toNat = sp.age + 1 := by
              rw [hAge', ← hFinalEq, hfa]; simp only [Bool.not_false, ↓reduceIte, hinv.hAge]
            have hLastpF : (sp.age == tpSlot tx.op - 1) = false := hLastpEq.trans hfa
            have hLatInv' : LatchesInv c' ram' sp.tape lat' wromBank' := by
              rw [hramEq]; intro _
              constructor
              · intro h1'
                have h0 : w.c.age = 0#7 := by
                  have hlt := hinv.hCtrlGood.2.2.2.2.2.2.1
                  have h1n : (w.c.age + 1#7).toNat = 1 := by rw [← hFields.2.2.1, h1']; rfl
                  have hlt128 : w.c.age.toNat < 128 := by
                    have := (by unfold pcSlot; split <;> omega : pcSlot w.c.pc ≤ 128); omega
                  have h0n : w.c.age.toNat = 0 := by rw [BitVec.toNat_add] at h1n; simp at h1n; omega
                  exact BitVec.eq_of_toNat_eq h0n
                have h0est := nextCoreReadLatches_age0_establishes w.c sp.ram w.written sp.tape w.lat w.wromBank
                  hb hfault h0 hpcLt hellLt hiiLt hjjLt hkkLt hFinalEll hStepOk
                have htrEq : tapeRead = (w.c.pc == 0#8) := by simp [tapeRead, hlvT, h0]
                have hwrEq' : wread = ((w.c.pc != 1#8) && isWeightPc w.c.pc) := by simp [wread, hlvT, h0]
                have hc's : c' = { w.c with age := 1#7 } := by
                  have hcf' : c'.fault = false := hCtrlGood'.1
                  rcases hwc : w.c with ⟨cb, cf, cpc, cage, cpos, clq, cell, cii, cjj, ckk⟩
                  rcases hwc' : c' with ⟨cb', cf', cpc', cage', cpos', clq', cell', cii', cjj', ckk'⟩
                  rw [hwc] at hFields hb hfault hLastQSame
                  rw [hwc'] at hFields h1' hcf' hLastQSame
                  dsimp only at hFields h1' hcf' hb hfault hLastQSame
                  subst hcf'; subst hfault; subst hb; rcases hFields with ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩
                  subst h1'; subst hLastQSame; rfl
                rw [hc's]; simpa [lat', wromBank', tapeNext, tapeKNext, hp, htrEq, hwrEq'] using h0est
              · intro h2'
                have h1 : w.c.age = 1#7 := by
                  have hlt := hinv.hCtrlGood.2.2.2.2.2.2.1
                  have h2n : (w.c.age + 1#7).toNat = 2 := by rw [← hFields.2.2.1, h2']; rfl
                  have hlt128 : w.c.age.toNat < 128 := by
                    have := (by unfold pcSlot; split <;> omega : pcSlot w.c.pc ≤ 128); omega
                  have h1n : w.c.age.toNat = 1 := by rw [BitVec.toNat_add] at h2n; simp at h2n; omega
                  exact BitVec.eq_of_toNat_eq h1n
                have h1est := nextCoreReadLatches_age1_preserves w.c sp.ram w.written sp.tape w.lat w.wromBank
                  hb hfault h1 ((hinv.hLatInv hb).1 h1)
                have htrF : tapeRead = false := by simp [tapeRead, h1]
                have hwrEq' : wread = (w.c.pc == 1#8) := by simp [wread, hlvT, h1]
                have hc's : c' = { w.c with age := 2#7 } := by
                  have hcf' : c'.fault = false := hCtrlGood'.1
                  rcases hwc : w.c with ⟨cb, cf, cpc, cage, cpos, clq, cell, cii, cjj, ckk⟩
                  rcases hwc' : c' with ⟨cb', cf', cpc', cage', cpos', clq', cell', cii', cjj', ckk'⟩
                  rw [hwc] at hFields hb hfault hLastQSame
                  rw [hwc'] at hFields h2' hcf' hLastQSame
                  dsimp only at hFields h2' hcf' hb hfault hLastQSame
                  subst hcf'; subst hfault; subst hb; rcases hFields with ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩
                  subst h2'; subst hLastQSame; rfl
                rw [hc's]; simpa [lat', wromBank', tapeNext, tapeKNext, hp, htrF, hwrEq'] using h1est
            -- Events check
            have hEvsOk : tpV2EffectsOk
                (if sp.age == 0 then tpReads (if (tx.op == .embed || tx.op == .lut) then tx.args.dropLast else tx.args) sp.owner
                 else if sp.age == 1 && (tx.op == .embed || tx.op == .lut) then
                   tpReads (match tx.args.getLast? with | some x => [x] | none => []) sp.owner
                 else if sp.age == 2 then [.issue sp.owner tx.op tx.args tx.dst]
                 else if sp.age == tpSlot tx.op - 1 then [.write sp.owner tx.dst tx.val]
                 else [])
                (observeBoardEdge preW postW edge ghost).1.events = true := by
              rw [hAge0Eq, hAge1Eq, hAge2Eq, hLastpF]
              rcases hObsRest with ⟨hEv, _⟩
              dsimp only [indexed] at hEv
              rw [hfa] at hEv
              cases ha0 : (w.c.age == 0#7)
              · cases ha1 : (w.c.age == 1#7 && (tx.op == .embed || tx.op == .lut))
                · cases ha2 : (w.c.age == 2#7)
                  · simp only [ha0, ha1, ha2, Bool.false_eq_true, ↓reduceIte] at hEv ⊢
                    rw [hEv]; rfl
                  · simp only [ha0, ha1, ha2, Bool.false_eq_true, ↓reduceIte] at hEv ⊢
                    rw [hEv]; exact tpV2EffectsOk_eq_self _
                · simp only [ha0, ha1, Bool.false_eq_true, ↓reduceIte] at hEv ⊢
                  rw [hEv]; exact tpV2EffectsOk_eq_self _
              · simp only [ha0, ↓reduceIte] at hEv ⊢; exact hEv
            -- Unfold `tpEngine` in goal
            have hSpNextRam : spNext.ram = ram' := by dsimp only [spNext, sp0]; rw [hramEq]; split <;> rfl
            have hSpNextTape : spNext.tape = sp.tape := by dsimp only [spNext, sp0]; split <;> rfl
            have hSpNextRx : spNext.rx = tpRx rx sp.rx := by dsimp only [spNext, sp0]; split <;> rfl
            have hSpNextPlan : spNext.plan = sp.plan := by dsimp only [spNext, sp0]; split <;> rfl
            have hSpNextIdx : spNext.index = sp.index := by dsimp only [spNext, sp0]; split <;> rfl
            have hSpNextTx : spNext.tx = none := by dsimp only [spNext, sp0]; split <;> rfl
            have hSpNextOwner : spNext.owner = sp.owner := by dsimp only [spNext, sp0]; split <;> rfl
            rw [tpEngine_cons netlistRomFn sp0 (pcBlock w.c.pc.toNat w.c.ell.toNat w.c.pos.toNat w.c.lastQ.toNat) restPlan hPlanSp]
            dsimp only
            rw [show sp0.age = sp.age from rfl, show sp0.index = sp.index from rfl, show sp0.ram = sp.ram from rfl,
                show sp0.tape = sp.tape from rfl, show sp0.txn = sp.txn from rfl, show sp0.owner = sp.owner from rfl]
            rw [hTxEng, hLastpF]
            simp only [Bool.not_false, ↓reduceIte]
            change CoreServiceRel st1 spNext _ ∧
                   (observeBoardEdge preW postW edge ghost).1.uartTx = some (tpTxPin spNext.tx) ∧ _
            refine ⟨⟨⟨r', sv', c', e', rt', dv', ml', written', lat', simpleVal', simpleK', wromBank'⟩, ?_⟩, by rw [hObsUart, hUartEq], by rw [← hLastpF]; exact hEvsOk⟩
            have hGhostPart := hObsRest.2
            simp only [hcdF, Bool.false_eq_true, ↓reduceIte] at hGhostPart
            exact {
              hRxHw     := hw.hRxHw'
              hSvcHw    := hw.hSvcHw'
              hCtrlHw   := hw.hCtrlHw'
              hExpHw    := hw.hExpHw'.1
              hRootHw   := hw.hRootHw'
              hDivHw    := hw.hDivHw'
              hMulHw    := hw.hMulHw'
              hMemHw    := by rw [hSpNextRam]; exact hw.hMemHw'
              hTapeBp   := hw.hTapeRam'.2
              hRxRef    := by rw [hSpNextRx]; exact hRxRef'
              hSvcRef   := hSvcRef'
              hCtrlGood := by rw [hSpNextTape]; exact hCtrlGood'
              hPlan     := by rw [hSpNextPlan, hPlanSame]
              hIndex    := by rw [hSpNextIdx, hIdxSame]
              hAge      := hAgeNext.symm
              hTxIdle   := fun h => by rw [hSpNextTx] at h; cases h
              hTapeLt   := by rw [hSpNextTape]; exact hinv.hTapeLt
              hTokLt    := hTokLt'
              hBusyTxn  := fun _ _ => by
                have htxEq : curTx c' sp.ram sp.tape = tx := by
                  unfold curTx ctrlEnv
                  rw [hFields.2.1, hFields.2.2.2.1, hFields.2.2.2.2.1, hFields.2.2.2.2.2.1, hFields.2.2.2.2.2.2.1, hFields.2.2.2.2.2.2.2]
                  rfl
                rw [hSpNextRam, hSpNextTape, hramEq, htxEq]
                dsimp only [spNext, sp0]
                by_cases hsp0 : sp.age = 0
                · simp only [hsp0, beq_self_eq_true, ↓reduceIte]
                · have hne0 : w.c.age ≠ 0#7 := fun h => hsp0 (by rw [hinv.hAge, h]; rfl)
                  simp only [beq_false_of_ne hsp0, Bool.false_eq_true, ↓reduceIte]
                  exact hinv.hBusyTxn hb hne0
              hExecBusy := fun _ => by
                rw [hSpNextRam, hramEq, hwrEq, hFields.2.1, hFields.2.2.2.1, hFields.2.2.2.2.1,
                    hFields.2.2.2.2.2.1, hFields.2.2.2.2.2.2.1, hFields.2.2.2.2.2.2.2]
                exact hinv.hExecBusy hb
              hExecIdle := fun h => by rw [hFields.1] at h; cases h
              hLatInv   := by rw [hSpNextRam, hSpNextTape]; exact hLatInv'
              hExpInv   := by rw [hSpNextRam, hSpNextTape]; exact hExpInv'
              hRootInv  := by rw [hSpNextRam, hSpNextTape]; exact hRootInv'
              hDivInv   := by rw [hSpNextRam, hSpNextTape]; exact hDivInv'
              hMulInv   := by rw [hSpNextRam, hSpNextTape]; exact hMulInv'
              hSimpInv  := by rw [hSpNextRam, hSpNextTape]; exact hSimpInv'
              hGhostOwn := fun _ => by rw [hSpNextOwner, hGhostPart.1]
              hGhostIdl := fun h => by rw [hFields.1] at h; cases h
              hGhostFet := fun _ h12 => hGhostPart.2.1 h12 hFields.1 hFields.2.1 hFields.2.2.2.1
                hFields.2.2.2.2.1 hFields.2.2.2.2.2.1 hFields.2.2.2.2.2.2.1 hFields.2.2.2.2.2.2.2
              hGhostNoLate := fun _ h1 => by
                have hage0' : w.c.age = 0#7 := by
                  have hadd : w.c.age + 1#7 = 1#7 := hFields.2.2.1.symm.trans h1
                  have hnat := congrArg BitVec.toNat hadd
                  rw [BitVec.toNat_add] at hnat
                  have hlt := w.c.age.isLt
                  have h0 : w.c.age.toNat = 0 := by simp at hnat; omega
                  exact BitVec.eq_of_toNat_eq h0
                have hnl := hGhostPart.2.2 hage0'
                rw [hFields.2.1]; exact hnl
            }
          · -- **Final age (`lastp = true`, `store = true`)**
            have hstoreT : store = true := by simp [store, hlvT, hfa]
            have hramWrite : ram' = RamState.write sp.ram tx.dst tx.val := by simp [ram', hstoreT, hDstEq]
            have hwrWrite : written' = markWritten w.written tx.dst := by simp [written', hstoreT, hDstEq]
            have hExecCtrl := coreExecInv_step_ctrl w.c sp.tape.length w.sv.cached
              w.rt.busy w.rt.valid w.e.valid w.dv.valid w.dv.busy w.dv.fault
              sp.ram w.written sp.tape hinv.hTapeLt hinv.hCtrlGood hb hfa hNoBad (hinv.hExecBusy hb)
            rw [← hc'EqPlan, curTx_eq_tpDecode w.c sp.tape.length sp.ram sp.tape hinv.hCtrlGood hb] at hExecCtrl
            have hLastpT : (sp.age == tpSlot tx.op - 1) = true := hLastpEq.trans hfa
            have hAgeGe7 : w.c.age ≠ 0#7 ∧ w.c.age ≠ 1#7 ∧ w.c.age ≠ 2#7 := by
              unfold pcIsFinalAge at hfa; split at hfa
              · have h := beq_iff_eq.mp hfa; rw [h]; decide
              · have h := beq_iff_eq.mp hfa; rw [h]; decide
            have hNe0 : (w.c.age == 0#7) = false := beq_false_of_ne hAgeGe7.1
            have hNe1 : (w.c.age == 1#7) = false := beq_false_of_ne hAgeGe7.2.1
            have hNe2 : (w.c.age == 2#7) = false := beq_false_of_ne hAgeGe7.2.2
            have hSpNe0 : (sp.age == 0) = false := hAge0Eq.trans hNe0
            have hSpNe1 : (sp.age == 1) = false := hAge1Eq.trans hNe1
            have hSpNe2 : (sp.age == 2) = false := hAge2Eq.trans hNe2
            have hc'Age0 : c'.age = 0#7 := by
              have hnb2 := hNoBad.2
              rw [hfa, Bool.true_and] at hnb2
              dsimp only [c', coreCtrlStep]
              simp only [hNoBad.1, hnb2, hp, hb, hfault, hfa, Bool.not_true, Bool.not_false,
                         Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.or_false,
                         Bool.false_eq_true, ↓reduceIte]
            cases hcd : coreDone
            · -- **Final age, NOT done (`coreDone = false`, `c'.busy = true`)**
              have hBusyT' : c'.busy = true := by
                have h := hDoneEq; simp only [coreDone, hlvT, Bool.true_and] at hcd
                rw [hcd] at h; rw [hBusy', ← h]; rfl
              have hDoneEngF : ((sp.age == tpSlot tx.op - 1) && (sp.index + 1 == tpCount (pcBlock w.c.pc.toNat w.c.ell.toNat w.c.pos.toNat w.c.lastQ.toNat)) && restPlan.isEmpty) = false :=
                hDoneEngEq.trans hcd
              have hTapeWeF : out.tapeWe = false := by unfold out svcCombEval; simp [hb, hcd]
              let spNext : ServiceState :=
                { sp0 with ram := RamState.write sp.ram tx.dst tx.val,
                           index := if sp.index + 1 == tpCount (pcBlock w.c.pc.toNat w.c.ell.toNat w.c.pos.toNat w.c.lastQ.toNat) then 0 else sp.index + 1,
                           plan := if sp.index + 1 == tpCount (pcBlock w.c.pc.toNat w.c.ell.toNat w.c.pos.toNat w.c.lastQ.toNat) then restPlan else sp0.plan,
                           age := 0 }
              have hSvcRef' : SvcTxRefines sv' (st1.sdpx9bs.getD 0 sdpx9bAllX) spNext := by
                have hsb' : TapeRamRefines (st1.sdpx9bs.getD 0 sdpx9bAllX) sp.tape := by
                  have h := hw.hTapeRam'.1; rw [hTapeWeF] at h; exact h
                have hsv'Eq : sv' = svcTxStep w.sv w.r.byteValid w.r.byteOut true false winner9 := by simp [sv', hb, hcd]
                rw [hsv'Eq]
                exact svcTxStep_refines_coreBusy hinv.hSvcRef hTx hinv.hRxRef winner9
                  (by simpa [permit, out0, hb] using hp) hsb' ⟨rfl, rfl, rfl, rfl⟩
              have hUartEq : (!sv'.txBusy || sv'.txShift.getLsbD 0) = tpTxPin none := txRefines_uartTx hSvcRef'.2.1
              rcases hObsRest with ⟨hEv, hGh⟩
              simp only [hNe0, hNe1, hNe2, hfa, hcd, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hEv hGh
              rw [tpEngine_cons netlistRomFn sp0 (pcBlock w.c.pc.toNat w.c.ell.toNat w.c.pos.toNat w.c.lastQ.toNat) restPlan hPlanSp]
              dsimp only
              rw [show sp0.age = sp.age from rfl, show sp0.index = sp.index from rfl, show sp0.ram = sp.ram from rfl,
                  show sp0.tape = sp.tape from rfl, show sp0.txn = sp.txn from rfl, show sp0.owner = sp.owner from rfl]
              rw [hTxEng, hDoneEngF, hLastpT, hSpNe0, hSpNe1, hSpNe2]
              simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              have hPlanNext : (if sp.index + 1 == tpCount (pcBlock w.c.pc.toNat w.c.ell.toNat w.c.pos.toNat w.c.lastQ.toNat) then restPlan else sp0.plan) = cursorPlan c' := by
                rw [hPlan', ← hFinalEq, hfa, hinv.hIndex, hRestEq, show sp0.plan = sp.plan from rfl, hPlanSp]; simp
              have hIdxNext : (if sp.index + 1 == tpCount (pcBlock w.c.pc.toNat w.c.ell.toNat w.c.pos.toNat w.c.lastQ.toNat) then 0 else sp.index + 1) = cursorIndex c' := by
                rw [hIndex', ← hFinalEq, hfa, hinv.hIndex]; simp
              have hSpNextRam : spNext.ram = ram' := hramWrite.symm
              change CoreServiceRel st1 spNext _ ∧
                     (observeBoardEdge preW postW edge ghost).1.uartTx = some (tpTxPin spNext.tx) ∧ _
              refine ⟨⟨⟨r', sv', c', e', rt', dv', ml', written', lat', simpleVal', simpleK', wromBank'⟩, ?_⟩, by rw [hObsUart, hUartEq], by rw [hEv]; exact tpV2EffectsOk_eq_self _⟩
              exact {
                hRxHw     := hw.hRxHw'
                hSvcHw    := hw.hSvcHw'
                hCtrlHw   := hw.hCtrlHw'
                hExpHw    := hw.hExpHw'.1
                hRootHw   := hw.hRootHw'
                hDivHw    := hw.hDivHw'
                hMulHw    := hw.hMulHw'
                hMemHw    := by rw [hSpNextRam]; exact hw.hMemHw'
                hTapeBp   := hw.hTapeRam'.2
                hRxRef    := hRxRef'
                hSvcRef   := hSvcRef'
                hCtrlGood := hCtrlGood'
                hPlan     := hPlanNext
                hIndex    := hIdxNext
                hAge      := by rw [hc'Age0]; rfl
                hTxIdle   := fun h => by cases h
                hTapeLt   := hinv.hTapeLt
                hTokLt    := hTokLt'
                hBusyTxn  := fun _ hne => absurd hc'Age0 hne
                hExecBusy := fun _ => by
                  have h := hExecCtrl.2; simp only [hBusyT', ↓reduceIte] at h
                  rw [hwrWrite]; exact h
                hExecIdle := fun h => by rw [hBusyT'] at h; cases h
                hLatInv   := fun _ => ⟨(fun h => by rw [hc'Age0] at h; cases h), (fun h => by rw [hc'Age0] at h; cases h)⟩
                hExpInv   := by rw [hSpNextRam]; exact hExpInv'
                hRootInv  := by rw [hSpNextRam]; exact hRootInv'
                hDivInv   := by rw [hSpNextRam]; exact hDivInv'
                hMulInv   := by rw [hSpNextRam]; exact hMulInv'
                hSimpInv  := by rw [hSpNextRam]; exact hSimpInv'
                hGhostOwn := fun _ => hGh.1
                hGhostIdl := fun h => by rw [hBusyT'] at h; cases h
                hGhostFet := fun _ h12 => by rw [hc'Age0] at h12; rcases h12 with h | h <;> cases h
                hGhostNoLate := fun _ h1 => by rw [hc'Age0] at h1; cases h1
              }
            · -- **Final age, DONE (`coreDone = true`, `c'.busy = false`, commit token!)**
              have hBusyF' : c'.busy = false := by
                have h := hDoneEq; simp only [coreDone, hlvT, Bool.true_and] at hcd
                rw [hcd] at h; rw [hBusy', ← h]; rfl
              have hDoneEngT : ((sp.age == tpSlot tx.op - 1) && (sp.index + 1 == tpCount (pcBlock w.c.pc.toNat w.c.ell.toNat w.c.pos.toNat w.c.lastQ.toNat)) && restPlan.isEmpty) = true :=
                hDoneEngEq.trans hcd
              have hPc103 : w.c.pc = 103#8 := by
                simp only [coreDone, Bool.and_eq_true, beq_iff_eq] at hcd; exact hcd.1.2
              have hDstBest : tx.dst = .scalar .best := by
                rw [← hDstEq]; unfold corePcDst; rw [hPc103]; rfl
              have hWinUnch : ram' (.scalar .winner) = sp.ram (.scalar .winner) := by
                rw [hramWrite, hDstBest]; rfl
              have hExecDone := hExecCtrl.2
              simp only [hBusyF', Bool.false_eq_true, ↓reduceIte] at hExecDone
              rcases hExecDone with ⟨hBw', _, hWinNN, hWinLt, hKvDone⟩
              have hAnsEq : (tpRead (.scalar .winner) (RamState.write sp.ram tx.dst tx.val) netlistRomFn sp.tape).toNat = winner9.toNat := by
                unfold tpRead
                rw [← hramWrite, hWinUnch]
                rw [← hramWrite] at hWinNN hWinLt
                rw [hWinUnch] at hWinNN hWinLt
                dsimp only [winner9]
                rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofInt,
                    Int.emod_eq_of_lt (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
              have hTapeWeT : out.tapeWe = true := by unfold out svcCombEval; simp [hcd]
              have hTapeWdEq : out.tapeWData = winner9 := by unfold out svcCombEval; simp [hcd]
              have hsb' : TapeRamRefines (st1.sdpx9bs.getD 0 sdpx9bAllX) (sp.tape ++ [winner9.toNat]) := by
                have h := hw.hTapeRam'.1; rw [hTapeWeT, hTapeWdEq] at h; exact h
              have hTapeLe128 : sp.tape.length ≤ 128 := (hinv.hCtrlGood.2.2.2.2.2.2.2 hb).2.1
              have hPosLast : w.c.pos.toNat + 1 = sp.tape.length := by
                have hbG := hinv.hCtrlGood.2.2.2.2.2.2.2 hb
                have hposQ := (hbG.2.2.2.2.2 (by rw [hPc103]; decide)).2
                rw [hposQ]; exact hbG.2.2.1
              have hIdleKv' : IdleKvInv sp.tape.length ram' written' := by
                intro e he p hp' m hm
                rw [hramWrite, hwrWrite]
                exact hKvDone e he p (by omega) m hm
              have hEndBlockT : (sp.index + 1 == tpCount (pcBlock w.c.pc.toNat w.c.ell.toNat w.c.pos.toNat w.c.lastQ.toNat)) = true ∧ restPlan = [] := by
                simp only [Bool.and_eq_true] at hDoneEngT
                exact ⟨hDoneEngT.1.2, List.isEmpty_iff.mp hDoneEngT.2⟩
              have hSvcRef' : SvcTxRefines sv' (st1.sdpx9bs.getD 0 sdpx9bAllX)
                  (tpReply 0x81 winner9.toNat
                    { sp0 with ram := RamState.write sp.ram tx.dst tx.val,
                               index := 0, plan := [], age := 0,
                               cached := sp.tape.length, tape := sp.tape ++ [winner9.toNat] }) := by
                have hsv'Eq : sv' = svcTxStep w.sv w.r.byteValid w.r.byteOut w.c.busy true winner9 := by simp [sv', hcd]
                rw [hsv'Eq]
                exact svcTxStep_refines_coreDone hinv.hSvcRef hTx hTapeLe128 w.r.byteValid w.r.byteOut w.c.busy winner9
                  (by simpa [permit, out0] using hp) hsb' ⟨rfl, rfl, rfl, rfl⟩
              have hUartEq : (!sv'.txBusy || sv'.txShift.getLsbD 0) =
                  tpTxPin (some { bytes := tpFrame 0x5A 0x81 winner9.toNat, clock := 0 }) :=
                txRefines_uartTx hSvcRef'.2.1
              rcases hObsRest with ⟨hEv, hGh⟩
              simp only [hNe0, hNe1, hNe2, hfa, hcd, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hEv hGh
              rw [tpEngine_cons netlistRomFn sp0 (pcBlock w.c.pc.toNat w.c.ell.toNat w.c.pos.toNat w.c.lastQ.toNat) restPlan hPlanSp]
              dsimp only
              rw [show sp0.age = sp.age from rfl, show sp0.index = sp.index from rfl, show sp0.ram = sp.ram from rfl,
                  show sp0.tape = sp.tape from rfl, show sp0.txn = sp.txn from rfl, show sp0.owner = sp.owner from rfl]
              rw [hTxEng, hDoneEngT, hLastpT, hSpNe0, hSpNe1, hSpNe2, hEndBlockT.1, hEndBlockT.2, hAnsEq]
              simp only [List.cons_append, List.nil_append, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              refine ⟨⟨⟨r', sv', c', e', rt', dv', ml', written', lat', simpleVal', simpleK', wromBank'⟩, ?_⟩, by rw [hObsUart, hUartEq]; rfl, by rw [hEv]; exact tpV2EffectsOk_eq_self _⟩
              exact {
                hRxHw     := hw.hRxHw'
                hSvcHw    := hw.hSvcHw'
                hCtrlHw   := hw.hCtrlHw'
                hExpHw    := hw.hExpHw'.1
                hRootHw   := hw.hRootHw'
                hDivHw    := hw.hDivHw'
                hMulHw    := hw.hMulHw'
                hMemHw    := by rw [← hramWrite]; exact hw.hMemHw'
                hTapeBp   := hw.hTapeRam'.2
                hRxRef    := hRxRef'
                hSvcRef   := hSvcRef'
                hCtrlGood := ⟨hCtrlGood'.1, hCtrlGood'.2.1, hCtrlGood'.2.2.1, hCtrlGood'.2.2.2.1,
                              hCtrlGood'.2.2.2.2.1, hCtrlGood'.2.2.2.2.2.1, hCtrlGood'.2.2.2.2.2.2.1,
                              fun h => by rw [hBusyF'] at h; cases h⟩
                hPlan     := by simp [cursorPlan, hBusyF', tpReply]
                hIndex    := by simp [cursorIndex, hBusyF', tpReply]
                hAge      := by rw [hc'Age0]; rfl
                hTxIdle   := fun _ => hBusyF'
                hTapeLt   := by simp [tpReply, List.all_append, hinv.hTapeLt, winner9.isLt]
                hTokLt    := hTokLt'
                hBusyTxn  := fun h => by rw [hBusyF'] at h; cases h
                hExecBusy := fun h => by rw [hBusyF'] at h; cases h
                hExecIdle := fun _ => ⟨hc'Age0, by rw [hwrWrite]; exact hBw', by rw [← hramWrite]; exact hIdleKv'⟩
                hLatInv   := fun h => by rw [hBusyF'] at h; cases h
                hExpInv   := by
                  have h0 := hExpInv'
                  unfold ExpStateInv at h0 ⊢
                  refine ⟨h0.1, by simp [hBusyF', h0.2.1], fun h => by rw [hBusyF'] at h; cases h⟩
                hRootInv  := by
                  have h0 := hRootInv'
                  unfold RootStateInv at h0 ⊢; simp [hBusyF'] at h0 ⊢; exact h0
                hDivInv   := by
                  have h0 := hDivInv'
                  unfold DivStateInv at h0 ⊢; simp [hBusyF'] at h0 ⊢; exact h0
                hMulInv   := fun h => by rw [hBusyF'] at h; cases h
                hSimpInv  := fun h => by rw [hBusyF'] at h; cases h
                hGhostOwn := fun h => by rw [hBusyF'] at h; cases h
                hGhostIdl := fun _ => hGh
                hGhostFet := fun h => by rw [hBusyF'] at h; cases h
                hGhostNoLate := fun h => by rw [hBusyF'] at h; cases h
              }

end Stories260k.Proof.CoreRefinement
