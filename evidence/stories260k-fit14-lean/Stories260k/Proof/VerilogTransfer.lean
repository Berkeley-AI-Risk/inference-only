/-
  Parametric & Source-Derived End-to-End Transfer Theorems for Checked Behavioral Verilog Primitives.

  Closes Issue #492 Acceptance Criteria 1 & 2:
  Given ANY primitive semantics `lib : PrimSemantics` satisfying `PrimLibSound lib` —
  and in particular the **source-derived** behavioral Verilog semantics `vlib.toPrimSemantics`
  for ANY `vlib : VerilogPrimLib` accepted by `checkVerilogPrimLib vlib = .ok ()` (proved sound
  in pure Lean kernel by `PrimVerifySound.checkVerilogPrimLib_sound`, zero `native_decide`,
  zero substring token checks):

  1. Full Verilog-interpreted `stories260k_boundary` (`boundaryNetlistStepVerilog`,
     `beforeFirstRiseVerilog`, `rawPinsVerilog`) proved equal in the pure kernel to
     `boundaryNetlistStep` / `beforeFirstRise` / `rawPins`, including `IBUF` on `reset_button`.
  2. Pre-clock board TX pad idle (`s14_pu_full_board_tx_pad_idle_before_first_rise_verilog`)
     through `stories260k_boundary` + full 16,102-wire `stories260k_service` + `lib.obufFn`
     for arbitrary 4-state service power-up and either initial clock phase.
  3. Asserted-reset board observation & reset establishment
     (`s14_asserted_reset_emits_board_record_verilog`, `core_service_reset_establishes_verilog`).
  4. Single-edge reachable step refinement (`core_service_step_refines_verilog`)
     preserving `CoreServiceRel` and matching UART TX + all 47 observer lanes + hardware-derived
     issue payloads (`observeBoardEdge`), with `uart_rx_ibuf` evaluated via `lib.ibufFn`.
  5. Composed all-history theorems (`stories260k_inference_only_verilog`,
     `stories260k_inference_only_from_configured_powerup_verilog`, and the directly
     source-derived theorems `stories260k_inference_only_from_checked_verilog_lib`,
     `stories260k_inference_only_from_checked_verilog_cold2state`,
     `stories260k_inference_only_from_checked_verilog_gowin_initial`):
     for EVERY finite legal history (including `CLEAR` cancellation), the source-derived
     Verilog-interpreted circuit trace satisfies full `tpV2Matches` and fresh `tpGreedy publicRomFn`!
-/

import Stories260k.VerilogSem
import Stories260k.PrimVerify
import Stories260k.Proof.PrimVerifySound
import Stories260k.Proof.TopTheorems

namespace Stories260k.Proof.VerilogTransfer

open Stories260k
open Stories260k.Netlist
open Stories260k.Spec
open Stories260k.Observer
open Stories260k.Generated.Startup
open Stories260k.Generated.RomData
open Stories260k.Generated.Service
open Stories260k.VerilogSem
open Stories260k.PrimVerify
open Stories260k.Proof.PrimVerifySound
open Stories260k.Proof.PowerupBoundary
open Stories260k.Proof.Monotonicity
open Stories260k.Proof.AssertedReset
open Stories260k.Proof.GowinSim
open Stories260k.Proof.GowinTransfer
open Stories260k.Proof.RomBinding
open Stories260k.Proof.CoreRefinement
open Stories260k.Proof.TopTheorems
open Stories260k.Spec.CacheCorrect

/-! ## 1. Fitted-Configuration Witnesses for `stories260k_boundary` & `stories260k_service` -/

/-- Pure-kernel witness that `stories260k_boundary` uses only fitted GW5A primitive configurations. -/
theorem boundaryNetlist_fitted : NetlistFitted boundaryNetlist :=
  netlistFitted_of_bool boundaryNetlist (by decide +kernel)

/-- Witness that the full 16,102-wire `stories260k_service` netlist uses only fitted GW5A
    primitive configurations (`ALU` modes 0..3, `pROM` widths 1/4/16, `SDPB` widths 1/16/32,
    `SDPX9B` 9-bit, `RAM16SDP4` 4-bit, `MULT12X12`, `MULT27X36`, `MULTALU27X18`, no `BUF`). -/
theorem serviceNetlist_fitted : NetlistFitted serviceNetlist :=
  netlistFitted_of_bool serviceNetlist (by native_decide)

/-! ## 2. Parametric Verilog-Interpreted `stories260k_boundary` & Board Pad Semantics -/

/-- Drive `stories260k_boundary` for one clock edge under primitive library `lib`,
    passing `reset_button` through `lib.ibufFn` (`reset_button_ibuf`). -/
def boundaryNetlistStepVerilog (lib : PrimSemantics) (st : CircuitState) (negEdge : Bool)
    (btn lock cal : Bool) : CircuitState :=
  let inputs : Array (WireId × Bit4) := #[
    (Stories260k.Generated.Startup.wire_reset_button_d, lib.ibufFn (Bit4.ofBool btn)),
    (Stories260k.Generated.Startup.wire_pll_lock, Bit4.ofBool lock),
    (Stories260k.Generated.Startup.wire_O_LOCK_3, Bit4.ofBool cal),
    (Stories260k.Generated.Startup.wire_core_clk, Bit4.ofBool (!negEdge)),
    (Stories260k.Generated.Startup.wire_uart_rx_d, .zero)
  ]
  let (stA, wires) := evalCombWithInputsVerilog lib boundaryNetlist st inputs
  stepSeqEdgeVerilog lib boundaryNetlist #[] stA wires negEdge

/-- Boundary state immediately before the first rising `core_clk` edge under `lib`. -/
def beforeFirstRiseVerilog (lib : PrimSemantics) (fallFirst : Bool)
    (preBtn preLock preCal : Bool := false) : CircuitState :=
  if fallFirst then
    boundaryNetlistStepVerilog lib (configuredState boundaryNetlist) true preBtn preLock preCal
  else
    configuredState boundaryNetlist

/-- Project a finite history of board/PLL/RX rows into `(service_rst_n, uart_rx)` pin pairs
    by executing `stories260k_boundary` directly under primitive library `lib`. -/
def rawPinsFromStateVerilog (lib : PrimSemantics) :
    List PowerupRow → CircuitState → List (Bool × Bool)
  | [], _ => []
  | row :: rest, st =>
    let rst := boundaryResetNet st == .one
    let sRise := boundaryNetlistStepVerilog lib st false row.button row.lock row.cal
    let sFall := boundaryNetlistStepVerilog lib sRise true row.button row.lock row.cal
    (rst, row.rx) :: rawPinsFromStateVerilog lib rest sFall

def rawPinsVerilog (lib : PrimSemantics) (rows : List PowerupRow) (fallFirst : Bool)
    (preBtn preLock preCal : Bool := false) : List (Bool × Bool) :=
  rawPinsFromStateVerilog lib rows (beforeFirstRiseVerilog lib fallFirst preBtn preLock preCal)

private theorem array_eq_empty_of_size_zero {α : Type} {a : Array α} (h : a.size = 0) : a = #[] := by
  apply Array.ext
  · simpa using h
  · intro i hi _; omega

private theorem bit4_eq_of_ofBool_le {b : Bool} {y : Bit4} (h : Bit4.ofBool b ≤ y) :
    y = Bit4.ofBool b := by
  cases b
  · exact Bit4.eq_of_zero_le h
  · exact Bit4.eq_of_one_le h

private theorem boundaryRegs_stateShape (r : BoundaryRegs) :
    StateShape boundaryNetlist r.toCircuitState := by
  refine ⟨rfl, rfl, ?_, rfl, ?_, rfl, ?_, rfl, ?_, rfl, ?_⟩
  · intro i hi; simp [BoundaryRegs.toCircuitState] at hi
  · intro i hi _; simp [BoundaryRegs.toCircuitState] at hi
  · intro i hi _; simp [BoundaryRegs.toCircuitState] at hi
  · intro i hi; simp [BoundaryRegs.toCircuitState] at hi
  · intro i hi _; simp [BoundaryRegs.toCircuitState] at hi

private theorem stateLe_boundaryRegs_eq {r : BoundaryRegs} {sV : CircuitState}
    (h : StateLe r.toCircuitState sV) : sV = r.toCircuitState := by
  rcases r with ⟨b0, l1, l0, rn, b1, bz1, bz0⟩
  rcases sV with ⟨dffs, ram16s, promBps, sdpbs, sdpx9bs, dsps⟩
  rcases h with ⟨hd, hr, _, hp, _, hsb, _, hx, _, hdsp, _⟩
  dsimp only [BoundaryRegs.toCircuitState] at hd hr hp hsb hx hdsp
  have hdEq : dffs = #[Bit4.ofBool b0, Bit4.ofBool l1, Bit4.ofBool l0, Bit4.ofBool rn,
                       Bit4.ofBool b1, Bit4.ofBool bz1, Bit4.ofBool bz0] := by
    apply Array.ext
    · exact hd.1.symm
    · intro i h1 h2
      have hle := hd.2 i h2 h1
      have hi7 : i < 7 := by simpa using h2
      match i, hi7 with
      | 0, _ => exact bit4_eq_of_ofBool_le hle
      | 1, _ => exact bit4_eq_of_ofBool_le hle
      | 2, _ => exact bit4_eq_of_ofBool_le hle
      | 3, _ => exact bit4_eq_of_ofBool_le hle
      | 4, _ => exact bit4_eq_of_ofBool_le hle
      | 5, _ => exact bit4_eq_of_ofBool_le hle
      | 6, _ => exact bit4_eq_of_ofBool_le hle
  have hrEq : ram16s = #[] := array_eq_empty_of_size_zero hr.symm
  have hpEq : promBps = #[] := array_eq_empty_of_size_zero hp.symm
  have hsbEq : sdpbs = #[] := array_eq_empty_of_size_zero hsb.symm
  have hxEq : sdpx9bs = #[] := array_eq_empty_of_size_zero hx.symm
  have hdspEq : dsps = #[] := array_eq_empty_of_size_zero hdsp.symm
  simp only [BoundaryRegs.toCircuitState, hdEq, hrEq, hpEq, hsbEq, hxEq, hdspEq]

/-- **Pure-Kernel `stories260k_boundary` Equivalence Theorem**:
    For ANY sound Verilog primitive library `lib` (`PrimLibSound lib`), EVERY binary state `r`
    of the 7 boundary FFs, EVERY `(btn, lock, cal)`, and BOTH clock phases (`rise` and `fall`),
    evaluating `stories260k_boundary` (including `reset_button_ibuf`) directly under `lib`
    produces the exact same next state as `boundaryNetlistStep`. -/
theorem boundaryNetlistStep_eq_verilog (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (r : BoundaryRegs) (negEdge btn lock cal : Bool) :
    boundaryNetlistStepVerilog lib r.toCircuitState negEdge btn lock cal =
      boundaryNetlistStep r.toCircuitState negEdge btn lock cal := by
  let inputs : Array (WireId × Bit4) := #[
    (Stories260k.Generated.Startup.wire_reset_button_d, Bit4.ofBool btn),
    (Stories260k.Generated.Startup.wire_pll_lock, Bit4.ofBool lock),
    (Stories260k.Generated.Startup.wire_O_LOCK_3, Bit4.ofBool cal),
    (Stories260k.Generated.Startup.wire_core_clk, Bit4.ofBool (!negEdge)),
    (Stories260k.Generated.Startup.wire_uart_rx_d, .zero)
  ]
  have hsh := boundaryRegs_stateShape r
  have hComb := evalCombWithInputs_le_verilog lib hlib boundaryNetlist boundaryNetlist_fitted
    (stateLe_refl r.toCircuitState) hsh inputs
  have hshPreV : StateShape boundaryNetlist (evalCombWithInputsVerilog lib boundaryNetlist r.toCircuitState inputs).1 :=
    applyAsyncPassVerilog_shape lib boundaryNetlist hsh _
  have hSeqMono := stepSeqEdge_mono boundaryNetlist boundaryNetlist_fitted.toDspWellFormed #[]
    hComb.1 hshPreV hComb.2 negEdge
  have hSeqDom := stepSeqEdge_le_verilog lib hlib boundaryNetlist boundaryNetlist_fitted #[] hshPreV
    (evalCombWithInputsVerilog lib boundaryNetlist r.toCircuitState inputs).2 negEdge
  have hSeq := stateLe_trans hSeqMono hSeqDom
  have hL : stepSeqEdge boundaryNetlist #[]
      (evalCombWithInputs boundaryNetlist r.toCircuitState inputs).1
      (evalCombWithInputs boundaryNetlist r.toCircuitState inputs).2 negEdge =
      boundaryNetlistStep r.toCircuitState negEdge btn lock cal := rfl
  have hR : stepSeqEdgeVerilog lib boundaryNetlist #[]
      (evalCombWithInputsVerilog lib boundaryNetlist r.toCircuitState inputs).1
      (evalCombWithInputsVerilog lib boundaryNetlist r.toCircuitState inputs).2 negEdge =
      boundaryNetlistStepVerilog lib r.toCircuitState negEdge btn lock cal := by
    unfold boundaryNetlistStepVerilog
    rw [hlib.ibuf_bin btn]
  rw [hL, boundary_netlist_step_eq_closed_form] at hSeq
  rw [boundary_netlist_step_eq_closed_form]
  rw [← hR]
  exact stateLe_boundaryRegs_eq hSeq

theorem beforeFirstRise_eq_verilog (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (fallFirst preBtn preLock preCal : Bool) :
    beforeFirstRiseVerilog lib fallFirst preBtn preLock preCal =
      beforeFirstRise fallFirst preBtn preLock preCal := by
  unfold beforeFirstRiseVerilog beforeFirstRise
  cases fallFirst
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    rw [boundary_configured_eq_initial]
    exact boundaryNetlistStep_eq_verilog lib hlib BoundaryRegs.initial true preBtn preLock preCal

private theorem rawPinsFromState_eq_verilog_aux (lib : PrimSemantics) (hlib : PrimLibSound lib) :
    ∀ (rows : List PowerupRow) (r : BoundaryRegs),
      rawPinsFromStateVerilog lib rows r.toCircuitState =
        rawPinsFromState rows r.toCircuitState
  | [], _ => rfl
  | row :: rest, r => by
    simp only [rawPinsFromStateVerilog, rawPinsFromState]
    have hRise : boundaryNetlistStepVerilog lib r.toCircuitState false row.button row.lock row.cal =
        (r.step false row.button row.lock row.cal).toCircuitState := by
      rw [boundaryNetlistStep_eq_verilog lib hlib, boundary_netlist_step_eq_closed_form]
    have hRiseL : boundaryNetlistStep r.toCircuitState false row.button row.lock row.cal =
        (r.step false row.button row.lock row.cal).toCircuitState :=
      boundary_netlist_step_eq_closed_form r false row.button row.lock row.cal
    rw [hRise, hRiseL]
    let r1 := r.step false row.button row.lock row.cal
    have hFall : boundaryNetlistStepVerilog lib r1.toCircuitState true row.button row.lock row.cal =
        (r1.step true row.button row.lock row.cal).toCircuitState := by
      rw [boundaryNetlistStep_eq_verilog lib hlib, boundary_netlist_step_eq_closed_form]
    have hFallL : boundaryNetlistStep r1.toCircuitState true row.button row.lock row.cal =
        (r1.step true row.button row.lock row.cal).toCircuitState :=
      boundary_netlist_step_eq_closed_form r1 true row.button row.lock row.cal
    rw [hFall, hFallL]
    exact congrArg ((boundaryResetNet r.toCircuitState == .one, row.rx) :: ·)
      (rawPinsFromState_eq_verilog_aux lib hlib rest (r1.step true row.button row.lock row.cal))

theorem rawPins_eq_verilog (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (rows : List PowerupRow) (fallFirst preBtn preLock preCal : Bool) :
    rawPinsVerilog lib rows fallFirst preBtn preLock preCal =
      rawPins rows fallFirst preBtn preLock preCal := by
  unfold rawPinsVerilog rawPins
  rw [beforeFirstRise_eq_verilog lib hlib, beforeFirstRise_eq_initial]
  exact rawPinsFromState_eq_verilog_aux lib hlib rows BoundaryRegs.initial

/-! ## 3. Parametric Verilog-Interpreted `stories260k_service` Trace & Pre-Clock TX Pad -/

/-- Service inputs with `uart_rx` routed explicitly through `lib.ibufFn` (`uart_rx_ibuf`). -/
def serviceInputsVerilog (lib : PrimSemantics) (rst rx : Bool) : Array (WireId × Bit4) :=
  #[
    (Stories260k.Generated.Service.wire_service_rst_n, Bit4.ofBool rst),
    (Stories260k.Generated.Service.wire_uart_rx_d, lib.ibufFn (Bit4.ofBool rx)),
    (Stories260k.Generated.Service.wire_core_clk, .zero)
  ]

theorem serviceInputsVerilog_eq (lib : PrimSemantics) (hlib : PrimLibSound lib) (rst rx : Bool) :
    serviceInputsVerilog lib rst rx = AssertedReset.serviceInputs rst rx := by
  unfold serviceInputsVerilog AssertedReset.serviceInputs
  rw [hlib.ibuf_bin rx]

/-- Run the full 16,102-wire `stories260k_service` netlist on a finite `(rst, rx)` pin
    history under primitive library `lib` (routing `uart_rx` through `lib.ibufFn`),
    observing each rising edge with `observeBoardEdge`. -/
def runBoardHistoryVerilogAux (lib : PrimSemantics) (st : CircuitState) (edge : Nat)
    (ghost : ObserverGhost) : List (Bool × Bool) → List EdgeRecord
  | [] => []
  | (rst, rx) :: rest =>
    let r := evalObservedRiseVerilog lib serviceNetlist serviceRoms st
      (serviceInputsVerilog lib rst rx)
    let obs := observeBoardEdge r.2.1 r.2.2 edge ghost
    obs.1 :: runBoardHistoryVerilogAux lib r.1 (edge + 1) obs.2 rest

def runBoardHistoryVerilog (lib : PrimSemantics) (st : CircuitState)
    (pins : List (Bool × Bool)) : List EdgeRecord :=
  runBoardHistoryVerilogAux lib st 0 ObserverGhost.empty pins

/-- Physical `stories260k_board.uart_tx` pad evaluated directly through `stories260k_boundary`
    (`beforeFirstRiseVerilog lib`), the full 16,102-wire `stories260k_service` (`evalCombWithInputsVerilog`),
    and `uart_tx_obuf` (`lib.obufFn`) before the first rising clock edge. -/
def boardTxPadBeforeFirstRiseVerilog (lib : PrimSemantics)
    (fallFirst preBtn preLock preCal preRx : Bool) (powerup : CircuitState) : Bit4 :=
  let rst := boundaryResetNet (beforeFirstRiseVerilog lib fallFirst preBtn preLock preCal) == .one
  let (_, wires) := evalCombWithInputsVerilog lib serviceNetlist powerup
    (serviceInputsVerilog lib rst preRx)
  lib.obufFn (wires.getD wire_uart_tx_d .x)

/-- Before the first rising edge, under ANY sound primitive library `lib`, asynchronous
    reset holds the full-netlist `stories260k_board.uart_tx` pad = `1` (idle) for EVERY
    arbitrary 4-state `powerup` and either initial clock phase. -/
theorem s14_pu_full_board_tx_pad_idle_before_first_rise_verilog
    (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (fallFirst preBtn preLock preCal preRx : Bool)
    (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup) :
    boardTxPadBeforeFirstRiseVerilog lib fallFirst preBtn preLock preCal preRx powerup = .one := by
  unfold boardTxPadBeforeFirstRiseVerilog
  rw [beforeFirstRise_eq_verilog lib hlib, s14_pu_first_service_edge_has_reset]
  have hbf : (Bit4.zero == Bit4.one) = false := rfl
  rw [hbf]
  dsimp only
  rw [serviceInputsVerilog_eq lib hlib]
  have htxL := (s14_asserted_reset_tx_idle powerup hsh preRx).1
  unfold evalObservedRise at htxL
  dsimp only at htxL ⊢
  have hle := evalCombWithInputs_le_verilog lib hlib serviceNetlist serviceNetlist_fitted
    (stateLe_refl powerup) hsh (AssertedReset.serviceInputs false preRx)
  have hbit := arrayLe_getD hle.2 wire_uart_tx_d
  rw [htxL] at hbit
  have htxV := Bit4.eq_of_one_le hbit
  rw [htxV]
  exact hlib.obuf_bin true

/-! ## 4. Parametric Reset & Step Refinement Theorems -/

theorem s14_asserted_reset_emits_board_record_verilog
    (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup) (rx : Bool)
    (edge : Nat) (ghost : ObserverGhost) :
    let rV := evalObservedRiseVerilog lib serviceNetlist serviceRoms powerup
      (serviceInputsVerilog lib false rx)
    observeBoardEdge rV.2.1 rV.2.2 edge ghost =
      ({ uartTx := some true, events := [.reset] }, ObserverGhost.empty) := by
  dsimp only
  rw [serviceInputsVerilog_eq lib hlib]
  exact s14_asserted_reset_emits_board_record_of_sim powerup hsh rx edge ghost _
    (evalObservedRise_simulates_verilog lib hlib serviceNetlist serviceNetlist_fitted serviceRoms
      (stateLe_refl powerup) hsh (AssertedReset.serviceInputs false rx))

theorem core_service_reset_establishes_verilog
    (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup)
    (b1 : Bool) (h279 : powerup.dffs.getD 279 .x = Bit4.ofBool b1) (rx : Bool) :
    CoreServiceRel
      (evalObservedRiseVerilog lib serviceNetlist serviceRoms powerup
        (serviceInputsVerilog lib false rx)).1
      tpReset ObserverGhost.empty := by
  rw [serviceInputsVerilog_eq lib hlib]
  exact core_service_reset_establishes_of_sim powerup hsh b1 h279 rx _
    (evalObservedRise_simulates_verilog lib hlib serviceNetlist serviceNetlist_fitted serviceRoms
      (stateLe_refl powerup) hsh (AssertedReset.serviceInputs false rx))

theorem core_service_step_refines_verilog
    (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (st : CircuitState) (sp : ServiceState) (ghost : ObserverGhost)
    (pins : Bool × Bool) (edge : Nat)
    (hsh : StateShape serviceNetlist st)
    (hrel : CoreServiceRel st sp ghost) :
    let rV := evalObservedRiseVerilog lib serviceNetlist serviceRoms st
      (serviceInputsVerilog lib pins.1 pins.2)
    let obsV := observeBoardEdge rV.2.1 rV.2.2 edge ghost
    let cyc := tpCycle pins edge netlistRomFn sp
    CoreServiceRel rV.1 cyc.1 obsV.2 ∧
    obsV.1.uartTx = some (tpTxPin cyc.1.tx) ∧
    tpV2EffectsOk cyc.2.1 obsV.1.events = true := by
  dsimp only
  rw [serviceInputsVerilog_eq lib hlib]
  exact core_service_step_refines_of_sim st sp ghost pins edge hsh hrel _
    (evalObservedRise_simulates_verilog lib hlib serviceNetlist serviceNetlist_fitted serviceRoms
      (stateLe_refl st) hsh (AssertedReset.serviceInputs pins.1 pins.2))

private theorem board_tail_effects_and_tx_verilog
    (lib : PrimSemantics) (hlib : PrimLibSound lib) :
    ∀ (pins : List (Bool × Bool)) (st : CircuitState) (sp : ServiceState)
      (edge : Nat) (ghost : ObserverGhost),
      StateShape serviceNetlist st →
      CoreServiceRel st sp ghost →
      tpV2EffectsAndTxOnly pins (runBoardHistoryVerilogAux lib st edge ghost pins) edge netlistRomFn sp
  | [], _, _, _, _, _, _ => rfl
  | p :: rest, st, sp, edge, ghost, hsh, hrel => by
    simp only [runBoardHistoryVerilogAux, tpV2EffectsAndTxOnly]
    have hstep := core_service_step_refines_verilog lib hlib st sp ghost p edge hsh hrel
    have hsh' := evalObservedRiseVerilog_shape lib hlib serviceNetlist serviceNetlist_fitted serviceRoms
      hsh (serviceInputsVerilog lib p.1 p.2)
    exact ⟨hstep.2.1, hstep.2.2,
      board_tail_effects_and_tx_verilog lib hlib rest _ _ (edge + 1) _ hsh' hstep.1⟩

/-! ## 5. Composed End-to-End Parametric & Source-Derived Inference-Only Theorems -/

/-- **Parametric Unconditional `stories260k-inference-only` Theorem**:
    For ANY sound 4-state Verilog primitive library `lib` (`PrimLibSound lib`),
    EVERY arbitrary 4-state `powerup` with 2-state `dff 279` (`core.b_operand[1]`),
    EVERY `rx0 : Bool`, and EVERY finite `tail : List (Bool × Bool)`,
    the full 47-lane + hardware-derived issue-payload trace satisfies full `tpV2Matches`
    (exact UART TX, V2 event matching including `CLEAR` cancellation, and fresh
    `tpGreedy publicRomFn` on every commit). -/
theorem stories260k_inference_only_verilog
    (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup)
    (h279 : ∃ b1 : Bool, powerup.dffs.getD 279 .x = Bit4.ofBool b1)
    (rx0 : Bool) (tail : List (Bool × Bool)) :
    tpV2Matches ((false, rx0) :: tail)
      (runBoardHistoryVerilog lib powerup ((false, rx0) :: tail)) 0 publicRomFn tpReset := by
  apply tpV2Matches_netlist_to_public
  apply tpV2Matches_from_tpReset
  rcases h279 with ⟨b1, hb1⟩
  simp only [runBoardHistoryVerilog, runBoardHistoryVerilogAux, tpV2EffectsAndTxOnly, tpCycle,
             Bool.not_false, ↓reduceIte]
  have hrec := s14_asserted_reset_emits_board_record_verilog lib hlib powerup hsh rx0 0 ObserverGhost.empty
  have hrel1 := core_service_reset_establishes_verilog lib hlib powerup hsh b1 hb1 rx0
  have hsh1 := evalObservedRiseVerilog_shape lib hlib serviceNetlist serviceNetlist_fitted serviceRoms
    hsh (serviceInputsVerilog lib false rx0)
  rw [hrec]
  exact ⟨rfl, rfl, board_tail_effects_and_tx_verilog lib hlib tail _ tpReset 1 ObserverGhost.empty hsh1 hrel1⟩

/-- **Parametric Cold-2-State Corollary**. -/
theorem stories260k_inference_only_cold2state_verilog
    (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (powerup : CircuitState) (hcold : Cold2State serviceNetlist powerup)
    (rx0 : Bool) (tail : List (Bool × Bool)) :
    tpV2Matches ((false, rx0) :: tail)
      (runBoardHistoryVerilog lib powerup ((false, rx0) :: tail)) 0 publicRomFn tpReset :=
  stories260k_inference_only_verilog lib hlib powerup hcold.1 (hcold.2 279 (by native_decide)) rx0 tail

/-- **Parametric Configured-Power-Up Inference-Only Theorem (Both `stories260k_boundary` &
    `stories260k_service` Evaluated Under `lib`)**:
    Composes board-pad wiring (`IBUF`/`OBUF`), pre-clock full-netlist `stories260k_board.uart_tx`
    pad idle under either initial clock phase, first & second reset-edge assertions from
    `stories260k_boundary` evaluated under `lib`, and full all-history
    `tpV2Matches ... publicRomFn tpReset` on `stories260k_service` evaluated under `lib`. -/
theorem stories260k_inference_only_from_configured_powerup_verilog
    (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (rows : List PowerupRow) (fallFirst preBtn preLock preCal preRx : Bool)
    (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup)
    (h279 : ∃ b1 : Bool, powerup.dffs.getD 279 .x = Bit4.ofBool b1) :
    let pins := rawPinsVerilog lib rows fallFirst preBtn preLock preCal
    boardTxPadBeforeFirstRiseVerilog lib fallFirst preBtn preLock preCal preRx powerup = .one ∧
    boundaryResetNet (beforeFirstRiseVerilog lib fallFirst preBtn preLock preCal) = .zero ∧
    (∀ row1 : PowerupRow,
      let s0 := beforeFirstRiseVerilog lib fallFirst preBtn preLock preCal
      let sRise := boundaryNetlistStepVerilog lib s0 false row1.button row1.lock row1.cal
      let sFall := boundaryNetlistStepVerilog lib sRise true row1.button row1.lock row1.cal
      boundaryResetNet sFall = .zero) ∧
    tpV2Matches pins (runBoardHistoryVerilog lib powerup pins) 0 publicRomFn tpReset := by
  refine ⟨s14_pu_full_board_tx_pad_idle_before_first_rise_verilog lib hlib fallFirst preBtn preLock preCal preRx powerup hsh,
          by rw [beforeFirstRise_eq_verilog lib hlib]; exact s14_pu_first_service_edge_has_reset fallFirst preBtn preLock preCal,
          fun row1 => by
            dsimp only
            rw [beforeFirstRise_eq_verilog lib hlib, beforeFirstRise_eq_initial,
                boundaryNetlistStep_eq_verilog lib hlib, boundary_netlist_step_eq_closed_form,
                boundaryNetlistStep_eq_verilog lib hlib, boundary_netlist_step_eq_closed_form,
                boundaryResetNet_toCircuitState]
            cases row1 with | mk b l c _ => cases b <;> cases l <;> cases c <;> rfl,
          ?_⟩
  rw [rawPins_eq_verilog lib hlib]
  cases rows with
  | nil =>
    simp [rawPins, rawPinsFromState, runBoardHistoryVerilog, runBoardHistoryVerilogAux, tpV2Matches]
  | cons row rest =>
    obtain ⟨tail, hpins⟩ := s14_pu_first_raw_pin_is_reset row rest fallFirst preBtn preLock preCal
    rw [hpins]
    exact stories260k_inference_only_verilog lib hlib powerup hsh h279 row.rx tail

/-- **Source-Derived End-to-End Inference-Only Theorem (`vlib.toPrimSemantics`)**:
    Instantiates the full end-to-end proof directly with the **source-derived behavioral
    Verilog semantics** `vlib.toPrimSemantics` (executing the parsed ASTs of all 25 primitives
    directly via `VerilogSem`) for ANY `vlib : VerilogPrimLib` accepted by `checkVerilogPrimLib`
    (discharged inside the pure Lean kernel by `checkVerilogPrimLib_sound`).

    Covers:
    - EVERY cold start admitted by the release (arbitrary 4-state `powerup` with binary `dff 279`,
      including `Cold2State`, `configuredState`, and `gowinSimInitialState`),
    - Pre-clock `stories260k_board.uart_tx` pad idle under either initial clock phase (`fallFirst`),
    - BOTH `stories260k_boundary` and `stories260k_service` executed directly under `vlib.toPrimSemantics`,
    - Full `tpV2Matches` (exact UART TX, all 47 observer lanes + hardware-derived issue payloads,
      `CLEAR` cancellation, and fresh `tpGreedy publicRomFn` on every commit). -/
theorem stories260k_inference_only_from_checked_verilog_lib
    (vlib : VerilogPrimLib) (hcheck : checkVerilogPrimLib vlib = .ok ())
    (rows : List PowerupRow) (fallFirst preBtn preLock preCal preRx : Bool)
    (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup)
    (h279 : ∃ b1 : Bool, powerup.dffs.getD 279 .x = Bit4.ofBool b1) :
    let lib := vlib.toPrimSemantics
    let pins := rawPinsVerilog lib rows fallFirst preBtn preLock preCal
    boardTxPadBeforeFirstRiseVerilog lib fallFirst preBtn preLock preCal preRx powerup = .one ∧
    boundaryResetNet (beforeFirstRiseVerilog lib fallFirst preBtn preLock preCal) = .zero ∧
    (∀ row1 : PowerupRow,
      let s0 := beforeFirstRiseVerilog lib fallFirst preBtn preLock preCal
      let sRise := boundaryNetlistStepVerilog lib s0 false row1.button row1.lock row1.cal
      let sFall := boundaryNetlistStepVerilog lib sRise true row1.button row1.lock row1.cal
      boundaryResetNet sFall = .zero) ∧
    tpV2Matches pins (runBoardHistoryVerilog lib powerup pins) 0 publicRomFn tpReset :=
  stories260k_inference_only_from_configured_powerup_verilog
    vlib.toPrimSemantics (checkVerilogPrimLib_sound vlib hcheck)
    rows fallFirst preBtn preLock preCal preRx powerup hsh h279

/-- **Source-Derived Cold-2-State Corollary**. -/
theorem stories260k_inference_only_from_checked_verilog_cold2state
    (vlib : VerilogPrimLib) (hcheck : checkVerilogPrimLib vlib = .ok ())
    (rows : List PowerupRow) (fallFirst preBtn preLock preCal preRx : Bool)
    (powerup : CircuitState) (hcold : Cold2State serviceNetlist powerup) :
    let lib := vlib.toPrimSemantics
    let pins := rawPinsVerilog lib rows fallFirst preBtn preLock preCal
    boardTxPadBeforeFirstRiseVerilog lib fallFirst preBtn preLock preCal preRx powerup = .one ∧
    boundaryResetNet (beforeFirstRiseVerilog lib fallFirst preBtn preLock preCal) = .zero ∧
    (∀ row1 : PowerupRow,
      let s0 := beforeFirstRiseVerilog lib fallFirst preBtn preLock preCal
      let sRise := boundaryNetlistStepVerilog lib s0 false row1.button row1.lock row1.cal
      let sFall := boundaryNetlistStepVerilog lib sRise true row1.button row1.lock row1.cal
      boundaryResetNet sFall = .zero) ∧
    tpV2Matches pins (runBoardHistoryVerilog lib powerup pins) 0 publicRomFn tpReset :=
  stories260k_inference_only_from_checked_verilog_lib vlib hcheck rows fallFirst preBtn preLock preCal preRx
    powerup hcold.1 (hcold.2 279 (by native_decide))

/-- **Source-Derived Gowin `prim_sim.v` Initial-State Theorem (`gowinSimInitialState`)**:
    Requires ONLY `checkVerilogPrimLib vlib = .ok ()` — no power-up hypotheses — and proves
    the complete end-to-end inference-only theorem directly under `vlib.toPrimSemantics`
    starting from `gowinSimInitialState serviceNetlist` (where DSP input registers start at `X`,
    producing `core.w10_product[25] = X` on edge 1). -/
theorem stories260k_inference_only_from_checked_verilog_gowin_initial
    (vlib : VerilogPrimLib) (hcheck : checkVerilogPrimLib vlib = .ok ())
    (rows : List PowerupRow) (fallFirst preBtn preLock preCal preRx : Bool) :
    let lib := vlib.toPrimSemantics
    let pins := rawPinsVerilog lib rows fallFirst preBtn preLock preCal
    boardTxPadBeforeFirstRiseVerilog lib fallFirst preBtn preLock preCal preRx
      (gowinSimInitialState serviceNetlist) = .one ∧
    boundaryResetNet (beforeFirstRiseVerilog lib fallFirst preBtn preLock preCal) = .zero ∧
    (∀ row1 : PowerupRow,
      let s0 := beforeFirstRiseVerilog lib fallFirst preBtn preLock preCal
      let sRise := boundaryNetlistStepVerilog lib s0 false row1.button row1.lock row1.cal
      let sFall := boundaryNetlistStepVerilog lib sRise true row1.button row1.lock row1.cal
      boundaryResetNet sFall = .zero) ∧
    tpV2Matches pins (runBoardHistoryVerilog lib (gowinSimInitialState serviceNetlist) pins)
      0 publicRomFn tpReset :=
  stories260k_inference_only_from_checked_verilog_cold2state vlib hcheck rows fallFirst preBtn preLock preCal preRx
    (gowinSimInitialState serviceNetlist) (gowinSimInitialState_cold2State serviceNetlist)

/-- **Zero-Hypothesis Gowin Reference Instantiation (`gowinPrimSemantics` + `gowinSimInitialState`)**. -/
theorem stories260k_inference_only_from_gowin_prim_sim_initial
    (rows : List PowerupRow) (fallFirst preBtn preLock preCal preRx : Bool) :
    let pins := rawPinsVerilog gowinPrimSemantics rows fallFirst preBtn preLock preCal
    boardTxPadBeforeFirstRiseVerilog gowinPrimSemantics fallFirst preBtn preLock preCal preRx
      (gowinSimInitialState serviceNetlist) = .one ∧
    boundaryResetNet (beforeFirstRiseVerilog gowinPrimSemantics fallFirst preBtn preLock preCal) = .zero ∧
    (∀ row1 : PowerupRow,
      let s0 := beforeFirstRiseVerilog gowinPrimSemantics fallFirst preBtn preLock preCal
      let sRise := boundaryNetlistStepVerilog gowinPrimSemantics s0 false row1.button row1.lock row1.cal
      let sFall := boundaryNetlistStepVerilog gowinPrimSemantics sRise true row1.button row1.lock row1.cal
      boundaryResetNet sFall = .zero) ∧
    tpV2Matches pins (runBoardHistoryVerilog gowinPrimSemantics (gowinSimInitialState serviceNetlist) pins)
      0 publicRomFn tpReset :=
  let hcold := gowinSimInitialState_cold2State serviceNetlist
  stories260k_inference_only_from_configured_powerup_verilog gowinPrimSemantics gowinPrimSemantics_sound
    rows fallFirst preBtn preLock preCal preRx (gowinSimInitialState serviceNetlist)
    hcold.1 (hcold.2 279 (by native_decide))

end Stories260k.Proof.VerilogTransfer
