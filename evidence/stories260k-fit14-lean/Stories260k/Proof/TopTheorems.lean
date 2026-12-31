/-
  Unconditional Lean 4 counterparts of the two released theorems in
  `Berkeley-AI-Risk/inference-only` (`evidence/stories260k-fit14`):
    - `stories260k-inference-only` (`fit14-inference-only.lisp`)
    - `stories260k-inference-only-from-configured-powerup` (`fit14-inference-from-powerup.lisp`)

  These theorems compose the following layers on the pinned stories260k.vg
  netlist. See the #print axioms audit in PROOF-REFERENCE.md. The proofs use
  propext, Classical.choice and Quot.sound. They also trust Lean's compiler
  for native evaluation, including the checks of bit-vector certificates.
  The audit lists 432 to 438 native_decide dependencies and 88 bv_decide
  dependencies for the top theorems here. The checked SVEX machine theorem
  in SvexTransfer has 438 and 88 respectively. The audit found no sorryAx
  or user-declared axioms.

    1. `Stories260k.Proof.PowerupBoundary` — exhaustive 2,048-case boundary netlist
       equivalence, both clock phases, first & second reset edges, pre-clock idle TX
       for arbitrary 4-state TX flip-flops (pure kernel `decide +kernel`).
    2. `Stories260k.Proof.Monotonicity` — full 4-state `Bit4.le` monotonicity of the
       structural Gowin netlist evaluator (pure Lean, standard axioms only).
    3. `Stories260k.Proof.AssertedReset` — directly on the full 16,102-wire
       `stories260k_service` netlist: arbitrary 4-state cold power-up asserted-reset
       serial TX idle, all 47 observer lanes silent, exact `observeBoardEdge` reset
       record, and structural `uart_rx_d` isolation.
    4. `Stories260k.Proof.RomBinding` — independently pinned public trained ROM
       `Spec.publicRomFn` (`Spec/PublicRom.lean` from `rom-inputs.lisp`), exhaustive
       in-Lean proof that all 265,153 words decoded from the 169 Gowin `pROM`s in
       `stories260k.vg` equal `publicRomFn`, pure-Lean `tpV2Matches_rom_congr`, and
       golden `tpGreedy publicRomFn` tokens `[1] ↦ 403`, `[1, 403] ↦ 407`,
       `[1, 403, 407, 261] ↦ 378`.
    5. `Stories260k.Spec.CacheCorrect` — unconditional all-history KV-cache &
       incremental-execution proof that every `tpCycle` commit equals `tpGreedy rom tape`
       (pure Lean, standard axioms only).
    6. `Stories260k.Proof.CoreRefinement` — unconditional single-cycle hardware-to-spec
       refinement of the full 16,102-wire `stories260k_service` + 5,157-cell
       `stories260k_core` netlist across all 104 micro-instructions, all 47 physical
       observer lanes, issue-payload authentication, and UART RX/TX framing.
-/

import Stories260k.Netlist
import Stories260k.Observer
import Stories260k.Spec.Program
import Stories260k.Spec.Service
import Stories260k.Spec.ServiceV2
import Stories260k.Spec.CacheCorrect
import Stories260k.Generated.ServiceNetlist
import Stories260k.Generated.RomData
import Stories260k.Proof.Monotonicity
import Stories260k.Proof.PowerupBoundary
import Stories260k.Proof.AssertedReset
import Stories260k.Proof.RomBinding
import Stories260k.Proof.CoreRefinement
import Stories260k.Proof.GowinSim
import Stories260k.Proof.GowinTransfer

namespace Stories260k.Proof.TopTheorems

open Stories260k
open Stories260k.Primitives
open Stories260k.Netlist
open Stories260k.Observer
open Stories260k.Spec
open Stories260k.Spec.CacheCorrect
open Stories260k.Generated.Service
open Stories260k.Generated.RomData
open Stories260k.Proof.Monotonicity
open Stories260k.Proof.PowerupBoundary
open Stories260k.Proof.AssertedReset
open Stories260k.Proof.RomBinding
open Stories260k.Proof.CoreRefinement
open Stories260k.Proof.GowinSim
open Stories260k.Proof.GowinTransfer

/-! ## Multi-Cycle Hardware Execution on Full 16,102-Wire `serviceNetlist` -/

/-- Run the full 16,102-wire `serviceNetlist` on a finite `(rst, rx)` pin history starting
    from `st`, observing each rising edge with a stateless observer `obs`. -/
def runServiceHistoryWith (obs : Array Bit4 → Array Bit4 → EdgeRecord)
    (st : CircuitState) : List (Bool × Bool) → List EdgeRecord
  | [] => []
  | (rst, rx) :: rest =>
    let r := evalObservedRise serviceNetlist serviceRoms st (AssertedReset.serviceInputs rst rx)
    obs r.2.1 r.2.2 :: runServiceHistoryWith obs r.1 rest

/-- Default reset-aware hardware trace observer (`observeResetAwareEdge`). -/
abbrev runServiceHistory (st : CircuitState) (pins : List (Bool × Bool)) : List EdgeRecord :=
  runServiceHistoryWith observeResetAwareEdge st pins

/-- Run the full 16,102-wire `serviceNetlist` on a finite `(rst, rx)` pin history starting
    from `(st, edge, ghost)`, observing each rising edge with the full 47-lane + issue-payload
    observer `observeBoardEdge` (exact Lean counterpart of ACL2's `s14-board-trace`). -/
def runBoardHistoryAux (st : CircuitState) (edge : Nat) (ghost : ObserverGhost) :
    List (Bool × Bool) → List EdgeRecord
  | [] => []
  | (rst, rx) :: rest =>
    let r := evalObservedRise serviceNetlist serviceRoms st (AssertedReset.serviceInputs rst rx)
    let obs := observeBoardEdge r.2.1 r.2.2 edge ghost
    obs.1 :: runBoardHistoryAux r.1 (edge + 1) obs.2 rest

/-- Full 47-lane + issue-payload hardware trace starting from `edge = 0` and `ObserverGhost.empty`. -/
def runBoardHistory (st : CircuitState) (pins : List (Bool × Bool)) : List EdgeRecord :=
  runBoardHistoryAux st 0 ObserverGhost.empty pins

/-! ## Cold 2-State Flip-Flop Power-Up Predicate (`s14-native-cold` Counterpart) -/

/-- All flip-flops of `net` in `st` have 2-state values (`Bit4.zero` or `Bit4.one`),
    while all RAM16, BRAM (SDPB/SDPX9B), DSP, and pROM bypass latches remain arbitrary
    4-state `Bit4` (including `.x` and `.z`). Matches ACL2's 2-state `s14-native-cold`. -/
def Cold2State (net : Netlist) (st : CircuitState) : Prop :=
  StateShape net st ∧ ∀ i < net.dffs.size, ∃ b : Bool, st.dffs.getD i .x = Bit4.ofBool b

/-- The configured power-up state `configuredState net` satisfies `Cold2State net`. -/
theorem configuredState_cold2State (net : Netlist) :
    Cold2State net (configuredState net) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [configuredState]
  · simp [configuredState]
  · intro i hi; simp [configuredState]
  · simp [configuredState]
  · intro i h1 h2; simp [configuredState]
  · simp [configuredState]
  · intro i h1 h2; simp [configuredState]
  · simp [configuredState]
  · intro i hi; simp [configuredState]
  · simp [configuredState]
  · intro i h1 h2; simp [configuredState]
  · intro i hi
    refine ⟨(net.dffs[i]'hi).initVal, ?_⟩
    simp [configuredState, Array.getD, hi]

/-- The Gowin `prim_sim.v` `t = 0` state (`gowinSimInitialState net`, where DSP input
    registers start at `X` under released `GSR.GSRO = 1'b1`) satisfies `Cold2State net`. -/
theorem gowinSimInitialState_cold2State (net : Netlist) :
    Cold2State net (gowinSimInitialState net) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [gowinSimInitialState]
  · simp [gowinSimInitialState]
  · intro i hi; simp [gowinSimInitialState]
  · simp [gowinSimInitialState]
  · intro i h1 h2; simp [gowinSimInitialState]
  · simp [gowinSimInitialState]
  · intro i h1 h2; simp [gowinSimInitialState]
  · simp [gowinSimInitialState]
  · intro i hi; simp [gowinSimInitialState]
  · simp [gowinSimInitialState]
  · intro i h1 h2; simp [gowinSimInitialState, dspAllX, Bit4.allX]
  · intro i hi
    refine ⟨(net.dffs[i]'hi).initVal, ?_⟩
    simp [gowinSimInitialState, Array.getD, hi]

private theorem dff279_lt_size : 279 < serviceNetlist.dffs.size := by native_decide

/-! ## Unconditional All-Reset History Theorem (Arbitrary 4-State, Zero Hypotheses) -/

/-- **Unconditional All-Reset History Theorem**:
    Directly on the full flattened 16,102-wire `stories260k_service` netlist, for EVERY
    arbitrary 4-state cold power-up state `powerup` (`StateShape serviceNetlist powerup`,
    no 2-state bit assumptions at all) and EVERY finite reset-asserted pin history
    (`∀ p ∈ pins, p.1 = false`), the observed trace satisfies FULL `tpV2Matches` against
    the independently pinned public trained ROM `publicRomFn` starting from `tpReset`. -/
theorem stories260k_all_reset_history_matches
    (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup)
    (pins : List (Bool × Bool)) (hallRst : ∀ p ∈ pins, p.1 = false) :
    tpV2Matches pins (runServiceHistory powerup pins) 0 publicRomFn tpReset := by
  apply tpV2Matches_netlist_to_public
  apply tpV2Matches_from_tpReset
  have haux : ∀ (ps : List (Bool × Bool)) (st : CircuitState) (edge : Nat),
      StateShape serviceNetlist st →
      (∀ p ∈ ps, p.1 = false) →
      tpV2EffectsAndTxOnly ps (runServiceHistory st ps) edge netlistRomFn tpReset := by
    intro ps
    induction ps with
    | nil => intro _ _ _ _; rfl
    | cons p rest ih =>
      intro st edge hst hrst
      rcases p with ⟨rst, rx⟩
      have hrf : rst = false := hrst (rst, rx) (by simp)
      subst hrf
      simp only [runServiceHistory, runServiceHistoryWith, tpV2EffectsAndTxOnly, tpCycle,
                 Bool.not_false, ↓reduceIte]
      have hrec := s14_asserted_reset_emits_reset_record st hst rx
      have hsh' := evalObservedRise_shape serviceNetlist serviceNetlist_dsp_wf serviceRoms hst
        (AssertedReset.serviceInputs false rx)
      refine ⟨by rw [hrec]; rfl, by rw [hrec]; decide, ih _ (edge + 1) hsh' (fun q hq => hrst q (by simp [hq]))⟩
  exact haux pins powerup 0 hsh hallRst

/-! ## Unconditional Post-Reset All-History Refinement Induction -/

private theorem board_tail_effects_and_tx
    (pins : List (Bool × Bool)) (st : CircuitState) (sp : ServiceState)
    (edge : Nat) (ghost : ObserverGhost)
    (hsh : StateShape serviceNetlist st) (hrel : CoreServiceRel st sp ghost) :
    tpV2EffectsAndTxOnly pins (runBoardHistoryAux st edge ghost pins) edge netlistRomFn sp := by
  induction pins generalizing st sp edge ghost with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨rst, rx⟩
    simp only [runBoardHistoryAux, tpV2EffectsAndTxOnly]
    have hstep := core_service_step_refines st sp ghost (rst, rx) edge hsh hrel
    have hsh' := evalObservedRise_shape serviceNetlist serviceNetlist_dsp_wf serviceRoms hsh
      (AssertedReset.serviceInputs rst rx)
    exact ⟨hstep.2.1, hstep.2.2, ih _ _ (edge + 1) _ hsh' hstep.1⟩

/-- **Full-Board Pre-Clock `uart_tx` Pad Evaluation (`stories260k_board` -> `stories260k_boundary` ->
    full 16,102-wire `stories260k_service`)**:
    Samples `service_rst_n` from `stories260k_boundary` before the first rising clock edge,
    evaluates the full 16,102-wire `serviceNetlist` asynchronous/combinational network
    (`evalCombWithInputs`) from ANY arbitrary 4-state `powerup`, and passes `uart_tx_d` through
    `stories260k_board.uart_tx_obuf` (`OBUF`). -/
def boardTxPadBeforeFirstRise (fallFirst preBtn preLock preCal preRx : Bool)
    (powerup : CircuitState) : Bit4 :=
  let rst := boundaryResetNet (beforeFirstRise fallFirst preBtn preLock preCal) == .one
  let (_, wires) := evalCombWithInputs serviceNetlist powerup (AssertedReset.serviceInputs rst preRx)
  obufEval (wires.getD wire_uart_tx_d .x)

/-- **Full-Netlist Pre-Clock Board TX Pad Idle Theorem**:
    For EITHER initial clock phase (`fallFirst : Bool`), ANY pre-first-rise inputs
    `(preBtn, preLock, preCal, preRx)`, and EVERY arbitrary 4-state service state `powerup`
    (`StateShape serviceNetlist powerup`), asynchronous reset from `stories260k_boundary`
    holds the external `stories260k_board.uart_tx` pad at `.one` (idle) before the first
    rising clock edge — proved directly on the full 16,102-wire `serviceNetlist`! -/
theorem s14_pu_full_board_tx_pad_idle_before_first_rise
    (fallFirst preBtn preLock preCal preRx : Bool)
    (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup) :
    boardTxPadBeforeFirstRise fallFirst preBtn preLock preCal preRx powerup = .one := by
  unfold boardTxPadBeforeFirstRise
  rw [s14_pu_first_service_edge_has_reset]
  have hbf : (Bit4.zero == Bit4.one) = false := rfl
  rw [hbf]
  have htx := (s14_asserted_reset_tx_idle powerup hsh preRx).1
  unfold evalObservedRise at htx
  dsimp only at htx ⊢
  rw [htx]; rfl

/-! ## Unconditional Top-Level Theorems (`stories260k-inference-only` Counterparts) -/

/-- **Unconditional Lean 4 Counterpart of `stories260k-inference-only` (`fit14-inference-only.lisp`)**:
    Directly on the full flattened 16,102-wire `stories260k_service` netlist (all 169 `pROM`
    tables, all 1,787 DFFs, all RAM16 / SDPB / SDPX9B / DSP primitives), for EVERY arbitrary
    4-state cold power-up state `powerup` (`StateShape serviceNetlist powerup`) whose single
    synthesized LUT-shared bit `dff 279` (`core.\b_operand_bit[1].fetch_reg`, Q output
    `core.b_operand[1]`, D input `core.b_q[1]`) starts 2-state, EVERY initial RX pin
    `rx0 : Bool`, and EVERY finite subsequent pin history `tail : List (Bool × Bool)`:
    the full 47-lane + issue-payload observed trace `runBoardHistory powerup ((false, rx0) :: tail)`
    satisfies FULL `tpV2Matches` against the independently pinned public trained ROM
    `publicRomFn` (`rom-inputs.lisp`) starting from `tpReset` — including exact cycle-by-cycle
    `uart_tx_d`, all 47 physical observer lanes and issue payloads (`tpV2EffectsOk`), AND that
    EVERY committed token `(tape, ans)` equals fresh uncached `tpGreedy publicRomFn tape`! -/
theorem stories260k_inference_only
    (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup)
    (h279 : ∃ b1 : Bool, powerup.dffs.getD 279 .x = Bit4.ofBool b1)
    (rx0 : Bool) (tail : List (Bool × Bool)) :
    tpV2Matches ((false, rx0) :: tail)
      (runBoardHistory powerup ((false, rx0) :: tail)) 0 publicRomFn tpReset := by
  apply tpV2Matches_netlist_to_public
  apply tpV2Matches_from_tpReset
  rcases h279 with ⟨b1, hb1⟩
  simp only [runBoardHistory, runBoardHistoryAux, tpV2EffectsAndTxOnly, tpCycle,
             Bool.not_false, ↓reduceIte]
  have hrec := s14_asserted_reset_emits_board_record powerup hsh rx0 0 ObserverGhost.empty
  have hrel1 : CoreServiceRel
      (evalObservedRise serviceNetlist serviceRoms powerup (AssertedReset.serviceInputs false rx0)).1
      tpReset ObserverGhost.empty := by
    rw [evalObservedRise_serviceInputs_eq_svcInputs]
    exact core_service_reset_establishes powerup hsh b1 hb1 rx0
  have hsh1 := evalObservedRise_shape serviceNetlist serviceNetlist_dsp_wf serviceRoms hsh
    (AssertedReset.serviceInputs false rx0)
  rw [hrec]
  exact ⟨rfl, rfl, board_tail_effects_and_tx tail _ tpReset 1 ObserverGhost.empty hsh1 hrel1⟩

/-- **2-State Cold Power-Up Corollary (`s14-native-cold` Counterpart)**:
    Specializes `stories260k_inference_only` to any `Cold2State serviceNetlist powerup`
    (all 1,787 DFFs arbitrary 2-state, all RAMs/BRAMs/DSPs/pROM bypass latches arbitrary
    4-state — strictly stronger than ACL2's 2-state `s14-native-cold` integer cold state). -/
theorem stories260k_inference_only_cold2state
    (powerup : CircuitState) (hcold : Cold2State serviceNetlist powerup)
    (rx0 : Bool) (tail : List (Bool × Bool)) :
    tpV2Matches ((false, rx0) :: tail)
      (runBoardHistory powerup ((false, rx0) :: tail)) 0 publicRomFn tpReset :=
  stories260k_inference_only powerup hcold.1 (hcold.2 279 dff279_lt_size) rx0 tail

/-- **Unconditional Lean 4 Counterpart of `stories260k-inference-only-from-configured-powerup`
    (`fit14-inference-from-powerup.lisp`)**:
    For EVERY finite board/PLL/RX history `rows : List PowerupRow`, EITHER initial clock
    phase `fallFirst : Bool`, ANY pre-first-rise inputs `(preBtn, preLock, preCal, preRx)`,
    ANY arbitrary 4-state initial service state `powerup` (`StateShape serviceNetlist powerup`)
    with 2-state `dff 279` (`core.b_operand[1]`):
    1. Before the first rising edge, asynchronous reset from `stories260k_boundary` holds the
       external `stories260k_board.uart_tx` pad (through `uart_tx_obuf` and the full
       16,102-wire `serviceNetlist`) at `.one` (idle) for EVERY arbitrary 4-state `powerup`
       and either initial clock phase.
    2. The first rising edge samples `service_rst_n = 0` (and for any `row1`, the second
       rising edge also samples `service_rst_n = 0`).
    3. The projected pin history `pins := rawPins rows fallFirst preBtn preLock preCal`
       satisfies FULL `tpV2Matches` on `runBoardHistory powerup pins` against the
       independently pinned public trained ROM `publicRomFn` starting from `tpReset`! -/
theorem stories260k_inference_only_from_configured_powerup
    (rows : List PowerupRow) (fallFirst preBtn preLock preCal preRx : Bool)
    (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup)
    (h279 : ∃ b1 : Bool, powerup.dffs.getD 279 .x = Bit4.ofBool b1) :
    let pins := rawPins rows fallFirst preBtn preLock preCal
    boardTxPadBeforeFirstRise fallFirst preBtn preLock preCal preRx powerup = .one ∧
    boundaryResetNet (beforeFirstRise fallFirst preBtn preLock preCal) = .zero ∧
    (∀ row1 : PowerupRow,
      let s0 := beforeFirstRise fallFirst preBtn preLock preCal
      let sRise := boundaryNetlistStep s0 false row1.button row1.lock row1.cal
      let sFall := boundaryNetlistStep sRise true row1.button row1.lock row1.cal
      boundaryResetNet sFall = .zero) ∧
    tpV2Matches pins (runBoardHistory powerup pins) 0 publicRomFn tpReset := by
  refine ⟨s14_pu_full_board_tx_pad_idle_before_first_rise fallFirst preBtn preLock preCal preRx powerup hsh,
          s14_pu_first_service_edge_has_reset fallFirst preBtn preLock preCal,
          fun row1 => s14_pu_second_rise_also_samples_reset fallFirst preBtn preLock preCal row1,
          ?_⟩
  cases rows with
  | nil =>
    simp [rawPins, rawPinsFromState, runBoardHistory, runBoardHistoryAux, tpV2Matches]
  | cons row rest =>
    obtain ⟨tail, hpins⟩ := s14_pu_first_raw_pin_is_reset row rest fallFirst preBtn preLock preCal
    rw [hpins]
    exact stories260k_inference_only powerup hsh h279 row.rx tail

/-- **2-State Cold Power-Up Corollary for Configured Power-Up**:
    Specializes `stories260k_inference_only_from_configured_powerup` to any
    `Cold2State serviceNetlist powerup` (including `configuredState serviceNetlist` via
    `configuredState_cold2State serviceNetlist`). -/
theorem stories260k_inference_only_from_configured_powerup_cold2state
    (rows : List PowerupRow) (fallFirst preBtn preLock preCal preRx : Bool)
    (powerup : CircuitState) (hcold : Cold2State serviceNetlist powerup) :
    let pins := rawPins rows fallFirst preBtn preLock preCal
    boardTxPadBeforeFirstRise fallFirst preBtn preLock preCal preRx powerup = .one ∧
    boundaryResetNet (beforeFirstRise fallFirst preBtn preLock preCal) = .zero ∧
    (∀ row1 : PowerupRow,
      let s0 := beforeFirstRise fallFirst preBtn preLock preCal
      let sRise := boundaryNetlistStep s0 false row1.button row1.lock row1.cal
      let sFall := boundaryNetlistStep sRise true row1.button row1.lock row1.cal
      boundaryResetNet sFall = .zero) ∧
    tpV2Matches pins (runBoardHistory powerup pins) 0 publicRomFn tpReset :=
  stories260k_inference_only_from_configured_powerup rows fallFirst preBtn preLock preCal preRx
    powerup hcold.1 (hcold.2 279 dff279_lt_size)

/-- **Zero-Hypothesis Configured-Power-Up Corollary**:
    Starting directly from the FPGA's configured bitstream state `configuredState serviceNetlist`
    (zero state hypotheses), every finite board/PLL/RX history `rows` and either initial clock
    phase satisfies full `tpV2Matches` against `publicRomFn` starting from `tpReset`. -/
theorem stories260k_inference_only_from_configured_bitstream
    (rows : List PowerupRow) (fallFirst preBtn preLock preCal preRx : Bool) :
    let pins := rawPins rows fallFirst preBtn preLock preCal
    boardTxPadBeforeFirstRise fallFirst preBtn preLock preCal preRx (configuredState serviceNetlist) = .one ∧
    boundaryResetNet (beforeFirstRise fallFirst preBtn preLock preCal) = .zero ∧
    (∀ row1 : PowerupRow,
      let s0 := beforeFirstRise fallFirst preBtn preLock preCal
      let sRise := boundaryNetlistStep s0 false row1.button row1.lock row1.cal
      let sFall := boundaryNetlistStep sRise true row1.button row1.lock row1.cal
      boundaryResetNet sFall = .zero) ∧
    tpV2Matches pins (runBoardHistory (configuredState serviceNetlist) pins) 0 publicRomFn tpReset :=
  stories260k_inference_only_from_configured_powerup_cold2state rows fallFirst preBtn preLock preCal preRx
    (configuredState serviceNetlist) (configuredState_cold2State serviceNetlist)

/-! ## Exact Gowin `prim_sim.v` 4-State Semantics Top-Level Theorems (`runBoardHistoryGowin`)

    Every theorem below evaluates the full 16,102-wire `stories260k_service` netlist under
    the exact Gowin `prim_sim.v` 4-state transition semantics (`evalObservedRiseGowin` in
    `GowinSim.lean`, matching Gowin's Verilog `if (WRE)` / `if (CE)` / `if (RESET)` guard
    semantics including `RAM16SDP4` hold-on-`WRE=X`), transferred cleanly via the pure-Lean
    one-way 4-state simulation theorem `evalObservedRise_simulates_gowin` and
    `core_service_step_refines_gowin`. -/

/-- Full-board pre-clock `uart_tx` pad evaluation under exact Gowin `prim_sim.v` 4-state semantics. -/
def boardTxPadBeforeFirstRiseGowin (fallFirst preBtn preLock preCal preRx : Bool)
    (powerup : CircuitState) : Bit4 :=
  let rst := boundaryResetNet (beforeFirstRise fallFirst preBtn preLock preCal) == .one
  let (_, wires) := evalCombWithInputsGowin serviceNetlist powerup (AssertedReset.serviceInputs rst preRx)
  obufEval (wires.getD wire_uart_tx_d .x)

/-- Full-netlist pre-clock board TX pad idle theorem under exact Gowin `prim_sim.v` semantics. -/
theorem s14_pu_full_board_tx_pad_idle_before_first_rise_gowin
    (fallFirst preBtn preLock preCal preRx : Bool)
    (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup) :
    boardTxPadBeforeFirstRiseGowin fallFirst preBtn preLock preCal preRx powerup = .one := by
  unfold boardTxPadBeforeFirstRiseGowin
  rw [s14_pu_first_service_edge_has_reset]
  have hbf : (Bit4.zero == Bit4.one) = false := rfl
  rw [hbf]
  have htxL := (s14_asserted_reset_tx_idle powerup hsh preRx).1
  unfold evalObservedRise at htxL
  dsimp only at htxL ⊢
  have hle := evalCombWithInputs_le_gowin serviceNetlist powerup (AssertedReset.serviceInputs false preRx)
  have htxG : (evalCombWithInputsGowin serviceNetlist powerup (AssertedReset.serviceInputs false preRx)).2.getD
      wire_uart_tx_d .x = .one :=
    Bit4.eq_of_one_le (htxL ▸ arrayLe_getD hle.2 wire_uart_tx_d)
  rw [htxG]; rfl

private theorem board_tail_effects_and_tx_gowin
    (pins : List (Bool × Bool)) (st : CircuitState) (sp : ServiceState)
    (edge : Nat) (ghost : ObserverGhost)
    (hsh : StateShape serviceNetlist st) (hrel : CoreServiceRel st sp ghost) :
    tpV2EffectsAndTxOnly pins (runBoardHistoryGowinAux st edge ghost pins) edge netlistRomFn sp := by
  induction pins generalizing st sp edge ghost with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨rst, rx⟩
    simp only [runBoardHistoryGowinAux, tpV2EffectsAndTxOnly]
    have hstep := core_service_step_refines_gowin st sp ghost (rst, rx) edge hsh hrel
    have hsh' := evalObservedRiseGowin_shape serviceNetlist serviceNetlist_dsp_wf serviceRoms hsh
      (AssertedReset.serviceInputs rst rx)
    exact ⟨hstep.2.1, hstep.2.2, ih _ _ (edge + 1) _ hsh' hstep.1⟩

/-- **Unconditional Gowin `prim_sim.v` Counterpart of `stories260k-inference-only`**:
    Under the exact Gowin `prim_sim.v` 4-state evaluator (`runBoardHistoryGowin`),
    for EVERY arbitrary 4-state `powerup` with 2-state `dff 279` (`core.b_operand[1]`),
    EVERY `rx0 : Bool`, and EVERY finite `tail`, the full 47-lane + hardware-derived
    issue-payload trace satisfies FULL `tpV2Matches` against `publicRomFn` from `tpReset`. -/
theorem stories260k_inference_only_gowin
    (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup)
    (h279 : ∃ b1 : Bool, powerup.dffs.getD 279 .x = Bit4.ofBool b1)
    (rx0 : Bool) (tail : List (Bool × Bool)) :
    tpV2Matches ((false, rx0) :: tail)
      (runBoardHistoryGowin powerup ((false, rx0) :: tail)) 0 publicRomFn tpReset := by
  apply tpV2Matches_netlist_to_public
  apply tpV2Matches_from_tpReset
  rcases h279 with ⟨b1, hb1⟩
  simp only [runBoardHistoryGowin, runBoardHistoryGowinAux, tpV2EffectsAndTxOnly, tpCycle,
             Bool.not_false, ↓reduceIte]
  have hrec := s14_asserted_reset_emits_board_record_gowin powerup hsh rx0 0 ObserverGhost.empty
  have hrel1 := core_service_reset_establishes_gowin powerup hsh b1 hb1 rx0
  have hsh1 := evalObservedRiseGowin_shape serviceNetlist serviceNetlist_dsp_wf serviceRoms hsh
    (AssertedReset.serviceInputs false rx0)
  rw [hrec]
  exact ⟨rfl, rfl, board_tail_effects_and_tx_gowin tail _ tpReset 1 ObserverGhost.empty hsh1 hrel1⟩

/-- **2-State Cold Power-Up Corollary under Exact Gowin `prim_sim.v` Semantics**. -/
theorem stories260k_inference_only_cold2state_gowin
    (powerup : CircuitState) (hcold : Cold2State serviceNetlist powerup)
    (rx0 : Bool) (tail : List (Bool × Bool)) :
    tpV2Matches ((false, rx0) :: tail)
      (runBoardHistoryGowin powerup ((false, rx0) :: tail)) 0 publicRomFn tpReset :=
  stories260k_inference_only_gowin powerup hcold.1 (hcold.2 279 dff279_lt_size) rx0 tail

/-- **Unconditional Gowin `prim_sim.v` Counterpart of `stories260k-inference-only-from-configured-powerup`**:
    Composes pre-clock `stories260k_board.uart_tx` pad idle, both first & second reset-edge
    assertions from `stories260k_boundary`, and full `tpV2Matches` on `runBoardHistoryGowin`
    against `publicRomFn` from `tpReset`. -/
theorem stories260k_inference_only_from_configured_powerup_gowin
    (rows : List PowerupRow) (fallFirst preBtn preLock preCal preRx : Bool)
    (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup)
    (h279 : ∃ b1 : Bool, powerup.dffs.getD 279 .x = Bit4.ofBool b1) :
    let pins := rawPins rows fallFirst preBtn preLock preCal
    boardTxPadBeforeFirstRiseGowin fallFirst preBtn preLock preCal preRx powerup = .one ∧
    boundaryResetNet (beforeFirstRise fallFirst preBtn preLock preCal) = .zero ∧
    (∀ row1 : PowerupRow,
      let s0 := beforeFirstRise fallFirst preBtn preLock preCal
      let sRise := boundaryNetlistStep s0 false row1.button row1.lock row1.cal
      let sFall := boundaryNetlistStep sRise true row1.button row1.lock row1.cal
      boundaryResetNet sFall = .zero) ∧
    tpV2Matches pins (runBoardHistoryGowin powerup pins) 0 publicRomFn tpReset := by
  refine ⟨s14_pu_full_board_tx_pad_idle_before_first_rise_gowin fallFirst preBtn preLock preCal preRx powerup hsh,
          s14_pu_first_service_edge_has_reset fallFirst preBtn preLock preCal,
          fun row1 => s14_pu_second_rise_also_samples_reset fallFirst preBtn preLock preCal row1,
          ?_⟩
  cases rows with
  | nil =>
    simp [rawPins, rawPinsFromState, runBoardHistoryGowin, runBoardHistoryGowinAux, tpV2Matches]
  | cons row rest =>
    obtain ⟨tail, hpins⟩ := s14_pu_first_raw_pin_is_reset row rest fallFirst preBtn preLock preCal
    rw [hpins]
    exact stories260k_inference_only_gowin powerup hsh h279 row.rx tail

/-- **2-State Cold Power-Up Corollary for Configured Power-Up under Exact Gowin `prim_sim.v` Semantics**. -/
theorem stories260k_inference_only_from_configured_powerup_cold2state_gowin
    (rows : List PowerupRow) (fallFirst preBtn preLock preCal preRx : Bool)
    (powerup : CircuitState) (hcold : Cold2State serviceNetlist powerup) :
    let pins := rawPins rows fallFirst preBtn preLock preCal
    boardTxPadBeforeFirstRiseGowin fallFirst preBtn preLock preCal preRx powerup = .one ∧
    boundaryResetNet (beforeFirstRise fallFirst preBtn preLock preCal) = .zero ∧
    (∀ row1 : PowerupRow,
      let s0 := beforeFirstRise fallFirst preBtn preLock preCal
      let sRise := boundaryNetlistStep s0 false row1.button row1.lock row1.cal
      let sFall := boundaryNetlistStep sRise true row1.button row1.lock row1.cal
      boundaryResetNet sFall = .zero) ∧
    tpV2Matches pins (runBoardHistoryGowin powerup pins) 0 publicRomFn tpReset :=
  stories260k_inference_only_from_configured_powerup_gowin rows fallFirst preBtn preLock preCal preRx
    powerup hcold.1 (hcold.2 279 dff279_lt_size)

/-- **Zero-Hypothesis Configured-Bitstream Corollary under Exact Gowin `prim_sim.v` Semantics**:
    Starting directly from `configuredState serviceNetlist` (zero state hypotheses) under
    exact Gowin `prim_sim.v` 4-state semantics (`runBoardHistoryGowin`). -/
theorem stories260k_inference_only_from_configured_bitstream_gowin
    (rows : List PowerupRow) (fallFirst preBtn preLock preCal preRx : Bool) :
    let pins := rawPins rows fallFirst preBtn preLock preCal
    boardTxPadBeforeFirstRiseGowin fallFirst preBtn preLock preCal preRx (configuredState serviceNetlist) = .one ∧
    boundaryResetNet (beforeFirstRise fallFirst preBtn preLock preCal) = .zero ∧
    (∀ row1 : PowerupRow,
      let s0 := beforeFirstRise fallFirst preBtn preLock preCal
      let sRise := boundaryNetlistStep s0 false row1.button row1.lock row1.cal
      let sFall := boundaryNetlistStep sRise true row1.button row1.lock row1.cal
      boundaryResetNet sFall = .zero) ∧
    tpV2Matches pins (runBoardHistoryGowin (configuredState serviceNetlist) pins) 0 publicRomFn tpReset :=
  stories260k_inference_only_from_configured_powerup_cold2state_gowin rows fallFirst preBtn preLock preCal preRx
    (configuredState serviceNetlist) (configuredState_cold2State serviceNetlist)

/-- **Zero-Hypothesis Gowin `prim_sim.v` `t = 0` Corollary**:
    Starting directly from `gowinSimInitialState serviceNetlist` (where `MULT27X36` /
    `MULTALU27X18` input registers start at `X` under `GSR.GSRO = 1'b1`, producing
    `core.w10_product[25] = X` on edge 1 just like Icarus Verilog + `prim_sim.v`),
    every finite board/PLL/RX history satisfies full `tpV2Matches` against `publicRomFn`. -/
theorem stories260k_inference_only_from_gowin_sim_initial_gowin
    (rows : List PowerupRow) (fallFirst preBtn preLock preCal preRx : Bool) :
    let pins := rawPins rows fallFirst preBtn preLock preCal
    boardTxPadBeforeFirstRiseGowin fallFirst preBtn preLock preCal preRx (gowinSimInitialState serviceNetlist) = .one ∧
    boundaryResetNet (beforeFirstRise fallFirst preBtn preLock preCal) = .zero ∧
    (∀ row1 : PowerupRow,
      let s0 := beforeFirstRise fallFirst preBtn preLock preCal
      let sRise := boundaryNetlistStep s0 false row1.button row1.lock row1.cal
      let sFall := boundaryNetlistStep sRise true row1.button row1.lock row1.cal
      boundaryResetNet sFall = .zero) ∧
    tpV2Matches pins (runBoardHistoryGowin (gowinSimInitialState serviceNetlist) pins) 0 publicRomFn tpReset :=
  stories260k_inference_only_from_configured_powerup_cold2state_gowin rows fallFirst preBtn preLock preCal preRx
    (gowinSimInitialState serviceNetlist) (gowinSimInitialState_cold2State serviceNetlist)

end Stories260k.Proof.TopTheorems
