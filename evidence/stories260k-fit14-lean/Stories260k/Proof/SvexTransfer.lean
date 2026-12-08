/-
  Option A End-to-End Hardware-to-Specification Transfer for ACL2's Published SVEX Circuit
  (`*s14-native-service-machine*` in `native-machine.lisp` + `*fit14-powerup-netlist*` in
  `fit14-inference-from-powerup.lisp` / `powerup-boundary.lisp`).

  Composes:
    1. `Stories260k.Proof.SvexVerifySound` (`checkSvexMachine_sound` — pure Lean kernel,
       depending ONLY on `[propext, Classical.choice, Quot.sound]`, zero `sorry`,
       zero `native_decide`):
       - Cold startup (`s14NativeCold m powerup` for arbitrary `powerup : String → Int`)
         establishes `SvexStateRel` with `coldLeanState (intBit (powerup svexBOperandKey) 1)`
         after Edge 0 and emits the exact asserted-reset record on Edge 0.
       - Every rising edge `(currRst, rx)` preserves `SvexStateRel` and bounds all
         3,379 `PRE` contacts and 1,808 `POST` contacts (`evalProbeBit ≤ svexBit`).
    2. `Stories260k.Proof.SvexObserverTransfer` (`observeSvexBoardEdge_eq_observeBoardEdge`
       and `observeSvexBoardEdge_reset_of_bounds`, also depending ONLY on
       `[propext, Classical.choice, Quot.sound]`):
       transfers all 19 control contacts, `:uart` TX output, all 47 physical observer lanes,
       all 78 physical issue-payload pin groups, and all 4 multiply-polarity contacts from
       `(preW, postW)` to `(svexPre, svexPost)` via `checkSvexObserverCorrespondence = true`.
    3. `Stories260k.Proof.SvexStepFacts`, `Stories260k.Proof.CoreRefinement`,
       `Stories260k.Proof.RomBinding`, `Stories260k.Spec.CacheCorrect`, and
       `Stories260k.Proof.TopTheorems`:
       proves exact multi-cycle `List EdgeRecord` equality
       `stories260kSvexBoardRunFromReset m powerup rx0 tail =
        runBoardHistory (coldLeanState (intBit (powerup svexBOperandKey) 1)) ((false, rx0) :: tail)`
       and derives full `tpV2Matches` against `publicRomFn` (including fresh greedy token
       equality `ans = tpGreedy publicRomFn tape` at every commit) for both reset-entry
       histories and arbitrary configured power-up board/PLL/RX histories under either
       initial clock phase (`fallFirst : Bool`).
-/

import Stories260k.Proof.SvexObserverTransfer
import Stories260k.Proof.SvexStepFacts
import Stories260k.Proof.SvexVerifySound
import Stories260k.Proof.TopTheorems

namespace Stories260k.Proof.SvexTransfer

open Stories260k
open Stories260k.Primitives
open Stories260k.Netlist
open Stories260k.Observer
open Stories260k.Spec
open Stories260k.SvexSem
open Stories260k.SvexVerify
open Stories260k.Generated.Service
open Stories260k.Generated.RomData
open Stories260k.Generated.SvexContacts
open Stories260k.Proof.Monotonicity
open Stories260k.Proof.AssertedReset
open Stories260k.Proof.PowerupBoundary
open Stories260k.Proof.ServiceWrapper
open Stories260k.Proof.CoreRefinement
open Stories260k.Proof.RomBinding
open Stories260k.Proof.TopTheorems
open Stories260k.Proof.SvexVerifyBase
open Stories260k.Proof.SvexVerifySound
open Stories260k.Proof.SvexObserverTransfer
open Stories260k.Proof.SvexStepFacts

export Stories260k.Proof.SvexObserverTransfer
  (observeSvexBoardEdge_reset_of_bounds observeSvexBoardEdge_eq_observeBoardEdge)

/-- **Single-Edge Exact SVEX-to-Lean Observer & State-Relation Step**:
    For every state pair `(leanSt, svexEnv)` satisfying `SvexStateRel (machineConstSeqKeys m) leanSt svexEnv`
    and `CoreServiceRel leanSt sp ghost`, and EVERY next input `(currRst, rx)` (covering normal
    operation, reset re-assertion, and `CLEAR` during `STEP`), one rising edge of ACL2's SVEX
    machine (`s14NativeObservedRise`) and Lean's `evalObservedRise` emit the **EXACT SAME**
    `(EdgeRecord × ObserverGhost)` pair (`observeSvexBoardEdge = observeBoardEdge`), preserve
    `SvexStateRel`, and preserve `CoreServiceRel`! -/
theorem svex_step_observer_eq_lean {m : SvexMachine} (hValid : SvexMachineValid m)
    (leanSt : CircuitState) (svexEnv : SvexEnv)
    (sp : ServiceState) (edge : Nat) (ghost : ObserverGhost)
    (currRst rx : Bool)
    (hRel : SvexStateRel (machineConstSeqKeys m) leanSt svexEnv)
    (hCore : CoreServiceRel leanSt sp ghost) :
    let rL := evalObservedRise serviceNetlist serviceRoms leanSt (AssertedReset.serviceInputs currRst rx)
    let rS := s14NativeObservedRise m svexEnv currRst rx
    SvexStateRel (machineConstSeqKeys m) rL.1 rS.1 ∧
    CoreServiceRel rL.1 (tpCycle (currRst, rx) edge RomBinding.netlistRomFn sp).1 (observeBoardEdge rL.2.1 rL.2.2 edge ghost).2 ∧
    observeSvexBoardEdge rS.2.1 rS.2.2 edge ghost = observeBoardEdge rL.2.1 rL.2.2 edge ghost := by
  have hsh : StateShape serviceNetlist leanSt := hRel.hShape
  rcases hValid.hStep leanSt svexEnv currRst rx hRel with ⟨hNextRel, hPreBnd, hPostBnd⟩
  cases currRst with
  | false =>
    have hCoreStep := core_service_step_refines leanSt sp ghost (false, rx) edge hsh hCore
    have hRecL := s14_asserted_reset_emits_board_record leanSt hsh rx edge ghost
    rcases lean_reset_probes_facts leanSt hsh rx with ⟨hRst, hPerm, hDone, hTx, hSil, hIss, hStr⟩
    have hRecS := observeSvexBoardEdge_reset_of_bounds hValid.hObsCorr _ _ _ _ hPreBnd hPostBnd edge ghost
      hRst hPerm hDone hTx hSil hIss hStr
    exact ⟨hNextRel, hCoreStep.1, hRecS.trans hRecL.symm⟩
  | true =>
    rcases lean_active_observer_facts leanSt sp edge ghost rx hsh hCore with
      ⟨hCore1, hDone, hResp, hBPre, hBPost, hPc, hAge, hEll, hI, hJ, hK, hPos, hTx, hNoInv⟩
    refine ⟨hNextRel, hCore1, ?_⟩
    exact observeSvexBoardEdge_eq_observeBoardEdge hValid.hObsCorr _ _ _ _
      hPreBnd hPostBnd edge ghost
      hDone hResp hBPre hBPost hPc hAge hEll hI hJ hK hPos hTx hNoInv

private theorem s14PhysicalHistory_eq_runBoardHistoryAux {m : SvexMachine}
    (hValid : SvexMachineValid m)
    (pins : List (Bool × Bool))
    (leanSt : CircuitState) (svexEnv : SvexEnv)
    (sp : ServiceState) (edge : Nat) (ghost : ObserverGhost)
    (hRel : SvexStateRel (machineConstSeqKeys m) leanSt svexEnv)
    (hCore : CoreServiceRel leanSt sp ghost) :
    s14PhysicalHistory m pins svexEnv edge ghost =
      runBoardHistoryAux leanSt edge ghost pins := by
  induction pins generalizing leanSt svexEnv sp edge ghost with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨rst, rx⟩
    simp only [s14PhysicalHistory, runBoardHistoryAux]
    rcases svex_step_observer_eq_lean hValid leanSt svexEnv sp edge ghost rst rx hRel hCore with
      ⟨hRel', hCore', hObsEq⟩
    rw [hObsEq]
    exact congrArg (_ :: ·) (ih _ _ _ (edge + 1) _ hRel' hCore')

private theorem coldLeanStateNet_dff279 (net : Netlist) (hlt : 279 < net.dffs.size) (b1 : Bool) :
    (coldLeanStateNet net b1).dffs.getD 279 .x = Bit4.ofBool b1 := by
  unfold coldLeanStateNet allXState Bit4.allX
  simp [Array.getD, Array.set!, Array.setIfInBounds, hlt]

private theorem coldLeanState_dff279 (b1 : Bool) :
    (coldLeanState b1).dffs.getD 279 .x = Bit4.ofBool b1 :=
  coldLeanStateNet_dff279 serviceNetlist dff279_lt_service b1

/-- **Exact All-History SVEX-to-Lean Board-Trace Equality (`stories260k_svex_board_run_eq_lean`)**:
    For ANY `m : SvexMachine` passing `checkSvexMachine m = .ok ()`, EVERY arbitrary integer
    power-up environment `powerup : String → Int` (`s14NativeCold m powerup`), EVERY initial
    `rx0 : Bool`, and EVERY finite subsequent pin history `tail : List (Bool × Bool)`
    (including normal execution, reset re-assertion, and `CLEAR` during `STEP`),
    ACL2's physical board trace `stories260kSvexBoardRunFromReset m powerup rx0 tail` equals
    Lean's `runBoardHistory (coldLeanState (intBit (powerup svexBOperandKey) 1)) ((false, rx0) :: tail)`
    cycle-for-cycle across UART TX and all 47 observer lanes + issue-payload records! -/
theorem stories260k_svex_board_run_eq_lean
    (m : SvexMachine) (hOk : checkSvexMachine m = .ok ())
    (powerup : String → Int) (rx0 : Bool) (tail : List (Bool × Bool)) :
    stories260kSvexBoardRunFromReset m powerup rx0 tail =
      runBoardHistory (coldLeanState (intBit (powerup svexBOperandKey) 1)) ((false, rx0) :: tail) := by
  have hValid := checkSvexMachine_sound m hOk
  let b1 := intBit (powerup svexBOperandKey) 1
  have hsh0 : StateShape serviceNetlist (coldLeanState b1) :=
    coldLeanStateNet_shape serviceNetlist b1
  rcases hValid.hEdge0 powerup rx0 0 ObserverGhost.empty with ⟨hObsS0, hRel1⟩
  have hObsL0 := s14_asserted_reset_emits_board_record (coldLeanState b1) hsh0 rx0 0 ObserverGhost.empty
  have hCore1 : CoreServiceRel
      (evalObservedRise serviceNetlist serviceRoms (coldLeanState b1) (AssertedReset.serviceInputs false rx0)).1
      tpReset ObserverGhost.empty := by
    rw [evalObservedRise_serviceInputs_eq_svcInputs]
    exact core_service_reset_establishes (coldLeanState b1) hsh0 b1 (coldLeanState_dff279 b1) rx0
  unfold stories260kSvexBoardRunFromReset runBoardHistory
  simp only [s14PhysicalHistory, runBoardHistoryAux]
  rw [hObsS0, hObsL0]
  exact congrArg (_ :: ·)
    (s14PhysicalHistory_eq_runBoardHistoryAux hValid tail _ _ tpReset 1 ObserverGhost.empty hRel1 hCore1)

/-- **Option A Reset-Entry Inference-Only Theorem on ACL2's Released SVEX Machine**:
    Counterpart of `stories260k-inference-only` (`fit14-inference-only.lisp`) proved in Lean 4
    directly over ACL2's published SVEX circuit equations (`s14NativeCold`, `s14NativeObservedRise`,
    `observeSvexBoardEdge`, `stories260kSvexBoardRunFromReset`) for ANY `m : SvexMachine` passing
    `checkSvexMachine m = .ok ()`, EVERY arbitrary `powerup : String → Int`, EVERY initial
    `rx0 : Bool`, and EVERY finite subsequent pin history `tail : List (Bool × Bool)`.
    Establishes full `tpV2Matches` against `publicRomFn` starting from `tpReset` — including
    cycle-by-cycle `uartTx`, all 47 physical observer lanes and issue payloads (`tpV2EffectsOk`),
    and fresh uncached greedy token equality `ans = tpGreedy publicRomFn tape` at every commit! -/
theorem stories260k_inference_only_from_checked_svex_reset
    (m : SvexMachine) (hOk : checkSvexMachine m = .ok ())
    (powerup : String → Int) (rx0 : Bool) (tail : List (Bool × Bool)) :
    tpV2Matches ((false, rx0) :: tail)
      (stories260kSvexBoardRunFromReset m powerup rx0 tail) 0 publicRomFn tpReset := by
  rw [stories260k_svex_board_run_eq_lean m hOk powerup rx0 tail]
  let b1 := intBit (powerup svexBOperandKey) 1
  exact stories260k_inference_only (coldLeanState b1)
    (coldLeanStateNet_shape serviceNetlist b1)
    ⟨b1, coldLeanState_dff279 b1⟩ rx0 tail

/-- **Option A Full Configured-Power-Up Inference-Only Theorem on ACL2's Released SVEX Machine**:
    Counterpart of `stories260k-inference-only-from-configured-powerup`
    (`fit14-inference-from-powerup.lisp`) proved in Lean 4 directly over ACL2's published SVEX
    service machine (`s14NativeCold`, `s14NativeObservedRise`, `observeSvexBoardEdge`) and
    `*fit14-powerup-netlist*` (`s14PuBeforeFirstRise`, `s14PuRawPins`, `s14PuPadBeforeFirstRise`,
    `stories260kRunFromConfiguredPowerup`):
    For ANY `m : SvexMachine` passing `checkSvexMachine m = .ok ()`, EVERY arbitrary cold state
    `powerup : String → Int`, EITHER initial clock phase `fallFirst : Bool`, ANY arbitrary 4-state
    prior TX flip-flops `priorTx : Bit4 × Bit4`, ANY pre-first-rise row `preRow : PowerupRow`,
    and EVERY finite board/PLL/RX history `rows : List PowerupRow`:
    1. External `uart_tx` pad is idle (`.one`) before the first rising clock edge
       (`s14PuPadBeforeFirstRise fallFirst priorTx preRow = .one`).
    2. Both the first rising edge (`s14PuBeforeFirstRise`) and second rising edge sample
       asserted active-low reset (`rstN = false`).
    3. `stories260kRunFromConfiguredPowerup m powerup fallFirst rows preRow` satisfies full
       `tpV2Matches` against `publicRomFn` starting from `tpReset` (including fresh greedy
       token equality `ans = tpGreedy publicRomFn tape` at every commit)! -/
theorem stories260k_inference_only_from_checked_svex_machine
    (m : SvexMachine) (hOk : checkSvexMachine m = .ok ())
    (powerup : String → Int) (fallFirst : Bool)
    (priorTx : Bit4 × Bit4) (preRow : PowerupRow) (rows : List PowerupRow) :
    let pins := s14PuRawPins rows (s14PuBeforeFirstRise fallFirst preRow)
    s14PuPadBeforeFirstRise fallFirst priorTx preRow = .one ∧
    (s14PuBeforeFirstRise fallFirst preRow).rstN = false ∧
    (∀ row1 : PowerupRow,
      (s14PuTick (s14PuTick (s14PuBeforeFirstRise fallFirst preRow) false row1) true row1).rstN = false) ∧
    tpV2Matches pins
      (stories260kRunFromConfiguredPowerup m powerup fallFirst rows preRow)
      0 publicRomFn tpReset := by
  refine ⟨s14_pu_asynchronous_reset_holds_tx_idle_before_clocking_acl2 fallFirst priorTx preRow,
          s14_pu_first_service_edge_has_reset_acl2 fallFirst preRow,
          fun row1 => s14_pu_second_rise_also_samples_reset_acl2 fallFirst preRow row1,
          ?_⟩
  cases rows with
  | nil =>
    simp [stories260kRunFromConfiguredPowerup, s14PuRawPins, s14PhysicalHistory, tpV2Matches]
  | cons row rest =>
    dsimp only [stories260kRunFromConfiguredPowerup]
    unfold s14PuRawPins
    rw [s14_pu_first_service_edge_has_reset_acl2 fallFirst preRow]
    exact stories260k_inference_only_from_checked_svex_reset m hOk powerup row.rx _

end Stories260k.Proof.SvexTransfer
