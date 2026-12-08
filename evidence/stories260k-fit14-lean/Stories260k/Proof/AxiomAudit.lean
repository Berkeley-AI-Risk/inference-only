/-
  Complete `#print axioms` audit for every top-level and component theorem in the
  `Stories260k` Lean 4 verification package.

  Running `docker-lean.sh lake build Stories260k.Proof.AxiomAudit` prints the exact
  axioms used by every theorem:
  - Pure kernel proofs use ONLY `[propext, Classical.choice, Quot.sound]` (or empty `[]`).
  - Concrete 16,102-wire netlist evaluations (`AssertedReset`, `RomBinding`, `CoreRefinement`)
    and SAT-backed `bv_decide` proofs (`SubmoduleEquiv`, unit cones) additionally record
    Lean 4.36's compiler-reflection axioms (`*._native.native_decide.ax_*` /
    `*._native.bv_decide.ax_*` / `Lean.ofReduceBool` / `Lean.trustCompiler`)
    — documented explicitly in our trust boundary.
  - Zero `sorryAx`, zero custom axioms (`axiom`).
-/

import Stories260k.VerilogElab
import Stories260k.VerilogSem
import Stories260k.PrimVerify
import Stories260k.Proof.PrimVerifySound
import Stories260k.Proof.NonblockingRegression
import Stories260k.Proof.PowerupBoundary
import Stories260k.Proof.Monotonicity
import Stories260k.Proof.AssertedReset
import Stories260k.Proof.RomBinding
import Stories260k.Spec.CacheCorrect
import Stories260k.Proof.SubmoduleEquiv
import Stories260k.Proof.CoreObserverCommon
import Stories260k.Proof.CoreRefinement
import Stories260k.Proof.GowinSim
import Stories260k.Proof.GowinTransfer
import Stories260k.Proof.TopTheorems
import Stories260k.Proof.VerilogTransfer
import Stories260k.Proof.SvexVerifySound
import Stories260k.Proof.SvexObserverTransfer
import Stories260k.Proof.SvexTransfer

-- 1. Pure kernel NBA, Boundary, Board-Pad Wiring, Monotonicity, Gowin Simulation, & ROM Transfer proofs
#print axioms Stories260k.Proof.NonblockingRegression.nba_same_edge_preserves_pre_edge_values
#print axioms Stories260k.Proof.PowerupBoundary.boundary_netlist_step_eq_closed_form
#print axioms Stories260k.Proof.PowerupBoundary.s14_pu_board_pad_wiring_verified
#print axioms Stories260k.Proof.PowerupBoundary.s14_pu_optional_first_fall_keeps_initial_registers
#print axioms Stories260k.Proof.PowerupBoundary.s14_pu_first_service_edge_has_reset
#print axioms Stories260k.Proof.PowerupBoundary.s14_pu_second_rise_also_samples_reset
#print axioms Stories260k.Proof.PowerupBoundary.s14_pu_asynchronous_reset_holds_tx_idle_before_clocking
#print axioms Stories260k.Proof.Monotonicity.evalObservedRise_mono
#print axioms Stories260k.Proof.GowinSim.ram16_wre_x_gowin_holds
#print axioms Stories260k.Proof.GowinSim.evalObservedRise_simulates_gowin
#print axioms Stories260k.Proof.GowinTransfer.prom_rotary_low_ad_x_gowin_exact
#print axioms Stories260k.Proof.GowinTransfer.gowinSimInitialState_edge1_w10_product_25_is_x
#print axioms Stories260k.VerilogSem.gowinPrimSemantics_sound
#print axioms Stories260k.VerilogSem.evalObservedRise_simulates_verilog
#print axioms Stories260k.Proof.PrimVerifySound.checkVerilogPrimLib_sound
#print axioms Stories260k.Proof.VerilogTransfer.boundaryNetlistStep_eq_verilog
#print axioms Stories260k.Proof.VerilogTransfer.rawPins_eq_verilog
#print axioms Stories260k.Proof.TopTheorems.gowinSimInitialState_cold2State
#print axioms Stories260k.Spec.CacheCorrect.incremental_plan_matches_fresh
#print axioms Stories260k.Spec.CacheCorrect.tpV2Matches_from_tpReset
#print axioms Stories260k.Proof.RomBinding.tpGreedy_rom_congr
#print axioms Stories260k.Proof.RomBinding.tpV2Matches_rom_congr

-- 2. In-Lean Public Trained ROM Binding (`rom-inputs.lisp` <-> 169 Gowin pROMs) & Golden Tokens
#print axioms Stories260k.Proof.RomBinding.serviceRoms_shape
#print axioms Stories260k.Proof.RomBinding.serviceNetlist_prom_layout
#print axioms Stories260k.Proof.RomBinding.netlistRomFn_eq_publicRomFn
#print axioms Stories260k.Proof.RomBinding.tpV2Matches_netlist_to_public
#print axioms Stories260k.Proof.RomBinding.tpGreedyFast_eq_tpGreedy
#print axioms Stories260k.Proof.RomBinding.tpGreedy_publicRomFn_golden_tokens

-- 3. Pure-Lean SHA-256 NIST vectors & Fail-Closed Verilog Elaborator Negative Tests
#print axioms Stories260k.VerilogElab.sha256_nist_empty
#print axioms Stories260k.VerilogElab.sha256_nist_abc
#print axioms Stories260k.VerilogElab.sha256_nist_448
#print axioms Stories260k.VerilogElab.verilogElab_rejects_assign
#print axioms Stories260k.VerilogElab.verilogElab_rejects_comb_cycle
#print axioms Stories260k.VerilogElab.verilogElab_rejects_grounded_ram16_clk
#print axioms Stories260k.VerilogElab.verilogElab_rejects_grounded_prom_clk
#print axioms Stories260k.VerilogElab.verilogElab_rejects_grounded_sdpb_clka
#print axioms Stories260k.VerilogElab.verilogElab_rejects_grounded_sdpb_clkb
#print axioms Stories260k.VerilogElab.verilogElab_rejects_grounded_dsp_clk
#print axioms Stories260k.VerilogElab.verilogElab_rejects_narrow_lut2_defparam
#print axioms Stories260k.Proof.PrimVerifySound.primVerify_rejects_bad_alu
#print axioms Stories260k.Proof.PrimVerifySound.primVerify_rejects_bad_ram16
#print axioms Stories260k.Proof.PrimVerifySound.primVerify_rejects_sdpb_rd32_zero
#print axioms Stories260k.Proof.PrimVerifySound.primVerify_rejects_sdpb_wr32_missing_lane
#print axioms Stories260k.Proof.PrimVerifySound.primVerify_rejects_obuf_second_driver
#print axioms Stories260k.Proof.PrimVerifySound.primVerify_rejects_sdpb_missing_mc_sens
#print axioms Stories260k.Proof.PrimVerifySound.primVerify_rejects_sdpb_narrow_bp_reg
#print axioms Stories260k.Proof.PrimVerifySound.primVerify_rejects_lut2_narrow_init

-- 4. Hardware-Derived Issue Observer (`hwDecodePc` & `hwRecoverPhysicalDestination` directly on `serviceNetlist`)
#print axioms Stories260k.Proof.CoreObserverCommon.hwDecodePc_eq_pcInstr
#print axioms Stories260k.Proof.CoreObserverCommon.hwFittedDestinationMask_eq
#print axioms Stories260k.Proof.CoreObserverCommon.hwRecoverPhysicalDestination_eq

-- 5. Full 16,102-wire `stories260k_service` arbitrary 4-state power-up & pre-clock board TX pad theorems
#print axioms Stories260k.Proof.AssertedReset.s14_asserted_reset_tx_idle
#print axioms Stories260k.Proof.AssertedReset.s14_asserted_reset_all_47_lanes_silent
#print axioms Stories260k.Proof.AssertedReset.s14_asserted_reset_emits_reset_record
#print axioms Stories260k.Proof.AssertedReset.s14_asserted_reset_emits_board_record
#print axioms Stories260k.Proof.AssertedReset.s14_pu_first_rx_gives_identical_reset_state
#print axioms Stories260k.Proof.TopTheorems.s14_pu_full_board_tx_pad_idle_before_first_rise
#print axioms Stories260k.Proof.TopTheorems.s14_pu_full_board_tx_pad_idle_before_first_rise_gowin

-- 6. Direct SAT-backed (`bv_decide`) Gowin submodule gate-level equivalence proofs
#print axioms Stories260k.Proof.SubmoduleEquiv.pureDff_evalObservedRise_eq_bool
#print axioms Stories260k.Proof.SubmoduleEquiv.uartRxNetlist_equiv_rtl
#print axioms Stories260k.Proof.SubmoduleEquiv.uartTxNetlist_busy_or_reset_equiv
#print axioms Stories260k.Proof.SubmoduleEquiv.w10Mul_dsp_exact_signed_product

-- 7. Unconditional single-cycle hardware-to-spec refinement (conservative & exact Gowin `prim_sim.v`)
#print axioms Stories260k.Proof.CoreRefinement.core_service_reset_establishes
#print axioms Stories260k.Proof.CoreRefinement.core_service_step_refines
#print axioms Stories260k.Proof.GowinTransfer.core_service_reset_establishes_gowin
#print axioms Stories260k.Proof.GowinTransfer.core_service_step_refines_gowin

-- 8. Unconditional top-level inference-only theorems (conservative 4-state & exact Gowin `prim_sim.v` 4-state)
#print axioms Stories260k.Proof.TopTheorems.stories260k_all_reset_history_matches
#print axioms Stories260k.Proof.TopTheorems.stories260k_inference_only
#print axioms Stories260k.Proof.TopTheorems.stories260k_inference_only_cold2state
#print axioms Stories260k.Proof.TopTheorems.stories260k_inference_only_from_configured_powerup
#print axioms Stories260k.Proof.TopTheorems.stories260k_inference_only_from_configured_powerup_cold2state
#print axioms Stories260k.Proof.TopTheorems.stories260k_inference_only_from_configured_bitstream
#print axioms Stories260k.Proof.TopTheorems.stories260k_inference_only_gowin
#print axioms Stories260k.Proof.TopTheorems.stories260k_inference_only_cold2state_gowin
#print axioms Stories260k.Proof.TopTheorems.stories260k_inference_only_from_configured_powerup_gowin
#print axioms Stories260k.Proof.TopTheorems.stories260k_inference_only_from_configured_powerup_cold2state_gowin
#print axioms Stories260k.Proof.TopTheorems.stories260k_inference_only_from_configured_bitstream_gowin
#print axioms Stories260k.Proof.TopTheorems.stories260k_inference_only_from_gowin_sim_initial_gowin

-- 9. Parametric & Source-Derived Verilog-Interpreted Transfer Theorems (`vlib.toPrimSemantics` & `gowinPrimSemantics`)
#print axioms Stories260k.Proof.VerilogTransfer.s14_pu_full_board_tx_pad_idle_before_first_rise_verilog
#print axioms Stories260k.Proof.VerilogTransfer.core_service_step_refines_verilog
#print axioms Stories260k.Proof.VerilogTransfer.stories260k_inference_only_verilog
#print axioms Stories260k.Proof.VerilogTransfer.stories260k_inference_only_from_configured_powerup_verilog
#print axioms Stories260k.Proof.VerilogTransfer.stories260k_inference_only_from_checked_verilog_lib
#print axioms Stories260k.Proof.VerilogTransfer.stories260k_inference_only_from_checked_verilog_cold2state
#print axioms Stories260k.Proof.VerilogTransfer.stories260k_inference_only_from_checked_verilog_gowin_initial
#print axioms Stories260k.Proof.VerilogTransfer.stories260k_inference_only_from_gowin_prim_sim_initial

-- 10. Option A ACL2 SVEX Circuit Simulation & Observer Transfer Theorems (`SvexVerifySound`, `SvexObserverTransfer`, `SvexTransfer`)
#print axioms Stories260k.Proof.SvexVerifySound.checkSvexMachineNet_sound
#print axioms Stories260k.Proof.SvexVerifySound.checkSvexMachine_sound
#print axioms Stories260k.Proof.SvexVerifySound.svexVerify_rejects_cyclic_dag
#print axioms Stories260k.Proof.SvexVerifySound.svexVerify_rejects_duplicate_seq_key
#print axioms Stories260k.Proof.SvexVerifySound.svexVerify_rejects_external_pin_in_seq
#print axioms Stories260k.Proof.SvexVerifySound.svexVerify_rejects_out_of_bounds_seq_nid
#print axioms Stories260k.Proof.SvexObserverTransfer.observeSvexBoardEdge_reset_of_bounds
#print axioms Stories260k.Proof.SvexObserverTransfer.observeSvexBoardEdge_eq_observeBoardEdge
#print axioms Stories260k.Proof.SvexTransfer.svex_step_observer_eq_lean
#print axioms Stories260k.Proof.SvexTransfer.stories260k_svex_board_run_eq_lean
#print axioms Stories260k.Proof.SvexTransfer.stories260k_inference_only_from_checked_svex_reset
#print axioms Stories260k.Proof.SvexTransfer.stories260k_inference_only_from_checked_svex_machine
