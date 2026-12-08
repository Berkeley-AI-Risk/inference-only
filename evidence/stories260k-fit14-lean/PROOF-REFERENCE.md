# Lean proof reference for greedy fit14

## Architecture and file map

```text
evidence/stories260k-fit14-lean/
├── README.md                       # Reader’s guide, assumptions and full replay
├── replay.sh                       # Full build, artifact checks and differential tests
├── Dockerfile                      # Linux Lean 4.36.0 container image (lean4-stories260k:v4.36.0)
├── docker-lean.sh                  # Docker-only Lean/Lake runner (never invokes host Lean)
├── lean-toolchain                  # leanprover/lean4:v4.36.0
├── lakefile.toml                   # Lean library `Stories260k` + executables `stories260k-sim`, `verify-inputs`
├── tools/
│   ├── export_svex_machine.lsp     # ACL2 8.7 script exporting `*s14-native-service-machine*` to `s14-native-machine.dag`
│   ├── import_svex_contacts.py     # Generator for `Generated/SvexContacts.lean` (verified in pure Lean by `verify-inputs`)
│   ├── import_netlist.py           # Generator for `StartupNetlist`, `ServiceNetlist`, `RomData`, `ServiceSubmodules`
│   ├── import_public_rom.py        # Generator for `Spec/PublicRom.lean` from `rom-inputs.lisp`
│   ├── import_observer_contacts.py # Generator for `ObserverContacts.lean`
│   ├── extract_cone.py             # SSA combinational cone extractor for 16,102-wire netlist
│   ├── gen_{service,arith,ctrl,datapath}_cones.py # Cone generators (all verified by in-Lean cone checkers)
│   ├── check_rom_binding.py        # Independent Python cross-check of all 265,153 ROM words vs `rom-inputs.lisp`
│   └── validate_icarus.py          # Icarus Verilog + Gowin `prim_sim.v` co-sim (`evalObservedRiseGowin`) + 11 negative tests
└── Stories260k/
    ├── Bit4.lean                   # Exact 4-state logic (0/1/X/Z), `Bit4.le` info order, LUT2/3/4
    ├── Primitives.lean             # Conservative monotone 4-state semantics for all 25 Gowin GW5A primitives
    ├── Netlist.lean                # Structural Netlist IR, `evalObservedRise`, `configuredState`, `gowinSimInitialState`
    ├── Observer.lean               # Pure hardware-probing 47-lane + issue-payload board observer (`observeBoardEdge`)
    ├── SvexSem.lean                # Exact ACL2 `sv::4vec`, 18-op SVEX DAG evaluator, `s14NativeCold`, `s14NativeObservedRise`, `observeSvexBoardEdge`, `s14PhysicalHistory`, & `*fit14-powerup-netlist*`
    ├── SvexVerify.lean             # Pure-Lean `s14-native-machine.dag` parser & 2-pass symbolic SVEX machine verifier (`checkSvexMachine`)
    ├── VerilogElab.lean            # Pure-Lean FIPS 180-4 SHA-256, strict Verilog-1995 parser/flattener/clock verifier & Lisp parsers
    ├── VerilogSem.lean             # Total IEEE-1364 4-state Verilog behavioral interpreter, `NetlistFitted`, `PrimSemantics`, `PrimLibSound`, `evalObservedRise_simulates_verilog`
    ├── PrimVerify.lean             # Pure-Lean `prim_sim.v` behavioral AST parser, source-derived `VerilogPrimLib.toPrimSemantics`, & fail-closed 25-primitive checker `checkVerilogPrimLib`
    ├── VerifyInputs.lean           # Standalone pure-Lean 19-file SHA-256, clock, `SvexContacts`, `prim_sim.v`, & `s14-native-machine.dag` checker + 19 live negative mutations (`lake exe verify-inputs`)
    ├── SimMain.lean                # Native CLI co-simulator (`stories260k-sim`, runs `evalObservedRiseGowin` by default)
    ├── Generated/
    │   ├── StartupNetlist.lean     # 7-DFF `stories260k_boundary` + 5-module `boardWiringModules` (`IBUF`/`OBUF`/PLL/etc.)
    │   ├── RomData.lean            # All 169 Gowin `pROM` `INIT_RAM` tables from `stories260k.vg`
    │   ├── ServiceNetlist.lean     # Full flattened 16,102-wire `stories260k_service` netlist
    │   ├── ServiceSubmodules.lean  # Standalone Gowin submodules (`uart_rx`, `uart_tx`, `w10_a16_mul`)
    │   ├── ObserverContacts.lean   # Exact wire IDs for all 47 observer lanes + 78 physical issue pin groups
    │   ├── SvexContacts.lean       # All 47 string-keyed SVEX lanes, 19 controls, 78 issue pins, 4 polarity contacts, 3,379 PRE + 1,808 POST contacts, & 1,787 DFF bindings
    │   └── service_wiremap.json    # Wire name → ID map for differential validation
    ├── Spec/
    │   ├── Program.lean            # Fixed-point transformer spec (`tpGreedy`, `tpRunPlan`) matching `program.lisp`
    │   ├── PublicRom.lean          # Independent public trained ROM (`publicRomFn`, 265,153 words, 14 tensors)
    │   ├── Service.lean            # UART RX/TX + byte protocol + engine schedule (`tpCycle`, `tpReset`) matching `service.lisp`
    │   ├── ServiceV2.lean          # 47-lane read-sharing spec (`tpV2EffectsOk`, `tpV2Matches`) matching `service-v2.lisp`
    │   └── CacheCorrect.lean       # Unconditional all-history KV-cache & `tpGreedy` commit correctness theorem
    └── Proof/
        ├── NonblockingRegression.lean # Same-edge NBA regression (shift reg + RAM16 write at pre-edge index)
        ├── PowerupBoundary.lean    # Exhaustive 2,048-case boundary equiv, `boardWiringModules` pad check, clock phases
        ├── Monotonicity.lean       # Full 4-state `Bit4.le` monotonicity of every primitive & `evalObservedRise`
        ├── GowinSim.lean           # Gowin `prim_sim.v` 4-state semantics (`evalObservedRiseGowin`, aligned `promLookupGowin`/`sdpbReadBitsGowin`) & simulation theorem
        ├── GowinTransfer.lean      # End-to-end trace transfer (`core_service_step_refines_of_sim`), `prom_rotary_low_ad_x_gowin_exact`, `gowinSimInitialState_edge1_w10_product_25_is_x`
        ├── AssertedReset.lean      # Full 16,102-wire arbitrary-powerup reset TX/47-lane silence & RX isolation
        ├── RomBinding.lean         # `netlistRomFn_eq_publicRomFn` (265,153 words), `tpV2Matches_netlist_to_public`, golden tokens
        ├── SubmoduleEquiv.lean     # 4-state→2-state bridge + `bv_decide` UART RX/TX + pure-kernel DSP equiv
        ├── ConeEngine.lean         # Certified 2-state/3-state symbolic cone evaluator & DFF/BRAM/DSP tactics
        ├── ServiceCones.lean       # Extracted combinational cones for `stories260k_service` + UART RX/TX
        ├── ServiceWrapper.lean     # Single-cycle gate-level equivalence for RX/TX/service wrapper & tape RAM
        ├── ServiceRefinement.lean  # UART RX/TX/service-wrapper refinement against `Spec.Service`
        ├── ArithCommon.lean        # Shared arithmetic / signed bitvector / `Bit4` dual-rail lemmas
        ├── ArithCones.lean         # Extracted combinational cones for `ExpUnit`, `RootUnit`, `DivUnit`, `MulUnit`
        ├── ExpUnit.lean            # Exact `exp` LUT clamping + 8-pROM readout + endpoint 121 equivalence
        ├── RootUnit.lean           # Exact 22-cycle restoring integer square-root unit equivalence
        ├── DivUnit.lean            # Exact 64-cycle signed round-to-nearest-even divider equivalence
        ├── MulUnit.lean            # Exact general 47×33 & trained 10×16 (`MULTALU27X18`) MAC unit equivalence
        ├── CoreControlCones.lean   # Extracted cones for 54-FF microcode controller + `done` + `tape_read`
        ├── CoreControl.lean        # Exact 54-FF controller step equivalence across all 104 PCs
        ├── CorePlan.lean           # Microcode cursor ↔ `Spec.Program` `tpPlan` / `tpDecode` correspondence
        ├── CoreRanges.lean         # All-104-PC arithmetic range, no-overflow, and nonzero-divisor invariants
        ├── CoreDatapathCones.lean  # Extracted cones for operand muxes, fast ALU, memory addresses & writes
        ├── CoreDatapathMux.lean    # 3-state `arg0`/`arg1`/`arg2` operand muxes & control strobes
        ├── CoreDatapathAbs.lean    # Exact `abs` & `div` sign/magnitude load equivalence
        ├── CoreDatapathDiv.lean    # Divider operand & result bus equivalence
        ├── CoreDatapathOps.lean    # Fast datapath arithmetic & compare operations
        ├── CoreDatapathSimple.lean # Full fast-op result bus (`dpSimpleSpec`) & `simple_q` equivalence
        ├── CoreDatapathMem.lean    # All 13 RAM16/SDPB/weight-ROM banks + scalar registers read/write equiv
        ├── CoreObserverCommon.lean # Hardware-probe theorems (`hwDecodePc_eq_pcInstr`, `hwRecoverPhysicalDestination_eq`)
        ├── CoreObserverReads.lean  # 47-lane read enables, `age = 0`/`age = 1` read rows & `GhostFetchedInv`
        ├── CoreObserver.lean       # Write rows, issue-class strobes, and 5-class issue-payload authentication
        ├── CoreStepBridge.lean     # End-to-end bridge from `CoreRanges` + datapath + units to `CoreHwStepResult`
        ├── CoreRefinement.lean     # Unconditional reset establishment + single-cycle `core_service_step_refines`
        ├── PrimVerifySound.lean    # Pure-kernel soundness `checkVerilogPrimLib_sound` (all 25 primitives) + 8 pure-kernel negative rejection theorems
        ├── TopTheorems.lean        # Unconditional top theorems under `runBoardHistory` & `runBoardHistoryGowin` (incl. `gowinSimInitialState`)
        ├── VerilogTransfer.lean    # Source-derived (`vlib.toPrimSemantics`) & parametric end-to-end transfer across `stories260k_boundary` and `stories260k_service`
        ├── SvexVerifyBase.lean     # Pure-kernel DAG acyclicity, `SvexStateRel`, Edge-0 cold-start soundness (`checkEdge0Case_sound`), & `reduceVarsTT_sound`
        ├── SvexVerifyTables.lean   # Pure-kernel `SpaceTable` / `StepTables` soundness (`buildStepTables_ok`) & `simplifyExprSet_sound`
        ├── SvexVerifySym.lean      # Pure-kernel 18-operator symbolic SVEX DAG soundness (`evalSymCallNet_sound`, `evalDagSymNet_sound`)
        ├── SvexVerifySound.lean    # Pure-kernel `checkSvexMachineNet_sound` & `checkSvexMachine_sound` + 4 pure-kernel negative rejection theorems
        ├── SvexObserverTransfer.lean # Pure-kernel 47-lane + 78-issue-pin observer contact transfer (`observeSvexBoardEdge_eq_observeBoardEdge`)
        ├── SvexStepFacts.lean      # Netlist observer & control-contact step facts for `CoreServiceRel` & `AssertedReset`
        ├── SvexTransfer.lean       # End-to-end Option A theorems (`stories260k_svex_board_run_eq_lean`, `stories260k_inference_only_from_checked_svex_{reset,machine}`)
        └── AxiomAudit.lean         # Complete `#print axioms` audit across all 97 top-level & component theorems
```

---

## Machine-checked theorems

Every file in the package (68 library and executable source modules) builds with **zero `sorry`**, **zero custom user `axiom`s**, and **zero warnings**.

### A. Option A ACL2 SVEX Circuit Simulation & Observer Transfer Theorems (`SvexVerifySound.lean`, `SvexObserverTransfer.lean`, & `SvexTransfer.lean`)

1. **Pure-Kernel 2-Pass Symbolic SVEX Machine Checker Soundness (`Stories260k/Proof/SvexVerifySound.lean`)**:
   - **`SvexVerifySound.checkSvexMachine_sound`** & **`checkSvexMachineNet_sound`** (**pure Lean kernel `[propext, Classical.choice, Quot.sound]`, zero `native_decide`, zero `bv_decide`**):
     If `SvexVerify.checkSvexMachine m = .ok ()`, then `SvexMachineValid m` holds over ACL2's exact `sv::4vec` two-half-clock stepper (`s14NativeCold`, `s14NativeHalfClock`, `s14NativeObservedRise` in `SvexSem.lean`):
     - **Startup relation (`hEdge0`)**: For **every** arbitrary cold power-up assignment `powerup : String → Int` and **every** initial `rx0 : Bool`, running Edge 0 under asserted reset `(false, rx0)` from `s14NativeCold m powerup` emits the exact reset record `({ uartTx := some true, events := [.reset] }, ObserverGhost.empty)` under `observeSvexBoardEdge` and establishes `SvexStateRel (machineConstSeqKeys m) rL.1 rS.1` with `rL = evalObservedRise serviceNetlist serviceRoms (coldLeanState (intBit (powerup svexBOperandKey) 1)) (serviceInputs false rx0)`.
     - **Step preservation (`hStep`)**: For **every** state pair `(leanSt, svexEnv)` satisfying `SvexStateRel` and **every** next input `(currRst, rx)` (normal operation, reset re-assertion, and `CLEAR` during `STEP`), `s14NativeObservedRise m svexEnv currRst rx` and Lean's `evalObservedRise` preserve `SvexStateRel` across all 1,787 DFFs, 22 `RAM16SDP4`s, 169 `pROM`s, 87 `SDPB`s, 1 `SDPX9B`, 3 DSPs, and static `constSeqKeys`, and satisfy `evalProbeBit preW pb ≤ (svexPre cname).bit 0` across all 3,379 `PRE` contacts and `evalProbeBit postW pb ≤ (svexPost cname).bit 0` across all 1,808 `POST` contacts (leaving all 1,611 non-state combinational delayed `seq` keys completely unconstrained).
   - **Pure-kernel fail-closed rejection theorems (`[propext, Classical.choice, Quot.sound]`)**: `svexVerify_rejects_{cyclic_dag, duplicate_seq_key, external_pin_in_seq, out_of_bounds_seq_nid}` + **8 live fail-closed mutations below SHA-256** on `s14-native-machine.dag` in `verify-inputs` (`POST "uart_tx"`, `PRE "chip/service/busy_Z"`, `pROM[0] ram_MEM` 1-bit flip, `DFF[0]` `seq`, `SDPB[0] ram_MEM` `seq`, `RAM16[0] mem0` `seq`, DAG self-cycle, external pin `core_clk` in `m.seq`).

2. **Pure-Kernel String-Keyed Physical Observer Contact Transfer (`Stories260k/Proof/SvexObserverTransfer.lean`)**:
   - **`SvexObserverTransfer.observeSvexBoardEdge_eq_observeBoardEdge`** & **`observeSvexBoardEdge_reset_of_bounds`** (**pure Lean kernel `[propext, Classical.choice, Quot.sound]`, zero `native_decide`, zero `bv_decide`**):
     Whenever `checkSvexObserverCorrespondence = true` and `(preW, postW)` bounds `(svexPre, svexPost)` across the 3,379 `PRE` and 1,808 `POST` contacts on any well-observed edge, ACL2's string-keyed `observeSvexBoardEdge svexPre svexPost edge ghost` (`ordered-observer.lisp` + `payload-observer.lisp`) equals Lean's `observeBoardEdge preW postW edge ghost` across `uartTx`, all 19 control contacts, all 47 physical observer lanes, all 78 physical issue-payload pin groups, and all 4 multiply-polarity contacts.

3. **All-History SVEX Trace Equality & Release Theorems (`Stories260k/Proof/SvexTransfer.lean`)**:
   - **`SvexTransfer.stories260k_svex_board_run_eq_lean`**:
     For any `m` with `checkSvexMachine m = .ok ()`, every `powerup : String → Int`, every `rx0 : Bool`, and every finite `tail : List (Bool × Bool)`,
     `stories260kSvexBoardRunFromReset m powerup rx0 tail = runBoardHistory (coldLeanState (intBit (powerup svexBOperandKey) 1)) ((false, rx0) :: tail)`.
   - **`SvexTransfer.stories260k_inference_only_from_checked_svex_reset`** & **`SvexTransfer.stories260k_inference_only_from_checked_svex_machine`**:
     Prove the exact Lean 4 counterparts of `stories260k-inference-only` and `stories260k-inference-only-from-configured-powerup` directly over ACL2's SVEX service machine and `*fit14-powerup-netlist*` (`s14PuPadBeforeFirstRise fallFirst priorTx preRow = .one`, first and second rising edges sampling `rstN = false` for either `fallFirst : Bool`, and `tpV2Matches` against `publicRomFn` starting from `tpReset`, including fresh greedy token equality `ans = tpGreedy publicRomFn tape` at every commit).

### B. Source-Derived Behavioral Verilog & Direct Netlist Theorems (`TopTheorems.lean`, `PrimVerifySound.lean`, & `VerilogTransfer.lean`)

All top-level theorems bind directly to **`publicRomFn`** (`RomBinding.netlistRomFn_eq_publicRomFn`) and use the **pure hardware-probing observer** (`Observer.observeBoardEdge`):

1. **Source-Derived Behavioral Verilog Transfer Theorems (`Stories260k/Proof/PrimVerifySound.lean` & `Stories260k/Proof/VerilogTransfer.lean`)**:
   - **`PrimVerifySound.checkVerilogPrimLib_sound`** (pure kernel `[propext, Classical.choice, Quot.sound]`, zero `native_decide`):
     `PrimVerify.checkVerilogPrimLib vlib = .ok () → PrimLibSound vlib.toPrimSemantics` across all 25 Gowin GW5A primitives.
   - **`VerilogTransfer.stories260k_inference_only_from_checked_verilog_{lib, cold2state, gowin_initial}`**:
     Proves pre-clock idle external `uart_tx` pad (`.one`), first and second reset edges under either initial clock phase, and full `tpV2Matches` against `publicRomFn` under `vlib.toPrimSemantics` across both `stories260k_boundary` and 16,102-wire `stories260k_service`.

2. **Direct `runBoardHistoryGowin` & `runBoardHistory` Theorems (`Stories260k/Proof/TopTheorems.lean`)**:
   - `stories260k_inference_only{_gowin}`, `stories260k_inference_only_cold2state{_gowin}`
   - `stories260k_inference_only_from_configured_powerup{_gowin}`, `..._cold2state{_gowin}`
   - `stories260k_inference_only_from_configured_bitstream{_gowin}`, `stories260k_inference_only_from_gowin_sim_initial_gowin`, `stories260k_all_reset_history_matches`.

3. **Key Regression & Witness Theorems (`GowinSim.lean`, `GowinTransfer.lean`, `VerilogElab.lean`, `PrimVerifySound.lean`, `SvexVerifySound.lean`)**:
   - `prom_rotary_low_ad_x_gowin_exact` (pure kernel `decide +kernel`), `ram16_wre_x_gowin_holds`, `gowinSimInitialState_edge1_w10_product_25_is_x`.
   - `verilogElab_rejects_grounded_{ram16_clk, prom_clk, sdpb_clka, sdpb_clkb, dsp_clk}`, `verilogElab_rejects_narrow_lut2_defparam`.
   - `primVerify_rejects_{bad_alu, bad_ram16, sdpb_rd32_zero, sdpb_wr32_missing_lane, obuf_second_driver, sdpb_missing_mc_sens, sdpb_narrow_bp_reg, lut2_narrow_init}` (all 8 pure kernel) + 10 live `prim_sim.v` mutations in `verify-inputs`.

> **Note on Cold-Start Internal Differences & `dff 279`:**
> - **Unused/disabled cold internal signals (`core.w10_product[25]`):** Under Gowin `prim_sim.v` with `GSR.GSRO = 1'b1`, `MULT27X36` and `MULTALU27X18` have no `initial` block on `ina_reg_sync`/`inb_reg_sync`, so `core.w10_product[25]` (wire 773) is `X` after edge 1, whereas `configuredState` initializes DSP input registers to `0`. Both satisfy `Cold2State serviceNetlist`, and this cold DSP difference is completely irrelevant to UART TX and all 47 observer lanes + issue payloads.
> - **Single `dff 279` 2-state cold bit:** In `stories260k.vg`, `dff 279` (`chip/service/core/\b_operand_bit[1].fetch_reg`, SVEX key `(:VAR ("core" . "b_operand") . 1)` bit 1) is a `DFFRE` whose `CLEAR` is tied to `GND` and whose `CE` is deasserted on reset, while `core.b_operand[1]` sits in the shared mux cone of `arg0`/`arg1`. Under ACL2's `s14NativeCold m powerup`, `(powerup svexBOperandKey)` is an integer (`sv::2vec`), so bit 1 is automatically binary (`intBit (powerup svexBOperandKey) 1`), relating `s14NativeCold m powerup` unconditionally to `coldLeanState (intBit (powerup svexBOperandKey) 1)` for every `powerup : String → Int` without any extra hypothesis.

---

## Correspondence to the published ACL2 specification

| Published ACL2 Definition (`evidence/stories260k-fit14/sources/`) | Lean 4 Counterpart (`Stories260k/`) | Correspondence & Notes |
|---|---|---|
| `program.lisp`: `tp-plan`, `tp-decode`, `tp-transaction`, `tp-value`, `tp-run-plan`, `tp-greedy` | `Spec/Program.lean`: `tpPlan`, `tpDecode`, `tpTransaction`, `tpValue`, `tpRunPlan`, `tpGreedy` | 1-to-1 structural transcription of all 5 layers, 104 microcode PCs, RNE division (`tpRound` ↔ Common Lisp `round`), and integer square root (`tpIsqrt` ↔ `tp-root-iter`). |
| `rom-inputs.lisp`: `*s14-trained-rom*` (`stories260k-fixed-rom`) | `Spec/PublicRom.lean`: `publicRomFn` | Machine-checked bit-for-bit across all 265,153 words / 14 tensors by `verify-inputs` (`verifyPublicRomBytes`) directly from raw `rom-inputs.lisp` (SHA-256 verified). |
| `service.lisp`: `tp-rx`, `tp-tx-pin`, `tp-tx-advance`, `tp-packet`, `tp-kind`, `tp-dispatch`, `tp-engine`, `tp-cycle`, `tp-reset` | `Spec/Service.lean`: `tpRx`, `tpTxPin`, `tpTxAdvance`, `tpPacket`, `tpKind`, `tpDispatch`, `tpEngine`, `tpCycle`, `tpReset` | 1-to-1 transcription of the 234-clock UART RX/TX state machines, CRC-8 polynomial `0x07`, 5-byte `0xA5`/`0x5A` framing, `APPEND`/`STEP`/`CLEAR` dispatch, and 8-/128-clock engine schedule. |
| `service-v2.lisp`: `tp-v2-read-batch-p`, `tp-v2-match-reads`, `tp-v2-effects-okp`, `tp-v2-matches` | `Spec/ServiceV2.lean`: `tpV2ReadBatch`, `tpV2MatchReads`, `tpV2EffectsOk`, `tpV2Matches` | 1-to-1 transcription (including all 11 unit assertions from `service-v2.lisp` lines 53–67 kernel-verified in `tpV2_service_v2_assertions`). |
| `native-machine.lisp` + `native-machine-inputs.lisp`: `*s14-native-service-machine*`, `s14-native-cold`, `s14-native-half-clock`, `s14-native-observed-rise` | `SvexSem.lean` + `SvexVerify.lean`: `FourVec`, `evalSvexOp` (18 `sv::4vec-*` ops), `s14NativeCold`, `s14NativeHalfClock`, `s14NativeObservedRise`, `checkSvexMachine` | All 18 `sv::4vec-*` operators and 2-half-clock stepper semantics transcribed 1-to-1 and differentially validated across 113,040 values against ACL2 8.7 `sv::svex-alist-eval`; all 3,379 `PRE` and 1,808 `POST` contact keys verified in pure Lean against `native-machine-inputs.lisp`. |
| `native-history.lisp` + `observer-lanes.lisp` + `ordered-observer.lisp` + `payload-observer.lisp` | `SvexSem.lean` (`observeSvexBoardEdge`, `s14PhysicalHistory`) & `Observer.lean` (`observeBoardEdge`) | Exact string-keyed `SvexEnv` observer (`observeSvexBoardEdge`) proved equal on every reachable edge in the pure Lean kernel (`observeSvexBoardEdge_eq_observeBoardEdge`) to `observeBoardEdge`; all contact tables verified in pure Lean against `event-inputs.lisp`, `issue-contacts.lisp`, and `polarity-inputs.lisp`. |
| `powerup-boundary.lisp` + `fit14-inference-only.lisp` + `fit14-inference-from-powerup.lisp` | `SvexSem.lean` + `Proof/SvexTransfer.lean` + `Proof/TopTheorems.lean` + `Proof/VerilogTransfer.lean` | Exact `*fit14-powerup-netlist*` (`s14PuTick`, `s14PuBeforeFirstRise`, `s14PuRawPins`, `s14PuPadBeforeFirstRise`, `stories260kRunFromConfiguredPowerup`), pre-clock idle TX pad, either initial clock phase, first & second reset edges, V2 event matching, and fresh `tpGreedy publicRomFn` on every commit. |

**Explicit Transcription Assumptions:**
1. The 17 pinned public inputs in `evidence/stories260k-fit14/{netlist,sources}/` have their exact SHA-256 digests pinned and checked by `verify-inputs`. While `stories260k.vg`, `rom-inputs.lisp`, `event-inputs.lisp`, `issue-contacts.lisp`, `polarity-inputs.lisp`, `native-machine-inputs.lisp`, `prim_sim.v`, and `s14-native-machine.dag` are machine-parsed and checked bit-for-bit by `verify-inputs`, the executable specification definitions in `program.lisp`, `service.lisp`, `service-v2.lisp`, `native-machine.lisp`, `ordered-observer.lisp`, `payload-observer.lisp`, and `powerup-boundary.lisp` are transcribed into `Spec/{Program,Service,ServiceV2}.lean`, `Observer.lean`, and `SvexSem.lean` and reviewed by inspection (with 113,040 state and contact values compared by the differential evaluator replay).
2. `Spec/Program.lean` models `tpGreedy` as returning `Nat` (`.toNat` of `:winner`), which is exact because `:winner` is always in `0..511`; `EdgeRecord.uartTx : Option Bool` rejects `X`/`Z` (`none ≠ some b`), matching ACL2's integer/4vec equality check.

---

## Summary of the `#print axioms` audit (`Stories260k.Proof.AxiomAudit`)

Captured directly from `./docker-lean.sh lake build Stories260k.Proof.AxiomAudit` (Lean 4.36.0 — **97 audited theorems, 0 `sorryAx`, 0 custom user `axiom`s, 0 warnings**):

| Theorem | Standard Axioms | `native_decide` Axioms | `bv_decide` Axioms | `sorryAx` / Custom |
|---|---|---|---|---|
| **`SvexVerifySound.{checkSvexMachineNet_sound, checkSvexMachine_sound}`** | **`[propext, Classical.choice, Quot.sound]`** | **0** | **0** | **0** |
| **`SvexVerifySound.svexVerify_rejects_{cyclic_dag, duplicate_seq_key, external_pin_in_seq, out_of_bounds_seq_nid}`** | **`[propext, Classical.choice, Quot.sound]`** | **0** | **0** | **0** |
| **`SvexObserverTransfer.{observeSvexBoardEdge_reset_of_bounds, observeSvexBoardEdge_eq_observeBoardEdge}`** | **`[propext, Classical.choice, Quot.sound]`** | **0** | **0** | **0** |
| `NonblockingRegression.nba_same_edge_preserves_pre_edge_values` | `[propext, Quot.sound]` | 0 | 0 | **0** |
| `PowerupBoundary.*` (5 boundary/phase/TX theorems) | `[propext, Quot.sound]` | 0 | 0 | **0** |
| `PowerupBoundary.s14_pu_board_pad_wiring_verified` | `[propext, Classical.choice, Quot.sound]` | 0 | 0 | **0** |
| `Monotonicity.evalObservedRise_mono` | `[propext, Classical.choice, Quot.sound]` | 0 | 0 | **0** |
| `GowinSim.evalObservedRise_simulates_gowin` | `[propext, Classical.choice, Quot.sound]` | 0 | 0 | **0** |
| `GowinTransfer.prom_rotary_low_ad_x_gowin_exact` | `[propext, Quot.sound]` | 0 | 0 | **0** |
| `VerilogSem.{gowinPrimSemantics_sound, evalObservedRise_simulates_verilog}` | `[propext, Classical.choice, Quot.sound]` | 0 | 0 | **0** |
| `PrimVerifySound.checkVerilogPrimLib_sound` & 8 `primVerify_rejects_*` theorems | `[propext, Classical.choice, Quot.sound]` | 0 | 0 | **0** |
| `VerilogTransfer.{boundaryNetlistStep_eq_verilog, rawPins_eq_verilog}` | `[propext, Classical.choice, Quot.sound]` | 0 | 0 | **0** |
| `TopTheorems.gowinSimInitialState_cold2State` | `[propext, Quot.sound]` | 0 | 0 | **0** |
| `Spec.CacheCorrect.{incremental_plan_matches_fresh, tpV2Matches_from_tpReset}` | `[propext, Classical.choice, Quot.sound]` | 0 | 0 | **0** |
| `RomBinding.{tpGreedy_rom_congr, tpV2Matches_rom_congr, tpGreedyFast_eq_tpGreedy}` | `[propext, Classical.choice, Quot.sound]` | 0 | 0 | **0** |
| `RomBinding.{serviceRoms_shape, serviceNetlist_prom_layout}` | `[propext]` | 0 | 0 | **0** |
| `SubmoduleEquiv.{pureDff_evalObservedRise_eq_bool, w10Mul_dsp_exact_signed_product}` | `[propext, Classical.choice, Quot.sound]` | 0 | 0 | **0** |
| `GowinSim.ram16_wre_x_gowin_holds`, `GowinTransfer.gowinSimInitialState_edge1_w10_product_25_is_x` | `[propext, Quot.sound]` | 1 each | 0 | **0** |
| `RomBinding.{netlistRomFn_eq_publicRomFn, tpV2Matches_netlist_to_public}` | `[propext, Classical.choice, Quot.sound]` | 14 | 0 | **0** |
| `RomBinding.tpGreedy_publicRomFn_golden_tokens` | `[propext, Classical.choice, Quot.sound]` | 1 | 0 | **0** |
| `VerilogElab.{sha256_nist_*, verilogElab_rejects_*}` (11 theorems) | Standard | 1 each | 0 | **0** |
| `CoreObserverCommon.{hwDecodePc_eq_pcInstr, hwFittedDestinationMask_eq, hwRecoverPhysicalDestination_eq}` | `[propext, Classical.choice, Quot.sound]` | 1 / 15 / 35 | 0 / 2 / 6 | **0** |
| `AssertedReset.*` & `TopTheorems.s14_pu_full_board_tx_pad_idle_before_first_rise{,_gowin}` & `VerilogTransfer.s14_pu_full_board_tx_pad_idle_before_first_rise_verilog` | `[propext, Classical.choice, Quot.sound]` | 2–4 | 0 | **0** |
| `SubmoduleEquiv.{uartRxNetlist_equiv_rtl, uartTxNetlist_busy_or_reset_equiv}` | `[propext, Classical.choice, Quot.sound]` | 0 | 1 each | **0** |
| `CoreRefinement.core_service_step_refines` | `[propext, Classical.choice, Quot.sound]` | 418 | 88 | **0** |
| `GowinTransfer.core_service_step_refines_gowin` / `VerilogTransfer.core_service_step_refines_verilog` | `[propext, Classical.choice, Quot.sound]` | 423 / 424 | 88 | **0** |
| `SvexTransfer.{svex_step_observer_eq_lean, stories260k_svex_board_run_eq_lean}` | `[propext, Classical.choice, Quot.sound]` | 423 / 424 | 88 | **0** |
| `SvexTransfer.stories260k_inference_only_from_checked_svex_{reset, machine}` | `[propext, Classical.choice, Quot.sound]` | 438 | 88 | **0** |
| `TopTheorems.stories260k_inference_only*` (conservative & `_gowin`) | `[propext, Classical.choice, Quot.sound]` | 432–438 | 88 | **0** |
| `VerilogTransfer.stories260k_inference_only*` (`_verilog`, `_from_checked_verilog_{lib, cold2state, gowin_initial}`, `_from_gowin_prim_sim_initial`) | `[propext, Classical.choice, Quot.sound]` | 438–439 | 88 | **0** |

**`sorryAx`: 0. Custom user `axiom`s: 0. Compiler warnings: 0.**

---
