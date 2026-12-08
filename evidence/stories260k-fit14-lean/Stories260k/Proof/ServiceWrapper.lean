/-
  Gate-level equivalence and refinement of `chip/service/rx`, `chip/service/tx`,
  `chip/service` wrapper, and `chip/service/tape_ram` (`SDPX9B`) DIRECTLY inside
  the full flattened 16,102-wire `stories260k_service` netlist (`serviceNetlist`).

  Uses `ConeEngine` (`unroll_cone_2state`, `step_dff_2state`, `bv_decide`) — zero `sorry`,
  zero `simp` over netlist cells, zero custom axioms.
-/

import Std.Tactic.BVDecide
import Stories260k.Proof.ConeEngine
import Stories260k.Proof.ServiceCones
import Stories260k.Spec.Service

namespace Stories260k.Proof.ServiceWrapper

open Stories260k
open Stories260k.Primitives
open Stories260k.Netlist
open Stories260k.Spec
open Stories260k.Generated.Service
open Stories260k.Proof.ConeEngine
open Stories260k.Proof.ServiceCones

/-! ## Part 1: `chip/service/rx` (32 DFFs, 40 Comb Cells) Inside Full `serviceNetlist` -/

structure RxRegs where
  state     : BitVec 2
  counter   : BitVec 8
  bitIdx    : BitVec 3
  shift     : BitVec 8
  byteOut   : BitVec 8
  byteValid : Bool
  sync      : Bool
  rxMeta    : Bool
  deriving DecidableEq, Repr

/-- Exact RTL next-state transition of `fixed_uart_rx` when `service_rst_n = 1`. -/
def rxStep (rxPin : Bool) (r : RxRegs) : RxRegs :=
  let base := { r with rxMeta := rxPin, sync := r.rxMeta, byteValid := false }
  if r.state == 0#2 then
    if !r.sync then { base with counter := 116#8, state := 1#2 }
    else base
  else if r.state == 1#2 then
    if r.counter != 0#8 then { base with counter := r.counter - 1#8 }
    else if !r.sync then { base with counter := 233#8, bitIdx := 0#3, state := 2#2 }
    else { base with state := 0#2 }
  else if r.state == 2#2 then
    if r.counter != 0#8 then { base with counter := r.counter - 1#8 }
    else
      let mask : BitVec 8 := (1#8) <<< r.bitIdx.zeroExtend 8
      let nextShift : BitVec 8 := if r.sync then r.shift ||| mask else r.shift &&& (~~~mask)
      if r.bitIdx == 7#3 then
        { base with shift := nextShift, counter := 233#8, state := 3#2 }
      else
        { base with shift := nextShift, counter := 233#8, bitIdx := r.bitIdx + 1#3 }
  else
    if r.counter != 0#8 then { base with counter := r.counter - 1#8 }
    else if r.sync then
      { base with byteOut := r.shift, byteValid := true, state := 0#2 }
    else
      { base with state := 0#2 }

/-- Hardware state predicate relating the 32 `chip/service/rx/*` DFFs in `serviceNetlist` to `RxRegs`. -/
def RxHwState (st : CircuitState) (r : RxRegs) : Prop :=
  st.dffs.getD rx_meta_dff .x = Bit4.ofBool r.rxMeta ∧
  st.dffs.getD rx_sync_dff .x = Bit4.ofBool r.sync ∧
  st.dffs.getD rx_valid_dff .x = Bit4.ofBool r.byteValid ∧
  dffBitsEq st rx_state_dffs r.state ∧
  dffBitsEq st rx_bit_dffs r.bitIdx ∧
  dffBitsEq st rx_cnt_dffs r.counter ∧
  dffBitsEq st rx_shift_dffs r.shift ∧
  dffBitsEq st rx_byte_dffs r.byteOut

private theorem rx_ite_state (c : Bool) (a b : RxRegs) : (if c = true then a else b).state = if c = true then a.state else b.state := by cases c <;> rfl
private theorem rx_ite_counter (c : Bool) (a b : RxRegs) : (if c = true then a else b).counter = if c = true then a.counter else b.counter := by cases c <;> rfl
private theorem rx_ite_bitIdx (c : Bool) (a b : RxRegs) : (if c = true then a else b).bitIdx = if c = true then a.bitIdx else b.bitIdx := by cases c <;> rfl
private theorem rx_ite_shift (c : Bool) (a b : RxRegs) : (if c = true then a else b).shift = if c = true then a.shift else b.shift := by cases c <;> rfl
private theorem rx_ite_byteOut (c : Bool) (a b : RxRegs) : (if c = true then a else b).byteOut = if c = true then a.byteOut else b.byteOut := by cases c <;> rfl
private theorem rx_ite_byteValid (c : Bool) (a b : RxRegs) : (if c = true then a else b).byteValid = if c = true then a.byteValid else b.byteValid := by cases c <;> rfl
private theorem rx_ite_sync (c : Bool) (a b : RxRegs) : (if c = true then a else b).sync = if c = true then a.sync else b.sync := by cases c <;> rfl
private theorem rx_ite_rxMeta (c : Bool) (a b : RxRegs) : (if c = true then a else b).rxMeta = if c = true then a.rxMeta else b.rxMeta := by cases c <;> rfl

/-- Helper: prove `dffBitsEq st #[i0, ..., i_{n-1}] bv` from individual bit equalities. -/
private theorem dffBitsEq_of_bits2 (st : CircuitState) {i0 i1 : Nat} {bv : BitVec 2}
    (h0 : st.dffs.getD i0 .x = Bit4.ofBool (bv.getLsbD 0))
    (h1 : st.dffs.getD i1 .x = Bit4.ofBool (bv.getLsbD 1)) :
    dffBitsEq st #[i0, i1] bv := by
  intro k hk; match k with | 0 => exact h0 | 1 => exact h1 | k + 2 => omega

private theorem dffBitsEq_of_bits3 (st : CircuitState) {i0 i1 i2 : Nat} {bv : BitVec 3}
    (h0 : st.dffs.getD i0 .x = Bit4.ofBool (bv.getLsbD 0))
    (h1 : st.dffs.getD i1 .x = Bit4.ofBool (bv.getLsbD 1))
    (h2 : st.dffs.getD i2 .x = Bit4.ofBool (bv.getLsbD 2)) :
    dffBitsEq st #[i0, i1, i2] bv := by
  intro k hk; match k with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | k + 3 => omega

private theorem dffBitsEq_of_bits8 (st : CircuitState) {i0 i1 i2 i3 i4 i5 i6 i7 : Nat} {bv : BitVec 8}
    (h0 : st.dffs.getD i0 .x = Bit4.ofBool (bv.getLsbD 0))
    (h1 : st.dffs.getD i1 .x = Bit4.ofBool (bv.getLsbD 1))
    (h2 : st.dffs.getD i2 .x = Bit4.ofBool (bv.getLsbD 2))
    (h3 : st.dffs.getD i3 .x = Bit4.ofBool (bv.getLsbD 3))
    (h4 : st.dffs.getD i4 .x = Bit4.ofBool (bv.getLsbD 4))
    (h5 : st.dffs.getD i5 .x = Bit4.ofBool (bv.getLsbD 5))
    (h6 : st.dffs.getD i6 .x = Bit4.ofBool (bv.getLsbD 6))
    (h7 : st.dffs.getD i7 .x = Bit4.ofBool (bv.getLsbD 7)) :
    dffBitsEq st #[i0, i1, i2, i3, i4, i5, i6, i7] bv := by
  intro k hk
  match k with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | k + 8 => omega

/-- **Full-Netlist RX Step Equivalence (ALL `2^33` states × `rxPin`, directly on 16,102-wire `serviceNetlist`)**:
    For EVERY well-shaped 4-state `CircuitState` `st` whose 32 `chip/service/rx` DFFs match `r`,
    EVERY arbitrary state in the rest of the 16,102-wire chip, and BOTH `rxPin : Bool`:
    after one post-reset rising edge (`service_rst_n = true`), all 32 `chip/service/rx` DFFs
    match `rxStep rxPin r`! -/
theorem service_rx_step_equiv (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rxPin : Bool) (r : RxRegs) (hrx : RxHwState st r) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))
    let st1 := stepSeqEdge serviceNetlist serviceRoms st preW false
    RxHwState st1 (rxStep rxPin r) := by
  rcases r with ⟨state, counter, bitIdx, shift, byteOut, byteValid, sync, rxMeta⟩
  rcases hrx with ⟨hMeta, hSync, hValid, hState, hBit, hCnt, hShift, hByte⟩
  dsimp only at hMeta hSync hValid hState hBit hCnt hShift hByte ⊢
  have hSeed := service_seed_wires st hsh true rxPin
  have hCone := checkConeCells_sound serviceNetlist rxConeIndices rxConeCells
    serviceNetlist_ssa rxConeValid st (seedAll serviceNetlist st (svcInputs true rxPin)) (seedAll_size _ _ _)
  have hw_1 := hSeed.2.1
  have hw_2 := hSeed.2.2.1
  unpack_dff_bits
  bind_dff_wires rxDffs_valid st hsh true rxPin
  unroll_cone_2state hCone
  step_dff_2state rxDffs_valid serviceRoms st true rxPin
  -- Match all 32 next-state DFFs against `rxStep rxPin` via ONE single `bv_decide`!
  let r' := rxStep rxPin { state, counter, bitIdx, shift, byteOut, byteValid, sync, rxMeta }
  have hAll :
      nxt_100 = r'.rxMeta ∧ nxt_99 = r'.sync ∧ nxt_98 = r'.byteValid ∧
      nxt_76 = r'.state.getLsbD 0 ∧ nxt_107 = r'.state.getLsbD 1 ∧
      nxt_106 = r'.bitIdx.getLsbD 0 ∧ nxt_105 = r'.bitIdx.getLsbD 1 ∧ nxt_104 = r'.bitIdx.getLsbD 2 ∧
      nxt_81 = r'.counter.getLsbD 0 ∧ nxt_103 = r'.counter.getLsbD 1 ∧ nxt_80 = r'.counter.getLsbD 2 ∧
      nxt_79 = r'.counter.getLsbD 3 ∧ nxt_78 = r'.counter.getLsbD 4 ∧ nxt_102 = r'.counter.getLsbD 5 ∧
      nxt_101 = r'.counter.getLsbD 6 ∧ nxt_77 = r'.counter.getLsbD 7 ∧
      nxt_89 = r'.shift.getLsbD 0 ∧ nxt_88 = r'.shift.getLsbD 1 ∧ nxt_87 = r'.shift.getLsbD 2 ∧
      nxt_86 = r'.shift.getLsbD 3 ∧ nxt_85 = r'.shift.getLsbD 4 ∧ nxt_84 = r'.shift.getLsbD 5 ∧
      nxt_83 = r'.shift.getLsbD 6 ∧ nxt_82 = r'.shift.getLsbD 7 ∧
      nxt_97 = r'.byteOut.getLsbD 0 ∧ nxt_96 = r'.byteOut.getLsbD 1 ∧ nxt_95 = r'.byteOut.getLsbD 2 ∧
      nxt_94 = r'.byteOut.getLsbD 3 ∧ nxt_93 = r'.byteOut.getLsbD 4 ∧ nxt_92 = r'.byteOut.getLsbD 5 ∧
      nxt_91 = r'.byteOut.getLsbD 6 ∧ nxt_90 = r'.byteOut.getLsbD 7 := by
    clear_netlist_hyps
    simp only [r', rxStep, rx_ite_rxMeta, rx_ite_sync, rx_ite_byteValid, rx_ite_state,
               rx_ite_bitIdx, rx_ite_counter, rx_ite_shift, rx_ite_byteOut]
    bv_decide
  rcases hAll with ⟨h100, h99, h98, h76, h107, h106, h105, h104,
    h81, h103, h80, h79, h78, h102, h101, h77,
    h89, h88, h87, h86, h85, h84, h83, h82,
    h97, h96, h95, h94, h93, h92, h91, h90⟩
  exact ⟨hnxt_100.trans (congrArg Bit4.ofBool h100),
         hnxt_99.trans (congrArg Bit4.ofBool h99),
         hnxt_98.trans (congrArg Bit4.ofBool h98),
         dffBitsEq_of_bits2 _ (hnxt_76.trans (congrArg Bit4.ofBool h76)) (hnxt_107.trans (congrArg Bit4.ofBool h107)),
         dffBitsEq_of_bits3 _ (hnxt_106.trans (congrArg Bit4.ofBool h106)) (hnxt_105.trans (congrArg Bit4.ofBool h105))
           (hnxt_104.trans (congrArg Bit4.ofBool h104)),
         dffBitsEq_of_bits8 _ (hnxt_81.trans (congrArg Bit4.ofBool h81)) (hnxt_103.trans (congrArg Bit4.ofBool h103))
           (hnxt_80.trans (congrArg Bit4.ofBool h80)) (hnxt_79.trans (congrArg Bit4.ofBool h79))
           (hnxt_78.trans (congrArg Bit4.ofBool h78)) (hnxt_102.trans (congrArg Bit4.ofBool h102))
           (hnxt_101.trans (congrArg Bit4.ofBool h101)) (hnxt_77.trans (congrArg Bit4.ofBool h77)),
         dffBitsEq_of_bits8 _ (hnxt_89.trans (congrArg Bit4.ofBool h89)) (hnxt_88.trans (congrArg Bit4.ofBool h88))
           (hnxt_87.trans (congrArg Bit4.ofBool h87)) (hnxt_86.trans (congrArg Bit4.ofBool h86))
           (hnxt_85.trans (congrArg Bit4.ofBool h85)) (hnxt_84.trans (congrArg Bit4.ofBool h84))
           (hnxt_83.trans (congrArg Bit4.ofBool h83)) (hnxt_82.trans (congrArg Bit4.ofBool h82)),
         dffBitsEq_of_bits8 _ (hnxt_97.trans (congrArg Bit4.ofBool h97)) (hnxt_96.trans (congrArg Bit4.ofBool h96))
           (hnxt_95.trans (congrArg Bit4.ofBool h95)) (hnxt_94.trans (congrArg Bit4.ofBool h94))
           (hnxt_93.trans (congrArg Bit4.ofBool h93)) (hnxt_92.trans (congrArg Bit4.ofBool h92))
           (hnxt_91.trans (congrArg Bit4.ofBool h91)) (hnxt_90.trans (congrArg Bit4.ofBool h90))⟩

/-! ## Part 2: `chip/service` Wrapper + `chip/service/tx` (98 DFFs, 180 Comb Cells) -/

private theorem dffBitsEq_of_bits4 (st : CircuitState) {i0 i1 i2 i3 : Nat} {bv : BitVec 4}
    (h0 : st.dffs.getD i0 .x = Bit4.ofBool (bv.getLsbD 0))
    (h1 : st.dffs.getD i1 .x = Bit4.ofBool (bv.getLsbD 1))
    (h2 : st.dffs.getD i2 .x = Bit4.ofBool (bv.getLsbD 2))
    (h3 : st.dffs.getD i3 .x = Bit4.ofBool (bv.getLsbD 3)) :
    dffBitsEq st #[i0, i1, i2, i3] bv := by
  intro k hk; match k with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | k + 4 => omega

private theorem dffBitsEq_of_bits5 (st : CircuitState) {i0 i1 i2 i3 i4 : Nat} {bv : BitVec 5}
    (h0 : st.dffs.getD i0 .x = Bit4.ofBool (bv.getLsbD 0))
    (h1 : st.dffs.getD i1 .x = Bit4.ofBool (bv.getLsbD 1))
    (h2 : st.dffs.getD i2 .x = Bit4.ofBool (bv.getLsbD 2))
    (h3 : st.dffs.getD i3 .x = Bit4.ofBool (bv.getLsbD 3))
    (h4 : st.dffs.getD i4 .x = Bit4.ofBool (bv.getLsbD 4)) :
    dffBitsEq st #[i0, i1, i2, i3, i4] bv := by
  intro k hk; match k with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4 | k + 5 => omega

private theorem dffBitsEq_of_bits7 (st : CircuitState) {i0 i1 i2 i3 i4 i5 i6 : Nat} {bv : BitVec 7}
    (h0 : st.dffs.getD i0 .x = Bit4.ofBool (bv.getLsbD 0))
    (h1 : st.dffs.getD i1 .x = Bit4.ofBool (bv.getLsbD 1))
    (h2 : st.dffs.getD i2 .x = Bit4.ofBool (bv.getLsbD 2))
    (h3 : st.dffs.getD i3 .x = Bit4.ofBool (bv.getLsbD 3))
    (h4 : st.dffs.getD i4 .x = Bit4.ofBool (bv.getLsbD 4))
    (h5 : st.dffs.getD i5 .x = Bit4.ofBool (bv.getLsbD 5))
    (h6 : st.dffs.getD i6 .x = Bit4.ofBool (bv.getLsbD 6)) :
    dffBitsEq st #[i0, i1, i2, i3, i4, i5, i6] bv := by
  intro k hk
  match k with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | k + 7 => omega

private theorem dffBitsEq_of_bits9 (st : CircuitState) {i0 i1 i2 i3 i4 i5 i6 i7 i8 : Nat} {bv : BitVec 9}
    (h0 : st.dffs.getD i0 .x = Bit4.ofBool (bv.getLsbD 0))
    (h1 : st.dffs.getD i1 .x = Bit4.ofBool (bv.getLsbD 1))
    (h2 : st.dffs.getD i2 .x = Bit4.ofBool (bv.getLsbD 2))
    (h3 : st.dffs.getD i3 .x = Bit4.ofBool (bv.getLsbD 3))
    (h4 : st.dffs.getD i4 .x = Bit4.ofBool (bv.getLsbD 4))
    (h5 : st.dffs.getD i5 .x = Bit4.ofBool (bv.getLsbD 5))
    (h6 : st.dffs.getD i6 .x = Bit4.ofBool (bv.getLsbD 6))
    (h7 : st.dffs.getD i7 .x = Bit4.ofBool (bv.getLsbD 7))
    (h8 : st.dffs.getD i8 .x = Bit4.ofBool (bv.getLsbD 8)) :
    dffBitsEq st #[i0, i1, i2, i3, i4, i5, i6, i7, i8] bv := by
  intro k hk
  match k with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8
  | k + 9 => omega

abbrev crc8StepBv (c : BitVec 8) : BitVec 8 :=
  let s := c <<< 1
  if c.getLsbD 7 then s ^^^ 0x07#8 else s

abbrev crc8ByteBv (crc b : BitVec 8) : BitVec 8 :=
  crc8StepBv (crc8StepBv (crc8StepBv (crc8StepBv (crc8StepBv (crc8StepBv (crc8StepBv (crc8StepBv (crc ^^^ b))))))))

/-- Reconstruct full 8-bit `response_kind` from its 5 Gowin-synthesized bits `[0, 1, 3, 6, 7]`
    (bit 2 is always equal to bit 3, and bits 4..5 are always 0 across all valid response kinds). -/
abbrev rkindExpand (rk : BitVec 5) : BitVec 8 :=
  BitVec.ofBool (rk.getLsbD 4) ++ BitVec.ofBool (rk.getLsbD 3) ++ 0#2 ++
  BitVec.ofBool (rk.getLsbD 2) ++ BitVec.ofBool (rk.getLsbD 2) ++
  BitVec.ofBool (rk.getLsbD 1) ++ BitVec.ofBool (rk.getLsbD 0)

abbrev rkindCompress (k : BitVec 8) : BitVec 5 :=
  BitVec.ofBool (k.getLsbD 7) ++ BitVec.ofBool (k.getLsbD 6) ++
  BitVec.ofBool (k.getLsbD 3) ++ BitVec.ofBool (k.getLsbD 1) ++ BitVec.ofBool (k.getLsbD 0)

/-- Register state of `chip/service` wrapper (76 DFFs) + `chip/service/tx` (22 DFFs). -/
structure SvcTxRegs where
  rxIndex  : BitVec 3
  txIndex  : BitVec 3
  sending  : Bool
  length   : BitVec 8
  cached   : BitVec 7
  opcode   : BitVec 8
  lowByte  : BitVec 8
  highByte : BitVec 8
  checksum : BitVec 8
  rkind    : BitVec 5   -- bits [0, 1, 3, 6, 7] of response_kind
  rlow     : BitVec 8
  rhigh    : Bool       -- bit 0 of response_high
  rcrc     : BitVec 8
  txBusy   : Bool
  txBit    : BitVec 4
  txCnt    : BitVec 8
  txShift  : BitVec 9
  deriving DecidableEq, Repr

/-- Combinational outputs of `stories260k_service` (when `service_rst_n = true`) given
    service/TX regs, RX outputs `(rxValid, rxByte)`, and core outputs `(coreBusy, coreDone, coreWinner)`. -/
structure SvcCombOut where
  uartTx    : Bool
  respond   : Bool
  permit    : Bool     -- !clear (wire 7)
  start     : Bool     -- wire 94
  appendOk  : Bool
  tapeWe    : Bool     -- wire 35 = appendOk || coreDone
  tapeWData : BitVec 9 -- wires [32,29,26,23,20,17,14,11,8]
  lastPos   : BitVec 7 -- 7'(length - 1)
  deriving DecidableEq, Repr

/-- Exact combinational outputs of `service.sv` when `service_rst_n = true`. -/
abbrev svcCombEval (s : SvcTxRegs) (rxValid : Bool) (rxByte : BitVec 8)
    (coreBusy coreDone : Bool) (coreWinner : BitVec 9) : SvcCombOut :=
  let byteIn := rxValid && !s.sending
  let packet := byteIn && (s.rxIndex == 4#3)
  let wellFormed := (s.checksum == rxByte) && ((s.highByte &&& 0xF0#8) == 0#8) && (s.opcode ≤ 2#8)
  let argZero := ((s.highByte &&& 0x0F#8) == 0#8) && (s.lowByte == 0#8)
  let argLt512 := (s.highByte &&& 0x0E#8) == 0#8
  let clear := packet && wellFormed && (s.opcode == 2#8) && argZero
  let appendOk := packet && !coreBusy && wellFormed && (s.opcode == 0#8) && argLt512 && (s.length < 128#8)
  let start := packet && !coreBusy && wellFormed && (s.opcode == 1#8) && argZero &&
               (s.length != 0#8) && (s.length ≤ 128#8)
  let respond := clear || coreDone || (packet && !coreBusy && !start)
  let arg9 : BitVec 9 := BitVec.ofBool (s.highByte.getLsbD 0) ++ s.lowByte
  { uartTx := (!s.txBusy) || s.txShift.getLsbD 0
    respond := respond
    permit := !clear
    start := start
    appendOk := appendOk
    tapeWe := appendOk || coreDone
    tapeWData := if coreDone then coreWinner else arg9
    lastPos := (s.length - 1#8).truncate 7 }

/-- Exact 1-cycle RTL next-state of all 98 `chip/service` + `chip/service/tx` DFFs when `service_rst_n = true`. -/
abbrev svcTxStep (s : SvcTxRegs) (rxValid : Bool) (rxByte : BitVec 8)
    (coreBusy coreDone : Bool) (coreWinner : BitVec 9) : SvcTxRegs :=
  let byteIn := rxValid && !s.sending
  let packet := byteIn && (s.rxIndex == 4#3)
  let wellFormed := (s.checksum == rxByte) && ((s.highByte &&& 0xF0#8) == 0#8) && (s.opcode ≤ 2#8)
  let argZero := ((s.highByte &&& 0x0F#8) == 0#8) && (s.lowByte == 0#8)
  let argLt512 := (s.highByte &&& 0x0E#8) == 0#8
  let clear := packet && wellFormed && (s.opcode == 2#8) && argZero
  let appendOk := packet && !coreBusy && wellFormed && (s.opcode == 0#8) && argLt512 && (s.length < 128#8)
  let start := packet && !coreBusy && wellFormed && (s.opcode == 1#8) && argZero &&
               (s.length != 0#8) && (s.length ≤ 128#8)
  let respond := clear || coreDone || (packet && !coreBusy && !start)
  let kindByte : BitVec 8 :=
    if clear then 0x82#8
    else if coreDone then 0x81#8
    else if !wellFormed then 0xCF#8
    else if appendOk then 0x80#8
    else 0xC0#8 ||| s.opcode
  let respTok : BitVec 9 := if coreDone then coreWinner else 0#9
  let length' : BitVec 8 :=
    if clear then 0#8
    else if coreDone || appendOk then s.length + 1#8
    else s.length
  let cached' : BitVec 7 :=
    if clear then 0#7
    else if coreDone then s.length.truncate 7
    else s.cached
  let rxIdxByte : BitVec 3 :=
    if !byteIn then s.rxIndex
    else if s.rxIndex == 0#3 then (if rxByte == 0xA5#8 then 1#3 else 0#3)
    else if s.rxIndex == 1#3 then 2#3
    else if s.rxIndex == 2#3 then 3#3
    else if s.rxIndex == 3#3 then 4#3
    else 0#3
  let rxIndex' : BitVec 3 := if respond then 0#3 else rxIdxByte
  let opcode' : BitVec 8 := if byteIn && (s.rxIndex == 1#3) then rxByte else s.opcode
  let lowByte' : BitVec 8 := if byteIn && (s.rxIndex == 2#3) then rxByte else s.lowByte
  let highByte' : BitVec 8 := if byteIn && (s.rxIndex == 3#3) then rxByte else s.highByte
  let checksum' : BitVec 8 :=
    if !byteIn then s.checksum
    else if s.rxIndex == 0#3 then (if rxByte == 0xA5#8 then crc8ByteBv 0#8 rxByte else s.checksum)
    else if s.rxIndex == 1#3 || s.rxIndex == 2#3 || s.rxIndex == 3#3 then crc8ByteBv s.checksum rxByte
    else s.checksum
  let txReady := !s.txBusy
  let sending' : Bool :=
    if respond then true
    else if s.sending && txReady && (s.txIndex == 5#3) then false
    else s.sending
  let txIndex' : BitVec 3 :=
    if respond then 1#3
    else if s.sending && txReady && (s.txIndex != 5#3) then s.txIndex + 1#3
    else s.txIndex
  let rkind' : BitVec 5 := if respond then rkindCompress kindByte else s.rkind
  let rlow' : BitVec 8 := if respond then respTok.truncate 8 else s.rlow
  let rhigh' : Bool := if respond then respTok.getLsbD 8 else s.rhigh
  let rcrc' : BitVec 8 :=
    if !respond && s.sending && (s.txIndex == 1#3) then
      crc8ByteBv (crc8ByteBv (crc8ByteBv (crc8ByteBv 0#8 0x5A#8) (rkindExpand s.rkind)) s.rlow)
        (0#7 ++ BitVec.ofBool s.rhigh)
    else s.rcrc
  let txByteSel : BitVec 8 :=
    if respond then 0x5A#8
    else if s.txIndex == 1#3 then rkindExpand s.rkind
    else if s.txIndex == 2#3 then s.rlow
    else if s.txIndex == 3#3 then (0#7 ++ BitVec.ofBool s.rhigh)
    else if s.txIndex == 4#3 then s.rcrc
    else 0#8
  let txValid := respond || (s.sending && (s.txIndex < 5#3))
  let txBusy' : Bool :=
    if !s.txBusy then txValid
    else if s.txCnt != 0#8 then true
    else s.txBit != 9#4
  let txCnt' : BitVec 8 :=
    if !s.txBusy then (if txValid then 233#8 else s.txCnt)
    else if s.txCnt != 0#8 then s.txCnt - 1#8
    else if s.txBit == 9#4 then s.txCnt
    else 233#8
  let txBit' : BitVec 4 :=
    if !s.txBusy then (if txValid then 0#4 else s.txBit)
    else if s.txCnt != 0#8 then s.txBit
    else if s.txBit == 9#4 then s.txBit
    else s.txBit + 1#4
  let txShift' : BitVec 9 :=
    if !s.txBusy then (if txValid then (txByteSel ++ 0#1) else s.txShift)
    else if s.txCnt != 0#8 then s.txShift
    else if s.txBit == 9#4 then s.txShift
    else (s.txShift >>> 1) ||| 0x100#9
  { rxIndex := rxIndex', txIndex := txIndex', sending := sending',
    length := length', cached := cached', opcode := opcode',
    lowByte := lowByte', highByte := highByte', checksum := checksum',
    rkind := rkind', rlow := rlow', rhigh := rhigh', rcrc := rcrc',
    txBusy := txBusy', txBit := txBit', txCnt := txCnt', txShift := txShift' }

/-- Hardware state predicate relating all 98 `chip/service` + `chip/service/tx` DFFs to `SvcTxRegs`. -/
def SvcTxHwState (st : CircuitState) (s : SvcTxRegs) : Prop :=
  dffBitsEq st svc_rxidx_dffs s.rxIndex ∧
  dffBitsEq st svc_txidx_dffs s.txIndex ∧
  st.dffs.getD svc_sending_dff .x = Bit4.ofBool s.sending ∧
  dffBitsEq st svc_length_dffs s.length ∧
  dffBitsEq st svc_cached_dffs s.cached ∧
  dffBitsEq st svc_opcode_dffs s.opcode ∧
  dffBitsEq st svc_low_dffs s.lowByte ∧
  dffBitsEq st svc_high_dffs s.highByte ∧
  dffBitsEq st svc_cksum_dffs s.checksum ∧
  dffBitsEq st svc_rkind_dffs s.rkind ∧
  dffBitsEq st svc_rlow_dffs s.rlow ∧
  st.dffs.getD svc_rhigh_dff .x = Bit4.ofBool s.rhigh ∧
  dffBitsEq st svc_rcrc_dffs s.rcrc ∧
  st.dffs.getD tx_busy_dff .x = Bit4.ofBool s.txBusy ∧
  dffBitsEq st tx_bit_dffs s.txBit ∧
  dffBitsEq st tx_cnt_dffs s.txCnt ∧
  dffBitsEq st tx_shift_dffs s.txShift

/-- **Full-Netlist Service Wrapper + TX Step Equivalence (ALL 98 DFFs + ALL boundary outputs,
    180 comb cells directly inside 16,102-wire `serviceNetlist`)**:
    Proves that on EVERY post-reset rising edge (`service_rst_n = true`), for EVERY binary state
    of the 98 service+TX DFFs, RX outputs `(rxValid, rxByte)`, and core interface `(coreBusy, coreDone, coreWinner)`:
    1. All 98 next-state service+TX DFFs match `svcTxStep` BIT-FOR-BIT,
    2. All pre-edge combinational boundary wires (`uart_tx_d`, `respond`, `permit`, `start`, `n1081_4`,
       `tape_we`, `tape_write_data[8:0]`, `last_pos[6:0]`) match `svcCombEval` BIT-FOR-BIT! -/
theorem service_svcTx_step_equiv (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rxPin : Bool) (s : SvcTxRegs) (hSvc : SvcTxHwState st s)
    (rxValid : Bool) (rxByte : BitVec 8)
    (hRxV : st.dffs.getD rx_valid_dff .x = Bit4.ofBool rxValid)
    (hRxB : dffBitsEq st rx_byte_dffs rxByte)
    (coreBusy coreDone : Bool) (coreWinner : BitVec 9)
    (hBusy : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 93 .x = Bit4.ofBool coreBusy)
    (hDone : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 6 .x = Bit4.ofBool coreDone)
    (hWin0 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 33 .x = Bit4.ofBool (coreWinner.getLsbD 0))
    (hWin1 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 30 .x = Bit4.ofBool (coreWinner.getLsbD 1))
    (hWin2 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 27 .x = Bit4.ofBool (coreWinner.getLsbD 2))
    (hWin3 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 24 .x = Bit4.ofBool (coreWinner.getLsbD 3))
    (hWin4 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 21 .x = Bit4.ofBool (coreWinner.getLsbD 4))
    (hWin5 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 18 .x = Bit4.ofBool (coreWinner.getLsbD 5))
    (hWin6 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 15 .x = Bit4.ofBool (coreWinner.getLsbD 6))
    (hWin7 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 12 .x = Bit4.ofBool (coreWinner.getLsbD 7))
    (hWin8 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 9 .x = Bit4.ofBool (coreWinner.getLsbD 8))
    (hNoClearDone : coreDone = true → (svcCombEval s rxValid rxByte coreBusy coreDone coreWinner).permit = true) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))
    let st1 := stepSeqEdge serviceNetlist serviceRoms st preW false
    let out := svcCombEval s rxValid rxByte coreBusy coreDone coreWinner
    SvcTxHwState st1 (svcTxStep s rxValid rxByte coreBusy coreDone coreWinner) ∧
    preW.getD 3 .x = Bit4.ofBool out.uartTx ∧
    preW.getD 4 .x = Bit4.ofBool out.respond ∧
    preW.getD 7 .x = Bit4.ofBool out.permit ∧
    preW.getD 56 .x = Bit4.ofBool (!out.permit) ∧
    preW.getD 94 .x = Bit4.ofBool out.start ∧
    preW.getD 35 .x = Bit4.ofBool out.tapeWe ∧
    preW.getD 181 .x = .one ∧
    preW.getD 182 .x = .zero ∧
    preW.getD 278 .x = .zero ∧
    preW.getD 32 .x = Bit4.ofBool (out.tapeWData.getLsbD 0) ∧
    preW.getD 29 .x = Bit4.ofBool (out.tapeWData.getLsbD 1) ∧
    preW.getD 26 .x = Bit4.ofBool (out.tapeWData.getLsbD 2) ∧
    preW.getD 23 .x = Bit4.ofBool (out.tapeWData.getLsbD 3) ∧
    preW.getD 20 .x = Bit4.ofBool (out.tapeWData.getLsbD 4) ∧
    preW.getD 17 .x = Bit4.ofBool (out.tapeWData.getLsbD 5) ∧
    preW.getD 14 .x = Bit4.ofBool (out.tapeWData.getLsbD 6) ∧
    preW.getD 11 .x = Bit4.ofBool (out.tapeWData.getLsbD 7) ∧
    preW.getD 8  .x = Bit4.ofBool (out.tapeWData.getLsbD 8) ∧
    preW.getD 225 .x = Bit4.ofBool (out.lastPos.getLsbD 0) ∧
    preW.getD 200 .x = Bit4.ofBool (out.lastPos.getLsbD 1) ∧
    preW.getD 202 .x = Bit4.ofBool (out.lastPos.getLsbD 2) ∧
    preW.getD 204 .x = Bit4.ofBool (out.lastPos.getLsbD 3) ∧
    preW.getD 206 .x = Bit4.ofBool (out.lastPos.getLsbD 4) ∧
    preW.getD 208 .x = Bit4.ofBool (out.lastPos.getLsbD 5) ∧
    preW.getD 210 .x = Bit4.ofBool (out.lastPos.getLsbD 6) := by
  rcases s with ⟨rxIndex, txIndex, sending, length, cached, opcode, lowByte, highByte, checksum,
                 rkind, rlow, rhigh, rcrc, txBusy, txBit, txCnt, txShift⟩
  rcases hSvc with ⟨hRxI, hTxI, hSend, hLen, hCach, hOp, hLow, hHigh, hChk,
                    hRkind, hRlow, hRhigh, hRcrc, hTxB, hTxBit, hTxCnt, hTxSh⟩
  dsimp only at *
  have hSeed := service_seed_wires st hsh true rxPin
  have hCone := checkConeCells_sound serviceNetlist svcTxConeIndices svcTxConeCells
    serviceNetlist_ssa svcTxConeValid st (seedAll serviceNetlist st (svcInputs true rxPin)) (seedAll_size _ _ _)
  have hw_1 := hSeed.2.1
  unpack_dff_bits
  bind_dff_wires svcTxDffs_valid st hsh true rxPin
  unroll_cone_2state hCone
  step_dff_2state svcTxDffs_valid serviceRoms st true rxPin
  let s0 : SvcTxRegs := ⟨rxIndex, txIndex, sending, length, cached, opcode, lowByte, highByte, checksum,
                         rkind, rlow, rhigh, rcrc, txBusy, txBit, txCnt, txShift⟩
  let s' := svcTxStep s0 rxValid rxByte coreBusy coreDone coreWinner
  let o := svcCombEval s0 rxValid rxByte coreBusy coreDone coreWinner
  -- Part A: Combinational boundary wires + service control DFFs (via ONE bv_decide)
  have hComb :
      v_3 = o.uartTx ∧ v_4 = o.respond ∧ v_7 = o.permit ∧ v_56 = !o.permit ∧
      v_94 = o.start ∧ v_35 = o.tapeWe ∧ v_278 = false ∧
      v_32 = o.tapeWData.getLsbD 0 ∧ v_29 = o.tapeWData.getLsbD 1 ∧ v_26 = o.tapeWData.getLsbD 2 ∧
      v_23 = o.tapeWData.getLsbD 3 ∧ v_20 = o.tapeWData.getLsbD 4 ∧ v_17 = o.tapeWData.getLsbD 5 ∧
      v_14 = o.tapeWData.getLsbD 6 ∧ v_11 = o.tapeWData.getLsbD 7 ∧ v_8  = o.tapeWData.getLsbD 8 ∧
      v_225 = o.lastPos.getLsbD 0 ∧ v_200 = o.lastPos.getLsbD 1 ∧ v_202 = o.lastPos.getLsbD 2 ∧
      v_204 = o.lastPos.getLsbD 3 ∧ v_206 = o.lastPos.getLsbD 4 ∧ v_208 = o.lastPos.getLsbD 5 ∧
      v_210 = o.lastPos.getLsbD 6 := by
    clear_netlist_hyps
    bv_decide
  -- Part B: Service wrapper DFFs (76 DFFs)
  have hSvcNext :
      nxt_1 = s'.rxIndex.getLsbD 0 ∧ nxt_0 = s'.rxIndex.getLsbD 1 ∧ nxt_73 = s'.rxIndex.getLsbD 2 ∧
      nxt_74 = s'.txIndex.getLsbD 0 ∧ nxt_3 = s'.txIndex.getLsbD 1 ∧ nxt_2 = s'.txIndex.getLsbD 2 ∧
      nxt_75 = s'.sending ∧
      nxt_11 = s'.length.getLsbD 0 ∧ nxt_10 = s'.length.getLsbD 1 ∧ nxt_9 = s'.length.getLsbD 2 ∧
      nxt_8 = s'.length.getLsbD 3 ∧ nxt_7 = s'.length.getLsbD 4 ∧ nxt_6 = s'.length.getLsbD 5 ∧
      nxt_5 = s'.length.getLsbD 6 ∧ nxt_4 = s'.length.getLsbD 7 ∧
      nxt_18 = s'.cached.getLsbD 0 ∧ nxt_17 = s'.cached.getLsbD 1 ∧ nxt_16 = s'.cached.getLsbD 2 ∧
      nxt_15 = s'.cached.getLsbD 3 ∧ nxt_14 = s'.cached.getLsbD 4 ∧ nxt_13 = s'.cached.getLsbD 5 ∧
      nxt_12 = s'.cached.getLsbD 6 ∧
      nxt_26 = s'.opcode.getLsbD 0 ∧ nxt_25 = s'.opcode.getLsbD 1 ∧ nxt_24 = s'.opcode.getLsbD 2 ∧
      nxt_23 = s'.opcode.getLsbD 3 ∧ nxt_22 = s'.opcode.getLsbD 4 ∧ nxt_21 = s'.opcode.getLsbD 5 ∧
      nxt_20 = s'.opcode.getLsbD 6 ∧ nxt_19 = s'.opcode.getLsbD 7 ∧
      nxt_34 = s'.lowByte.getLsbD 0 ∧ nxt_33 = s'.lowByte.getLsbD 1 ∧ nxt_32 = s'.lowByte.getLsbD 2 ∧
      nxt_31 = s'.lowByte.getLsbD 3 ∧ nxt_30 = s'.lowByte.getLsbD 4 ∧ nxt_29 = s'.lowByte.getLsbD 5 ∧
      nxt_28 = s'.lowByte.getLsbD 6 ∧ nxt_27 = s'.lowByte.getLsbD 7 ∧
      nxt_42 = s'.highByte.getLsbD 0 ∧ nxt_41 = s'.highByte.getLsbD 1 ∧ nxt_40 = s'.highByte.getLsbD 2 ∧
      nxt_39 = s'.highByte.getLsbD 3 ∧ nxt_38 = s'.highByte.getLsbD 4 ∧ nxt_37 = s'.highByte.getLsbD 5 ∧
      nxt_36 = s'.highByte.getLsbD 6 ∧ nxt_35 = s'.highByte.getLsbD 7 ∧
      nxt_50 = s'.checksum.getLsbD 0 ∧ nxt_49 = s'.checksum.getLsbD 1 ∧ nxt_48 = s'.checksum.getLsbD 2 ∧
      nxt_47 = s'.checksum.getLsbD 3 ∧ nxt_46 = s'.checksum.getLsbD 4 ∧ nxt_45 = s'.checksum.getLsbD 5 ∧
      nxt_44 = s'.checksum.getLsbD 6 ∧ nxt_43 = s'.checksum.getLsbD 7 ∧
      nxt_55 = s'.rkind.getLsbD 0 ∧ nxt_54 = s'.rkind.getLsbD 1 ∧ nxt_53 = s'.rkind.getLsbD 2 ∧
      nxt_52 = s'.rkind.getLsbD 3 ∧ nxt_51 = s'.rkind.getLsbD 4 ∧
      nxt_63 = s'.rlow.getLsbD 0 ∧ nxt_62 = s'.rlow.getLsbD 1 ∧ nxt_61 = s'.rlow.getLsbD 2 ∧
      nxt_60 = s'.rlow.getLsbD 3 ∧ nxt_59 = s'.rlow.getLsbD 4 ∧ nxt_58 = s'.rlow.getLsbD 5 ∧
      nxt_57 = s'.rlow.getLsbD 6 ∧ nxt_56 = s'.rlow.getLsbD 7 ∧
      nxt_64 = s'.rhigh ∧
      nxt_72 = s'.rcrc.getLsbD 0 ∧ nxt_71 = s'.rcrc.getLsbD 1 ∧ nxt_70 = s'.rcrc.getLsbD 2 ∧
      nxt_69 = s'.rcrc.getLsbD 3 ∧ nxt_68 = s'.rcrc.getLsbD 4 ∧ nxt_67 = s'.rcrc.getLsbD 5 ∧
      nxt_66 = s'.rcrc.getLsbD 6 ∧ nxt_65 = s'.rcrc.getLsbD 7 := by
    clear_netlist_hyps
    bv_decide
  -- Part C: TX DFFs (22 DFFs)
  have hTxNext :
      nxt_1786 = s'.txBusy ∧
      nxt_1775 = s'.txBit.getLsbD 0 ∧ nxt_1774 = s'.txBit.getLsbD 1 ∧
      nxt_1773 = s'.txBit.getLsbD 2 ∧ nxt_1772 = s'.txBit.getLsbD 3 ∧
      nxt_1771 = s'.txCnt.getLsbD 0 ∧ nxt_1770 = s'.txCnt.getLsbD 1 ∧ nxt_1769 = s'.txCnt.getLsbD 2 ∧
      nxt_1768 = s'.txCnt.getLsbD 3 ∧ nxt_1767 = s'.txCnt.getLsbD 4 ∧ nxt_1766 = s'.txCnt.getLsbD 5 ∧
      nxt_1765 = s'.txCnt.getLsbD 6 ∧ nxt_1785 = s'.txCnt.getLsbD 7 ∧
      nxt_1784 = s'.txShift.getLsbD 0 ∧ nxt_1783 = s'.txShift.getLsbD 1 ∧ nxt_1782 = s'.txShift.getLsbD 2 ∧
      nxt_1781 = s'.txShift.getLsbD 3 ∧ nxt_1780 = s'.txShift.getLsbD 4 ∧ nxt_1779 = s'.txShift.getLsbD 5 ∧
      nxt_1778 = s'.txShift.getLsbD 6 ∧ nxt_1777 = s'.txShift.getLsbD 7 ∧ nxt_1776 = s'.txShift.getLsbD 8 := by
    clear_netlist_hyps
    bv_decide
  rcases hComb with ⟨hc3, hc4, hc7, hc56, hc94, hc35, hc278,
    hc32, hc29, hc26, hc23, hc20, hc17, hc14, hc11, hc8,
    hc225, hc200, hc202, hc204, hc206, hc208, hc210⟩
  rcases hSvcNext with ⟨hn1, hn0, hn73, hn74, hn3, hn2, hn75,
    hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4,
    hn18, hn17, hn16, hn15, hn14, hn13, hn12,
    hn26, hn25, hn24, hn23, hn22, hn21, hn20, hn19,
    hn34, hn33, hn32, hn31, hn30, hn29, hn28, hn27,
    hn42, hn41, hn40, hn39, hn38, hn37, hn36, hn35,
    hn50, hn49, hn48, hn47, hn46, hn45, hn44, hn43,
    hn55, hn54, hn53, hn52, hn51,
    hn63, hn62, hn61, hn60, hn59, hn58, hn57, hn56,
    hn64, hn72, hn71, hn70, hn69, hn68, hn67, hn66, hn65⟩
  rcases hTxNext with ⟨ht1786, ht1775, ht1774, ht1773, ht1772,
    ht1771, ht1770, ht1769, ht1768, ht1767, ht1766, ht1765, ht1785,
    ht1784, ht1783, ht1782, ht1781, ht1780, ht1779, ht1778, ht1777, ht1776⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dffBitsEq_of_bits3 _ (hnxt_1.trans (congrArg Bit4.ofBool hn1)) (hnxt_0.trans (congrArg Bit4.ofBool hn0)) (hnxt_73.trans (congrArg Bit4.ofBool hn73))
  · exact dffBitsEq_of_bits3 _ (hnxt_74.trans (congrArg Bit4.ofBool hn74)) (hnxt_3.trans (congrArg Bit4.ofBool hn3)) (hnxt_2.trans (congrArg Bit4.ofBool hn2))
  · exact hnxt_75.trans (congrArg Bit4.ofBool hn75)
  · exact dffBitsEq_of_bits8 _ (hnxt_11.trans (congrArg Bit4.ofBool hn11)) (hnxt_10.trans (congrArg Bit4.ofBool hn10)) (hnxt_9.trans (congrArg Bit4.ofBool hn9)) (hnxt_8.trans (congrArg Bit4.ofBool hn8)) (hnxt_7.trans (congrArg Bit4.ofBool hn7)) (hnxt_6.trans (congrArg Bit4.ofBool hn6)) (hnxt_5.trans (congrArg Bit4.ofBool hn5)) (hnxt_4.trans (congrArg Bit4.ofBool hn4))
  · exact dffBitsEq_of_bits7 _ (hnxt_18.trans (congrArg Bit4.ofBool hn18)) (hnxt_17.trans (congrArg Bit4.ofBool hn17)) (hnxt_16.trans (congrArg Bit4.ofBool hn16)) (hnxt_15.trans (congrArg Bit4.ofBool hn15)) (hnxt_14.trans (congrArg Bit4.ofBool hn14)) (hnxt_13.trans (congrArg Bit4.ofBool hn13)) (hnxt_12.trans (congrArg Bit4.ofBool hn12))
  · exact dffBitsEq_of_bits8 _ (hnxt_26.trans (congrArg Bit4.ofBool hn26)) (hnxt_25.trans (congrArg Bit4.ofBool hn25)) (hnxt_24.trans (congrArg Bit4.ofBool hn24)) (hnxt_23.trans (congrArg Bit4.ofBool hn23)) (hnxt_22.trans (congrArg Bit4.ofBool hn22)) (hnxt_21.trans (congrArg Bit4.ofBool hn21)) (hnxt_20.trans (congrArg Bit4.ofBool hn20)) (hnxt_19.trans (congrArg Bit4.ofBool hn19))
  · exact dffBitsEq_of_bits8 _ (hnxt_34.trans (congrArg Bit4.ofBool hn34)) (hnxt_33.trans (congrArg Bit4.ofBool hn33)) (hnxt_32.trans (congrArg Bit4.ofBool hn32)) (hnxt_31.trans (congrArg Bit4.ofBool hn31)) (hnxt_30.trans (congrArg Bit4.ofBool hn30)) (hnxt_29.trans (congrArg Bit4.ofBool hn29)) (hnxt_28.trans (congrArg Bit4.ofBool hn28)) (hnxt_27.trans (congrArg Bit4.ofBool hn27))
  · exact dffBitsEq_of_bits8 _ (hnxt_42.trans (congrArg Bit4.ofBool hn42)) (hnxt_41.trans (congrArg Bit4.ofBool hn41)) (hnxt_40.trans (congrArg Bit4.ofBool hn40)) (hnxt_39.trans (congrArg Bit4.ofBool hn39)) (hnxt_38.trans (congrArg Bit4.ofBool hn38)) (hnxt_37.trans (congrArg Bit4.ofBool hn37)) (hnxt_36.trans (congrArg Bit4.ofBool hn36)) (hnxt_35.trans (congrArg Bit4.ofBool hn35))
  · exact dffBitsEq_of_bits8 _ (hnxt_50.trans (congrArg Bit4.ofBool hn50)) (hnxt_49.trans (congrArg Bit4.ofBool hn49)) (hnxt_48.trans (congrArg Bit4.ofBool hn48)) (hnxt_47.trans (congrArg Bit4.ofBool hn47)) (hnxt_46.trans (congrArg Bit4.ofBool hn46)) (hnxt_45.trans (congrArg Bit4.ofBool hn45)) (hnxt_44.trans (congrArg Bit4.ofBool hn44)) (hnxt_43.trans (congrArg Bit4.ofBool hn43))
  · exact dffBitsEq_of_bits5 _ (hnxt_55.trans (congrArg Bit4.ofBool hn55)) (hnxt_54.trans (congrArg Bit4.ofBool hn54)) (hnxt_53.trans (congrArg Bit4.ofBool hn53)) (hnxt_52.trans (congrArg Bit4.ofBool hn52)) (hnxt_51.trans (congrArg Bit4.ofBool hn51))
  · exact dffBitsEq_of_bits8 _ (hnxt_63.trans (congrArg Bit4.ofBool hn63)) (hnxt_62.trans (congrArg Bit4.ofBool hn62)) (hnxt_61.trans (congrArg Bit4.ofBool hn61)) (hnxt_60.trans (congrArg Bit4.ofBool hn60)) (hnxt_59.trans (congrArg Bit4.ofBool hn59)) (hnxt_58.trans (congrArg Bit4.ofBool hn58)) (hnxt_57.trans (congrArg Bit4.ofBool hn57)) (hnxt_56.trans (congrArg Bit4.ofBool hn56))
  · exact hnxt_64.trans (congrArg Bit4.ofBool hn64)
  · exact dffBitsEq_of_bits8 _ (hnxt_72.trans (congrArg Bit4.ofBool hn72)) (hnxt_71.trans (congrArg Bit4.ofBool hn71)) (hnxt_70.trans (congrArg Bit4.ofBool hn70)) (hnxt_69.trans (congrArg Bit4.ofBool hn69)) (hnxt_68.trans (congrArg Bit4.ofBool hn68)) (hnxt_67.trans (congrArg Bit4.ofBool hn67)) (hnxt_66.trans (congrArg Bit4.ofBool hn66)) (hnxt_65.trans (congrArg Bit4.ofBool hn65))
  · exact hnxt_1786.trans (congrArg Bit4.ofBool ht1786)
  · exact dffBitsEq_of_bits4 _ (hnxt_1775.trans (congrArg Bit4.ofBool ht1775)) (hnxt_1774.trans (congrArg Bit4.ofBool ht1774)) (hnxt_1773.trans (congrArg Bit4.ofBool ht1773)) (hnxt_1772.trans (congrArg Bit4.ofBool ht1772))
  · exact dffBitsEq_of_bits8 _ (hnxt_1771.trans (congrArg Bit4.ofBool ht1771)) (hnxt_1770.trans (congrArg Bit4.ofBool ht1770)) (hnxt_1769.trans (congrArg Bit4.ofBool ht1769)) (hnxt_1768.trans (congrArg Bit4.ofBool ht1768)) (hnxt_1767.trans (congrArg Bit4.ofBool ht1767)) (hnxt_1766.trans (congrArg Bit4.ofBool ht1766)) (hnxt_1765.trans (congrArg Bit4.ofBool ht1765)) (hnxt_1785.trans (congrArg Bit4.ofBool ht1785))
  · exact dffBitsEq_of_bits9 _ (hnxt_1784.trans (congrArg Bit4.ofBool ht1784)) (hnxt_1783.trans (congrArg Bit4.ofBool ht1783)) (hnxt_1782.trans (congrArg Bit4.ofBool ht1782)) (hnxt_1781.trans (congrArg Bit4.ofBool ht1781)) (hnxt_1780.trans (congrArg Bit4.ofBool ht1780)) (hnxt_1779.trans (congrArg Bit4.ofBool ht1779)) (hnxt_1778.trans (congrArg Bit4.ofBool ht1778)) (hnxt_1777.trans (congrArg Bit4.ofBool ht1777)) (hnxt_1776.trans (congrArg Bit4.ofBool ht1776))
  · exact hw_3.trans (congrArg Bit4.ofBool hc3)
  · exact hw_4.trans (congrArg Bit4.ofBool hc4)
  · exact hw_7.trans (congrArg Bit4.ofBool hc7)
  · exact hw_56.trans (congrArg Bit4.ofBool hc56)
  · exact hw_94.trans (congrArg Bit4.ofBool hc94)
  · exact hw_35.trans (congrArg Bit4.ofBool hc35)
  · exact hw_181
  · exact hw_182
  · exact hw_278.trans (congrArg Bit4.ofBool hc278)
  · exact hw_32.trans (congrArg Bit4.ofBool hc32)
  · exact hw_29.trans (congrArg Bit4.ofBool hc29)
  · exact hw_26.trans (congrArg Bit4.ofBool hc26)
  · exact hw_23.trans (congrArg Bit4.ofBool hc23)
  · exact hw_20.trans (congrArg Bit4.ofBool hc20)
  · exact hw_17.trans (congrArg Bit4.ofBool hc17)
  · exact hw_14.trans (congrArg Bit4.ofBool hc14)
  · exact hw_11.trans (congrArg Bit4.ofBool hc11)
  · exact hw_8.trans (congrArg Bit4.ofBool hc8)
  · exact hw_225.trans (congrArg Bit4.ofBool hc225)
  · exact hw_200.trans (congrArg Bit4.ofBool hc200)
  · exact hw_202.trans (congrArg Bit4.ofBool hc202)
  · exact hw_204.trans (congrArg Bit4.ofBool hc204)
  · exact hw_206.trans (congrArg Bit4.ofBool hc206)
  · exact hw_208.trans (congrArg Bit4.ofBool hc208)
  · exact hw_210.trans (congrArg Bit4.ofBool hc210)

/-- Stage-1 combinational boundary wires of `stories260k_service` (`uart_tx_d`, `permit`, `start`,
    `lastPos[6:0]`, `n6_6 = 0`) that depend ONLY on `(SvcTxRegs, RxRegs, coreBusy)` — completely
    independent of `coreDone` (wire 6) and `coreWinner` (wires 33..9), even when those are `.x`! -/
theorem service_permit_start_equiv (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rxPin : Bool) (s : SvcTxRegs) (hSvc : SvcTxHwState st s)
    (rxValid : Bool) (rxByte : BitVec 8)
    (hRxV : st.dffs.getD rx_valid_dff .x = Bit4.ofBool rxValid)
    (hRxB : dffBitsEq st rx_byte_dffs rxByte)
    (coreBusy : Bool)
    (hBusy : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 93 .x = Bit4.ofBool coreBusy) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))
    let out := svcCombEval s rxValid rxByte coreBusy false 0#9
    preW.getD 3 .x = Bit4.ofBool out.uartTx ∧
    preW.getD 7 .x = Bit4.ofBool out.permit ∧
    preW.getD 56 .x = Bit4.ofBool (!out.permit) ∧
    preW.getD 94 .x = Bit4.ofBool out.start ∧
    preW.getD 278 .x = .zero ∧
    preW.getD 225 .x = Bit4.ofBool (out.lastPos.getLsbD 0) ∧
    preW.getD 200 .x = Bit4.ofBool (out.lastPos.getLsbD 1) ∧
    preW.getD 202 .x = Bit4.ofBool (out.lastPos.getLsbD 2) ∧
    preW.getD 204 .x = Bit4.ofBool (out.lastPos.getLsbD 3) ∧
    preW.getD 206 .x = Bit4.ofBool (out.lastPos.getLsbD 4) ∧
    preW.getD 208 .x = Bit4.ofBool (out.lastPos.getLsbD 5) ∧
    preW.getD 210 .x = Bit4.ofBool (out.lastPos.getLsbD 6) := by
  intro preW out
  rcases s with ⟨rxIndex, txIndex, sending, length, cached, opcode, lowByte, highByte, checksum,
                 rkind, rlow, rhigh, rcrc, txBusy, txBit, txCnt, txShift⟩
  rcases hSvc with ⟨hRxI, hTxI, hSend, hLen, hCach, hOp, hLow, hHigh, hChk,
                    hRkind, hRlow, hRhigh, hRcrc, hTxB, hTxBit, hTxCnt, hTxSh⟩
  dsimp only [out] at *
  have hSeed := service_seed_wires st hsh true rxPin
  have hCone := checkConeCells_sound serviceNetlist svcTxConeIndices svcTxConeCells
    serviceNetlist_ssa svcTxConeValid st (seedAll serviceNetlist st (svcInputs true rxPin)) (seedAll_size _ _ _)
  have hw_1 := hSeed.2.1
  have hDoneX : ofDual false false ≤ preW.getD 6 .x := ofDual_x _ _
  have hWinX0 : ofDual false false ≤ preW.getD 33 .x := ofDual_x _ _
  have hWinX1 : ofDual false false ≤ preW.getD 30 .x := ofDual_x _ _
  have hWinX2 : ofDual false false ≤ preW.getD 27 .x := ofDual_x _ _
  have hWinX3 : ofDual false false ≤ preW.getD 24 .x := ofDual_x _ _
  have hWinX4 : ofDual false false ≤ preW.getD 21 .x := ofDual_x _ _
  have hWinX5 : ofDual false false ≤ preW.getD 18 .x := ofDual_x _ _
  have hWinX6 : ofDual false false ≤ preW.getD 15 .x := ofDual_x _ _
  have hWinX7 : ofDual false false ≤ preW.getD 12 .x := ofDual_x _ _
  have hWinX8 : ofDual false false ≤ preW.getD 9  .x := ofDual_x _ _
  unpack_dff_bits
  bind_dff_wires svcTxDffs_valid st hsh true rxPin
  unroll_cone_3state hCone
  change preW.getD 3 .x = Bit4.ofBool _ ∧ preW.getD 7 .x = Bit4.ofBool _ ∧
    preW.getD 56 .x = Bit4.ofBool _ ∧ preW.getD 94 .x = Bit4.ofBool _ ∧
    preW.getD 278 .x = Bit4.ofBool false ∧
    preW.getD 225 .x = Bit4.ofBool _ ∧ preW.getD 200 .x = Bit4.ofBool _ ∧
    preW.getD 202 .x = Bit4.ofBool _ ∧ preW.getD 204 .x = Bit4.ofBool _ ∧
    preW.getD 206 .x = Bit4.ofBool _ ∧ preW.getD 208 .x = Bit4.ofBool _ ∧
    preW.getD 210 .x = Bit4.ofBool _
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

/-- Full 3-state X-isolated service+TX step theorem: identical to `service_svcTx_step_equiv`,
    except `coreWinner` (wires 33..9) only needs to be 2-state when `coreDone = true`!
    Allows cold `.x` on `winner` before the first `step` finishes! -/
theorem service_svcTx_step_equiv_3state (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rxPin : Bool) (s : SvcTxRegs) (hSvc : SvcTxHwState st s)
    (rxValid : Bool) (rxByte : BitVec 8)
    (hRxV : st.dffs.getD rx_valid_dff .x = Bit4.ofBool rxValid)
    (hRxB : dffBitsEq st rx_byte_dffs rxByte)
    (coreBusy coreDone : Bool) (coreWinner : BitVec 9) (winnerK : Bool)
    (hBusy : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 93 .x = Bit4.ofBool coreBusy)
    (hDone : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 6 .x = Bit4.ofBool coreDone)
    (hWin0 : ofDual (coreWinner.getLsbD 0) winnerK ≤ (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 33 .x)
    (hWin1 : ofDual (coreWinner.getLsbD 1) winnerK ≤ (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 30 .x)
    (hWin2 : ofDual (coreWinner.getLsbD 2) winnerK ≤ (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 27 .x)
    (hWin3 : ofDual (coreWinner.getLsbD 3) winnerK ≤ (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 24 .x)
    (hWin4 : ofDual (coreWinner.getLsbD 4) winnerK ≤ (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 21 .x)
    (hWin5 : ofDual (coreWinner.getLsbD 5) winnerK ≤ (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 18 .x)
    (hWin6 : ofDual (coreWinner.getLsbD 6) winnerK ≤ (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 15 .x)
    (hWin7 : ofDual (coreWinner.getLsbD 7) winnerK ≤ (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 12 .x)
    (hWin8 : ofDual (coreWinner.getLsbD 8) winnerK ≤ (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))).getD 9  .x)
    (hWinNeeded : coreDone = true → winnerK = true)
    (hNoClearDone : coreDone = true → (svcCombEval s rxValid rxByte coreBusy coreDone coreWinner).permit = true) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rxPin))
    let st1 := stepSeqEdge serviceNetlist serviceRoms st preW false
    let out := svcCombEval s rxValid rxByte coreBusy coreDone coreWinner
    SvcTxHwState st1 (svcTxStep s rxValid rxByte coreBusy coreDone coreWinner) ∧
    preW.getD 3 .x = Bit4.ofBool out.uartTx ∧
    preW.getD 4 .x = Bit4.ofBool out.respond ∧
    preW.getD 7 .x = Bit4.ofBool out.permit ∧
    preW.getD 56 .x = Bit4.ofBool (!out.permit) ∧
    preW.getD 94 .x = Bit4.ofBool out.start ∧
    preW.getD 35 .x = Bit4.ofBool out.tapeWe ∧
    preW.getD 181 .x = .one ∧
    preW.getD 182 .x = .zero ∧
    preW.getD 278 .x = .zero ∧
    preW.getD 32 .x = Bit4.ofBool (out.tapeWData.getLsbD 0) ∧
    preW.getD 29 .x = Bit4.ofBool (out.tapeWData.getLsbD 1) ∧
    preW.getD 26 .x = Bit4.ofBool (out.tapeWData.getLsbD 2) ∧
    preW.getD 23 .x = Bit4.ofBool (out.tapeWData.getLsbD 3) ∧
    preW.getD 20 .x = Bit4.ofBool (out.tapeWData.getLsbD 4) ∧
    preW.getD 17 .x = Bit4.ofBool (out.tapeWData.getLsbD 5) ∧
    preW.getD 14 .x = Bit4.ofBool (out.tapeWData.getLsbD 6) ∧
    preW.getD 11 .x = Bit4.ofBool (out.tapeWData.getLsbD 7) ∧
    preW.getD 8  .x = Bit4.ofBool (out.tapeWData.getLsbD 8) ∧
    preW.getD 225 .x = Bit4.ofBool (out.lastPos.getLsbD 0) ∧
    preW.getD 200 .x = Bit4.ofBool (out.lastPos.getLsbD 1) ∧
    preW.getD 202 .x = Bit4.ofBool (out.lastPos.getLsbD 2) ∧
    preW.getD 204 .x = Bit4.ofBool (out.lastPos.getLsbD 3) ∧
    preW.getD 206 .x = Bit4.ofBool (out.lastPos.getLsbD 4) ∧
    preW.getD 208 .x = Bit4.ofBool (out.lastPos.getLsbD 5) ∧
    preW.getD 210 .x = Bit4.ofBool (out.lastPos.getLsbD 6) := by
  intro preW st1 out
  rcases s with ⟨rxIndex, txIndex, sending, length, cached, opcode, lowByte, highByte, checksum,
                 rkind, rlow, rhigh, rcrc, txBusy, txBit, txCnt, txShift⟩
  rcases hSvc with ⟨hRxI, hTxI, hSend, hLen, hCach, hOp, hLow, hHigh, hChk,
                    hRkind, hRlow, hRhigh, hRcrc, hTxB, hTxBit, hTxCnt, hTxSh⟩
  dsimp only [out] at *
  have hSeed := service_seed_wires st hsh true rxPin
  have hCone := checkConeCells_sound serviceNetlist svcTxConeIndices svcTxConeCells
    serviceNetlist_ssa svcTxConeValid st (seedAll serviceNetlist st (svcInputs true rxPin)) (seedAll_size _ _ _)
  have hw_1 := hSeed.2.1
  unpack_dff_bits
  bind_dff_wires svcTxDffs_valid st hsh true rxPin
  unroll_cone_3state hCone
  step_dff_3state svcTxDffs_valid serviceRoms st true rxPin
  let s0 : SvcTxRegs := ⟨rxIndex, txIndex, sending, length, cached, opcode, lowByte, highByte, checksum,
                         rkind, rlow, rhigh, rcrc, txBusy, txBit, txCnt, txShift⟩
  let s' := svcTxStep s0 rxValid rxByte coreBusy coreDone coreWinner
  let o := svcCombEval s0 rxValid rxByte coreBusy coreDone coreWinner
  have hComb :
      preW.getD 3 .x = Bit4.ofBool o.uartTx ∧ preW.getD 4 .x = Bit4.ofBool o.respond ∧
      preW.getD 7 .x = Bit4.ofBool o.permit ∧ preW.getD 56 .x = Bit4.ofBool (!o.permit) ∧
      preW.getD 94 .x = Bit4.ofBool o.start ∧ preW.getD 35 .x = Bit4.ofBool o.tapeWe ∧
      preW.getD 181 .x = Bit4.ofBool true ∧ preW.getD 182 .x = Bit4.ofBool false ∧
      preW.getD 278 .x = Bit4.ofBool false ∧
      preW.getD 32 .x = Bit4.ofBool (o.tapeWData.getLsbD 0) ∧ preW.getD 29 .x = Bit4.ofBool (o.tapeWData.getLsbD 1) ∧
      preW.getD 26 .x = Bit4.ofBool (o.tapeWData.getLsbD 2) ∧ preW.getD 23 .x = Bit4.ofBool (o.tapeWData.getLsbD 3) ∧
      preW.getD 20 .x = Bit4.ofBool (o.tapeWData.getLsbD 4) ∧ preW.getD 17 .x = Bit4.ofBool (o.tapeWData.getLsbD 5) ∧
      preW.getD 14 .x = Bit4.ofBool (o.tapeWData.getLsbD 6) ∧ preW.getD 11 .x = Bit4.ofBool (o.tapeWData.getLsbD 7) ∧
      preW.getD 8  .x = Bit4.ofBool (o.tapeWData.getLsbD 8) ∧
      preW.getD 225 .x = Bit4.ofBool (o.lastPos.getLsbD 0) ∧ preW.getD 200 .x = Bit4.ofBool (o.lastPos.getLsbD 1) ∧
      preW.getD 202 .x = Bit4.ofBool (o.lastPos.getLsbD 2) ∧ preW.getD 204 .x = Bit4.ofBool (o.lastPos.getLsbD 3) ∧
      preW.getD 206 .x = Bit4.ofBool (o.lastPos.getLsbD 4) ∧ preW.getD 208 .x = Bit4.ofBool (o.lastPos.getLsbD 5) ∧
      preW.getD 210 .x = Bit4.ofBool (o.lastPos.getLsbD 6) := by
    reduce_bit_goals
    clear_netlist_hyps
    bv_decide
  have hSvcNext :
      dffBitsEq st1 svc_rxidx_dffs s'.rxIndex ∧
      dffBitsEq st1 svc_txidx_dffs s'.txIndex ∧
      st1.dffs.getD svc_sending_dff .x = Bit4.ofBool s'.sending ∧
      dffBitsEq st1 svc_length_dffs s'.length ∧
      dffBitsEq st1 svc_cached_dffs s'.cached ∧
      dffBitsEq st1 svc_opcode_dffs s'.opcode ∧
      dffBitsEq st1 svc_low_dffs s'.lowByte ∧
      dffBitsEq st1 svc_high_dffs s'.highByte ∧
      dffBitsEq st1 svc_cksum_dffs s'.checksum ∧
      dffBitsEq st1 svc_rkind_dffs s'.rkind ∧
      dffBitsEq st1 svc_rlow_dffs s'.rlow ∧
      st1.dffs.getD svc_rhigh_dff .x = Bit4.ofBool s'.rhigh ∧
      dffBitsEq st1 svc_rcrc_dffs s'.rcrc := by
    reduce_bit_goals
    clear_netlist_hyps
    bv_decide
  have hTxNext :
      st1.dffs.getD tx_busy_dff .x = Bit4.ofBool s'.txBusy ∧
      dffBitsEq st1 tx_bit_dffs s'.txBit ∧
      dffBitsEq st1 tx_cnt_dffs s'.txCnt ∧
      dffBitsEq st1 tx_shift_dffs s'.txShift := by
    reduce_bit_goals
    clear_netlist_hyps
    bv_decide
  rcases hSvcNext with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
  rcases hTxNext with ⟨b1, b2, b3, b4⟩
  rcases hComb with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25⟩
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, b1, b2, b3, b4⟩,
    c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25⟩

end Stories260k.Proof.ServiceWrapper
