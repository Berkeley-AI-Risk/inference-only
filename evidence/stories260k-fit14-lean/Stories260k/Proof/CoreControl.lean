/-
  Gate-level equivalence proof for `stories260k_core`'s controller (54 `dffre`s, 425 cells),
  bank-select registers (6 `dffre`s), all 47 observer lane enable/address decoders, and
  all 5 issue strobes directly inside the full flattened 16,102-wire `serviceNetlist`.
-/

import Std.Tactic.BVDecide
import Stories260k.Proof.ConeEngine
import Stories260k.Proof.ArithCones
import Stories260k.Proof.ArithCommon
import Stories260k.Proof.MulUnit
import Stories260k.Proof.ServiceCones
import Stories260k.Proof.CoreControlCones

namespace Stories260k.Proof.CoreControl

open Stories260k Stories260k.Primitives Stories260k.Netlist
open Stories260k.Generated.Service
open Stories260k.Proof.ConeEngine Stories260k.Proof.ArithCones Stories260k.Proof.ArithCommon
open Stories260k.Proof.MulUnit Stories260k.Proof.ServiceCones
open Stories260k.Proof.CoreControlCones

/-! ## 1. Hardware State, Reset, & PC Schedule Tables -/

structure CoreCtrlRegs where
  busy  : Bool
  fault : Bool
  pc    : BitVec 8
  age   : BitVec 7
  pos   : BitVec 7
  lastQ : BitVec 7
  ell   : BitVec 3
  ii    : BitVec 9
  jj    : BitVec 8
  kk    : BitVec 3
  deriving DecidableEq, Repr

def coreCtrlReset : CoreCtrlRegs :=
  { busy := false, fault := false, pc := 0#8, age := 0#7, pos := 0#7,
    lastQ := 0#7, ell := 0#3, ii := 0#9, jj := 0#8, kk := 0#3 }

def CoreCtrlRegs.toStatus (c : CoreCtrlRegs) : CoreStatus :=
  { busy := c.busy, fault := c.fault, pc := c.pc, age := c.age }

def CoreCtrlHwState (st : CircuitState) (c : CoreCtrlRegs) : Prop :=
  st.dffs.getD ctrl_busy_dff .x = Bit4.ofBool c.busy ∧
  st.dffs.getD ctrl_fault_dff .x = Bit4.ofBool c.fault ∧
  dffBitsEq st ctrl_pc_dffs c.pc ∧
  dffBitsEq st ctrl_age_dffs c.age ∧
  dffBitsEq st ctrl_pos_dffs c.pos ∧
  dffBitsEq st ctrl_lastq_dffs c.lastQ ∧
  dffBitsEq st ctrl_ell_dffs c.ell ∧
  dffBitsEq st ctrl_ii_dffs c.ii ∧
  dffBitsEq st ctrl_jj_dffs c.jj ∧
  dffBitsEq st ctrl_kk_dffs c.kk

theorem CoreCtrlHwState.toStatus {st : CircuitState} {c : CoreCtrlRegs}
    (h : CoreCtrlHwState st c) : CoreStatusHw st c.toStatus :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Reset cell 3561: `.lut2 0x7 56 1 7` (`!(rst_n && permit)`). When `rst_n = false`, wire 56 = `.one`! -/
private def wire56CellIdx : Array Nat := #[3561]
private def wire56Cell : Array CombCell := #[.lut2 0x7 56 1 7]
private theorem wire56Cell_valid : checkConeCells serviceNetlist wire56CellIdx wire56Cell = true := by
  native_decide

theorem wire56_reset (st : CircuitState) (hsh : StateShape serviceNetlist st) (rx : Bool) :
    (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs false rx))).getD 56 .x = .one := by
  have h1 := (service_seed_wires st hsh false rx).2.1
  have hc := checkConeCells_sound serviceNetlist wire56CellIdx wire56Cell
    serviceNetlist_ssa wire56Cell_valid st (seedAll serviceNetlist st (svcInputs false rx))
    (seedAll_size _ _ _) 0 (by decide)
  dsimp only [wire56Cell, CombCellEq] at hc
  rw [hc, h1]
  generalize (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs false rx))).getD 7 .x = b
  cases b <;> decide

private theorem coreCtrlDffs_ctrl_zero : checkAllDffCtrlZero coreCtrlDffs 56 = true := by native_decide

/-- Asserted reset (`rstN = false`) establishes `CoreCtrlHwState st1 coreCtrlReset`
    from ANY arbitrary 4-state powerup state! -/
theorem core_ctrl_reset_establishes (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx : Bool) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs false rx))
    CoreCtrlHwState (stepSeqEdge serviceNetlist roms st preW false) coreCtrlReset := by
  intro preW
  have h56 : preW.getD 56 .x = .one := wire56_reset st hsh rx
  have hAll := dffSpecs_reset_all_zero coreCtrlDffs 56 coreCtrlDffs_valid coreCtrlDffs_ctrl_zero roms st preW h56
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dff_zero_of_reset _ coreCtrlDffs ctrl_busy_dff hAll (by native_decide)
  · exact dff_zero_of_reset _ coreCtrlDffs ctrl_fault_dff hAll (by native_decide)
  · exact dffBitsEq_zero_of_reset _ coreCtrlDffs ctrl_pc_dffs hAll (by native_decide)
  · exact dffBitsEq_zero_of_reset _ coreCtrlDffs ctrl_age_dffs hAll (by native_decide)
  · exact dffBitsEq_zero_of_reset _ coreCtrlDffs ctrl_pos_dffs hAll (by native_decide)
  · exact dffBitsEq_zero_of_reset _ coreCtrlDffs ctrl_lastq_dffs hAll (by native_decide)
  · exact dffBitsEq_zero_of_reset _ coreCtrlDffs ctrl_ell_dffs hAll (by native_decide)
  · exact dffBitsEq_zero_of_reset _ coreCtrlDffs ctrl_ii_dffs hAll (by native_decide)
  · exact dffBitsEq_zero_of_reset _ coreCtrlDffs ctrl_jj_dffs hAll (by native_decide)
  · exact dffBitsEq_zero_of_reset _ coreCtrlDffs ctrl_kk_dffs hAll (by native_decide)

/-! ## 2. Exact PC Schedule & 1-Cycle Controller Equivalence (`coreCtrlCone`, 425 cells) -/

abbrev pcBlockFirst (pc : BitVec 8) : BitVec 8 :=
  if pc == 5#8 then 4#8
  else if pc == 6#8 || pc == 7#8 || pc == 8#8 || pc == 9#8 then 6#8
  else if pc == 12#8 || pc == 13#8 then 12#8
  else if pc == 16#8 || pc == 17#8 then 16#8
  else if pc == 20#8 || pc == 21#8 then 20#8
  else if 22#8 ≤ pc && pc ≤ 29#8 then 22#8
  else if 30#8 ≤ pc && pc ≤ 37#8 then 30#8
  else if pc == 38#8 || pc == 39#8 then 38#8
  else if pc == 40#8 || pc == 41#8 then 40#8
  else if pc == 44#8 || pc == 45#8 || pc == 46#8 then 44#8
  else if pc == 47#8 || pc == 48#8 || pc == 49#8 then 47#8
  else if pc == 55#8 || pc == 56#8 then 55#8
  else if pc == 57#8 || pc == 58#8 then 57#8
  else if pc == 61#8 || pc == 62#8 then 61#8
  else if 63#8 ≤ pc && pc ≤ 66#8 then 63#8
  else if pc == 69#8 || pc == 70#8 then 69#8
  else if pc == 73#8 || pc == 74#8 then 73#8
  else if 75#8 ≤ pc && pc ≤ 83#8 then 75#8
  else if pc == 86#8 || pc == 87#8 then 86#8
  else if pc == 88#8 || pc == 89#8 then 88#8
  else if pc == 92#8 || pc == 93#8 then 92#8
  else if 94#8 ≤ pc && pc ≤ 97#8 then 94#8
  else if pc == 100#8 || pc == 101#8 then 100#8
  else if pc == 102#8 || pc == 103#8 then 102#8
  else if pc < 104#8 then pc
  else 0#8

abbrev pcBlockLast (pc : BitVec 8) : Bool :=
  pc == 0#8 || pc == 1#8 || pc == 2#8 || pc == 3#8 || pc == 5#8 ||
  pc == 9#8 || pc == 10#8 || pc == 11#8 || pc == 13#8 || pc == 14#8 ||
  pc == 15#8 || pc == 17#8 || pc == 18#8 || pc == 19#8 || pc == 21#8 ||
  pc == 29#8 || pc == 37#8 || pc == 39#8 || pc == 41#8 || pc == 42#8 ||
  pc == 43#8 || pc == 46#8 || pc == 49#8 || pc == 50#8 || pc == 51#8 ||
  pc == 52#8 || pc == 53#8 || pc == 54#8 || pc == 56#8 || pc == 58#8 ||
  pc == 59#8 || pc == 60#8 || pc == 62#8 || pc == 66#8 || pc == 67#8 ||
  pc == 68#8 || pc == 70#8 || pc == 71#8 || pc == 72#8 || pc == 74#8 ||
  pc == 83#8 || pc == 84#8 || pc == 85#8 || pc == 87#8 || pc == 89#8 ||
  pc == 90#8 || pc == 91#8 || pc == 93#8 || pc == 97#8 || pc == 98#8 ||
  pc == 99#8 || pc == 101#8 || pc == 103#8

abbrev pcNi (pc : BitVec 8) : BitVec 10 :=
  if pc == 98#8 || pc == 99#8 || pc == 102#8 || pc == 103#8 then 512#10
  else if 67#8 ≤ pc && pc ≤ 83#8 then 172#10
  else if pc == 1#8 || pc == 3#8 || (6#8 ≤ pc && pc ≤ 13#8) || pc == 50#8 ||
          (52#8 ≤ pc && pc ≤ 58#8) || pc == 60#8 || (63#8 ≤ pc && pc ≤ 66#8) ||
          (84#8 ≤ pc && pc ≤ 89#8) || pc == 91#8 || (94#8 ≤ pc && pc ≤ 97#8) then 64#10
  else if (14#8 ≤ pc && pc ≤ 29#8) || pc == 38#8 || pc == 39#8 then 32#10
  else if 30#8 ≤ pc && pc ≤ 37#8 then 16#10
  else if (40#8 ≤ pc && pc ≤ 49#8) || pc == 51#8 then 8#10
  else 1#10

abbrev pcNj (pc : BitVec 8) (pos : BitVec 7) : BitVec 10 :=
  if pc == 85#8 then 172#10
  else if pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 54#8 ||
          pc == 68#8 || pc == 72#8 || pc == 99#8 then 64#10
  else if (42#8 ≤ pc && pc ≤ 49#8) || pc == 51#8 then pos.zeroExtend 10 + 1#10
  else 1#10

abbrev pcNk (pc : BitVec 8) : BitVec 10 :=
  if pc == 43#8 || pc == 51#8 then 8#10 else 1#10

abbrev pcIsSlow (pc : BitVec 8) : Bool := isDivPc pc || isRootPc pc

abbrev pcIsFinalAge (pc : BitVec 8) (age : BitVec 7) : Bool :=
  if pcIsSlow pc then age == 127#7 else age == 7#7

abbrev isFastPc (pc : BitVec 8) : Bool :=
  pc < 104#8 && !isMultiplyPc pc && !isDivPc pc && !isRootPc pc

/-- Exact 1-cycle RTL transition of all 54 controller DFFs when `rstN = true`. -/
def coreCtrlStep (permit start : Bool) (length : BitVec 8) (cached : BitVec 7)
    (rootBusy rootValid expOk divValid divBusy divFault : Bool)
    (c : CoreCtrlRegs) : CoreCtrlRegs :=
  let live := c.busy && permit && !c.fault
  let finalAge := pcIsFinalAge c.pc c.age
  let issue := live && (c.age == 2#7)
  let store := live && finalAge
  let divReady := permit && !divBusy && !divValid
  let rootReady := permit && !rootBusy && !rootValid
  let badIssue := issue && ((isDivPc c.pc && !divReady) ||
                            (isRootPc c.pc && !rootReady) ||
                            (isLutPc c.pc && !expOk))
  let badResult := store && ((isDivPc c.pc && (!divValid || divFault)) ||
                             (isRootPc c.pc && !rootValid))
  let bad := badIssue || badResult
  let ni := pcNi c.pc
  let nj := pcNj c.pc c.pos
  let nk := pcNk c.pc
  let bf := pcBlockFirst c.pc
  let bl := pcBlockLast c.pc
  let kkMore := decide (c.kk.zeroExtend 10 + 1#10 < nk)
  let jjMore := decide (c.jj.zeroExtend 10 + 1#10 < nj)
  let iiMore := decide (c.ii.zeroExtend 10 + 1#10 < ni)
  let endBlock := bl && !kkMore && !jjMore && !iiMore
  let lastPos : BitVec 7 := (length - 1#8).truncate 7
  { busy :=
      if !permit then false
      else if bad then c.busy
      else if start && !c.busy then true
      else if live && finalAge && endBlock && (c.pc == 103#8) then false
      else c.busy
    fault :=
      if !permit then false
      else if bad then true
      else c.fault
    pc :=
      if !permit then 0#8
      else if bad then c.pc
      else if start && !c.busy then 0#8
      else if live && finalAge then
        if !bl then c.pc + 1#8
        else if kkMore || jjMore || iiMore then bf
        else if c.pc == 103#8 then c.pc
        else if c.pc != 89#8 then c.pc + 1#8
        else if decide (c.ell < 4#3) then 2#8
        else if decide (c.pos < c.lastQ) then 0#8
        else 90#8
      else c.pc
    age :=
      if !permit then 0#7
      else if bad then c.age
      else if start && !c.busy then 0#7
      else if live then (if !finalAge then c.age + 1#7 else 0#7)
      else c.age
    pos :=
      if !permit then 0#7
      else if bad then c.pos
      else if start && !c.busy then cached
      else if live && finalAge && endBlock && (c.pc == 89#8) && !decide (c.ell < 4#3) && decide (c.pos < c.lastQ) then
        c.pos + 1#7
      else c.pos
    lastQ :=
      if !permit then 0#7
      else if bad then c.lastQ
      else if start && !c.busy then lastPos
      else c.lastQ
    ell :=
      if !permit then 0#3
      else if bad then c.ell
      else if start && !c.busy then 0#3
      else if live && finalAge && endBlock && (c.pc == 89#8) then
        if decide (c.ell < 4#3) then c.ell + 1#3 else 0#3
      else c.ell
    ii :=
      if !permit then 0#9
      else if bad then c.ii
      else if start && !c.busy then 0#9
      else if live && finalAge && bl && !kkMore && !jjMore then
        if iiMore then c.ii + 1#9 else 0#9
      else c.ii
    jj :=
      if !permit then 0#8
      else if bad then c.jj
      else if start && !c.busy then 0#8
      else if live && finalAge && bl && !kkMore then
        if jjMore then c.jj + 1#8 else 0#8
      else c.jj
    kk :=
      if !permit then 0#3
      else if bad then c.kk
      else if start && !c.busy then 0#3
      else if live && finalAge && bl then
        if kkMore then c.kk + 1#3 else 0#3
      else c.kk }

set_option maxHeartbeats 1200000 in
private theorem core_ctrl_step_part1 (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit start : Bool)
    (length : BitVec 8) (cached : BitVec 7)
    (rootBusy rootValid expOk divValid divBusy divFault : Bool)
    (cb cf : Bool) (cpc : BitVec 8) (cage cpos clq : BitVec 7)
    (cell : BitVec 3) (cii : BitVec 9) (cjj : BitVec 8) (ckk : BitVec 3)
    (hcb : st.dffs.getD ctrl_busy_dff .x = Bit4.ofBool cb)
    (hcf : st.dffs.getD ctrl_fault_dff .x = Bit4.ofBool cf)
    (hcpc : dffBitsEq st ctrl_pc_dffs cpc)
    (hcage : dffBitsEq st ctrl_age_dffs cage)
    (hcpos : dffBitsEq st ctrl_pos_dffs cpos)
    (hclq : dffBitsEq st ctrl_lastq_dffs clq)
    (hcell : dffBitsEq st ctrl_ell_dffs cell)
    (hcii : dffBitsEq st ctrl_ii_dffs cii)
    (hcjj : dffBitsEq st ctrl_jj_dffs cjj)
    (hckk : dffBitsEq st ctrl_kk_dffs ckk)
    (_hlen : dffBitsEq st svc_length_dffs length)
    (_hcac : dffBitsEq st svc_cached_dffs cached)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (h56 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 56 .x =
      Bit4.ofBool (!permit))
    (hstart : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 94 .x =
      Bit4.ofBool start)
    (h2532 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2532 .x =
      Bit4.ofBool rootBusy)
    (h2533 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2533 .x =
      Bit4.ofBool rootValid)
    (h2534 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2534 .x =
      Bit4.ofBool expOk)
    (h3865 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 3865 .x =
      Bit4.ofBool divValid)
    (h3866 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 3866 .x =
      Bit4.ofBool divBusy)
    (h3867 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 3867 .x =
      Bit4.ofBool divFault)
    (hpcLt : cpc < 104#8) (hellLt : cell < 5#3)
    (hiiLt : cii.zeroExtend 10 < pcNi cpc)
    (hjjLt : cjj.zeroExtend 10 < pcNj cpc cpos)
    (hkkLt : ckk.zeroExtend 10 < pcNk cpc)
    (hstartNotBusy : (start && cb) = false)
    (nBusy nFault : Bool) (nPc : BitVec 8) (nAge : BitVec 7) (doneB tapeB : Bool)
    (sLive sFinalAge sIssue sStore sDivReady sRootReady sBadIssue sBadResult sBad sBl sKkMore sJjMore sIiMore sEndBlock : Bool) (sBf : BitVec 8)
    (hSLive : sLive = (cb && permit && !cf))
    (hSFinalAge : sFinalAge = pcIsFinalAge cpc cage)
    (hSIssue : sIssue = (sLive && (cage == 2#7)))
    (hSStore : sStore = (sLive && sFinalAge))
    (hSDivR : sDivReady = (permit && !divBusy && !divValid))
    (hSRootR : sRootReady = (permit && !rootBusy && !rootValid))
    (hSBadI : sBadIssue = (sIssue && ((isDivPc cpc && !sDivReady) || (isRootPc cpc && !sRootReady) || (isLutPc cpc && !expOk))))
    (hSBadR : sBadResult = (sStore && ((isDivPc cpc && (!divValid || divFault)) || (isRootPc cpc && !rootValid))))
    (hSBad : sBad = (sBadIssue || sBadResult))
    (hSBl : sBl = pcBlockLast cpc)
    (hSBf : sBf = pcBlockFirst cpc)
    (hSKkM : sKkMore = decide ((ckk.zeroExtend 10 + 1#10) < pcNk cpc))
    (hSJjM : sJjMore = decide ((cjj.zeroExtend 10 + 1#10) < pcNj cpc cpos))
    (hSIiM : sIiMore = decide ((cii.zeroExtend 10 + 1#10) < pcNi cpc))
    (hSEndB : sEndBlock = (sBl && !sKkMore && !sJjMore && !sIiMore))
    (hNB  : nBusy  = (if !permit then false else if sBad then cb else if start && !cb then true else if sLive && sFinalAge && sEndBlock && (cpc == 103#8) then false else cb))
    (hNF  : nFault = (if !permit then false else if sBad then true else cf))
    (hNPc : nPc    = (if !permit then 0#8 else if sBad then cpc else if start && !cb then 0#8 else if sLive && sFinalAge then (if !sBl then cpc + 1#8 else if sKkMore || sJjMore || sIiMore then sBf else if cpc == 103#8 then cpc else if cpc != 89#8 then cpc + 1#8 else if decide (cell < 4#3) then 2#8 else if decide (cpos < clq) then 0#8 else 90#8) else cpc))
    (hNAg : nAge   = (if !permit then 0#7 else if sBad then cage else if start && !cb then 0#7 else if sLive then (if !sFinalAge then cage + 1#7 else 0#7) else cage))
    (hDn  : doneB  = (sLive && sFinalAge && (cpc == 103#8) && (cii == 511#9)))
    (hTp  : tapeB  = (sLive && (cage == 0#7) && (cpc == 0#8))) :
    (stepSeqEdge serviceNetlist roms st (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) false).dffs.getD ctrl_busy_dff .x = Bit4.ofBool nBusy ∧
    (stepSeqEdge serviceNetlist roms st (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) false).dffs.getD ctrl_fault_dff .x = Bit4.ofBool nFault ∧
    dffBitsEq (stepSeqEdge serviceNetlist roms st (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) false) ctrl_pc_dffs nPc ∧
    dffBitsEq (stepSeqEdge serviceNetlist roms st (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) false) ctrl_age_dffs nAge ∧
    (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 6 .x = Bit4.ofBool doneB ∧
    (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 5188 .x = Bit4.ofBool tapeB := by
  have hw_1 := (service_seed_wires st hsh true rx).2.1
  have hCells := checkConeCells_sound serviceNetlist coreCtrlConeIndices coreCtrlConeCells
    serviceNetlist_ssa coreCtrlConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  unpack_dff_bits
  bind_dff_wires coreCtrlDffs_valid st hsh true rx
  bind_dff_wires svcTxDffs_valid st hsh true rx
  unroll_cone_2state hCells
  step_dff_2state coreCtrlDffs_valid roms st true rx
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

set_option maxHeartbeats 1200000 in
private theorem core_ctrl_step_part2 (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit start : Bool)
    (length : BitVec 8) (cached : BitVec 7)
    (rootBusy rootValid expOk divValid divBusy divFault : Bool)
    (cb cf : Bool) (cpc : BitVec 8) (cage cpos clq : BitVec 7)
    (cell : BitVec 3) (cii : BitVec 9) (cjj : BitVec 8) (ckk : BitVec 3)
    (hcb : st.dffs.getD ctrl_busy_dff .x = Bit4.ofBool cb)
    (hcf : st.dffs.getD ctrl_fault_dff .x = Bit4.ofBool cf)
    (hcpc : dffBitsEq st ctrl_pc_dffs cpc)
    (hcage : dffBitsEq st ctrl_age_dffs cage)
    (hcpos : dffBitsEq st ctrl_pos_dffs cpos)
    (hclq : dffBitsEq st ctrl_lastq_dffs clq)
    (hcell : dffBitsEq st ctrl_ell_dffs cell)
    (hcii : dffBitsEq st ctrl_ii_dffs cii)
    (hcjj : dffBitsEq st ctrl_jj_dffs cjj)
    (hckk : dffBitsEq st ctrl_kk_dffs ckk)
    (hlen : dffBitsEq st svc_length_dffs length)
    (hcac : dffBitsEq st svc_cached_dffs cached)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (h56 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 56 .x =
      Bit4.ofBool (!permit))
    (hstart : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 94 .x =
      Bit4.ofBool start)
    (h2532 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2532 .x =
      Bit4.ofBool rootBusy)
    (h2533 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2533 .x =
      Bit4.ofBool rootValid)
    (h2534 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2534 .x =
      Bit4.ofBool expOk)
    (h3865 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 3865 .x =
      Bit4.ofBool divValid)
    (h3866 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 3866 .x =
      Bit4.ofBool divBusy)
    (h3867 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 3867 .x =
      Bit4.ofBool divFault)
    (hpcLt : cpc < 104#8) (hellLt : cell < 5#3)
    (hiiLt : cii.zeroExtend 10 < pcNi cpc)
    (hjjLt : cjj.zeroExtend 10 < pcNj cpc cpos)
    (hkkLt : ckk.zeroExtend 10 < pcNk cpc)
    (hstartNotBusy : (start && cb) = false)
    (nPos nLastQ : BitVec 7) (nEll : BitVec 3) (nIi : BitVec 9) (nJj : BitVec 8) (nKk : BitVec 3)
    (sLive sFinalAge sIssue sStore sDivReady sRootReady sBadIssue sBadResult sBad sBl sKkMore sJjMore sIiMore sEndBlock : Bool) (sLastPos : BitVec 7)
    (hSLive : sLive = (cb && permit && !cf))
    (hSFinalAge : sFinalAge = pcIsFinalAge cpc cage)
    (hSIssue : sIssue = (sLive && (cage == 2#7)))
    (hSStore : sStore = (sLive && sFinalAge))
    (hSDivR : sDivReady = (permit && !divBusy && !divValid))
    (hSRootR : sRootReady = (permit && !rootBusy && !rootValid))
    (hSBadI : sBadIssue = (sIssue && ((isDivPc cpc && !sDivReady) || (isRootPc cpc && !sRootReady) || (isLutPc cpc && !expOk))))
    (hSBadR : sBadResult = (sStore && ((isDivPc cpc && (!divValid || divFault)) || (isRootPc cpc && !rootValid))))
    (hSBad : sBad = (sBadIssue || sBadResult))
    (hSBl : sBl = pcBlockLast cpc)
    (hSKkM : sKkMore = decide ((ckk.zeroExtend 10 + 1#10) < pcNk cpc))
    (hSJjM : sJjMore = decide ((cjj.zeroExtend 10 + 1#10) < pcNj cpc cpos))
    (hSIiM : sIiMore = decide ((cii.zeroExtend 10 + 1#10) < pcNi cpc))
    (hSEndB : sEndBlock = (sBl && !sKkMore && !sJjMore && !sIiMore))
    (hSLPos : sLastPos = (length - 1#8).truncate 7)
    (hNPo : nPos   = (if !permit then 0#7 else if sBad then cpos else if start && !cb then cached else if sLive && sFinalAge && sEndBlock && (cpc == 89#8) && !decide (cell < 4#3) && decide (cpos < clq) then cpos + 1#7 else cpos))
    (hNLq : nLastQ = (if !permit then 0#7 else if sBad then clq else if start && !cb then sLastPos else clq))
    (hNEl : nEll   = (if !permit then 0#3 else if sBad then cell else if start && !cb then 0#3 else if sLive && sFinalAge && sEndBlock && (cpc == 89#8) then (if decide (cell < 4#3) then cell + 1#3 else 0#3) else cell))
    (hNIi : nIi    = (if !permit then 0#9 else if sBad then cii else if start && !cb then 0#9 else if sLive && sFinalAge && sBl && !sKkMore && !sJjMore then (if sIiMore then cii + 1#9 else 0#9) else cii))
    (hNJj : nJj    = (if !permit then 0#8 else if sBad then cjj else if start && !cb then 0#8 else if sLive && sFinalAge && sBl && !sKkMore then (if sJjMore then cjj + 1#8 else 0#8) else cjj))
    (hNKk : nKk    = (if !permit then 0#3 else if sBad then ckk else if start && !cb then 0#3 else if sLive && sFinalAge && sBl then (if sKkMore then ckk + 1#3 else 0#3) else ckk)) :
    dffBitsEq (stepSeqEdge serviceNetlist roms st (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) false) ctrl_pos_dffs nPos ∧
    dffBitsEq (stepSeqEdge serviceNetlist roms st (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) false) ctrl_lastq_dffs nLastQ ∧
    dffBitsEq (stepSeqEdge serviceNetlist roms st (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) false) ctrl_ell_dffs nEll ∧
    dffBitsEq (stepSeqEdge serviceNetlist roms st (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) false) ctrl_ii_dffs nIi ∧
    dffBitsEq (stepSeqEdge serviceNetlist roms st (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) false) ctrl_jj_dffs nJj ∧
    dffBitsEq (stepSeqEdge serviceNetlist roms st (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) false) ctrl_kk_dffs nKk := by
  have hw_1 := (service_seed_wires st hsh true rx).2.1
  have hCells := checkConeCells_sound serviceNetlist coreCtrlConeIndices coreCtrlConeCells
    serviceNetlist_ssa coreCtrlConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  unpack_dff_bits
  bind_dff_wires coreCtrlDffs_valid st hsh true rx
  bind_dff_wires svcTxDffs_valid st hsh true rx
  unroll_cone_2state hCells
  step_dff_2state coreCtrlDffs_valid roms st true rx
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

/-- Direct single-cycle 2-state gate-level equivalence of all 54 `stories260k_core`
    controller DFFs + `done (wire 6)` + `tape_read (wire 5188)` inside 16,102-wire `serviceNetlist`! -/
theorem core_ctrl_step_equiv (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit start : Bool)
    (length : BitVec 8) (cached : BitVec 7)
    (rootBusy rootValid expOk divValid divBusy divFault : Bool)
    (c : CoreCtrlRegs) (hctrl : CoreCtrlHwState st c)
    (hlen : dffBitsEq st svc_length_dffs length)
    (hcac : dffBitsEq st svc_cached_dffs cached)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (h56 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 56 .x =
      Bit4.ofBool (!permit))
    (hstart : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 94 .x =
      Bit4.ofBool start)
    (h2532 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2532 .x =
      Bit4.ofBool rootBusy)
    (h2533 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2533 .x =
      Bit4.ofBool rootValid)
    (h2534 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2534 .x =
      Bit4.ofBool expOk)
    (h3865 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 3865 .x =
      Bit4.ofBool divValid)
    (h3866 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 3866 .x =
      Bit4.ofBool divBusy)
    (h3867 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 3867 .x =
      Bit4.ofBool divFault)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hkkLt : c.kk.zeroExtend 10 < pcNk c.pc)
    (hstartNotBusy : (start && c.busy) = false) :
    let c' := coreCtrlStep permit start length cached rootBusy rootValid expOk divValid divBusy divFault c
    let live := c.busy && permit && !c.fault
    CoreCtrlHwState (stepSeqEdge serviceNetlist roms st (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) false) c' ∧
    (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 6 .x = Bit4.ofBool (live && pcIsFinalAge c.pc c.age && (c.pc == 103#8) && (c.ii == 511#9)) ∧
    (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 5188 .x = Bit4.ofBool (live && (c.age == 0#7) && (c.pc == 0#8)) := by
  rcases c with ⟨cb, cf, cpc, cage, cpos, clq, cell, cii, cjj, ckk⟩
  dsimp only [CoreCtrlHwState] at hctrl
  rcases hctrl with ⟨hcb, hcf, hcpc, hcage, hcpos, hclq, hcell, hcii, hcjj, hckk⟩
  have h1 := core_ctrl_step_part1 roms st hsh rx permit start length cached
    rootBusy rootValid expOk divValid divBusy divFault
    cb cf cpc cage cpos clq cell cii cjj ckk
    hcb hcf hcpc hcage hcpos hclq hcell hcii hcjj hckk
    hlen hcac hpermit h56 hstart h2532 h2533 h2534 h3865 h3866 h3867 hpcLt hellLt hiiLt hjjLt hkkLt hstartNotBusy
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl
  have h2 := core_ctrl_step_part2 roms st hsh rx permit start length cached
    rootBusy rootValid expOk divValid divBusy divFault
    cb cf cpc cage cpos clq cell cii cjj ckk
    hcb hcf hcpc hcage hcpos hclq hcell hcii hcjj hckk
    hlen hcac hpermit h56 hstart h2532 h2533 h2534 h3865 h3866 h3867 hpcLt hellLt hiiLt hjjLt hkkLt hstartNotBusy
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl
  rcases h1 with ⟨hb, hf, hpc, hage, hdn, htp⟩
  rcases h2 with ⟨hpos, hlq, hell, hii, hjj, hkk⟩
  exact ⟨⟨hb, hf, hpc, hage, hpos, hlq, hell, hii, hjj, hkk⟩, hdn, htp⟩

/-! ## 3. All 30 Non-Weight/Non-Exp Observer Lane Enables & Issue Strobes (`coreLaneEnCone`, 317 cells) -/

set_option maxHeartbeats 800000 in
/-- Exact 1-cycle lane read/write enables + issue strobes + `kc/vc` bank-select D/CE
    (all 30 non-weight/non-exp lanes + `:done, :fast, :general, :trained`, 100% 2-state!). -/
theorem core_lane_en_equiv (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool)
    (c : CoreCtrlRegs) (hctrl : CoreCtrlHwState st c)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hkkLt : c.kk.zeroExtend 10 < pcNk c.pc) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let live := c.busy && permit && !c.fault
    let fetch := live && (c.age == 0#7)
    let issue := live && (c.age == 2#7)
    let store := live && pcIsFinalAge c.pc c.age
    let pc := c.pc
    let ellHi := c.ell.getLsbD 2
    -- Issue strobes + constants
    preW.getD 5439 .x = Bit4.ofBool (issue && isFastPc pc) ∧
    preW.getD 1187 .x = Bit4.ofBool (issue && isMultiplyPc pc && !isW10Pc pc) ∧
    preW.getD 764  .x = Bit4.ofBool (issue && isMultiplyPc pc && isW10Pc pc) ∧
    preW.getD 1241 .x = Bit4.ofBool false ∧
    -- Scalar read enables (lanes 0..8)
    preW.getD 5262 .x = Bit4.ofBool (fetch && (pc == 1#8)) ∧
    preW.getD 5357 .x = Bit4.ofBool (fetch && (pc == 3#8 || pc == 4#8 || pc == 60#8 || pc == 61#8 || pc == 91#8 || pc == 92#8)) ∧
    preW.getD 2229 .x = Bit4.ofBool (fetch && (pc == 5#8 || pc == 8#8 || pc == 62#8 || pc == 65#8 || pc == 93#8 || pc == 96#8)) ∧
    preW.getD 2225 .x = Bit4.ofBool (fetch && (pc == 7#8 || pc == 8#8 || pc == 9#8 || pc == 13#8 || pc == 17#8 || pc == 21#8 ||
      pc == 23#8 || pc == 25#8 || pc == 31#8 || pc == 33#8 || pc == 45#8 || pc == 48#8 || pc == 56#8 || pc == 58#8 ||
      pc == 64#8 || pc == 65#8 || pc == 66#8 || pc == 70#8 || pc == 74#8 || pc == 76#8 || pc == 79#8 || pc == 81#8 ||
      pc == 82#8 || pc == 87#8 || pc == 89#8 || pc == 95#8 || pc == 96#8 || pc == 97#8)) ∧
    preW.getD 5271 .x = Bit4.ofBool (fetch && (pc == 26#8 || pc == 28#8 || pc == 34#8 || pc == 36#8 || pc == 79#8 || pc == 82#8 || pc == 83#8)) ∧
    preW.getD 5272 .x = Bit4.ofBool (fetch && (pc == 27#8 || pc == 29#8 || pc == 35#8 || pc == 37#8)) ∧
    preW.getD 5273 .x = Bit4.ofBool (fetch && (pc == 77#8 || pc == 80#8)) ∧
    preW.getD 2224 .x = Bit4.ofBool (fetch && (pc == 102#8 || pc == 103#8)) ∧
    preW.getD 2223 .x = Bit4.ofBool (fetch && (pc == 102#8)) ∧
    -- Scalar write enables (lanes 0..8)
    preW.getD 5327 .x = Bit4.ofBool (store && (pc == 0#8)) ∧
    preW.getD 1167 .x = Bit4.ofBool (store && (pc == 2#8 || pc == 3#8 || pc == 59#8 || pc == 60#8 || pc == 90#8 || pc == 91#8)) ∧
    preW.getD 5335 .x = Bit4.ofBool (store && (pc == 4#8 || pc == 5#8 || pc == 61#8 || pc == 62#8 || pc == 92#8 || pc == 93#8)) ∧
    preW.getD 1172 .x = Bit4.ofBool (store && (pc == 6#8 || pc == 7#8 || pc == 8#8 || pc == 12#8 || pc == 16#8 || pc == 20#8 ||
      pc == 22#8 || pc == 24#8 || pc == 30#8 || pc == 32#8 || pc == 44#8 || pc == 47#8 || pc == 55#8 || pc == 57#8 ||
      pc == 63#8 || pc == 64#8 || pc == 65#8 || pc == 69#8 || pc == 73#8 || pc == 75#8 || pc == 77#8 || pc == 80#8 ||
      pc == 81#8 || pc == 86#8 || pc == 88#8 || pc == 94#8 || pc == 95#8 || pc == 96#8)) ∧
    preW.getD 1176 .x = Bit4.ofBool (store && (pc == 23#8 || pc == 26#8 || pc == 31#8 || pc == 34#8 || pc == 78#8 || pc == 79#8 || pc == 82#8)) ∧
    preW.getD 1180 .x = Bit4.ofBool (store && (pc == 25#8 || pc == 27#8 || pc == 33#8 || pc == 35#8)) ∧
    preW.getD 5336 .x = Bit4.ofBool (store && (pc == 76#8)) ∧
    preW.getD 1184 .x = Bit4.ofBool (store && (pc == 100#8 || pc == 103#8)) ∧
    preW.getD 5334 .x = Bit4.ofBool (store && (pc == 101#8 || pc == 102#8)) ∧
    -- Scratch RAM read enables (lanes 9..22)
    preW.getD 5364 .x = Bit4.ofBool (fetch && (pc == 3#8 || pc == 6#8 || pc == 57#8 || pc == 60#8 || pc == 63#8 || pc == 88#8 || pc == 91#8 || pc == 94#8)) ∧
    preW.getD 5270 .x = Bit4.ofBool (fetch && (pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 68#8 || pc == 72#8 || pc == 99#8)) ∧
    preW.getD 1950 .x = Bit4.ofBool (fetch && (pc == 11#8 || pc == 12#8 || pc == 22#8 || pc == 23#8 || pc == 24#8 || pc == 25#8 || pc == 43#8)) ∧
    preW.getD 1954 .x = Bit4.ofBool (fetch && (pc == 15#8 || pc == 16#8 || pc == 30#8 || pc == 31#8 || pc == 32#8 || pc == 33#8 || pc == 38#8)) ∧
    preW.getD 5277 .x = Bit4.ofBool (fetch && (pc == 19#8 || pc == 20#8 || pc == 39#8)) ∧
    preW.getD 1957 .x = Bit4.ofBool (fetch && (pc == 54#8 || pc == 55#8 || pc == 57#8 || pc == 85#8 || pc == 86#8 || pc == 88#8)) ∧
    preW.getD 5276 .x = Bit4.ofBool (fetch && (pc == 43#8 || pc == 44#8 || pc == 46#8 || pc == 47#8)) ∧
    preW.getD 5275 .x = Bit4.ofBool (fetch && (pc == 49#8 || pc == 51#8)) ∧
    preW.getD 5274 .x = Bit4.ofBool (fetch && (pc == 46#8 || pc == 47#8)) ∧
    preW.getD 5278 .x = Bit4.ofBool (fetch && (pc == 49#8 || pc == 52#8)) ∧
    preW.getD 5325 .x = Bit4.ofBool (fetch && (pc == 51#8 || pc == 52#8 || pc == 54#8)) ∧
    preW.getD 5319 .x = Bit4.ofBool (fetch && (pc == 68#8 || pc == 69#8 || pc == 75#8 || pc == 77#8 || pc == 78#8 || pc == 85#8)) ∧
    preW.getD 5356 .x = Bit4.ofBool (fetch && (pc == 72#8 || pc == 73#8 || pc == 78#8)) ∧
    preW.getD 1974 .x = Bit4.ofBool (fetch && (pc == 99#8 || pc == 100#8 || pc == 102#8 || pc == 103#8)) ∧
    -- Scratch RAM write enables (lanes 9..22)
    preW.getD 5328 .x = Bit4.ofBool (store && (pc == 1#8 || pc == 58#8 || pc == 89#8)) ∧
    preW.getD 5195 .x = Bit4.ofBool (store && (pc == 9#8 || pc == 66#8 || pc == 97#8)) ∧
    preW.getD 5331 .x = Bit4.ofBool (store && (pc == 10#8 || pc == 11#8 || pc == 13#8 || pc == 28#8 || pc == 29#8)) ∧
    preW.getD 5329 .x = Bit4.ofBool (store && (pc == 14#8 || pc == 15#8 || pc == 17#8 || pc == 36#8 || pc == 37#8)) ∧
    preW.getD 5187 .x = Bit4.ofBool (store && (pc == 18#8 || pc == 19#8 || pc == 21#8)) ∧
    preW.getD 5330 .x = Bit4.ofBool (store && (pc == 53#8 || pc == 54#8 || pc == 56#8 || pc == 84#8 || pc == 85#8 || pc == 87#8)) ∧
    preW.getD 5224 .x = Bit4.ofBool (store && (pc == 42#8 || pc == 43#8 || pc == 45#8)) ∧
    preW.getD 5326 .x = Bit4.ofBool (store && (pc == 48#8)) ∧
    preW.getD 5175 .x = Bit4.ofBool (store && (pc == 40#8 || pc == 46#8)) ∧
    preW.getD 2121 .x = Bit4.ofBool (store && (pc == 41#8 || pc == 49#8)) ∧
    preW.getD 5170 .x = Bit4.ofBool (store && (pc == 50#8 || pc == 51#8 || pc == 52#8)) ∧
    preW.getD 5332 .x = Bit4.ofBool (store && (pc == 67#8 || pc == 68#8 || pc == 70#8 || pc == 83#8)) ∧
    preW.getD 5214 .x = Bit4.ofBool (store && (pc == 71#8 || pc == 72#8 || pc == 74#8)) ∧
    preW.getD 5333 .x = Bit4.ofBool (store && (pc == 98#8 || pc == 99#8)) ∧
    -- KV cache bank enables (lanes 23..26) + rotary read (lane 43) + tape read (lane 46)
    preW.getD 545  .x = Bit4.ofBool (fetch && (pc == 43#8)) ∧
    preW.getD 548  .x = Bit4.ofBool (fetch && (pc == 51#8)) ∧
    preW.getD 543  .x = Bit4.ofBool (fetch && (pc == 43#8) && !ellHi) ∧
    preW.getD 546  .x = Bit4.ofBool (fetch && (pc == 43#8) && ellHi) ∧
    preW.getD 5294 .x = Bit4.ofBool (store && (pc == 38#8) && !ellHi) ∧
    preW.getD 5293 .x = Bit4.ofBool (store && (pc == 38#8) && ellHi) ∧
    preW.getD 547  .x = Bit4.ofBool (fetch && (pc == 51#8) && !ellHi) ∧
    preW.getD 549  .x = Bit4.ofBool (fetch && (pc == 51#8) && ellHi) ∧
    preW.getD 5261 .x = Bit4.ofBool (store && (pc == 39#8) && !ellHi) ∧
    preW.getD 5259 .x = Bit4.ofBool (store && (pc == 39#8) && ellHi) ∧
    preW.getD 5235 .x = Bit4.ofBool (fetch && (pc == 22#8 || pc == 23#8 || pc == 24#8 || pc == 25#8 ||
      pc == 30#8 || pc == 31#8 || pc == 32#8 || pc == 33#8)) ∧
    preW.getD 5188 .x = Bit4.ofBool (fetch && (pc == 0#8)) ∧
    -- `kc_selected` / `vc_selected` next state (capture `ell[2]` when reading `kc`/`vc`, else hold!)
    ((fetch && (pc == 43#8)) = true →
      (stepSeqEdge serviceNetlist roms st preW false).dffs.getD kc_selected_dff .x = Bit4.ofBool ellHi) ∧
    ((fetch && (pc == 51#8)) = true →
      (stepSeqEdge serviceNetlist roms st preW false).dffs.getD vc_selected_dff .x = Bit4.ofBool ellHi) := by
  intro preW live fetch issue store pc ellHi
  rcases hctrl with ⟨hcb, hcf, hcpc, hcage, hcpos, hclq, hcell, hcii, hcjj, hckk⟩
  have hw_1 := (service_seed_wires st hsh true rx).2.1
  have hCells := checkConeCells_sound serviceNetlist coreLaneEnConeIndices coreLaneEnConeCells
    serviceNetlist_ssa coreLaneEnConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  -- Prove all combinational wires + `544` (when `pc == 43 || pc == 51`) in one fast 2-state SAT query!
  have hWires :
      preW.getD 5439 .x = Bit4.ofBool (issue && isFastPc pc) ∧
      preW.getD 1187 .x = Bit4.ofBool (issue && isMultiplyPc pc && !isW10Pc pc) ∧
      preW.getD 764  .x = Bit4.ofBool (issue && isMultiplyPc pc && isW10Pc pc) ∧
      preW.getD 1241 .x = Bit4.ofBool false ∧
      preW.getD 5262 .x = Bit4.ofBool (fetch && (pc == 1#8)) ∧
      preW.getD 5357 .x = Bit4.ofBool (fetch && (pc == 3#8 || pc == 4#8 || pc == 60#8 || pc == 61#8 || pc == 91#8 || pc == 92#8)) ∧
      preW.getD 2229 .x = Bit4.ofBool (fetch && (pc == 5#8 || pc == 8#8 || pc == 62#8 || pc == 65#8 || pc == 93#8 || pc == 96#8)) ∧
      preW.getD 2225 .x = Bit4.ofBool (fetch && (pc == 7#8 || pc == 8#8 || pc == 9#8 || pc == 13#8 || pc == 17#8 || pc == 21#8 ||
        pc == 23#8 || pc == 25#8 || pc == 31#8 || pc == 33#8 || pc == 45#8 || pc == 48#8 || pc == 56#8 || pc == 58#8 ||
        pc == 64#8 || pc == 65#8 || pc == 66#8 || pc == 70#8 || pc == 74#8 || pc == 76#8 || pc == 79#8 || pc == 81#8 ||
        pc == 82#8 || pc == 87#8 || pc == 89#8 || pc == 95#8 || pc == 96#8 || pc == 97#8)) ∧
      preW.getD 5271 .x = Bit4.ofBool (fetch && (pc == 26#8 || pc == 28#8 || pc == 34#8 || pc == 36#8 || pc == 79#8 || pc == 82#8 || pc == 83#8)) ∧
      preW.getD 5272 .x = Bit4.ofBool (fetch && (pc == 27#8 || pc == 29#8 || pc == 35#8 || pc == 37#8)) ∧
      preW.getD 5273 .x = Bit4.ofBool (fetch && (pc == 77#8 || pc == 80#8)) ∧
      preW.getD 2224 .x = Bit4.ofBool (fetch && (pc == 102#8 || pc == 103#8)) ∧
      preW.getD 2223 .x = Bit4.ofBool (fetch && (pc == 102#8)) ∧
      preW.getD 5327 .x = Bit4.ofBool (store && (pc == 0#8)) ∧
      preW.getD 1167 .x = Bit4.ofBool (store && (pc == 2#8 || pc == 3#8 || pc == 59#8 || pc == 60#8 || pc == 90#8 || pc == 91#8)) ∧
      preW.getD 5335 .x = Bit4.ofBool (store && (pc == 4#8 || pc == 5#8 || pc == 61#8 || pc == 62#8 || pc == 92#8 || pc == 93#8)) ∧
      preW.getD 1172 .x = Bit4.ofBool (store && (pc == 6#8 || pc == 7#8 || pc == 8#8 || pc == 12#8 || pc == 16#8 || pc == 20#8 ||
        pc == 22#8 || pc == 24#8 || pc == 30#8 || pc == 32#8 || pc == 44#8 || pc == 47#8 || pc == 55#8 || pc == 57#8 ||
        pc == 63#8 || pc == 64#8 || pc == 65#8 || pc == 69#8 || pc == 73#8 || pc == 75#8 || pc == 77#8 || pc == 80#8 ||
        pc == 81#8 || pc == 86#8 || pc == 88#8 || pc == 94#8 || pc == 95#8 || pc == 96#8)) ∧
      preW.getD 1176 .x = Bit4.ofBool (store && (pc == 23#8 || pc == 26#8 || pc == 31#8 || pc == 34#8 || pc == 78#8 || pc == 79#8 || pc == 82#8)) ∧
      preW.getD 1180 .x = Bit4.ofBool (store && (pc == 25#8 || pc == 27#8 || pc == 33#8 || pc == 35#8)) ∧
      preW.getD 5336 .x = Bit4.ofBool (store && (pc == 76#8)) ∧
      preW.getD 1184 .x = Bit4.ofBool (store && (pc == 100#8 || pc == 103#8)) ∧
      preW.getD 5334 .x = Bit4.ofBool (store && (pc == 101#8 || pc == 102#8)) ∧
      preW.getD 5364 .x = Bit4.ofBool (fetch && (pc == 3#8 || pc == 6#8 || pc == 57#8 || pc == 60#8 || pc == 63#8 || pc == 88#8 || pc == 91#8 || pc == 94#8)) ∧
      preW.getD 5270 .x = Bit4.ofBool (fetch && (pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 68#8 || pc == 72#8 || pc == 99#8)) ∧
      preW.getD 1950 .x = Bit4.ofBool (fetch && (pc == 11#8 || pc == 12#8 || pc == 22#8 || pc == 23#8 || pc == 24#8 || pc == 25#8 || pc == 43#8)) ∧
      preW.getD 1954 .x = Bit4.ofBool (fetch && (pc == 15#8 || pc == 16#8 || pc == 30#8 || pc == 31#8 || pc == 32#8 || pc == 33#8 || pc == 38#8)) ∧
      preW.getD 5277 .x = Bit4.ofBool (fetch && (pc == 19#8 || pc == 20#8 || pc == 39#8)) ∧
      preW.getD 1957 .x = Bit4.ofBool (fetch && (pc == 54#8 || pc == 55#8 || pc == 57#8 || pc == 85#8 || pc == 86#8 || pc == 88#8)) ∧
      preW.getD 5276 .x = Bit4.ofBool (fetch && (pc == 43#8 || pc == 44#8 || pc == 46#8 || pc == 47#8)) ∧
      preW.getD 5275 .x = Bit4.ofBool (fetch && (pc == 49#8 || pc == 51#8)) ∧
      preW.getD 5274 .x = Bit4.ofBool (fetch && (pc == 46#8 || pc == 47#8)) ∧
      preW.getD 5278 .x = Bit4.ofBool (fetch && (pc == 49#8 || pc == 52#8)) ∧
      preW.getD 5325 .x = Bit4.ofBool (fetch && (pc == 51#8 || pc == 52#8 || pc == 54#8)) ∧
      preW.getD 5319 .x = Bit4.ofBool (fetch && (pc == 68#8 || pc == 69#8 || pc == 75#8 || pc == 77#8 || pc == 78#8 || pc == 85#8)) ∧
      preW.getD 5356 .x = Bit4.ofBool (fetch && (pc == 72#8 || pc == 73#8 || pc == 78#8)) ∧
      preW.getD 1974 .x = Bit4.ofBool (fetch && (pc == 99#8 || pc == 100#8 || pc == 102#8 || pc == 103#8)) ∧
      preW.getD 5328 .x = Bit4.ofBool (store && (pc == 1#8 || pc == 58#8 || pc == 89#8)) ∧
      preW.getD 5195 .x = Bit4.ofBool (store && (pc == 9#8 || pc == 66#8 || pc == 97#8)) ∧
      preW.getD 5331 .x = Bit4.ofBool (store && (pc == 10#8 || pc == 11#8 || pc == 13#8 || pc == 28#8 || pc == 29#8)) ∧
      preW.getD 5329 .x = Bit4.ofBool (store && (pc == 14#8 || pc == 15#8 || pc == 17#8 || pc == 36#8 || pc == 37#8)) ∧
      preW.getD 5187 .x = Bit4.ofBool (store && (pc == 18#8 || pc == 19#8 || pc == 21#8)) ∧
      preW.getD 5330 .x = Bit4.ofBool (store && (pc == 53#8 || pc == 54#8 || pc == 56#8 || pc == 84#8 || pc == 85#8 || pc == 87#8)) ∧
      preW.getD 5224 .x = Bit4.ofBool (store && (pc == 42#8 || pc == 43#8 || pc == 45#8)) ∧
      preW.getD 5326 .x = Bit4.ofBool (store && (pc == 48#8)) ∧
      preW.getD 5175 .x = Bit4.ofBool (store && (pc == 40#8 || pc == 46#8)) ∧
      preW.getD 2121 .x = Bit4.ofBool (store && (pc == 41#8 || pc == 49#8)) ∧
      preW.getD 5170 .x = Bit4.ofBool (store && (pc == 50#8 || pc == 51#8 || pc == 52#8)) ∧
      preW.getD 5332 .x = Bit4.ofBool (store && (pc == 67#8 || pc == 68#8 || pc == 70#8 || pc == 83#8)) ∧
      preW.getD 5214 .x = Bit4.ofBool (store && (pc == 71#8 || pc == 72#8 || pc == 74#8)) ∧
      preW.getD 5333 .x = Bit4.ofBool (store && (pc == 98#8 || pc == 99#8)) ∧
      preW.getD 545  .x = Bit4.ofBool (fetch && (pc == 43#8)) ∧
      preW.getD 548  .x = Bit4.ofBool (fetch && (pc == 51#8)) ∧
      preW.getD 543  .x = Bit4.ofBool (fetch && (pc == 43#8) && !ellHi) ∧
      preW.getD 546  .x = Bit4.ofBool (fetch && (pc == 43#8) && ellHi) ∧
      preW.getD 5294 .x = Bit4.ofBool (store && (pc == 38#8) && !ellHi) ∧
      preW.getD 5293 .x = Bit4.ofBool (store && (pc == 38#8) && ellHi) ∧
      preW.getD 547  .x = Bit4.ofBool (fetch && (pc == 51#8) && !ellHi) ∧
      preW.getD 549  .x = Bit4.ofBool (fetch && (pc == 51#8) && ellHi) ∧
      preW.getD 5261 .x = Bit4.ofBool (store && (pc == 39#8) && !ellHi) ∧
      preW.getD 5259 .x = Bit4.ofBool (store && (pc == 39#8) && ellHi) ∧
      preW.getD 5235 .x = Bit4.ofBool (fetch && (pc == 22#8 || pc == 23#8 || pc == 24#8 || pc == 25#8 ||
        pc == 30#8 || pc == 31#8 || pc == 32#8 || pc == 33#8)) ∧
      preW.getD 5188 .x = Bit4.ofBool (fetch && (pc == 0#8)) ∧
      ofDual ellHi (pc == 43#8 || pc == 51#8) ≤ preW.getD 544 .x := by
    dsimp only [preW]
    clear preW
    unpack_dff_bits
    bind_dff_wires coreCtrlDffs_valid st hsh true rx
    unroll_cone_2state hCells
    reduce_bit_goals
    clear_netlist_hyps
    rcases c with ⟨cb, cf, cpc, cage, cpos, clq, cell, cii, cjj, ckk⟩
    dsimp only [live, fetch, issue, store, pc, ellHi] at hpcLt hellLt hiiLt hjjLt hkkLt ⊢
    clear live fetch issue store pc ellHi
    bv_decide
  -- Extract `kc_selected` and `vc_selected` DFF captures from `hWires`
  have h1241 : preW.getD 1241 .x = Bit4.ofBool false := hWires.2.2.2.1
  have h545 : preW.getD 545 .x = Bit4.ofBool (fetch && (pc == 43#8)) :=
    hWires.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h548 : preW.getD 548 .x = Bit4.ofBool (fetch && (pc == 51#8)) :=
    hWires.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h544 : ofDual ellHi (pc == 43#8 || pc == 51#8) ≤ preW.getD 544 .x :=
    hWires.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hKcSel : (fetch && (pc == 43#8)) = true →
      (stepSeqEdge serviceNetlist roms st preW false).dffs.getD kc_selected_dff .x = Bit4.ofBool ellHi := by
    intro hf
    have hpc43 : (pc == 43#8) = true := (Bool.and_eq_true _ _).mp hf |>.2
    have h544Eq : preW.getD 544 .x = Bit4.ofBool ellHi := by
      have ht := h544; rw [hpc43, Bool.true_or] at ht; exact eq_of_ofDual_le ht
    have h545T : preW.getD 545 .x = Bit4.ofBool true := by rw [h545, hf]
    have hn := dffSpec_next coreBankSelDffs coreBankSelDffs_valid 4 (by decide) roms st preW
    have hsp : coreBankSelDffs[4]'(by decide) = { idx := 1285, kind := .dffre, q := 3675, d := 544, ce := 545, ctrl := 1241 } := rfl
    dsimp only at hn; rw [hsp] at hn; dsimp only at hn
    rw [h1241, h545T, h544Eq] at hn
    cases hb : ellHi <;> (rw [hb] at hn; exact hn)
  have hVcSel : (fetch && (pc == 51#8)) = true →
      (stepSeqEdge serviceNetlist roms st preW false).dffs.getD vc_selected_dff .x = Bit4.ofBool ellHi := by
    intro hf
    have hpc51 : (pc == 51#8) = true := (Bool.and_eq_true _ _).mp hf |>.2
    have h544Eq : preW.getD 544 .x = Bit4.ofBool ellHi := by
      have ht := h544; rw [hpc51, Bool.or_true] at ht; exact eq_of_ofDual_le ht
    have h548T : preW.getD 548 .x = Bit4.ofBool true := by rw [h548, hf]
    have hn := dffSpec_next coreBankSelDffs coreBankSelDffs_valid 5 (by decide) roms st preW
    have hsp : coreBankSelDffs[5]'(by decide) = { idx := 1286, kind := .dffre, q := 3672, d := 544, ce := 548, ctrl := 1241 } := rfl
    dsimp only at hn; rw [hsp] at hn; dsimp only at hn
    rw [h1241, h548T, h544Eq] at hn
    cases hb : ellHi <;> (rw [hb] at hn; exact hn)
  -- Re-package all 62 combinational wire equalities + `hKcSel` + `hVcSel`
  rcases hWires with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20,
    w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40,
    w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52, w53, w54, w55, w56, w57, w58, w59, w60, w61, w62, _⟩
  exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20,
    w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40,
    w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52, w53, w54, w55, w56, w57, w58, w59, w60, w61, w62,
    hKcSel, hVcSel⟩

/-! ## 4. All Non-Weight/Non-Exp Observer Lane Addresses (`coreLaneAddrCone`, 361 cells) -/

abbrev xRaWires : Array Nat := #[5363, 5362, 5361, 5360, 5359, 5358]
abbrev xWaWires : Array Nat := #[2204, 2206, 2207, 2208, 2209, 2210]
abbrev nRaWires : Array Nat := #[5269, 5268, 5267, 5266, 5265, 5264]
abbrev nWaWires : Array Nat := #[5194, 5193, 5192, 5191, 5190, 5189]
abbrev qRaWires : Array Nat := #[1322, 1319, 1315, 5442, 5441, 1312]
abbrev qWaWires : Array Nat := #[2003, 2002, 2001, 2000, 1999, 1996]
abbrev kRaWires : Array Nat := #[2011, 2010, 2009, 2008, 2005]
abbrev kWaWires : Array Nat := #[2018, 2017, 2016, 2015, 2012]
abbrev vRaWires : Array Nat := #[2198, 2200, 2201, 2202, 2203]
abbrev vWaWires : Array Nat := #[5186, 5185, 5184, 5183, 5182]
abbrev outRaWires : Array Nat := #[2192, 2193, 2194, 2195, 2196, 2197]
abbrev outWaWires : Array Nat := #[2185, 2187, 2188, 2189, 2190, 2191]
abbrev scoreRaWires : Array Nat := #[5409, 5410, 5411, 5412, 5413, 5414, 5415, 1965, 1964, 1960]
abbrev scoreWaWires : Array Nat := #[5223, 5222, 5221, 5220, 5219, 5218, 5217, 1969, 1968, 1966]
abbrev probRaWires : Array Nat := #[2126, 2127, 2128, 2129, 2130, 2131, 2132, 1973, 1972, 1970]
abbrev probWaWires : Array Nat := #[5232, 5231, 5230, 5229, 5228, 5227, 5226, 5225, 2182, 2184]
abbrev maxRaWires : Array Nat := #[2122, 2124, 2125]
abbrev maxWaWires : Array Nat := #[5178, 5177, 5176]
abbrev sumRaWires : Array Nat := #[2023, 2022, 2020]
abbrev sumWaWires : Array Nat := #[2116, 2119, 2120]
abbrev attRaWires : Array Nat := #[1335, 1332, 1329, 5440, 1325, 5320]
abbrev attWaWires : Array Nat := #[2030, 2029, 2028, 2026, 2024, 5397]
abbrev gateRaWires : Array Nat := #[2039, 2038, 2037, 2036, 2035, 2034, 2033, 2031]
abbrev gateWaWires : Array Nat := #[2173, 2175, 2176, 2177, 2178, 2179, 2180, 2181]
abbrev upRaWires : Array Nat := #[5355, 5354, 5353, 5352, 5351, 5350, 5349, 5348]
abbrev upWaWires : Array Nat := #[5213, 5212, 5211, 5210, 5209, 5208, 5207, 5206]
abbrev logitRaWires : Array Nat := #[5408, 5407, 5406, 5405, 5404, 5403, 5402, 5401, 5400]
abbrev logitWaWires : Array Nat := #[2106, 2108, 2109, 2110, 2111, 2112, 2113, 2114, 2115]
abbrev kcRaWires : Array Nat := #[1324, 1321, 1318, 5347, 5346, 5345, 5344, 5343, 5342, 5341, 5340, 5339, 5338, 5337]
abbrev kcWaWires : Array Nat := #[5292, 5291, 5290, 5289, 5288, 5287, 5286, 5285, 5284, 5283, 5282, 5281, 5280, 5279]
abbrev vcRaWires : Array Nat := #[1337, 1334, 1331, 5317, 5316, 5314, 5312, 5310, 5308, 5306, 5304, 5302, 5300, 5298]
abbrev vcWaWires : Array Nat := #[5258, 5257, 5256, 5255, 5254, 5252, 5250, 5248, 5246, 5244, 5242, 5240, 5238, 5236]
abbrev rotaryRaWires : Array Nat := #[1270, 1267, 951, 952, 947, 5174, 940, 936, 932, 550]

/-- Exact lane read/write address specs (matching `schedule.svh` when each lane's PC is active). -/
abbrev xRaSpec (c : CoreCtrlRegs) : BitVec 6 := c.ii.truncate 6
abbrev xWaSpec (c : CoreCtrlRegs) : BitVec 6 := c.ii.truncate 6
abbrev nRaSpec (c : CoreCtrlRegs) : BitVec 6 := c.jj.truncate 6
abbrev nWaSpec (c : CoreCtrlRegs) : BitVec 6 := c.ii.truncate 6
abbrev qRaSpec (c : CoreCtrlRegs) : BitVec 6 :=
  if c.pc == 22#8 || c.pc == 24#8 then (c.ii.truncate 6) <<< 1
  else if c.pc == 23#8 || c.pc == 25#8 then ((c.ii.truncate 6) <<< 1) + 1#6
  else if c.pc == 43#8 then ((c.ii.truncate 6) <<< 3) + c.kk.zeroExtend 6
  else c.ii.truncate 6
abbrev qWaSpec (c : CoreCtrlRegs) : BitVec 6 :=
  if c.pc == 28#8 then (c.ii.truncate 6) <<< 1
  else if c.pc == 29#8 then ((c.ii.truncate 6) <<< 1) + 1#6
  else c.ii.truncate 6
abbrev kRaSpec (c : CoreCtrlRegs) : BitVec 5 :=
  if c.pc == 30#8 || c.pc == 32#8 then (c.ii.truncate 5) <<< 1
  else if c.pc == 31#8 || c.pc == 33#8 then ((c.ii.truncate 5) <<< 1) + 1#5
  else c.ii.truncate 5
abbrev kWaSpec (c : CoreCtrlRegs) : BitVec 5 :=
  if c.pc == 36#8 then (c.ii.truncate 5) <<< 1
  else if c.pc == 37#8 then ((c.ii.truncate 5) <<< 1) + 1#5
  else c.ii.truncate 5
abbrev vRaSpec (c : CoreCtrlRegs) : BitVec 5 := c.ii.truncate 5
abbrev vWaSpec (c : CoreCtrlRegs) : BitVec 5 := c.ii.truncate 5
abbrev outRaSpec (c : CoreCtrlRegs) : BitVec 6 := c.ii.truncate 6
abbrev outWaSpec (c : CoreCtrlRegs) : BitVec 6 := c.ii.truncate 6
abbrev scoreRaSpec (c : CoreCtrlRegs) : BitVec 10 := ((c.ii.truncate 3) ++ (c.jj.truncate 7))
abbrev scoreWaSpec (c : CoreCtrlRegs) : BitVec 10 := ((c.ii.truncate 3) ++ (c.jj.truncate 7))
abbrev probRaSpec (c : CoreCtrlRegs) : BitVec 10 := ((c.ii.truncate 3) ++ (c.jj.truncate 7))
abbrev probWaSpec (c : CoreCtrlRegs) : BitVec 10 := ((c.ii.truncate 3) ++ (c.jj.truncate 7))
abbrev maxRaSpec (c : CoreCtrlRegs) : BitVec 3 := c.ii.truncate 3
abbrev maxWaSpec (c : CoreCtrlRegs) : BitVec 3 := c.ii.truncate 3
abbrev sumRaSpec (c : CoreCtrlRegs) : BitVec 3 :=
  if c.pc == 52#8 then c.ii.extractLsb' 3 3 else c.ii.truncate 3
abbrev sumWaSpec (c : CoreCtrlRegs) : BitVec 3 := c.ii.truncate 3
abbrev attRaSpec (c : CoreCtrlRegs) : BitVec 6 :=
  if c.pc == 51#8 then ((c.ii.truncate 6) <<< 3) + c.kk.zeroExtend 6
  else if c.pc == 54#8 then c.jj.truncate 6
  else c.ii.truncate 6
abbrev attWaSpec (c : CoreCtrlRegs) : BitVec 6 :=
  if c.pc == 51#8 then ((c.ii.truncate 6) <<< 3) + c.kk.zeroExtend 6
  else c.ii.truncate 6
abbrev gateRaSpec (c : CoreCtrlRegs) : BitVec 8 :=
  if c.pc == 85#8 then c.jj else c.ii.truncate 8
abbrev gateWaSpec (c : CoreCtrlRegs) : BitVec 8 := c.ii.truncate 8
abbrev upRaSpec (c : CoreCtrlRegs) : BitVec 8 := c.ii.truncate 8
abbrev upWaSpec (c : CoreCtrlRegs) : BitVec 8 := c.ii.truncate 8
abbrev logitRaSpec (c : CoreCtrlRegs) : BitVec 9 :=
  if c.pc == 100#8 then 0#9 else c.ii
abbrev logitWaSpec (c : CoreCtrlRegs) : BitVec 9 := c.ii
abbrev kvRa14Spec (c : CoreCtrlRegs) : BitVec 14 :=
  (c.ell.truncate 2) ++ (c.jj.truncate 7) ++ (c.ii.extractLsb' 1 2) ++ c.kk
abbrev kvWa14Spec (c : CoreCtrlRegs) : BitVec 14 :=
  (c.ell.truncate 2) ++ c.pos ++ (c.ii.truncate 5)
abbrev rotaryRaSpec (c : CoreCtrlRegs) : BitVec 10 :=
  let isSin := c.pc == 23#8 || c.pc == 24#8 || c.pc == 31#8 || c.pc == 32#8
  BitVec.ofBool isSin ++ c.pos ++ c.ii.truncate 2

set_option maxHeartbeats 800000 in
/-- Exact gate-level equivalence of ALL non-weight/non-exp/non-tape observer lane addresses
    (`ra` when reading, `wa` on ALL cycles of the write PC so `recoverPhysicalDestination` at
    `age = 2` AND `write` at `store` are both proved!). -/
theorem core_lane_addr_equiv (st : CircuitState) (hsh : StateShape serviceNetlist st) (rx : Bool)
    (c : CoreCtrlRegs) (hctrl : CoreCtrlHwState st c)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hkkLt : c.kk.zeroExtend 10 < pcNk c.pc) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let pc := c.pc
    wireBitsDual preW xRaWires (xRaSpec c) (pc == 3#8 || pc == 6#8 || pc == 57#8 || pc == 60#8 || pc == 63#8 || pc == 88#8 || pc == 91#8 || pc == 94#8) ∧
    wireBitsDual preW xWaWires (xWaSpec c) (pc == 1#8 || pc == 58#8 || pc == 89#8) ∧
    wireBitsDual preW nRaWires (nRaSpec c) (pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 68#8 || pc == 72#8 || pc == 99#8) ∧
    wireBitsDual preW nWaWires (nWaSpec c) (pc == 9#8 || pc == 66#8 || pc == 97#8) ∧
    wireBitsDual preW qRaWires (qRaSpec c) (pc == 11#8 || pc == 12#8 || pc == 22#8 || pc == 23#8 || pc == 24#8 || pc == 25#8 || pc == 43#8) ∧
    wireBitsDual preW qWaWires (qWaSpec c) (pc == 10#8 || pc == 11#8 || pc == 13#8 || pc == 28#8 || pc == 29#8) ∧
    wireBitsDual preW kRaWires (kRaSpec c) (pc == 15#8 || pc == 16#8 || pc == 30#8 || pc == 31#8 || pc == 32#8 || pc == 33#8 || pc == 38#8) ∧
    wireBitsDual preW kWaWires (kWaSpec c) (pc == 14#8 || pc == 15#8 || pc == 17#8 || pc == 36#8 || pc == 37#8) ∧
    wireBitsDual preW vRaWires (vRaSpec c) (pc == 19#8 || pc == 20#8 || pc == 39#8) ∧
    wireBitsDual preW vWaWires (vWaSpec c) (pc == 18#8 || pc == 19#8 || pc == 21#8) ∧
    wireBitsDual preW outRaWires (outRaSpec c) (pc == 54#8 || pc == 55#8 || pc == 57#8 || pc == 85#8 || pc == 86#8 || pc == 88#8) ∧
    wireBitsDual preW outWaWires (outWaSpec c) (pc == 53#8 || pc == 54#8 || pc == 56#8 || pc == 84#8 || pc == 85#8 || pc == 87#8) ∧
    wireBitsDual preW scoreRaWires (scoreRaSpec c) (pc == 43#8 || pc == 44#8 || pc == 46#8 || pc == 47#8) ∧
    wireBitsDual preW scoreWaWires (scoreWaSpec c) (pc == 42#8 || pc == 43#8 || pc == 45#8) ∧
    wireBitsDual preW probRaWires (probRaSpec c) (pc == 49#8 || pc == 51#8) ∧
    wireBitsDual preW probWaWires (probWaSpec c) (pc == 48#8) ∧
    wireBitsDual preW maxRaWires (maxRaSpec c) (pc == 46#8 || pc == 47#8) ∧
    wireBitsDual preW maxWaWires (maxWaSpec c) (pc == 40#8 || pc == 46#8) ∧
    wireBitsDual preW sumRaWires (sumRaSpec c) (pc == 49#8 || pc == 52#8) ∧
    wireBitsDual preW sumWaWires (sumWaSpec c) (pc == 41#8 || pc == 49#8) ∧
    wireBitsDual preW attRaWires (attRaSpec c) (pc == 51#8 || pc == 52#8 || pc == 54#8) ∧
    wireBitsDual preW attWaWires (attWaSpec c) (pc == 50#8 || pc == 51#8 || pc == 52#8) ∧
    wireBitsDual preW gateRaWires (gateRaSpec c) (pc == 68#8 || pc == 69#8 || pc == 75#8 || pc == 77#8 || pc == 78#8 || pc == 85#8) ∧
    wireBitsDual preW gateWaWires (gateWaSpec c) (pc == 67#8 || pc == 68#8 || pc == 70#8 || pc == 83#8) ∧
    wireBitsDual preW upRaWires (upRaSpec c) (pc == 72#8 || pc == 73#8 || pc == 78#8) ∧
    wireBitsDual preW upWaWires (upWaSpec c) (pc == 71#8 || pc == 72#8 || pc == 74#8) ∧
    wireBitsDual preW logitRaWires (logitRaSpec c) (pc == 99#8 || pc == 100#8 || pc == 102#8 || pc == 103#8) ∧
    wireBitsDual preW logitWaWires (logitWaSpec c) (pc == 98#8 || pc == 99#8) ∧
    wireBitsDual preW kcRaWires (kvRa14Spec c) (pc == 43#8) ∧
    wireBitsDual preW kcWaWires (kvWa14Spec c) (pc == 38#8) ∧
    wireBitsDual preW vcRaWires (kvRa14Spec c) (pc == 51#8) ∧
    wireBitsDual preW vcWaWires (kvWa14Spec c) (pc == 39#8) ∧
    wireBitsDual preW rotaryRaWires (rotaryRaSpec c)
      (pc == 22#8 || pc == 23#8 || pc == 24#8 || pc == 25#8 || pc == 30#8 || pc == 31#8 || pc == 32#8 || pc == 33#8) := by
  intro preW pc
  rcases c with ⟨cb, cf, cpc, cage, cpos, clq, cell, cii, cjj, ckk⟩
  dsimp only [CoreCtrlHwState] at hctrl
  rcases hctrl with ⟨hcb, hcf, hcpc, hcage, hcpos, hclq, hcell, hcii, hcjj, hckk⟩
  dsimp only [pc] at hcb hcf hcpc hcage hcpos hclq hcell hcii hcjj hckk hpcLt hellLt hiiLt hjjLt hkkLt ⊢
  clear pc
  have hCells := checkConeCells_sound serviceNetlist coreLaneAddrConeIndices coreLaneAddrConeCells
    serviceNetlist_ssa coreLaneAddrConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  have hEq1 :
      wireBitsEq preW xRaWires (if cpc == 3#8 || cpc == 6#8 || cpc == 57#8 || cpc == 60#8 || cpc == 63#8 || cpc == 88#8 || cpc == 91#8 || cpc == 94#8 then cii.truncate 6 else 0#6) ∧
      wireBitsEq preW xWaWires (if cpc == 1#8 || cpc == 58#8 || cpc == 89#8 then cii.truncate 6 else 0#6) ∧
      wireBitsEq preW nRaWires (if cpc == 11#8 || cpc == 15#8 || cpc == 19#8 || cpc == 68#8 || cpc == 72#8 || cpc == 99#8 then cjj.truncate 6 else 0#6) ∧
      wireBitsEq preW nWaWires (if cpc == 9#8 || cpc == 66#8 || cpc == 97#8 then cii.truncate 6 else 0#6) ∧
      wireBitsEq preW qRaWires (if cpc == 11#8 || cpc == 12#8 || cpc == 22#8 || cpc == 23#8 || cpc == 24#8 || cpc == 25#8 || cpc == 43#8 then
        (if cpc == 22#8 || cpc == 24#8 then (cii.truncate 6) <<< 1 else if cpc == 23#8 || cpc == 25#8 then ((cii.truncate 6) <<< 1) + 1#6 else if cpc == 43#8 then ((cii.truncate 6) <<< 3) + ckk.zeroExtend 6 else cii.truncate 6) else 0#6) ∧
      wireBitsEq preW qWaWires (if cpc == 10#8 || cpc == 11#8 || cpc == 13#8 || cpc == 28#8 || cpc == 29#8 then
        (if cpc == 28#8 then (cii.truncate 6) <<< 1 else if cpc == 29#8 then ((cii.truncate 6) <<< 1) + 1#6 else cii.truncate 6) else 0#6) ∧
      wireBitsEq preW kRaWires (if cpc == 15#8 || cpc == 16#8 || cpc == 30#8 || cpc == 31#8 || cpc == 32#8 || cpc == 33#8 || cpc == 38#8 then
        (if cpc == 30#8 || cpc == 32#8 then (cii.truncate 5) <<< 1 else if cpc == 31#8 || cpc == 33#8 then ((cii.truncate 5) <<< 1) + 1#5 else cii.truncate 5) else 0#5) ∧
      wireBitsEq preW kWaWires (if cpc == 14#8 || cpc == 15#8 || cpc == 17#8 || cpc == 36#8 || cpc == 37#8 then
        (if cpc == 36#8 then (cii.truncate 5) <<< 1 else if cpc == 37#8 then ((cii.truncate 5) <<< 1) + 1#5 else cii.truncate 5) else 0#5) ∧
      wireBitsEq preW vRaWires (if cpc == 19#8 || cpc == 20#8 || cpc == 39#8 then cii.truncate 5 else 0#5) ∧
      wireBitsEq preW vWaWires (if cpc == 18#8 || cpc == 19#8 || cpc == 21#8 then cii.truncate 5 else 0#5) ∧
      wireBitsEq preW outRaWires (if cpc == 54#8 || cpc == 55#8 || cpc == 57#8 || cpc == 85#8 || cpc == 86#8 || cpc == 88#8 then cii.truncate 6 else 0#6) ∧
      wireBitsEq preW outWaWires (if cpc == 53#8 || cpc == 54#8 || cpc == 56#8 || cpc == 84#8 || cpc == 85#8 || cpc == 87#8 then cii.truncate 6 else 0#6) ∧
      wireBitsEq preW scoreRaWires (if cpc == 43#8 || cpc == 44#8 || cpc == 46#8 || cpc == 47#8 then ((cii.truncate 3) ++ (cjj.truncate 7)) else 0#10) ∧
      wireBitsEq preW scoreWaWires (if cpc == 42#8 || cpc == 43#8 || cpc == 45#8 then ((cii.truncate 3) ++ (cjj.truncate 7)) else 0#10) ∧
      wireBitsEq preW probRaWires (if cpc == 49#8 || cpc == 51#8 then ((cii.truncate 3) ++ (cjj.truncate 7)) else 0#10) ∧
      wireBitsEq preW probWaWires (if cpc == 48#8 then ((cii.truncate 3) ++ (cjj.truncate 7)) else 0#10) := by
    dsimp only [preW]; clear preW
    unpack_dff_bits
    bind_dff_wires coreCtrlDffs_valid st hsh true rx
    unroll_cone_2state hCells
    reduce_bit_goals
    clear_netlist_hyps
    bv_decide
  have hEq2 :
      wireBitsEq preW maxRaWires (if cpc == 46#8 || cpc == 47#8 then cii.truncate 3 else 0#3) ∧
      wireBitsEq preW maxWaWires (if cpc == 40#8 || cpc == 46#8 then cii.truncate 3 else 0#3) ∧
      wireBitsEq preW sumRaWires (if cpc == 49#8 || cpc == 52#8 then (if cpc == 52#8 then cii.extractLsb' 3 3 else cii.truncate 3) else 0#3) ∧
      wireBitsEq preW sumWaWires (if cpc == 41#8 || cpc == 49#8 then cii.truncate 3 else 0#3) ∧
      wireBitsEq preW attRaWires (if cpc == 51#8 || cpc == 52#8 || cpc == 54#8 then
        (if cpc == 51#8 then ((cii.truncate 6) <<< 3) + ckk.zeroExtend 6 else if cpc == 54#8 then cjj.truncate 6 else cii.truncate 6) else 0#6) ∧
      wireBitsEq preW attWaWires (if cpc == 50#8 || cpc == 51#8 || cpc == 52#8 then
        (if cpc == 51#8 then ((cii.truncate 6) <<< 3) + ckk.zeroExtend 6 else cii.truncate 6) else 0#6) ∧
      wireBitsEq preW gateRaWires (if cpc == 68#8 || cpc == 69#8 || cpc == 75#8 || cpc == 77#8 || cpc == 78#8 || cpc == 85#8 then (if cpc == 85#8 then cjj else cii.truncate 8) else 0#8) ∧
      wireBitsEq preW gateWaWires (if cpc == 67#8 || cpc == 68#8 || cpc == 70#8 || cpc == 83#8 then cii.truncate 8 else 0#8) ∧
      wireBitsEq preW upRaWires (if cpc == 72#8 || cpc == 73#8 || cpc == 78#8 then cii.truncate 8 else 0#8) ∧
      wireBitsEq preW upWaWires (if cpc == 71#8 || cpc == 72#8 || cpc == 74#8 then cii.truncate 8 else 0#8) ∧
      wireBitsEq preW logitRaWires (if cpc == 99#8 || cpc == 100#8 || cpc == 102#8 || cpc == 103#8 then (if cpc == 100#8 then 0#9 else cii) else 0#9) ∧
      wireBitsEq preW logitWaWires (if cpc == 98#8 || cpc == 99#8 then cii else 0#9) ∧
      wireBitsEq preW kcRaWires (if cpc == 43#8 then (cell.truncate 2) ++ (cjj.truncate 7) ++ (cii.extractLsb' 1 2) ++ ckk else 0#14) ∧
      wireBitsEq preW kcWaWires (if cpc == 38#8 then (cell.truncate 2) ++ cpos ++ (cii.truncate 5) else 0#14) ∧
      wireBitsEq preW vcRaWires (if cpc == 51#8 then (cell.truncate 2) ++ (cjj.truncate 7) ++ (cii.extractLsb' 1 2) ++ ckk else 0#14) ∧
      wireBitsEq preW vcWaWires (if cpc == 39#8 then (cell.truncate 2) ++ cpos ++ (cii.truncate 5) else 0#14) ∧
      wireBitsEq preW rotaryRaWires (BitVec.ofBool (cpc == 23#8 || cpc == 24#8 || cpc == 31#8 || cpc == 32#8) ++ cpos ++ cii.truncate 2) := by
    dsimp only [preW]; clear hEq1 preW
    unpack_dff_bits
    bind_dff_wires coreCtrlDffs_valid st hsh true rx
    unroll_cone_2state hCells
    reduce_bit_goals
    clear_netlist_hyps
    bv_decide
  have mkDual : ∀ {n : Nat} {wids : Array Nat} {b : Bool} {v : BitVec n},
      wireBitsEq preW wids (if b then v else 0#n) → wireBitsDual preW wids v b := by
    intro n wids b v h
    cases b
    · exact wireBitsDual_false _ _ _
    · exact wireBitsDual_of_eq (by simpa using h)
  rcases hEq1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩
  rcases hEq2 with ⟨a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33⟩
  refine ⟨mkDual a1, mkDual a2, mkDual a3, mkDual a4, mkDual a5, mkDual a6, mkDual a7, mkDual a8,
    mkDual a9, mkDual a10, mkDual a11, mkDual a12, mkDual a13, mkDual a14, mkDual a15, mkDual a16,
    mkDual a17, mkDual a18, mkDual a19, mkDual a20, mkDual a21, mkDual a22, mkDual a23, mkDual a24,
    mkDual a25, mkDual a26, mkDual a27, mkDual a28, mkDual a29, mkDual a30, mkDual a31, mkDual a32,
    fun k hk => by
      cases h : (cpc == 22#8 || cpc == 23#8 || cpc == 24#8 || cpc == 25#8 || cpc == 30#8 || cpc == 31#8 || cpc == 32#8 || cpc == 33#8)
      · exact ofDual_x _ _
      · exact ofDual_of_eq (a33 k hk)⟩

/-! ## 5. Weight ROM 18-Bit Address, 16 Bank Enables, & `ADAREG_G[14..17]` (`coreWeightAddrCone`) -/

private theorem getWires_ii172A (W : Array Bit4) (ii : BitVec 9)
    (h1241 : W.getD 1241 .x = Bit4.ofBool false)
    (hii : wireBitsEq W #[1270, 1267, 1264, 1260, 1257, 1254, 1251, 1248, 1245] ii) :
    getWires W #[1270, 1267, 1264, 1260, 1257, 1254, 1251, 1248, 1245, 1241, 1241, 1241] =
      bvToBit4s (ii.zeroExtend 12) := by
  apply Array.ext
  · simp [getWires, bvToBit4s]
  · intro k hk1 hk2
    simp only [getWires, Array.getElem_map, bvToBit4s, Array.getElem_ofFn]
    have hk12 : k < 12 := by simp [bvToBit4s] at hk2; exact hk2
    match k with
    | 0 => simpa [BitVec.getLsbD_setWidth] using hii 0 (by omega)
    | 1 => simpa [BitVec.getLsbD_setWidth] using hii 1 (by omega)
    | 2 => simpa [BitVec.getLsbD_setWidth] using hii 2 (by omega)
    | 3 => simpa [BitVec.getLsbD_setWidth] using hii 3 (by omega)
    | 4 => simpa [BitVec.getLsbD_setWidth] using hii 4 (by omega)
    | 5 => simpa [BitVec.getLsbD_setWidth] using hii 5 (by omega)
    | 6 => simpa [BitVec.getLsbD_setWidth] using hii 6 (by omega)
    | 7 => simpa [BitVec.getLsbD_setWidth] using hii 7 (by omega)
    | 8 => simpa [BitVec.getLsbD_setWidth] using hii 8 (by omega)
    | 9 => simpa [BitVec.getLsbD_setWidth] using h1241
    | 10 => simpa [BitVec.getLsbD_setWidth] using h1241
    | 11 => simpa [BitVec.getLsbD_setWidth] using h1241
    | _ + 12 => omega

private theorem getWires_ii172B (W : Array Bit4)
    (h1241 : W.getD 1241 .x = Bit4.ofBool false)
    (h5637 : W.getD 5637 .x = Bit4.ofBool true) :
    getWires W #[1241, 1241, 5637, 5637, 1241, 5637, 1241, 5637, 1241, 1241, 1241, 1241] =
      bvToBit4s 172#12 := by
  apply Array.ext
  · simp [getWires, bvToBit4s]
  · intro k hk1 hk2
    simp only [getWires, Array.getElem_map, bvToBit4s, Array.getElem_ofFn]
    have hk12 : k < 12 := by simp [bvToBit4s] at hk2; exact hk2
    match k with
    | 0 => exact h1241 | 1 => exact h1241 | 2 => exact h5637 | 3 => exact h5637
    | 4 => exact h1241 | 5 => exact h5637 | 6 => exact h1241 | 7 => exact h5637
    | 8 => exact h1241 | 9 => exact h1241 | 10 => exact h1241 | 11 => exact h1241
    | _ + 12 => omega

private theorem get_comb_cell {st : CircuitState} {W : Array Bit4} {cells : Array CombCell}
    (h : ∀ j (hj : j < cells.size), CombCellEq st W cells[j])
    (j : Nat) (c : CombCell) (hj : j < cells.size) (hc : cells[j] = c) :
    CombCellEq st W c := hc ▸ h j hj

private theorem ii_q_wire (st : CircuitState) (hsh : StateShape serviceNetlist st) (rx : Bool)
    (j : Nat) (hj : j < coreCtrlDffs.size) (q idx : Nat)
    (hq : (coreCtrlDffs[j]'hj).q = q) (hi : (coreCtrlDffs[j]'hj).idx = idx)
    (b : Bool) (hdff : st.dffs.getD idx .x = Bit4.ofBool b) :
    (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD q .x = Bit4.ofBool b := by
  have h := dffSpec_q_wire coreCtrlDffs coreCtrlDffs_valid j hj st hsh true rx
  rw [hq, hi] at h; exact h.trans hdff

private theorem ii172_mult_core (W : Array Bit4) (ii : BitVec 9)
    (h1241 : W.getD 1241 .x = Bit4.ofBool false)
    (h5637 : W.getD 5637 .x = Bit4.ofBool true)
    (hiiW : wireBitsEq W #[1270, 1267, 1264, 1260, 1257, 1254, 1251, 1248, 1245] ii)
    (hc2 : ∀ k < min (#[2212, 2214, 2216, 2218, 2220, 2222, 2673, 2669, 2667, 2666, 2663, 2661, 2659, 2657, 2654, 2653, 1949, 1947, 5631, 5632, 5633, 5634, 5635, 5636] : Array Nat).size
      (signedMul4 12 12 24
        (getWires W #[1270, 1267, 1264, 1260, 1257, 1254, 1251, 1248, 1245, 1241, 1241, 1241])
        (getWires W #[1241, 1241, 5637, 5637, 1241, 5637, 1241, 5637, 1241, 1241, 1241, 1241])).size,
      W.getD ((#[2212, 2214, 2216, 2218, 2220, 2222, 2673, 2669, 2667, 2666, 2663, 2661, 2659, 2657, 2654, 2653, 1949, 1947, 5631, 5632, 5633, 5634, 5635, 5636] : Array Nat).getD k 0) .x =
      (signedMul4 12 12 24
        (getWires W #[1270, 1267, 1264, 1260, 1257, 1254, 1251, 1248, 1245, 1241, 1241, 1241])
        (getWires W #[1241, 1241, 5637, 5637, 1241, 5637, 1241, 5637, 1241, 1241, 1241, 1241])).getD k .x) :
    wireBitsEq W ii172Wires (ii.zeroExtend 18 * 172#18) := by
  have hA := getWires_ii172A W ii h1241 hiiW
  have hB := getWires_ii172B W h1241 h5637
  rw [hA, hB, signedMul4_bvToBit4s (by omega) (by omega) 24] at hc2
  have hprod : BitVec.ofInt 24 ((ii.zeroExtend 12).toInt * (172#12).toInt) =
      BitVec.ofNat 24 (ii.toNat * 172) := by
    have hiiPos : (ii.zeroExtend 12).toInt = (ii.toNat : Int) := by
      unfold BitVec.toInt
      have hlt : (ii.zeroExtend 12).toNat = ii.toNat := by simp [BitVec.toNat_setWidth]; omega
      have h9 := ii.isLt
      simp [hlt, show 2 * ii.toNat < 2 ^ 12 by omega]
    have h172 : (172#12).toInt = (172 : Nat) := by decide
    rw [hiiPos, h172, ← Int.natCast_mul]
    exact BitVec.ofInt_natCast 24 (ii.toNat * 172)
  intro k hk
  have hsz24 : (#[2212, 2214, 2216, 2218, 2220, 2222, 2673, 2669, 2667, 2666, 2663, 2661, 2659, 2657, 2654, 2653, 1949, 1947, 5631, 5632, 5633, 5634, 5635, 5636] : Array Nat).size = 24 := rfl
  have hck := hc2 k (by rw [hsz24, bvToBit4s_size]; omega)
  rw [hprod] at hck
  have hwidEq : (#[2212, 2214, 2216, 2218, 2220, 2222, 2673, 2669, 2667, 2666, 2663, 2661, 2659, 2657, 2654, 2653, 1949, 1947, 5631, 5632, 5633, 5634, 5635, 5636] : Array Nat).getD k 0 =
      ii172Wires.getD k 0 := by
    match k with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
    | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
    | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl | 17 => rfl
    | _ + 18 => omega
  rw [hwidEq] at hck
  rw [hck, bvToBit4s_getD _ k (by omega)]
  apply congrArg Bit4.ofBool
  have hlt18 : ii.toNat * 172 < 2 ^ 18 := by have := ii.isLt; omega
  have hlt24 : ii.toNat * 172 < 2 ^ 24 := by omega
  have hmulEq : (ii.zeroExtend 18 * 172#18).toNat = ii.toNat * 172 := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth]
    have h9 := ii.isLt
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ii.toNat < 2 ^ 18),
      Nat.mod_eq_of_lt (by omega : 172 < 2 ^ 18)]
    exact Nat.mod_eq_of_lt hlt18
  rw [BitVec.getLsbD, BitVec.getLsbD, hmulEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt24]

/-- Exact combinational `mult12` proof: `ii172Wires = (ii.zeroExtend 18) * 172#18`! -/
private theorem ii172_mult_equiv (st : CircuitState) (hsh : StateShape serviceNetlist st) (rx : Bool)
    (ii : BitVec 9) (hii : dffBitsEq st ctrl_ii_dffs ii) :
    wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      ii172Wires (ii.zeroExtend 18 * 172#18) := by
  have hCells := checkConeCells_sound serviceNetlist ii172MultConeIndices ii172MultConeCells
    serviceNetlist_ssa ii172MultConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  have hc0 := get_comb_cell hCells 0 (.gnd 1241) (by decide) rfl
  have hc1 := get_comb_cell hCells 1 (.vcc 5637) (by decide) rfl
  have hc2 := get_comb_cell hCells 2
    (.mult12 #[2212, 2214, 2216, 2218, 2220, 2222, 2673, 2669, 2667, 2666, 2663, 2661, 2659, 2657, 2654, 2653, 1949, 1947, 5631, 5632, 5633, 5634, 5635, 5636]
      #[1270, 1267, 1264, 1260, 1257, 1254, 1251, 1248, 1245, 1241, 1241, 1241]
      #[1241, 1241, 5637, 5637, 1241, 5637, 1241, 5637, 1241, 1241, 1241, 1241])
    (by decide) rfl
  dsimp only [CombCellEq] at hc0 hc1 hc2
  have hiiW : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      #[1270, 1267, 1264, 1260, 1257, 1254, 1251, 1248, 1245] ii := by
    intro k hk
    match k with
    | 0 => exact ii_q_wire st hsh rx 34 (by decide) 1270 1269 rfl rfl _ (hii 0 (by omega))
    | 1 => exact ii_q_wire st hsh rx 35 (by decide) 1267 1268 rfl rfl _ (hii 1 (by omega))
    | 2 => exact ii_q_wire st hsh rx 36 (by decide) 1264 1267 rfl rfl _ (hii 2 (by omega))
    | 3 => exact ii_q_wire st hsh rx 37 (by decide) 1260 1266 rfl rfl _ (hii 3 (by omega))
    | 4 => exact ii_q_wire st hsh rx 38 (by decide) 1257 1265 rfl rfl _ (hii 4 (by omega))
    | 5 => exact ii_q_wire st hsh rx 39 (by decide) 1254 1264 rfl rfl _ (hii 5 (by omega))
    | 6 => exact ii_q_wire st hsh rx 40 (by decide) 1251 1263 rfl rfl _ (hii 6 (by omega))
    | 7 => exact ii_q_wire st hsh rx 41 (by decide) 1248 1262 rfl rfl _ (hii 7 (by omega))
    | 8 => exact ii_q_wire st hsh rx 42 (by decide) 1245 1261 rfl rfl _ (hii 8 (by omega))
    | _ + 9 => omega
  exact ii172_mult_core _ ii hc0 hc1 hiiW hc2

abbrev isWeightPc (pc : BitVec 8) : Bool :=
  pc == 1#8 || pc == 6#8 || pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 54#8 ||
  pc == 63#8 || pc == 68#8 || pc == 72#8 || pc == 85#8 || pc == 94#8 || pc == 99#8

abbrev weightAddrSpec (c : CoreCtrlRegs) (tok : BitVec 10) : BitVec 18 :=
  let ell18 := c.ell.zeroExtend 18
  let ii18 := c.ii.zeroExtend 18
  let jj18 := c.jj.zeroExtend 18
  if c.pc == 1#8 then (tok.zeroExtend 18 <<< 6) + ii18
  else if c.pc == 6#8 then 32768#18 + (ell18 <<< 6) + ii18
  else if c.pc == 11#8 then 33088#18 + (ell18 * 4096#18) + (ii18 <<< 6) + jj18
  else if c.pc == 15#8 then 53568#18 + (ell18 * 2048#18) + (ii18 <<< 6) + jj18
  else if c.pc == 19#8 then 63808#18 + (ell18 * 2048#18) + (ii18 <<< 6) + jj18
  else if c.pc == 54#8 then 74048#18 + (ell18 * 4096#18) + (ii18 <<< 6) + jj18
  else if c.pc == 63#8 then 94528#18 + (ell18 <<< 6) + ii18
  else if c.pc == 68#8 then 94848#18 + (ell18 * 11008#18) + (ii18 <<< 6) + jj18
  else if c.pc == 72#8 then 204928#18 + (ell18 * 11008#18) + (ii18 <<< 6) + jj18
  else if c.pc == 85#8 then 149888#18 + (ell18 * 11008#18) + (ii18 * 172#18) + jj18
  else if c.pc == 94#8 then 259968#18 + (ell18 <<< 6) + ii18
  else if c.pc == 99#8 then (ii18 <<< 6) + jj18
  else 0#18

private theorem evalLut3_z2_zero (init : Nat) (a b : Bit4)
    (h0 : init.testBit 0 = false) (h1 : init.testBit 1 = false)
    (h2 : init.testBit 2 = false) (h3 : init.testBit 3 = false) :
    Bit4.lut3 init a b (Bit4.ofBool false) = Bit4.ofBool false := by
  cases a <;> cases b <;>
    simp [Bit4.lut3, Bit4.ofBool, Bit4.mux2, h0, h1, h2, h3]

private theorem evalLut3_0x80_false (a : Bit4) (b c : Bool) (h : (b && c) = false) :
    Bit4.lut3 0x80 a (Bit4.ofBool b) (Bit4.ofBool c) = Bit4.ofBool false := by
  cases b <;> cases c <;> cases a <;> (try exact absurd h (by decide)) <;> rfl

private theorem evalLut4_0x8000_false (a : Bool) (b : Bit4) (c d : Bool) (h : (a && c && d) = false) :
    Bit4.lut4 0x8000 (Bit4.ofBool a) b (Bit4.ofBool c) (Bit4.ofBool d) = Bit4.ofBool false := by
  cases a <;> cases c <;> cases d <;> cases b <;> (try exact absurd h (by decide)) <;> rfl

private theorem evalLut4_0x777_z3 (a b : Bool) (c : Bit4) :
    Bit4.lut4 0x777 (Bit4.ofBool a) (Bit4.ofBool b) c (Bit4.ofBool false) = Bit4.ofBool (!(a && b)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem wrom_adareg_capture (roms : Array (Array Nat)) (st : CircuitState)
    (preW : Array Bit4) (bank : BitVec 4)
    (h2040 : preW.getD 2040 .x = Bit4.ofBool true)
    (h1241 : preW.getD 1241 .x = Bit4.ofBool false)
    (h0 : preW.getD 2044 .x = Bit4.ofBool (bank.getLsbD 0))
    (h1 : preW.getD 2043 .x = Bit4.ofBool (bank.getLsbD 1))
    (h2 : preW.getD 3638 .x = Bit4.ofBool (bank.getLsbD 2))
    (h3 : preW.getD 3639 .x = Bit4.ofBool (bank.getLsbD 3)) :
    dffBitsEq (stepSeqEdge serviceNetlist roms st preW false) wrom_adareg_dffs bank := by
  intro k hk
  have hstep := fun i (hi : i < coreBankSelDffs.size) =>
    dffSpec_next coreBankSelDffs coreBankSelDffs_valid i hi roms st preW
  match k with
  | 0 =>
    have hs := hstep 0 (by decide)
    have hsp : coreBankSelDffs[0]'(by decide) = { idx := 1281, kind := .dffre, q := 6215, d := 2044, ce := 2040, ctrl := 1241 } := rfl
    dsimp only at hs; rw [hsp] at hs; dsimp only at hs
    rw [show wrom_adareg_dffs.getD 0 0 = 1281 by rfl, hs, h0, h2040, h1241]
    cases bank.getLsbD 0 <;> rfl
  | 1 =>
    have hs := hstep 1 (by decide)
    have hsp : coreBankSelDffs[1]'(by decide) = { idx := 1282, kind := .dffre, q := 6195, d := 2043, ce := 2040, ctrl := 1241 } := rfl
    dsimp only at hs; rw [hsp] at hs; dsimp only at hs
    rw [show wrom_adareg_dffs.getD 1 0 = 1282 by rfl, hs, h1, h2040, h1241]
    cases bank.getLsbD 1 <;> rfl
  | 2 =>
    have hs := hstep 2 (by decide)
    have hsp : coreBankSelDffs[2]'(by decide) = { idx := 1283, kind := .dffre, q := 6154, d := 3638, ce := 2040, ctrl := 1241 } := rfl
    dsimp only at hs; rw [hsp] at hs; dsimp only at hs
    rw [show wrom_adareg_dffs.getD 2 0 = 1283 by rfl, hs, h2, h2040, h1241]
    cases bank.getLsbD 2 <;> rfl
  | 3 =>
    have hs := hstep 3 (by decide)
    have hsp : coreBankSelDffs[3]'(by decide) = { idx := 1284, kind := .dffre, q := 305, d := 3639, ce := 2040, ctrl := 1241 } := rfl
    dsimp only at hs; rw [hsp] at hs; dsimp only at hs
    rw [show wrom_adareg_dffs.getD 3 0 = 1284 by rfl, hs, h3, h2040, h1241]
    cases bank.getLsbD 3 <;> rfl
  | _ + 4 => omega

set_option maxHeartbeats 800000 in
/-- Exact 18-bit weight ROM address, 16 bank enables, `ra[13:0]`, and `ADAREG_G[14..17]` capture,
    including full X-isolation when `token_operand` is unknown (`tokKnown = false`)! -/
theorem core_weight_addr_equiv (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool)
    (c : CoreCtrlRegs) (tok : BitVec 10) (tokKnown : Bool)
    (hctrl : CoreCtrlHwState st c)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (htok : wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      tokenOperandWires tok tokKnown)
    (hneedTok : (c.busy && permit && !c.fault && (c.age == 1#7) && (c.pc == 1#8)) = true → tokKnown = true)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (htokLt : (c.pc == 1#8) = true → tok.toNat < 512) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let live := c.busy && permit && !c.fault
    let wread := live && ((c.pc == 1#8 && c.age == 1#7) || (c.pc != 1#8 && isWeightPc c.pc && c.age == 0#7))
    let waddr := weightAddrSpec c tok
    let bank := waddr.extractLsb' 14 4
    preW.getD 2040 .x = Bit4.ofBool wread ∧
    (∀ b : Nat, b < 16 → preW.getD (wromBankEnWires.getD b 0) .x = Bit4.ofBool (wread && (bank == BitVec.ofNat 4 b))) ∧
    wireBitsDual preW wromRaWires (waddr.truncate 14) wread ∧
    (wread = true → dffBitsEq (stepSeqEdge serviceNetlist roms st preW false) wrom_adareg_dffs bank) := by
  intro preW live wread waddr bank
  rcases c with ⟨cb, cf, cpc, cage, cpos, clq, cell, cii, cjj, ckk⟩
  dsimp only [CoreCtrlHwState] at hctrl
  dsimp only at hctrl hneedTok hpcLt hellLt hiiLt hjjLt htokLt ⊢
  have hii172 := ii172_mult_equiv st hsh rx cii hctrl.2.2.2.2.2.2.2.1
  rcases hctrl with ⟨hcb, hcf, hcpc, hcage, hcpos, hclq, hcell, hcii, hcjj, hckk⟩
  have hw_1 := (service_seed_wires st hsh true rx).2.1
  have hCore :
      preW.getD 2040 .x = Bit4.ofBool wread ∧
      preW.getD 1241 .x = Bit4.ofBool false ∧
      preW.getD 2042 .x = Bit4.ofBool (wread && (bank == 0#4)) ∧
      preW.getD 2046 .x = Bit4.ofBool (wread && (bank == 1#4)) ∧
      preW.getD 2047 .x = Bit4.ofBool (wread && (bank == 2#4)) ∧
      preW.getD 2048 .x = Bit4.ofBool (wread && (bank == 3#4)) ∧
      preW.getD 2049 .x = Bit4.ofBool (wread && (bank == 4#4)) ∧
      preW.getD 2051 .x = Bit4.ofBool (wread && (bank == 5#4)) ∧
      preW.getD 2052 .x = Bit4.ofBool (wread && (bank == 6#4)) ∧
      preW.getD 2053 .x = Bit4.ofBool (wread && (bank == 7#4)) ∧
      preW.getD 2054 .x = Bit4.ofBool (wread && (bank == 8#4)) ∧
      preW.getD 2056 .x = Bit4.ofBool (wread && (bank == 9#4)) ∧
      preW.getD 2057 .x = Bit4.ofBool (wread && (bank == 10#4)) ∧
      preW.getD 2058 .x = Bit4.ofBool (wread && (bank == 11#4)) ∧
      preW.getD 2059 .x = Bit4.ofBool (wread && (bank == 12#4)) ∧
      preW.getD 2061 .x = Bit4.ofBool (wread && (bank == 13#4)) ∧
      preW.getD 2062 .x = Bit4.ofBool (wread && (bank == 14#4)) ∧
      preW.getD 2063 .x = Bit4.ofBool (wread && (bank == 15#4)) ∧
      ofDual (waddr.getLsbD 0) wread ≤ preW.getD 5935 .x ∧
      ofDual (waddr.getLsbD 1) wread ≤ preW.getD 5937 .x ∧
      ofDual (waddr.getLsbD 2) wread ≤ preW.getD 5939 .x ∧
      ofDual (waddr.getLsbD 3) wread ≤ preW.getD 5941 .x ∧
      ofDual (waddr.getLsbD 4) wread ≤ preW.getD 5943 .x ∧
      ofDual (waddr.getLsbD 5) wread ≤ preW.getD 5945 .x ∧
      ofDual (waddr.getLsbD 6) wread ≤ preW.getD 5947 .x ∧
      ofDual (waddr.getLsbD 7) wread ≤ preW.getD 5949 .x ∧
      ofDual (waddr.getLsbD 8) wread ≤ preW.getD 5951 .x ∧
      ofDual (waddr.getLsbD 9) wread ≤ preW.getD 5953 .x ∧
      ofDual (waddr.getLsbD 10) wread ≤ preW.getD 5955 .x ∧
      ofDual (waddr.getLsbD 11) wread ≤ preW.getD 5957 .x ∧
      ofDual (waddr.getLsbD 12) wread ≤ preW.getD 5959 .x ∧
      ofDual (waddr.getLsbD 13) wread ≤ preW.getD 5961 .x ∧
      ofDual (bank.getLsbD 0) wread ≤ preW.getD 2044 .x ∧
      ofDual (bank.getLsbD 1) wread ≤ preW.getD 2043 .x ∧
      ofDual (bank.getLsbD 2) wread ≤ preW.getD 3638 .x ∧
      ofDual (bank.getLsbD 3) wread ≤ preW.getD 3639 .x := by
    cases htk : tokKnown
    · -- `tokKnown = false`
      have hnotPc1 : (cb && permit && !cf && (cage == 1#7) && (cpc == 1#8)) = false := by
        cases h : (cb && permit && !cf && (cage == 1#7) && (cpc == 1#8))
        · rfl
        · exact absurd (hneedTok h) (by rw [htk]; decide)
      have hPreCells := checkConeCells_sound serviceNetlist coreWeightPreConeIndices coreWeightPreConeCells
        serviceNetlist_ssa coreWeightPreConeValid st (seedAll serviceNetlist st (svcInputs true rx))
        (seedAll_size _ _ _)
      have hPostCells := checkConeCells_sound serviceNetlist coreWeightPostConeIndices coreWeightPostConeCells
        serviceNetlist_ssa coreWeightPostConeValid st (seedAll serviceNetlist st (svcInputs true rx))
        (seedAll_size _ _ _)
      by_cases hpc1 : cpc = 1#8
      · -- At `pc = 1` with `tokKnown = false`: `wread = false`!
        have hwrF : wread = false := by
          dsimp only [wread, live]; rw [hpc1] at hnotPc1 ⊢; simpa using hnotPc1
        have h2040_1241 :
            (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2040 .x = Bit4.ofBool false ∧
            (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 1241 .x = Bit4.ofBool false := by
          clear preW hwrF live wread waddr bank
          unpack_dff_bits
          bind_dff_wires coreCtrlDffs_valid st hsh true rx
          unpack_wire_bits
          unroll_cone_2state hPreCells
          reduce_bit_goals
          clear_netlist_hyps
          bv_decide
        have h2040 := h2040_1241.1
        have h1241 := h2040_1241.2
        have h2045 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2045 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 34 (.lut3 0x10 2045 3638 3639 2040) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2040]; exact evalLut3_z2_zero 0x10 _ _ rfl rfl rfl rfl
        have h2050 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2050 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 35 (.lut3 0x40 2050 3639 3638 2040) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2040]; exact evalLut3_z2_zero 0x40 _ _ rfl rfl rfl rfl
        have h2055 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2055 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 36 (.lut3 0x40 2055 3638 3639 2040) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2040]; exact evalLut3_z2_zero 0x40 _ _ rfl rfl rfl rfl
        have h2060 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2060 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 37 (.lut3 0x80 2060 3638 3639 2040) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2040]; exact evalLut3_z2_zero 0x80 _ _ rfl rfl rfl rfl
        have h2042 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2042 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 38 (.lut3 0x10 2042 2043 2044 2045) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2045]; exact evalLut3_z2_zero 0x10 _ _ rfl rfl rfl rfl
        have h2046 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2046 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 39 (.lut3 0x40 2046 2043 2044 2045) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2045]; exact evalLut3_z2_zero 0x40 _ _ rfl rfl rfl rfl
        have h2047 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2047 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 40 (.lut3 0x40 2047 2044 2043 2045) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2045]; exact evalLut3_z2_zero 0x40 _ _ rfl rfl rfl rfl
        have h2048 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2048 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 41 (.lut3 0x80 2048 2043 2044 2045) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2045]; exact evalLut3_z2_zero 0x80 _ _ rfl rfl rfl rfl
        have h2049 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2049 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 42 (.lut3 0x10 2049 2043 2044 2050) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2050]; exact evalLut3_z2_zero 0x10 _ _ rfl rfl rfl rfl
        have h2051 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2051 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 43 (.lut3 0x40 2051 2043 2044 2050) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2050]; exact evalLut3_z2_zero 0x40 _ _ rfl rfl rfl rfl
        have h2052 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2052 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 44 (.lut3 0x40 2052 2044 2043 2050) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2050]; exact evalLut3_z2_zero 0x40 _ _ rfl rfl rfl rfl
        have h2053 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2053 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 45 (.lut3 0x80 2053 2043 2044 2050) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2050]; exact evalLut3_z2_zero 0x80 _ _ rfl rfl rfl rfl
        have h2054 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2054 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 46 (.lut3 0x10 2054 2043 2044 2055) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2055]; exact evalLut3_z2_zero 0x10 _ _ rfl rfl rfl rfl
        have h2056 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2056 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 47 (.lut3 0x40 2056 2043 2044 2055) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2055]; exact evalLut3_z2_zero 0x40 _ _ rfl rfl rfl rfl
        have h2057 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2057 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 48 (.lut3 0x40 2057 2044 2043 2055) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2055]; exact evalLut3_z2_zero 0x40 _ _ rfl rfl rfl rfl
        have h2058 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2058 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 49 (.lut3 0x80 2058 2043 2044 2055) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2055]; exact evalLut3_z2_zero 0x80 _ _ rfl rfl rfl rfl
        have h2059 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2059 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 50 (.lut3 0x10 2059 2043 2044 2060) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2060]; exact evalLut3_z2_zero 0x10 _ _ rfl rfl rfl rfl
        have h2061 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2061 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 51 (.lut3 0x40 2061 2043 2044 2060) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2060]; exact evalLut3_z2_zero 0x40 _ _ rfl rfl rfl rfl
        have h2062 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2062 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 52 (.lut3 0x40 2062 2044 2043 2060) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2060]; exact evalLut3_z2_zero 0x40 _ _ rfl rfl rfl rfl
        have h2063 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2063 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hPostCells 53 (.lut3 0x80 2063 2043 2044 2060) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2060]; exact evalLut3_z2_zero 0x80 _ _ rfl rfl rfl rfl
        rw [hwrF]
        simp only [Bool.false_and]
        exact ⟨h2040, h1241, h2042, h2046, h2047, h2048, h2049, h2051, h2052, h2053,
          h2054, h2056, h2057, h2058, h2059, h2061, h2062, h2063,
          ofDual_x _ _, ofDual_x _ _, ofDual_x _ _, ofDual_x _ _, ofDual_x _ _,
          ofDual_x _ _, ofDual_x _ _, ofDual_x _ _, ofDual_x _ _, ofDual_x _ _,
          ofDual_x _ _, ofDual_x _ _, ofDual_x _ _, ofDual_x _ _,
          ofDual_x _ _, ofDual_x _ _, ofDual_x _ _, ofDual_x _ _⟩
      · -- `cpc ≠ 1#8`: ALL 10 `tok`-masking LUTs are 100% 2-state and independent of `tok`!
        have hTokCells := checkConeCells_sound serviceNetlist coreWeightTokConeIndices coreWeightTokConeCells
          serviceNetlist_ssa coreWeightTokConeValid st (seedAll serviceNetlist st (svcInputs true rx))
          (seedAll_size _ _ _)
        let c1287 : Bool := cpc == 85#8
        have hPreMask :
            (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2656 .x = Bit4.ofBool false ∧
            (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 1287 .x = Bit4.ofBool c1287 ∧
            (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2236 .x = Bit4.ofBool (cpc.extractLsb' 4 4 == 0#4) ∧
            (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2652 .x = Bit4.ofBool (cpc.truncate 4 == 1#4) ∧
            (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 1182 .x = Bit4.ofBool (cpc.getLsbD 0) ∧
            (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2672 .x = Bit4.ofBool (cpc.extractLsb' 1 3 == 0#3) := by
          clear preW live wread waddr bank
          unpack_dff_bits
          bind_dff_wires coreCtrlDffs_valid st hsh true rx
          unpack_wire_bits
          unroll_cone_2state hPreCells
          reduce_bit_goals
          clear_netlist_hyps
          dsimp only [c1287] at hpc1 hpcLt hellLt hiiLt hjjLt ⊢
          clear c1287
          bv_decide
        have hA : ((cpc.extractLsb' 4 4 == 0#4) && (cpc.truncate 4 == 1#4)) = false := by
          clear_netlist_hyps; clear preW live wread waddr bank c1287; bv_decide
        have hB : (cpc.getLsbD 0 && (cpc.extractLsb' 4 4 == 0#4) && (cpc.extractLsb' 1 3 == 0#3)) = false := by
          clear_netlist_hyps; clear preW live wread waddr bank c1287; bv_decide
        rcases hPreMask with ⟨h2656, h1287, h2236, h2652, h1182, h2672⟩
        have hw_1242 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 1242 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hTokCells 0 (.lut3 0x80 1242 2651 2236 2652) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2236, h2652]; exact evalLut3_0x80_false _ _ _ hA
        have hw_1261 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 1261 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hTokCells 1 (.lut3 0x80 1261 2665 2236 2652) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h2236, h2652]; exact evalLut3_0x80_false _ _ _ hA
        have hw_1271 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 1271 .x = Bit4.ofBool false := by
          have hc := get_comb_cell hTokCells 2 (.lut4 0x8000 1271 1182 2671 2236 2672) (by decide) rfl
          dsimp only [CombCellEq] at hc; rw [hc, h1182, h2236, h2672]; exact evalLut4_0x8000_false _ _ _ _ hB
        have hw_1246 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 1246 .x =
            Bit4.ofBool (!((cii.zeroExtend 18 * 172#18).getLsbD 14 && c1287)) := by
          have hc := get_comb_cell hTokCells 3 (.lut4 0x777 1246 2654 1287 2655 2656) (by decide) rfl
          have hi := wireBitsEq_get _ _ _ hii172 14 (by omega) 2654 rfl
          dsimp only [CombCellEq] at hc; rw [hc, hi, h1287, h2656]; exact evalLut4_0x777_z3 _ _ _
        have hw_1249 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 1249 .x =
            Bit4.ofBool (!((cii.zeroExtend 18 * 172#18).getLsbD 13 && c1287)) := by
          have hc := get_comb_cell hTokCells 4 (.lut4 0x777 1249 2657 1287 2658 2656) (by decide) rfl
          have hi := wireBitsEq_get _ _ _ hii172 13 (by omega) 2657 rfl
          dsimp only [CombCellEq] at hc; rw [hc, hi, h1287, h2656]; exact evalLut4_0x777_z3 _ _ _
        have hw_1252 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 1252 .x =
            Bit4.ofBool (!((cii.zeroExtend 18 * 172#18).getLsbD 12 && c1287)) := by
          have hc := get_comb_cell hTokCells 5 (.lut4 0x777 1252 2659 1287 2660 2656) (by decide) rfl
          have hi := wireBitsEq_get _ _ _ hii172 12 (by omega) 2659 rfl
          dsimp only [CombCellEq] at hc; rw [hc, hi, h1287, h2656]; exact evalLut4_0x777_z3 _ _ _
        have hw_1255 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 1255 .x =
            Bit4.ofBool (!((cii.zeroExtend 18 * 172#18).getLsbD 11 && c1287)) := by
          have hc := get_comb_cell hTokCells 6 (.lut4 0x777 1255 2661 1287 2662 2656) (by decide) rfl
          have hi := wireBitsEq_get _ _ _ hii172 11 (by omega) 2661 rfl
          dsimp only [CombCellEq] at hc; rw [hc, hi, h1287, h2656]; exact evalLut4_0x777_z3 _ _ _
        have hw_1258 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 1258 .x =
            Bit4.ofBool (!((cii.zeroExtend 18 * 172#18).getLsbD 10 && c1287)) := by
          have hc := get_comb_cell hTokCells 7 (.lut4 0x777 1258 2663 1287 2664 2656) (by decide) rfl
          have hi := wireBitsEq_get _ _ _ hii172 10 (by omega) 2663 rfl
          dsimp only [CombCellEq] at hc; rw [hc, hi, h1287, h2656]; exact evalLut4_0x777_z3 _ _ _
        have hw_1265 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 1265 .x =
            Bit4.ofBool (!((cii.zeroExtend 18 * 172#18).getLsbD 8 && c1287)) := by
          have hc := get_comb_cell hTokCells 8 (.lut4 0x777 1265 2667 1287 2668 2656) (by decide) rfl
          have hi := wireBitsEq_get _ _ _ hii172 8 (by omega) 2667 rfl
          dsimp only [CombCellEq] at hc; rw [hc, hi, h1287, h2656]; exact evalLut4_0x777_z3 _ _ _
        have hw_1268 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 1268 .x =
            Bit4.ofBool (!((cii.zeroExtend 18 * 172#18).getLsbD 7 && c1287)) := by
          have hc := get_comb_cell hTokCells 9 (.lut4 0x777 1268 2669 1287 2670 2656) (by decide) rfl
          have hi := wireBitsEq_get _ _ _ hii172 7 (by omega) 2669 rfl
          dsimp only [CombCellEq] at hc; rw [hc, hi, h1287, h2656]; exact evalLut4_0x777_z3 _ _ _
        -- Now unroll `coreWeightPreCone` + `coreWeightPostCone` 100% 2-state!
        dsimp only [preW, live, wread, waddr, bank, c1287] at hw_1246 hw_1249 hw_1252 hw_1255 hw_1258 hw_1265 hw_1268 ⊢
        clear preW live wread waddr bank c1287 h2656 h1287 h2236 h2652 h1182 h2672 hA hB
        unpack_dff_bits
        bind_dff_wires coreCtrlDffs_valid st hsh true rx
        unpack_wire_bits
        unroll_cone_2state hPreCells
        unroll_cone_2state hPostCells
        reduce_bit_goals
        clear_netlist_hyps
        bv_decide
    · -- `tokKnown = true`: 100% 2-state `unroll_cone_2state`, < 1s!
      have hCells := checkConeCells_sound serviceNetlist coreWeightAddrConeIndices coreWeightAddrConeCells
        serviceNetlist_ssa coreWeightAddrConeValid st (seedAll serviceNetlist st (svcInputs true rx))
        (seedAll_size _ _ _)
      have htokEq : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) tokenOperandWires tok := by
        intro k hk; have ht := htok k hk; rw [htk] at ht; exact eq_of_ofDual_le ht
      dsimp only [preW, live, wread, waddr, bank]
      clear preW live wread waddr bank
      unpack_dff_bits
      bind_dff_wires coreCtrlDffs_valid st hsh true rx
      unpack_wire_bits
      unroll_cone_2state hCells
      reduce_bit_goals
      clear_netlist_hyps
      have htokB : (!(cpc == 1#8) || (tok < 512#10)) = true := by
        cases h : (cpc == 1#8)
        · rfl
        · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq, BitVec.lt_def]
          exact htokLt h
      clear htokLt
      bv_decide
  rcases hCore with ⟨h2040, h1241, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
    hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15,
    hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13,
    ha0, ha1, ha2, ha3⟩
  refine ⟨h2040, ?_, ?_, ?_⟩
  · intro b hb
    match b with
    | 0 => exact hb0 | 1 => exact hb1 | 2 => exact hb2 | 3 => exact hb3
    | 4 => exact hb4 | 5 => exact hb5 | 6 => exact hb6 | 7 => exact hb7
    | 8 => exact hb8 | 9 => exact hb9 | 10 => exact hb10 | 11 => exact hb11
    | 12 => exact hb12 | 13 => exact hb13 | 14 => exact hb14 | 15 => exact hb15
    | _ + 16 => omega
  · intro k hk
    match k with
    | 0 => simpa [BitVec.getLsbD_setWidth] using hr0
    | 1 => simpa [BitVec.getLsbD_setWidth] using hr1
    | 2 => simpa [BitVec.getLsbD_setWidth] using hr2
    | 3 => simpa [BitVec.getLsbD_setWidth] using hr3
    | 4 => simpa [BitVec.getLsbD_setWidth] using hr4
    | 5 => simpa [BitVec.getLsbD_setWidth] using hr5
    | 6 => simpa [BitVec.getLsbD_setWidth] using hr6
    | 7 => simpa [BitVec.getLsbD_setWidth] using hr7
    | 8 => simpa [BitVec.getLsbD_setWidth] using hr8
    | 9 => simpa [BitVec.getLsbD_setWidth] using hr9
    | 10 => simpa [BitVec.getLsbD_setWidth] using hr10
    | 11 => simpa [BitVec.getLsbD_setWidth] using hr11
    | 12 => simpa [BitVec.getLsbD_setWidth] using hr12
    | 13 => simpa [BitVec.getLsbD_setWidth] using hr13
    | _ + 14 => omega
  · intro hwr
    rw [hwr] at h2040 ha0 ha1 ha2 ha3
    exact wrom_adareg_capture roms st preW bank h2040 h1241
      (eq_of_ofDual_le ha0) (eq_of_ofDual_le ha1) (eq_of_ofDual_le ha2) (eq_of_ofDual_le ha3)

end Stories260k.Proof.CoreControl
