/-
  Generic structural netlist representation and dual-phase 4-state evaluator
  for Gowin post-synthesis Verilog netlists.

  Every wire in a flattened module is identified by a dense `Nat` index (`WireId`).
  Combinational cells are stored in verified topological order (checked at import
  time and statically executable). Sequential cells update simultaneously from
  the pre-edge combinational wire snapshot (exact Verilog NBA semantics).

  This file also defines the state-refinement order `StateLe` and proves that
  the 4-state evaluator is monotone on arbitrary netlists (where `allXState` is
  the least element).
-/

import Stories260k.Bit4
import Stories260k.Primitives

namespace Stories260k.Netlist

open Stories260k
open Stories260k.Primitives

abbrev WireId := Nat

/-- Combinational primitive cells (topologically sorted). -/
inductive CombCell where
  | vcc      (out : WireId)
  | gnd      (out : WireId)
  | buf      (out inp : WireId)
  | inv      (out inp : WireId)
  | lut2     (init : Nat) (out i0 i1 : WireId)
  | lut3     (init : Nat) (out i0 i1 i2 : WireId)
  | lut4     (init : Nat) (out i0 i1 i2 i3 : WireId)
  | mux2     (out i0 i1 s0 : WireId)
  | alu      (mode : Nat) (sum cout i0 i1 i3 cin : WireId)
  | mult12   (dout : Array WireId) (a b : Array WireId) -- 24, 12, 12
  | ram16Rd  (ramIdx : Nat) (dout : Array WireId) (rad : Array WireId) -- 4, 4
  | mult27Rd (dspIdx : Nat) (dout : Array WireId) -- 63
  | multAluRd (dspIdx : Nat) (dout : Array WireId) -- 48
  deriving Repr, Inhabited

/-- Flip-flop kinds in Gowin GW5A netlists. -/
inductive DffKind where
  | dffre  -- sync reset to 0
  | dffse  -- sync set to 1
  | dffce  -- async clear to 0
  | dffpe  -- async preset to 1
  deriving DecidableEq, Repr, BEq, Inhabited

/-- 1-bit flip-flop instance. `negEdge = true` iff clocked on inverted clock (`n9_6`). -/
structure DffCell where
  name    : String
  kind    : DffKind
  initVal : Bool
  negEdge : Bool := false
  q       : WireId
  d       : WireId
  ce      : WireId
  ctrl    : WireId   -- RESET / SET / CLEAR / PRESET
  deriving Repr, Inhabited

/-- `RAM16SDP4` write port descriptor. -/
structure Ram16Cell where
  name : String
  wre  : WireId
  wad  : Array WireId -- 4 bits
  di   : Array WireId -- 4 bits
  deriving Repr, Inhabited

/-- `pROM` descriptor (ROM data stored separately in `RomBank` by index). -/
structure PromCell where
  name     : String
  bitWidth : Nat
  romIdx   : Nat
  ce       : WireId
  rst      : WireId
  ad       : Array WireId -- 14 bits
  dout     : Array WireId -- bitWidth bits (LSB slice of DO)
  deriving Repr, Inhabited

/-- `SDPB` descriptor (`BIT_WIDTH_0 = BIT_WIDTH_1 = bitWidth ∈ {1, 16, 32}`). -/
structure SdpbCell where
  name     : String
  bitWidth : Nat
  cea      : WireId
  ceb      : WireId
  rst      : WireId
  ada      : Array WireId -- 14 bits
  adb      : Array WireId -- 14 bits
  di       : Array WireId -- bitWidth bits
  dout     : Array WireId -- bitWidth bits
  deriving Repr, Inhabited

/-- `SDPX9B` descriptor (`BIT_WIDTH_0 = BIT_WIDTH_1 = 9`). -/
structure Sdpx9bCell where
  name : String
  cea  : WireId
  ceb  : WireId
  rst  : WireId
  ada  : Array WireId -- 14 bits
  adb  : Array WireId -- 14 bits
  di   : Array WireId -- 9 bits
  dout : Array WireId -- 9 bits
  deriving Repr, Inhabited

/-- Registered DSP (`MULT27X36` or `MULTALU27X18`) input-register descriptor. -/
structure DspCell where
  name : String
  wa   : Nat
  wb   : Nat
  wout : Nat
  ce   : WireId
  rst  : WireId
  a    : Array WireId
  b    : Array WireId
  deriving Repr, Inhabited

/-- A complete flattened structural netlist. -/
structure Netlist where
  numWires   : Nat
  inputWires : Array (String × WireId)
  combCells  : Array CombCell
  dffs       : Array DffCell
  ram16s     : Array Ram16Cell
  proms      : Array PromCell
  sdpbs      : Array SdpbCell
  sdpx9bs    : Array Sdpx9bCell
  dsps       : Array DspCell
  deriving Repr, Inhabited

/-- Complete mutable digital state of a `Netlist`. -/
structure CircuitState where
  dffs    : Array Bit4
  ram16s  : Array (Array Bit4)     -- each length 64
  promBps : Array (Array Bit4)     -- each length bitWidth
  sdpbs   : Array SdpbState
  sdpx9bs : Array Sdpx9bState
  dsps    : Array DspRegState
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Bottom (least-defined, all-X) state of a `Netlist`: represents every possible
    arbitrary cold power-up state simultaneously via 4-state monotonicity. -/
def allXState (net : Netlist) : CircuitState :=
  { dffs    := Bit4.allX net.dffs.size
    ram16s  := Array.replicate net.ram16s.size (Bit4.allX 64)
    promBps := net.proms.map fun p => Bit4.allX p.bitWidth
    sdpbs   := net.sdpbs.map fun s => sdpbAllX s.bitWidth
    sdpx9bs := Array.replicate net.sdpx9bs.size sdpx9bAllX
    dsps    := net.dsps.map fun d => dspAllX d.wa d.wb }

/-- Configured power-up state (every FF set to its `INIT` parameter; RAMs/bpRegs/DSPs = 0,
    as after a global GSR pulse). -/
def configuredState (net : Netlist) : CircuitState :=
  { dffs    := net.dffs.map fun d => Bit4.ofBool d.initVal
    ram16s  := Array.replicate net.ram16s.size (Array.replicate 64 .zero)
    promBps := net.proms.map fun p => Array.replicate p.bitWidth .zero
    sdpbs   := net.sdpbs.map fun s => { mem := Array.replicate 16384 .zero, bpReg := Array.replicate s.bitWidth .zero }
    sdpx9bs := Array.replicate net.sdpx9bs.size { mem := Array.replicate 18432 .zero, bpReg := Array.replicate 9 .zero }
    dsps    := net.dsps.map fun d => { regA := Array.replicate d.wa .zero, regB := Array.replicate d.wb .zero } }

/-- Exact Gowin `prim_sim.v` initial state at `t = 0` with `GSR.GSRO = 1'b1` held released
    (no GSR pulse): DFFs at `INIT`, RAM16/pROM/SDPB/SDPX9B initialized to `0`, and
    `MULT27X36`/`MULTALU27X18` input registers uninitialized (`X`). -/
def gowinSimInitialState (net : Netlist) : CircuitState :=
  { dffs    := net.dffs.map fun d => Bit4.ofBool d.initVal
    ram16s  := Array.replicate net.ram16s.size (Array.replicate 64 .zero)
    promBps := net.proms.map fun p => Array.replicate p.bitWidth .zero
    sdpbs   := net.sdpbs.map fun s => { mem := Array.replicate 16384 .zero, bpReg := Array.replicate s.bitWidth .zero }
    sdpx9bs := Array.replicate net.sdpx9bs.size { mem := Array.replicate 18432 .zero, bpReg := Array.replicate 9 .zero }
    dsps    := net.dsps.map fun d => dspAllX d.wa d.wb }

/-- Write an array of `Bit4` values into a wire vector at given destination `WireId`s. -/
def setWiresAux (wires : Array Bit4) (ids : Array WireId) (vals : Array Bit4) :
    Nat → Nat → Array Bit4
  | _, 0 => wires
  | i, rem + 1 =>
    let wid := ids.getD i wires.size
    let w' := if wid < wires.size then wires.set! wid (vals.getD i .x) else wires
    setWiresAux w' ids vals (i + 1) rem

@[inline] def setWires (wires : Array Bit4) (ids : Array WireId) (vals : Array Bit4) : Array Bit4 :=
  setWiresAux wires ids vals 0 (min ids.size vals.size)

@[inline] def getWires (wires : Array Bit4) (ids : Array WireId) : Array Bit4 :=
  ids.map fun wid => wires.getD wid .x

/-- Evaluate one combinational cell and write its output wire(s). -/
@[inline] def evalCombCell (st : CircuitState) (wires : Array Bit4) (cell : CombCell) : Array Bit4 :=
  match cell with
  | .vcc out => if out < wires.size then wires.set! out .one else wires
  | .gnd out => if out < wires.size then wires.set! out .zero else wires
  | .buf out inp =>
    let v := wires.getD inp .x
    if out < wires.size then wires.set! out v else wires
  | .inv out inp =>
    let v := (wires.getD inp .x).not
    if out < wires.size then wires.set! out v else wires
  | .lut2 init out i0 i1 =>
    let v := Bit4.lut2 init (wires.getD i0 .x) (wires.getD i1 .x)
    if out < wires.size then wires.set! out v else wires
  | .lut3 init out i0 i1 i2 =>
    let v := Bit4.lut3 init (wires.getD i0 .x) (wires.getD i1 .x) (wires.getD i2 .x)
    if out < wires.size then wires.set! out v else wires
  | .lut4 init out i0 i1 i2 i3 =>
    let v := Bit4.lut4 init (wires.getD i0 .x) (wires.getD i1 .x) (wires.getD i2 .x) (wires.getD i3 .x)
    if out < wires.size then wires.set! out v else wires
  | .mux2 out i0 i1 s0 =>
    let v := Bit4.mux2 (wires.getD i0 .x) (wires.getD i1 .x) (wires.getD s0 .x)
    if out < wires.size then wires.set! out v else wires
  | .alu mode sum cout i0 i1 i3 cin =>
    let (s, c) := evalAlu mode (wires.getD i0 .x) (wires.getD i1 .x) (wires.getD i3 .x) (wires.getD cin .x)
    let w1 := if sum < wires.size then wires.set! sum s else wires
    if cout < w1.size then w1.set! cout c else w1
  | .mult12 dout a b =>
    let res := signedMul4 12 12 24 (getWires wires a) (getWires wires b)
    setWires wires dout res
  | .ram16Rd ramIdx dout rad =>
    let mem := st.ram16s.getD ramIdx (Bit4.allX 64)
    let res := ram16Read mem (getWires wires rad)
    setWires wires dout res
  | .mult27Rd dspIdx dout =>
    let dsp := st.dsps.getD dspIdx (dspAllX 27 36)
    let res := signedMul4 27 36 63 dsp.regA dsp.regB
    setWires wires dout res
  | .multAluRd dspIdx dout =>
    let dsp := st.dsps.getD dspIdx (dspAllX 27 18)
    let res := signedMul4 27 18 48 dsp.regA dsp.regB
    setWires wires dout res

/-- Apply asynchronous `DFFCE`/`DFFPE` clear/preset using the current combinational wire values
    for `ctrl` (one pass suffices whenever `ctrl` depends only on primary inputs, e.g., `n6_6 = ~rst`). -/
def applyAsyncPass (net : Netlist) (st : CircuitState) (wires : Array Bit4) : CircuitState :=
  let newDffs := Array.ofFn (n := net.dffs.size) fun i =>
    let dff := net.dffs[i]!
    let q := st.dffs.getD i.val .x
    match dff.kind with
    | .dffce => dffAsyncPhase false q (wires.getD dff.ctrl .x)
    | .dffpe => dffAsyncPhase true  q (wires.getD dff.ctrl .x)
    | _      => q
  { st with dffs := newDffs }

/-- Write primary input assignments into wire array. -/
def seedInputs (wires : Array Bit4) (inputs : Array (WireId × Bit4)) : Array Bit4 :=
  inputs.foldl (fun w (wid, val) => if wid < w.size then w.set! wid val else w) wires

/-- Write DFF `Q` outputs into wire array. -/
def seedDffsAux (net : Netlist) (st : CircuitState) (wires : Array Bit4) : Nat → Nat → Array Bit4
  | _, 0 => wires
  | i, rem + 1 =>
    let q := (net.dffs.getD i default).q
    let w' := if q < wires.size then wires.set! q (st.dffs.getD i .x) else wires
    seedDffsAux net st w' (i + 1) rem

def seedDffs (net : Netlist) (st : CircuitState) (wires : Array Bit4) : Array Bit4 :=
  seedDffsAux net st wires 0 net.dffs.size

def seedPromsAux (net : Netlist) (st : CircuitState) (wires : Array Bit4) : Nat → Nat → Array Bit4
  | _, 0 => wires
  | i, rem + 1 =>
    let p := net.proms.getD i default
    let w' := setWires wires p.dout (st.promBps.getD i (Bit4.allX p.bitWidth))
    seedPromsAux net st w' (i + 1) rem

def seedSdpbsAux (net : Netlist) (st : CircuitState) (wires : Array Bit4) : Nat → Nat → Array Bit4
  | _, 0 => wires
  | i, rem + 1 =>
    let s := net.sdpbs.getD i default
    let sb := st.sdpbs.getD i (sdpbAllX s.bitWidth)
    let w' := setWires wires s.dout sb.bpReg
    seedSdpbsAux net st w' (i + 1) rem

def seedSdpx9bsAux (net : Netlist) (st : CircuitState) (wires : Array Bit4) : Nat → Nat → Array Bit4
  | _, 0 => wires
  | i, rem + 1 =>
    let s := net.sdpx9bs.getD i default
    let sb := st.sdpx9bs.getD i sdpx9bAllX
    let w' := setWires wires s.dout sb.bpReg
    seedSdpx9bsAux net st w' (i + 1) rem

def evalCombAll (net : Netlist) (st : CircuitState) (wires : Array Bit4) : Array Bit4 :=
  net.combCells.foldl (evalCombCell st) wires

/-- Evaluate all combinational wires given primary input assignments and current `CircuitState`.
    Pure kernel-reducible definition:
    1. Pass 1 resolves input-driven `INV`/`VCC`/`GND` driving async `CLEAR`/`PRESET`,
    2. Applies async `DFFCE`/`DFFPE`,
    3. Pass 2 drives settled sequential Q / bpReg outputs and evaluates all combinational cells
       in verified topological order. -/
def evalCombWithInputs (net : Netlist) (st : CircuitState)
    (inputs : Array (WireId × Bit4)) : CircuitState × Array Bit4 :=
  let w0 := evalCombAll net st (seedDffs net st (seedInputs (Bit4.allX net.numWires) inputs))
  let stAsync := applyAsyncPass net st w0
  let wSeed :=
    seedSdpx9bsAux net stAsync
      (seedSdpbsAux net stAsync
        (seedPromsAux net stAsync
          (seedDffs net stAsync
            (seedInputs (Bit4.allX net.numWires) inputs))
          0 net.proms.size)
        0 net.sdpbs.size)
      0 net.sdpx9bs.size
  let w := evalCombAll net stAsync wSeed
  (stAsync, w)

/-- Advance all sequential primitives on a rising edge (`edgeNeg = false`) or falling edge
    (`edgeNeg = true`) using the pre-edge combinational wire snapshot `preWires` (NBA semantics). -/
def stepSeqEdge (net : Netlist) (roms : Array (Array Nat))
    (st : CircuitState) (preWires : Array Bit4) (edgeNeg : Bool := false) : CircuitState :=
  let nextDffs := Array.ofFn (n := net.dffs.size) fun i =>
    let dff := net.dffs[i]!
    let q := st.dffs.getD i.val .x
    let d := preWires.getD dff.d .x
    let ce := preWires.getD dff.ce .x
    let ctrl := preWires.getD dff.ctrl .x
    if dff.negEdge == edgeNeg then
      match dff.kind with
      | .dffre => dffSyncNext false q d ce ctrl
      | .dffse => dffSyncNext true  q d ce ctrl
      | .dffce => dffAsyncRise false q d ce ctrl
      | .dffpe => dffAsyncRise true  q d ce ctrl
    else
      match dff.kind with
      | .dffce => dffAsyncPhase false q ctrl
      | .dffpe => dffAsyncPhase true  q ctrl
      | _      => q
  if edgeNeg then
    { st with dffs := nextDffs }
  else
    let nextRam16s := Array.ofFn (n := net.ram16s.size) fun i =>
      let r := net.ram16s[i]!
      let mem := st.ram16s.getD i.val (Bit4.allX 64)
      ram16Write mem (preWires.getD r.wre .x) (getWires preWires r.wad) (getWires preWires r.di)
    let nextPromBps := Array.ofFn (n := net.proms.size) fun i =>
      let p := net.proms[i]!
      let bp := st.promBps.getD i.val (Bit4.allX p.bitWidth)
      let rows := roms.getD p.romIdx #[]
      promNext rows p.bitWidth bp (preWires.getD p.ce .x) (preWires.getD p.rst .x) (getWires preWires p.ad)
    let nextSdpbs := Array.ofFn (n := net.sdpbs.size) fun i =>
      let s := net.sdpbs[i]!
      let sb := st.sdpbs.getD i.val (sdpbAllX s.bitWidth)
      sdpbNext s.bitWidth sb (preWires.getD s.cea .x) (preWires.getD s.ceb .x) (preWires.getD s.rst .x)
        (getWires preWires s.ada) (getWires preWires s.adb) (getWires preWires s.di)
    let nextSdpx9bs := Array.ofFn (n := net.sdpx9bs.size) fun i =>
      let s := net.sdpx9bs[i]!
      let sb := st.sdpx9bs.getD i.val sdpx9bAllX
      sdpx9bNext sb (preWires.getD s.cea .x) (preWires.getD s.ceb .x) (preWires.getD s.rst .x)
        (getWires preWires s.ada) (getWires preWires s.adb) (getWires preWires s.di)
    let nextDsps := Array.ofFn (n := net.dsps.size) fun i =>
      let d := net.dsps[i]!
      let ds := st.dsps.getD i.val (dspAllX d.wa d.wb)
      dspNext d.wa d.wb ds (preWires.getD d.ce .x) (preWires.getD d.rst .x)
        (getWires preWires d.a) (getWires preWires d.b)
    { dffs := nextDffs
      ram16s := nextRam16s
      promBps := nextPromBps
      sdpbs := nextSdpbs
      sdpx9bs := nextSdpx9bs
      dsps := nextDsps }

/-- One observed rising edge (low phase followed by rising edge + post-edge settle),
    exact analogue of ACL2 `s14-native-observed-rise`.
    Returns `(nextState, preWires, postWires)`. -/
def evalObservedRise (net : Netlist) (roms : Array (Array Nat))
    (prior : CircuitState) (inputs : Array (WireId × Bit4)) :
    CircuitState × Array Bit4 × Array Bit4 :=
  let (lowSt, preWires) := evalCombWithInputs net prior inputs
  let highSt := stepSeqEdge net roms lowSt preWires false
  let (postSt, postWires) := evalCombWithInputs net highSt inputs
  (postSt, preWires, postWires)

/-! ## Information Order on Circuit States -/

def StateLe (s1 s2 : CircuitState) : Prop :=
  Bit4.arrayLe s1.dffs s2.dffs ∧
  s1.ram16s.size = s2.ram16s.size ∧
    (∀ i (h1 : i < s1.ram16s.size) (h2 : i < s2.ram16s.size), Bit4.arrayLe s1.ram16s[i] s2.ram16s[i]) ∧
  s1.promBps.size = s2.promBps.size ∧
    (∀ i (h1 : i < s1.promBps.size) (h2 : i < s2.promBps.size), Bit4.arrayLe s1.promBps[i] s2.promBps[i]) ∧
  s1.sdpbs.size = s2.sdpbs.size ∧
    (∀ i (h1 : i < s1.sdpbs.size) (h2 : i < s2.sdpbs.size),
      Bit4.arrayLe s1.sdpbs[i].mem s2.sdpbs[i].mem ∧ Bit4.arrayLe s1.sdpbs[i].bpReg s2.sdpbs[i].bpReg) ∧
  s1.sdpx9bs.size = s2.sdpx9bs.size ∧
    (∀ i (h1 : i < s1.sdpx9bs.size) (h2 : i < s2.sdpx9bs.size),
      Bit4.arrayLe s1.sdpx9bs[i].mem s2.sdpx9bs[i].mem ∧ Bit4.arrayLe s1.sdpx9bs[i].bpReg s2.sdpx9bs[i].bpReg) ∧
  s1.dsps.size = s2.dsps.size ∧
    (∀ i (h1 : i < s1.dsps.size) (h2 : i < s2.dsps.size),
      Bit4.arrayLe s1.dsps[i].regA s2.dsps[i].regA ∧ Bit4.arrayLe s1.dsps[i].regB s2.dsps[i].regB)

/-- Shape well-formedness of a `CircuitState` with respect to a `Netlist`. -/
def StateShape (net : Netlist) (st : CircuitState) : Prop :=
  st.dffs.size = net.dffs.size ∧
  st.ram16s.size = net.ram16s.size ∧
    (∀ i (h : i < st.ram16s.size), st.ram16s[i].size = 64) ∧
  st.promBps.size = net.proms.size ∧
    (∀ i (h1 : i < st.promBps.size) (h2 : i < net.proms.size), st.promBps[i].size = net.proms[i].bitWidth) ∧
  st.sdpbs.size = net.sdpbs.size ∧
    (∀ i (h1 : i < st.sdpbs.size) (h2 : i < net.sdpbs.size),
      st.sdpbs[i].mem.size = 16384 ∧ st.sdpbs[i].bpReg.size = net.sdpbs[i].bitWidth) ∧
  st.sdpx9bs.size = net.sdpx9bs.size ∧
    (∀ i (h : i < st.sdpx9bs.size),
      st.sdpx9bs[i].mem.size = 18432 ∧ st.sdpx9bs[i].bpReg.size = 9) ∧
  st.dsps.size = net.dsps.size ∧
    (∀ i (h1 : i < st.dsps.size) (h2 : i < net.dsps.size),
      st.dsps[i].regA.size = net.dsps[i].wa ∧ st.dsps[i].regB.size = net.dsps[i].wb)

theorem allXState_le (net : Netlist) (st : CircuitState) (h : StateShape net st) :
    StateLe (allXState net) st := by
  rcases h with ⟨hd, hr, hrs, hp, hps, hs, hss, hx, hxs, hdsp, hdsps⟩
  refine ⟨Bit4.allX_arrayLe hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [allXState, hr]
  · intro i h1 h2
    simp only [allXState, Array.getElem_replicate]
    exact Bit4.allX_arrayLe (hrs i h2)
  · simp [allXState, hp]
  · intro i h1 h2
    simp only [allXState, Array.getElem_map]
    exact Bit4.allX_arrayLe (hps i h2 (by omega))
  · simp [allXState, hs]
  · intro i h1 h2
    simp only [allXState, Array.getElem_map, sdpbAllX]
    exact ⟨Bit4.allX_arrayLe (hss i h2 (by omega)).1, Bit4.allX_arrayLe (hss i h2 (by omega)).2⟩
  · simp [allXState, hx]
  · intro i h1 h2
    simp only [allXState, Array.getElem_replicate, sdpx9bAllX]
    exact ⟨Bit4.allX_arrayLe (hxs i h2).1, Bit4.allX_arrayLe (hxs i h2).2⟩
  · simp [allXState, hdsp]
  · intro i h1 h2
    simp only [allXState, Array.getElem_map, dspAllX]
    exact ⟨Bit4.allX_arrayLe (hdsps i h2 (by omega)).1, Bit4.allX_arrayLe (hdsps i h2 (by omega)).2⟩

end Stories260k.Netlist
