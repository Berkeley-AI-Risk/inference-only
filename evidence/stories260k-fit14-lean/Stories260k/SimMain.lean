/-
  Executable Lean 4 simulator for the imported fit14 netlists.
  Used by Checkpoint 3 (`tools/validate_icarus.py`) to differentially validate
  the Lean 4 netlist model against Icarus Verilog + pinned Gowin `prim_sim.v`.
-/

import Stories260k.Bit4
import Stories260k.Primitives
import Stories260k.Netlist
import Stories260k.Generated.StartupNetlist
import Stories260k.Generated.RomData
import Stories260k.Generated.ServiceSubmodules
import Stories260k.Generated.ServiceNetlist
import Stories260k.Proof.GowinSim

open Stories260k
open Stories260k.Primitives
open Stories260k.Netlist
open Stories260k.Generated.RomData
open Stories260k.Proof.GowinSim

def bit4Char : Bit4 → Char
  | .zero => '0'
  | .one  => '1'
  | .x    => 'x'
  | .z    => 'z'

def parseBitChar : Char → Bit4
  | '0' => .zero
  | '1' => .one
  | 'z' | 'Z' => .z
  | _   => .x

def bitsToBinStr (wires : Array Bit4) (ids : Array WireId) : String :=
  -- MSB-first for easy comparison with Verilog %b
  String.ofList (ids.toList.reverse.map fun wid => bit4Char (wires.getD wid .x))

/-- Run the 7-FF `stories260k_boundary` netlist on the exact 256-edge PRNG trace
    from `replay/bindings/check_vendor_startup.py`. -/
def runBoundaryCheck : IO Unit := do
  let net := Stories260k.Generated.Startup.boundaryNetlist
  let st0 := configuredState net
  -- Initial fall edge before first rise (matches check_vendor_startup.py)
  let mkIn (btn lock cal : Bool) : Array (WireId × Bit4) := #[
    (Stories260k.Generated.Startup.wire_reset_button_d, Bit4.ofBool btn),
    (Stories260k.Generated.Startup.wire_pll_lock, Bit4.ofBool lock),
    (Stories260k.Generated.Startup.wire_O_LOCK_3, Bit4.ofBool cal),
    (Stories260k.Generated.Startup.wire_core_clk, .zero),
    (Stories260k.Generated.Startup.wire_uart_rx_d, .zero)
  ]
  let (st0a, w0) := evalCombWithInputs net st0 (mkIn false false false)
  let stAfterFall := stepSeqEdge net #[] st0a w0 true
  let (_, wInit) := evalCombWithInputs net stAfterFall (mkIn false false false)
  IO.println s!"INIT rst={bit4Char (wInit.getD Stories260k.Generated.Startup.wire_service_rst_n .x)}"

  let mut st := stAfterFall
  let mut pattern : UInt32 := 0x3e8b47c1
  for i in [:256] do
    pattern := pattern * 1664525 + 1013904223
    let top4 := (pattern >>> 28).toNat
    let btn := (top4 &&& 8) != 0
    let lock := (top4 &&& 2) != 0
    let cal := (top4 &&& 1) != 0
    -- Rising edge
    let (stA, wPre) := evalCombWithInputs net st (mkIn btn lock cal)
    let rstPre := wPre.getD Stories260k.Generated.Startup.wire_service_rst_n .x
    let stRise := stepSeqEdge net #[] stA wPre false
    let (_, wRise) := evalCombWithInputs net stRise (mkIn btn lock cal)
    -- Invert inputs before falling edge (matches check_vendor_startup.py)
    let (stB, wPreFall) := evalCombWithInputs net stRise (mkIn (!btn) (!lock) (!cal))
    let stFall := stepSeqEdge net #[] stB wPreFall true
    let (_, wFall) := evalCombWithInputs net stFall (mkIn (!btn) (!lock) (!cal))
    let l1 := bit4Char (wRise.getD Stories260k.Generated.Startup.wire_lock_sync_1_ .x)
    let l0 := bit4Char (wRise.getD Stories260k.Generated.Startup.wire_lock_sync_0_ .x)
    let b1 := bit4Char (wRise.getD Stories260k.Generated.Startup.wire_button_sync_Z_1_ .x)
    let b0 := bit4Char (wRise.getD Stories260k.Generated.Startup.wire_button_sync_Z_0_ .x)
    IO.println s!"{i} pre_rst={bit4Char rstPre} rise_rst={bit4Char (wRise.getD Stories260k.Generated.Startup.wire_service_rst_n .x)} lock={l1}{l0} btn={b1}{b0} fall_rst={bit4Char (wFall.getD Stories260k.Generated.Startup.wire_service_rst_n .x)}"
    st := stFall

/-- Run unit tests on all sequential & combinational Gowin primitives (matching Icarus testbench). -/
def runPrimitiveChecks : IO Unit := do
  -- 1. ALU modes 0,1,2,3 across all 16 binary input combinations
  for mode in [:4] do
    let mut acc : Nat := 0
    for idx in [:16] do
      let i0 := Bit4.ofBool ((idx &&& 1) != 0)
      let i1 := Bit4.ofBool ((idx &&& 2) != 0)
      let i3 := Bit4.ofBool ((idx &&& 4) != 0)
      let cin := Bit4.ofBool ((idx &&& 8) != 0)
      let (s, c) := evalAlu mode i0 i1 i3 cin
      let sv := if s == .one then 1 else 0
      let cv := if c == .one then 1 else 0
      acc := acc ||| ((sv ||| (cv <<< 1)) <<< (2 * idx))
    IO.println s!"ALU mode={mode} sig={acc}"
  -- 2. SDPB width 32 byte-enable write + same-edge read-before-write
  let mut sb : SdpbState := { mem := Array.replicate 16384 .zero, bpReg := Array.replicate 32 .zero }
  -- Write 0xDEADBEEF at word 3 with all 4 byte enables (ADA = {word3=3 << 5, 4'b1111})
  let ada1 := Bit4.natToBits 14 ((3 <<< 5) ||| 0xF)
  let adb1 := Bit4.natToBits 14 (3 <<< 5)
  let di1  := Bit4.natToBits 32 0xDEADBEEF
  sb := sdpbNext 32 sb .one .one .zero ada1 adb1 di1
  let bp1 := (Bit4.bitsToOptionNat sb.bpReg).getD 0 -- must be 0 (pre-edge read!)
  -- Next cycle: write 0x12345678 with byte enables 4'b0101 (bytes 0 and 2 only), read word 3
  let ada2 := Bit4.natToBits 14 ((3 <<< 5) ||| 0x5)
  let di2  := Bit4.natToBits 32 0x12345678
  sb := sdpbNext 32 sb .one .one .zero ada2 adb1 di2
  let bp2 := (Bit4.bitsToOptionNat sb.bpReg).getD 0 -- must be 0xDEADBEEF
  -- Next cycle: read word 3 -> must be 0xDE34BE78
  sb := sdpbNext 32 sb .zero .one .zero ada2 adb1 di2
  let bp3 := (Bit4.bitsToOptionNat sb.bpReg).getD 0
  IO.println s!"SDPB32 bp1={bp1} bp2={bp2} bp3={bp3}"
  -- 3. SDPX9B width 9 write + read-before-write
  let mut sx : Sdpx9bState := { mem := Array.replicate 18432 .zero, bpReg := Array.replicate 9 .zero }
  let xada := Bit4.natToBits 14 (7 <<< 3)
  sx := sdpx9bNext sx .one .one .zero xada xada (Bit4.natToBits 9 0x1A5)
  let xbp1 := (Bit4.bitsToOptionNat sx.bpReg).getD 0
  sx := sdpx9bNext sx .zero .one .zero xada xada (Bit4.natToBits 9 0)
  let xbp2 := (Bit4.bitsToOptionNat sx.bpReg).getD 0
  IO.println s!"SDPX9B bp1={xbp1} bp2={xbp2}"
  -- 4. RAM16SDP4 combinational read + synchronous write + WRE=X hold (exact Gowin prim_sim.v semantics)
  let mut rm := Array.replicate 64 Bit4.zero
  let r0 := (Bit4.bitsToOptionNat (ram16Read rm (Bit4.natToBits 4 5))).getD 0
  rm := ram16WriteGowin rm .one (Bit4.natToBits 4 5) (Bit4.natToBits 4 0xB)
  let r1 := (Bit4.bitsToOptionNat (ram16Read rm (Bit4.natToBits 4 5))).getD 0
  -- Under Gowin prim_sim.v (`if (WRE)`), WRE = 1'bx holds prior memory (`4'hB`),
  -- while conservative `ram16Write` invalidates to `xxxx` (simulated by `evalObservedRise_simulates_gowin`).
  let rmGowinX := ram16WriteGowin rm .x (Bit4.natToBits 4 5) (Bit4.natToBits 4 0x3)
  let r2 := (Bit4.bitsToOptionNat (ram16Read rmGowinX (Bit4.natToBits 4 5))).getD 99
  let rmConsX := ram16Write rm .x (Bit4.natToBits 4 5) (Bit4.natToBits 4 0x3)
  let consIsX := (ram16Read rmConsX (Bit4.natToBits 4 5)).all (· == .x)
  if !consIsX then
    throw <| IO.userError "Conservative ram16Write failed to produce xxxx on WRE=X"
  IO.println s!"RAM16 r0={r0} r1={r1} r2_wrex={r2}"
  -- 5. Signed MULT12X12, MULT27X36, MULTALU27X18
  let m12 := (Bit4.bitsToOptionNat (signedMul4 12 12 24 (Bit4.natToBits 12 (4096 - 7)) (Bit4.natToBits 12 172))).getD 0
  let m27 := (Bit4.bitsToOptionNat (signedMul4 27 36 63 (Bit4.natToBits 27 ((1 <<< 27) - 123)) (Bit4.natToBits 36 4567))).getD 0
  let malu := (Bit4.bitsToOptionNat (signedMul4 27 18 48 (Bit4.natToBits 27 ((1 <<< 27) - 255)) (Bit4.natToBits 18 ((1 <<< 18) - 1000)))).getD 0
  IO.println s!"MULT m12={m12} m27={m27} malu={malu}"
  -- 6. Fitted 16-bit rotary pROM (`rom_0`) with `AD[13:1]=0, AD[0]=X`:
  --    exact Gowin `promNextGowin` returns 16'h4000 (16384), while conservative `promNext` returns all-X.
  let adX0 := (Array.replicate 14 Bit4.zero).set! 0 .x
  let promGowin := promNextGowin rom_0 16 (Array.replicate 16 .zero) .one .zero adX0
  let promCons  := promNext rom_0 16 (Array.replicate 16 .zero) .one .zero adX0
  if !(promCons.all (· == .x)) then
    throw <| IO.userError "Conservative promNext failed to produce 16'hxxxx on AD[0]=X"
  let p16 := (Bit4.bitsToOptionNat promGowin).getD 99999
  IO.println s!"PROM16 adx0={p16}"

/-- Run full flattened `stories260k_service` on a stimulus file of lines `<rst> <rx>`
    (0 or 1 per line) and print `tx` plus selected probe wires (passed via args) at each rising edge.
    Uses `evalObservedRiseGowin` starting from `gowinSimInitialState` by default (matching Icarus +
    Gowin `prim_sim.v` with `GSR.GSRO = 1'b1`, including `core.w10_product[25] = x` on edge 1). -/
def runServiceTrace (stimPath : String) (probeWireIds : Array WireId) (stride : Nat := 1)
    (useGowin : Bool := true) : IO Unit := do
  let content ← IO.FS.readFile stimPath
  let lines := content.splitOn "\n"
  let net := Stories260k.Generated.Service.serviceNetlist
  let mut st := if useGowin then gowinSimInitialState net else configuredState net
  let mut cycle : Nat := 0
  for rawLine in lines do
    let line := rawLine.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then
      continue
    let parts := line.splitOn " " |>.filter (!·.isEmpty)
    if parts.length < 2 then
      continue
    let rst := parseBitChar (parts[0]!.toList.headD 'x')
    let rx  := parseBitChar (parts[1]!.toList.headD 'x')
    let inputs : Array (WireId × Bit4) := #[
      (Stories260k.Generated.Service.wire_service_rst_n, rst),
      (Stories260k.Generated.Service.wire_uart_rx_d, rx),
      (Stories260k.Generated.Service.wire_core_clk, .zero)
    ]
    let (nextSt, _preW, postW) :=
      if useGowin then evalObservedRiseGowin net serviceRoms st inputs
      else evalObservedRise net serviceRoms st inputs
    st := nextSt
    if stride <= 1 || cycle % stride == 0 then
      let tx := bit4Char (postW.getD Stories260k.Generated.Service.wire_uart_tx_d .x)
      let extras := probeWireIds.toList.map fun wid => bit4Char (postW.getD wid .x)
      let extraStr := if extras.isEmpty then "" else " " ++ String.ofList extras
      IO.println s!"{cycle} {tx}{extraStr}"
    cycle := cycle + 1

/-- Check asserted reset from `allXState` on the full flattened `stories260k_service` netlist. -/
def runAssertedResetAudit : IO Unit := do
  let net := Stories260k.Generated.Service.serviceNetlist
  let x0 := allXState net
  for rxBool in [false, true] do
    let inputs : Array (WireId × Bit4) := #[
      (Stories260k.Generated.Service.wire_service_rst_n, .zero),
      (Stories260k.Generated.Service.wire_uart_rx_d, Bit4.ofBool rxBool),
      (Stories260k.Generated.Service.wire_core_clk, .zero)
    ]
    let (st1, preW, postW) := evalObservedRise net serviceRoms x0 inputs
    let txPost := bit4Char (postW.getD Stories260k.Generated.Service.wire_uart_tx_d .x)
    let txPre  := bit4Char (preW.getD Stories260k.Generated.Service.wire_uart_tx_d .x)
    let binDffs := st1.dffs.foldl (fun acc b => if b.isBinary then acc + 1 else acc) 0
    IO.println s!"allX_reset rx={rxBool} pre_tx={txPre} post_tx={txPost} binary_dffs={binDffs}/{st1.dffs.size}"

def main (args : List String) : IO Unit := do
  match args with
  | ["boundary"] => runBoundaryCheck
  | ["primitives"] => runPrimitiveChecks
  | ["asserted-reset"] => runAssertedResetAudit
  | "service" :: stimPath :: rest =>
    let stride := match rest with
      | s :: _ => s.toNat?.getD 1
      | [] => 1
    let probes := match rest with
      | _ :: ps => ps.toArray.filterMap String.toNat?
      | [] => #[]
    runServiceTrace stimPath probes stride true
  | "service-conservative" :: stimPath :: rest =>
    let stride := match rest with
      | s :: _ => s.toNat?.getD 1
      | [] => 1
    let probes := match rest with
      | _ :: ps => ps.toArray.filterMap String.toNat?
      | [] => #[]
    runServiceTrace stimPath probes stride false
  | _ =>
    IO.eprintln "Usage: stories260k-sim <boundary | primitives | asserted-reset | service <stim.txt> [stride] [probeWireIds...]>"
    IO.Process.exit 1
