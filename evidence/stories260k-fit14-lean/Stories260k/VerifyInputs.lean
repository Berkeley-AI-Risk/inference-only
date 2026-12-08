/-
  Standalone Pure-Lean Input, Elaboration, Clock, `prim_sim.v`, & ACL2 SVEX Verifier
  (`lake exe verify-inputs`).

  Authenticates and checks the concrete inputs in Lean. The hardware preparation
  and ACL2 SVEX export are described in the release README. The verifier
  reads the raw pinned external files from `Berkeley-AI-Risk/inference-only`
  (`evidence/stories260k-fit14`), plus the pinned Gowin EDA 1.9.12.04
  `prim_sim.v` and the exported ACL2 SVEX DAG `s14-native-machine.dag` (neither
  committed to Git), verifies every SHA-256 digest using pure-Lean FIPS 180-4
  SHA-256, parses and hierarchically elaborates `stories260k.vg` completely in pure
  Lean 4 (verifying every sequential primitive's clock connection, including a live
  grounded-RAM-clock rejection regression on `max_mem_max_mem_0_0_s`), parses
  `rom-inputs.lisp`, `event-inputs.lisp`, `issue-contacts.lisp`, `polarity-inputs.lisp`,
  and `native-machine-inputs.lisp` completely in pure Lean 4, verifies `prim_sim.v`
  (all 25 GW5A primitives + 10 live negative mutations below SHA-256), and verifies
  ACL2's `*s14-native-service-machine*` (`s14-native-machine.dag`) via
  `checkSvexMachine` (+ 8 live negative mutations below SHA-256):
    - `Stories260k.Generated.Service.serviceNetlist` & port/DFF/clock bindings
    - `Stories260k.Generated.RomData.serviceRoms` (all 169 Gowin pROM tables)
    - `Stories260k.Generated.Startup.boundaryNetlist`, `boardWiringModules`,
      `txLutInit`, `txBusyInit`, `txShift0Init`, and all 13 boundary wire IDs
    - `Stories260k.Spec.publicRomFn` (all 265,153 parameters across 14 tensors)
    - `Stories260k.Generated.ObserverContacts` (all 47 lanes, control contacts,
      destination indices, physical issue pins, and multiply polarity contacts)
    - `Stories260k.Generated.SvexContacts` (all 47 SVEX lanes, 19 controls, 78 issue
      pins, 4 polarity contacts, 3,379 PRE contacts, 1,808 POST contacts, & 1,787 DFF bindings)
    - `prim_sim.v` (all 25 GW5A primitives + `mux2` UDP + `MUX2/4/8/16`, incl. `pROM` AD[0]=X)
    - `s14-native-machine.dag` (`*s14-native-service-machine*` 2-pass symbolic + Edge-0 checker)
-/

import Stories260k.VerilogElab
import Stories260k.PrimVerify
import Stories260k.SvexSem
import Stories260k.SvexVerify
import Stories260k.Generated.StartupNetlist
import Stories260k.Generated.ServiceNetlist
import Stories260k.Generated.RomData
import Stories260k.Generated.ObserverContacts
import Stories260k.Generated.SvexContacts
import Stories260k.Spec.PublicRom

open Stories260k Stories260k.Netlist Stories260k.Spec Stories260k.VerilogElab
open Stories260k.PrimVerify Stories260k.SvexSem Stories260k.SvexVerify
open Stories260k.Generated.Startup Stories260k.Generated.Service
open Stories260k.Generated.RomData Stories260k.Generated.ObserverContacts
open Stories260k.Generated.SvexContacts

def expectedNetlistSha256 : String :=
  "9a050a27a9b5a2a7143dd63e5d1779ee7f149541057d326c87613c166f90f6da"

def expectedRomInputsSha256 : String :=
  "a025099f5f72e9c917c0b00e8275ea78a091ae4fa0481f0de31ebe4e74d887e2"

def expectedEventInputsSha256 : String :=
  "b9bb9fca9ea8a76e7f19e3709c46e1e9d8688ea4e280107feb47d6a0950a1399"

def expectedIssueContactsSha256 : String :=
  "876327c91099be88101de2191d57fd1cf6facd40b7d68392221274c5b9703643"

def expectedPolarityInputsSha256 : String :=
  "e00bcb6f181f504977c38c48c047a9a67b0ca9820d39f48e47172520bb01ae79"

def expectedProgramLispSha256 : String :=
  "d3debfc12d620f714ecb47e120a93abdfb49341183707b1fd226a7d7d266b80a"

def expectedServiceLispSha256 : String :=
  "1a084bf130fafd2ac8203da01c2037ca0e693ad5606e270542b8014c9ef6cadc"

def expectedServiceV2LispSha256 : String :=
  "300149a7c4fcc42c390fd52befa43e2ca200e8c9988a73721a715d7155fc3feb"

def expectedNativeMachineInputsSha256 : String :=
  "dc9f3ddb712f693ff3d31d6c5dca32b7e9447fdebc21b5623e9c4b79eca99c89"

def expectedNativeMachineSha256 : String :=
  "2cd2689ead6166b70328ec6cf233a049fcc82dcd644502d188bbed9fd1460789"

def expectedNativeHistorySha256 : String :=
  "b1f78ac303ba1971446fcebedac2d03ec16f0e950c6eafab8b5195955f368cd0"

def expectedObserverLanesSha256 : String :=
  "e39333c1e2b8a1e6d37fe45a5b8f924af0e50e2f2a04cd9555efb9f932a941b1"

def expectedOrderedObserverSha256 : String :=
  "ced13bf9ca9343dae699ed59147bfd4714e8e3448ac2ae69391daac25388f1a2"

def expectedPayloadObserverSha256 : String :=
  "c10953b15828936eee03d7b8d572c8bd2ae994a491a83d312251e9bd097a8787"

def expectedPowerupBoundarySha256 : String :=
  "959381d5d605dd68555fe5f87630ee51f6e648b83cd759e8ac923a862d1d3830"

def expectedFit14InferenceOnlySha256 : String :=
  "2b58e990f053bb681d1f15404a17a75ec4d83ed88c76c62f12e2eef32d9e8497"

def expectedFit14FromPowerupSha256 : String :=
  "63647fe1ddb2fbd6fd160bf33d9b1e885d9d6efd2b3c592e05d9b86e045a9c7e"

def expectedSvexMachineSha256 : String :=
  "80b550d1fe0f0a34bb407b565a7afc17428a9b7771ef51071f3abb0c4f54dec9"

private def checkEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw <| IO.userError s!"MISMATCH in {label}: actual={reprStr actual} vs compiled={reprStr expected}"

private def readAndCheckSha (label : String) (path : System.FilePath) (expectedSha : String) :
    IO ByteArray := do
  let bs ← IO.FS.readBinFile path
  let actual := sha256Hex bs
  if actual != expectedSha then
    throw <| IO.userError s!"SHA-256 mismatch for {label} ({path}): expected {expectedSha}, got {actual}"
  IO.println s!"  [OK] {label}: {bs.size} bytes, SHA-256 = {actual}"
  return bs

private def unwrapOrFail {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error msg => throw <| IO.userError msg

/-! ### Pure-Lean `SvexContacts` Verification Against Raw Public Lisp Files -/

private inductive MiniSExp where
  | sym (s : String)
  | str (s : String)
  | int (n : Int)
  | lst (xs : Array MiniSExp)
  deriving Repr, Inhabited

private def sliceUtf8 (bs : ByteArray) (lo hi : Nat) : String :=
  String.fromUTF8! (bs.extract lo hi)

private def lexMiniSExp (bs : ByteArray) : Except String (Array String) := do
  let n := bs.size
  let mut i := 0
  let mut toks : Array String := #[]
  while i < n do
    let b := bs.get! i
    if b == 32 || b == 9 || b == 10 || b == 13 then
      i := i + 1
    else if b == 59 then
      while i < n && bs.get! i != 10 do i := i + 1
    else if b == 39 && i + 1 < n && bs.get! (i + 1) == 40 then
      toks := toks.push "'("; i := i + 2
    else if b == 40 then
      toks := toks.push "("; i := i + 1
    else if b == 41 then
      toks := toks.push ")"; i := i + 1
    else if b == 34 then
      let start := i
      i := i + 1
      while i < n && bs.get! i != 34 do i := i + 1
      if i >= n then throw "Unterminated Lisp string"
      i := i + 1
      toks := toks.push (sliceUtf8 bs start i)
    else
      let start := i
      while i < n do
        let c := bs.get! i
        if c == 32 || c == 9 || c == 10 || c == 13 || c == 40 || c == 41 || c == 59 then break
        i := i + 1
      toks := toks.push (sliceUtf8 bs start i)
  return toks

private partial def parseMiniOne (toks : Array String) : StateT Nat (Except String) MiniSExp := do
  let pos ← get
  let some t := toks[pos]? | throw "Unexpected EOF in S-expression"
  set (pos + 1)
  if t == "'(" then
    let mut out : Array MiniSExp := #[]
    repeat do
      let p ← get
      let some nxt := toks[p]? | throw "Unterminated quoted list"
      if nxt == ")" then set (p + 1); break
      out := out.push (← parseMiniOne toks)
    return .lst #[.sym "quote", .lst out]
  else if t == "(" then
    let mut out : Array MiniSExp := #[]
    repeat do
      let p ← get
      let some nxt := toks[p]? | throw "Unterminated list"
      if nxt == ")" then set (p + 1); break
      out := out.push (← parseMiniOne toks)
    return .lst out
  else if t.startsWith "\"" && t.endsWith "\"" && t.length >= 2 then
    return .str ((t.drop 1).dropEnd 1).toString
  else if let some z := t.toInt? then
    return .int z
  else
    return .sym t

private def parseMiniDefconsts (bs : ByteArray) : Except String (Std.HashMap String MiniSExp) := do
  let toks ← lexMiniSExp bs
  let run : StateT Nat (Except String) (Std.HashMap String MiniSExp) := do
    let mut m : Std.HashMap String MiniSExp := Std.HashMap.emptyWithCapacity 16
    while (← get) < toks.size do
      let form ← parseMiniOne toks
      match form with
      | .lst xs =>
        if xs.size >= 3 then
          match xs[0]!, xs[1]! with
          | .sym "defconst", .sym cname =>
            let val := match xs[2]! with
              | .lst #[.sym "quote", inner] => inner
              | other => other
            m := m.insert cname val
          | _, _ => pure ()
      | _ => pure ()
    return m
  let (m, _) ← run.run 0
  return m

private def miniStr : MiniSExp → Except String String
  | .str s | .sym s => pure s
  | other => throw s!"Expected string/symbol, got {reprStr other}"

private def miniNat : MiniSExp → Except String Nat
  | .int z => if z >= 0 then pure z.toNat else throw s!"Expected non-negative int, got {z}"
  | other => throw s!"Expected int, got {reprStr other}"

private partial def parseSvexProbeBitExpr : MiniSExp → Except String SvexProbeBit
  | .int 0 => pure (.const false)
  | .int 1 => pure (.const true)
  | .str e | .sym e => pure (.contact e)
  | .lst #[.sym "and", a, b] | .lst #[.str "and", a, b] =>
    return .and (← parseSvexProbeBitExpr a) (← parseSvexProbeBitExpr b)
  | other => throw s!"Unsupported SVEX observer bit expr: {reprStr other}"

private def parseSvexProbeWordExpr : MiniSExp → Except String (Array SvexProbeBit)
  | .lst xs => xs.mapM parseSvexProbeBitExpr
  | other => throw s!"Expected SVEX probe bit list, got {reprStr other}"

/-- Independently parse `event-inputs.lisp`, `issue-contacts.lisp`, `polarity-inputs.lisp`,
    and `native-machine-inputs.lisp` in pure Lean 4 and verify exact equality against
    `Stories260k.Generated.SvexContacts` (eliminating `tools/import_svex_contacts.py`
    completely from the TCB). -/
private def verifySvexContactsBytes (evBytes icBytes pcBytes nmiBytes : ByteArray) :
    Except String Unit := do
  let evConsts  ← parseMiniDefconsts evBytes
  let icConsts  ← parseMiniDefconsts icBytes
  let pcConsts  ← parseMiniDefconsts pcBytes
  let nmiConsts ← parseMiniDefconsts nmiBytes

  let some (.lst lanesRaw) := evConsts.get? "*s14-native-event-lanes*"
    | throw "event-inputs.lisp: missing *s14-native-event-lanes*"
  let some (.lst ctrlsRaw) := evConsts.get? "*s14-native-event-control*"
    | throw "event-inputs.lisp: missing *s14-native-event-control*"
  let some (.lst issueRaw) := icConsts.get? "*s14-physical-issue-pins*"
    | throw "issue-contacts.lisp: missing *s14-physical-issue-pins*"
  let some (.lst polRaw)   := pcConsts.get? "*s14-multiply-polarity-contacts*"
    | throw "polarity-inputs.lisp: missing *s14-multiply-polarity-contacts*"
  let some (.lst preRaw)   := nmiConsts.get? "*s14-physical-pre-contacts*"
    | throw "native-machine-inputs.lisp: missing *s14-physical-pre-contacts*"
  let some (.lst postRaw)  := nmiConsts.get? "*s14-physical-post-contacts*"
    | throw "native-machine-inputs.lisp: missing *s14-physical-post-contacts*"

  -- 1. All 47 string-keyed SVEX observer lanes
  let mut lanes : Array SvexLaneContact := Array.mkEmpty lanesRaw.size
  for laneS in lanesRaw do
    let .lst f := laneS | throw "Expected 9-element SVEX lane list"
    if f.size != 9 then throw s!"Expected 9 fields in SVEX lane, got {f.size}"
    lanes := lanes.push {
      bank   := ← miniStr f[0]!
      offset := ← miniNat f[1]!
      re     := ← parseSvexProbeBitExpr f[2]!
      we     := ← parseSvexProbeBitExpr f[3]!
      ra     := ← parseSvexProbeWordExpr f[4]!
      wa     := ← parseSvexProbeWordExpr f[5]!
      rd     := ← parseSvexProbeWordExpr f[6]!
      wd     := ← parseSvexProbeWordExpr f[7]!
      signed := (← miniNat f[8]!) != 0
    }
  if lanes != svexObserverLanes then
    throw s!"svexObserverLanes mismatch (parsed={lanes.size}, compiled={svexObserverLanes.size})"

  -- 2. All 19 string-keyed SVEX control contacts
  let mut ctrls : Array (String × Array SvexProbeBit) := Array.mkEmpty ctrlsRaw.size
  for cS in ctrlsRaw do
    let .lst #[nmS, bitsS] := cS | throw "Expected 2-element SVEX control contact"
    ctrls := ctrls.push (← miniStr nmS, ← parseSvexProbeWordExpr bitsS)
  if ctrls != svexControlContacts then
    throw "svexControlContacts mismatch"

  -- 3. All 78 string-keyed SVEX physical issue pins
  let mut issuePins : Array (String × Array SvexProbeBit) := Array.mkEmpty issueRaw.size
  for pS in issueRaw do
    let .lst #[nmS, bitsS] := pS | throw "Expected 2-element SVEX physical issue pin"
    issuePins := issuePins.push (← miniStr nmS, ← parseSvexProbeWordExpr bitsS)
  if issuePins != svexPhysicalIssuePins then
    throw "svexPhysicalIssuePins mismatch"

  -- 4. All 4 string-keyed SVEX multiply polarity contacts
  let mut polContacts : Array (String × Array SvexProbeBit) := Array.mkEmpty polRaw.size
  for pS in polRaw do
    let .lst #[nmS, bitsS] := pS | throw "Expected 2-element SVEX multiply polarity contact"
    polContacts := polContacts.push (← miniStr nmS, ← parseSvexProbeWordExpr bitsS)
  if polContacts != svexMultiplyPolarityContacts then
    throw "svexMultiplyPolarityContacts mismatch"

  -- 5. Exact 3,379 PRE and 1,808 POST contact lists against `native-machine-inputs.lisp`
  let preKeys ← preRaw.mapM fun item => do
    let .lst xs := item | throw "Expected 3-element entry in *s14-physical-pre-contacts*"
    if xs.size != 3 then throw "Expected 3 elements in *s14-physical-pre-contacts* entry"
    miniStr xs[0]!
  let postKeys ← postRaw.mapM fun item => do
    let .lst xs := item | throw "Expected 3-element entry in *s14-physical-post-contacts*"
    if xs.size != 3 then throw "Expected 3 elements in *s14-physical-post-contacts* entry"
    miniStr xs[0]!
  if preKeys != svexPreContacts.map Prod.fst then
    throw s!"svexPreContacts keys mismatch against *s14-physical-pre-contacts* ({preKeys.size} vs {svexPreContacts.size})"
  if postKeys != svexPostContacts.map Prod.fst then
    throw s!"svexPostContacts keys mismatch against *s14-physical-post-contacts* ({postKeys.size} vs {svexPostContacts.size})"

  -- 6. Cross-verify `svexPreContacts` / `svexPostContacts` `ProbeBit` targets against `ObserverContacts`
  --    and `svexDffBindings` structural well-formedness against `serviceNetlist`
  if !checkSvexObserverCorrespondence then
    throw "checkSvexObserverCorrespondence returned false"
  if !checkServiceSvexWf then
    throw "checkServiceSvexWf returned false"

  return ()

/-- Live structural-checker regression on the real `stories260k.vg` bytes:
    mutate ONLY `.CLK(core_clk)` → `.CLK(GND)` on `max_mem_max_mem_0_0_s` (bypassing SHA-256)
    and verify that `flattenModule` rejects the grounded RAM clock fail-closed! -/
private def checkGroundedRamClockRejected (vgBytes : ByteArray) : IO Unit := do
  let src := String.fromUTF8! vgBytes
  let needle := "RAM16SDP4 max_mem_max_mem_0_0_s ("
  let parts := src.splitOn needle
  if parts.length != 2 then
    throw <| IO.userError "Regression setup failed: could not locate unique max_mem_max_mem_0_0_s"
  let tail := parts[1]!
  let clkNeedle := ".CLK(core_clk)"
  let tailParts := tail.splitOn clkNeedle
  if tailParts.length < 2 then
    throw <| IO.userError "Regression setup failed: missing .CLK(core_clk) on max_mem_max_mem_0_0_s"
  let mutatedTail := tailParts[0]! ++ ".CLK(GND)" ++ (clkNeedle.intercalate tailParts.tail!)
  let mutatedSrc := parts[0]! ++ needle ++ mutatedTail
  let mods ← unwrapOrFail (parseVerilogBytes mutatedSrc.toUTF8)
  match flattenModule mods "stories260k_service" "chip/service" #[] with
  | .ok _ =>
    throw <| IO.userError "REGRESSION FAILURE: flattenModule accepted grounded RAM16SDP4 clock on max_mem_max_mem_0_0_s!"
  | .error msg =>
    IO.println s!"  [OK] Grounded-RAM-clock structural regression (max_mem_max_mem_0_0_s .CLK(GND)) rejected: {msg}"

/-- Mutate the first statement matching `stmtPrefix ... ;` inside `module <modName> (` of `src`
    and verify that `parseVerilogPrimLib >>= checkVerilogPrimLib` rejects it fail-closed
    (bypassing SHA-256). -/
private def mutateModuleStmt (src modName stmtPrefix replacement : String) : IO String := do
  let modAnchor := s!"module {modName} ("
  let modParts := src.splitOn modAnchor
  if modParts.length != 2 then
    throw <| IO.userError s!"Regression setup failed: could not locate unique '{modAnchor}'"
  let tail := modParts[1]!
  let stmtParts := tail.splitOn stmtPrefix
  if stmtParts.length < 2 then
    throw <| IO.userError s!"Regression setup failed: missing '{stmtPrefix}' in {modName}"
  let afterPrefix := stmtParts[1]!
  let semiParts := afterPrefix.splitOn ";"
  if semiParts.length < 2 then
    throw <| IO.userError s!"Regression setup failed: missing ';' after '{stmtPrefix}' in {modName}"
  let restAfterFirstSemi := ";".intercalate semiParts.tail!
  let tailRest := if stmtParts.length > 2 then stmtPrefix ++ stmtPrefix.intercalate (stmtParts.drop 2) else ""
  return modParts[0]! ++ modAnchor ++ stmtParts[0]! ++ replacement ++ restAfterFirstSemi ++ tailRest

private def assertPrimSimMutationRejected (label : String) (mutatedSrc : String) : IO Unit := do
  match parseVerilogPrimLib mutatedSrc.toUTF8 >>= checkVerilogPrimLib with
  | .ok () =>
    throw <| IO.userError s!"REGRESSION FAILURE: checkVerilogPrimLib accepted mutated prim_sim.v ({label})!"
  | .error msg =>
    IO.println s!"  [OK] Live prim_sim.v regression ({label}) rejected: {msg}"

private def mutateModuleExact (src modName oldStr newStr : String) : IO String := do
  let modAnchor := s!"module {modName} ("
  let modParts := src.splitOn modAnchor
  if modParts.length != 2 then
    throw <| IO.userError s!"Regression setup failed: could not locate unique '{modAnchor}'"
  let tail := modParts[1]!
  let hitParts := tail.splitOn oldStr
  if hitParts.length < 2 then
    throw <| IO.userError s!"Regression setup failed: missing '{oldStr}' in {modName}"
  return modParts[0]! ++ modAnchor ++ hitParts[0]! ++ newStr ++ (oldStr.intercalate hitParts.tail!)

/-- Live fail-closed negative regressions directly on the real `prim_sim.v` bytes (below SHA-256). -/
private def checkPrimSimMutationsRejected (primBytes : ByteArray) : IO Unit := do
  let src := String.fromUTF8! primBytes
  -- 1. Exact reviewer SDPB 32-bit read scratch edit: `mem_b[31:0] = 32'h00000000;`
  let m1 ← mutateModuleStmt src "SDPB" "mem_b[31:0]=" "mem_b[31:0] = 32'h00000000;"
  assertPrimSimMutationRejected "SDPB 32-bit read -> 32'h00000000" m1
  -- 2. SDPB 32-bit write byte-lane 2 edit (`ADA[2] == 1'b1` -> `ADA[2] == 1'b0`)
  let m2 ← mutateModuleExact src "SDPB" "if(ADA[2] == 1'b1)" "if(ADA[2] == 1'b0)"
  assertPrimSimMutationRejected "SDPB 32-bit write byte-lane ADA[2] inverted" m2
  -- 3. pROM 16-bit read edit: `mem_t[15:0] = 16'h0000;`
  let m3 ← mutateModuleStmt src "pROM" "mem_t[15:0] =" "mem_t[15:0] = 16'h0000;"
  assertPrimSimMutationRejected "pROM 16-bit read -> 16'h0000" m3
  -- 4. SDPX9B 9-bit read edit: `mem_b[8:0] = 9'h000;`
  let m4 ← mutateModuleStmt src "SDPX9B" "mem_b[8:0] =" "mem_b[8:0] = 9'h000;"
  assertPrimSimMutationRejected "SDPX9B 9-bit read -> 9'h000" m4
  -- 5. MULT27X36 product edit: `assign mult_out0 = a0 + b0;`
  let m5 ← mutateModuleStmt src "MULT27X36" "assign mult_out0 =" "assign mult_out0 = a0 + b0;"
  assertPrimSimMutationRejected "MULT27X36 mult_out0 -> a0 + b0" m5
  -- 6. MULTALU27X18 ALU edit: `alu_out = 49'd0;`
  let m6 ← mutateModuleStmt src "MULTALU27X18" "alu_out =" "alu_out = 49'd0;"
  assertPrimSimMutationRejected "MULTALU27X18 alu_out -> 49'd0" m6
  -- 7. Audit #492 re-audit witness 1: second constant-low driver `wire O = 1'b0;` in OBUF
  let m7 ← mutateModuleExact src "OBUF" "buf OB (O, I);" "wire O = 1'b0;\nbuf OB (O, I);"
  assertPrimSimMutationRejected "OBUF second driver wire O = 1'b0" m7
  -- 8. Audit #492 re-audit witness 2: remove `mc` from SDPB combinational read sensitivity list
  let m8 ← mutateModuleExact src "SDPB" "always@(ADA,ADB,bit_width_a0,bit_width_a1,mc)"
                                        "always@(ADA,ADB,bit_width_a0,bit_width_a1)"
  assertPrimSimMutationRejected "SDPB combinational read missing mc sensitivity" m8
  -- 9. Audit #492 re-audit witness 3: narrow SDPB bypass registers from [31:0] to [7:0]
  let m9 ← mutateModuleExact src "SDPB" "reg [31:0] bp_reg,bp_reg_async,bp_reg_sync;"
                                        "reg [7:0] bp_reg,bp_reg_async,bp_reg_sync;"
  assertPrimSimMutationRejected "SDPB bp_reg narrowed [31:0] -> [7:0]" m9
  -- 10. Audit #492 re-audit witness 4: narrow LUT2 INIT parameter with explicit [0:0] range
  let m10 ← mutateModuleExact src "LUT2" "parameter INIT = 4'h0;"
                                         "parameter [0:0] INIT = 4'h0;"
  assertPrimSimMutationRejected "LUT2 INIT parameter narrowed to [0:0]" m10

private def assertSvexMutationRejected (label : String) (m' : SvexMachine) : IO Unit := do
  match checkSvexMachine m' with
  | .ok () =>
    throw <| IO.userError s!"REGRESSION FAILURE: checkSvexMachine accepted mutated SvexMachine ({label})!"
  | .error msg =>
    IO.println s!"  [OK] Live SvexMachine regression ({label}) rejected: {msg}"

private def replaceAssocNid (arr : Array (String × Nat)) (targetKey : String) (newNid : Nat) :
    IO (Array (String × Nat)) := do
  let some idx := arr.findIdx? (fun p => p.1 == targetKey)
    | throw <| IO.userError s!"Regression setup failed: missing key '{targetKey}'"
  return arr.set! idx (targetKey, newNid)

/-- Live fail-closed negative regressions directly on the parsed `m : SvexMachine` (below SHA-256):
    verifies that corrupting `POST "uart_tx"`, a `PRE` contact, a 16,384-bit `pROM` `ram_MEM`
    parameter by 1 bit, a `DFF` `seq` equation, an `SDPB` `ram_MEM` `seq` equation, a `RAM16`
    `mem0` `seq` equation, DAG acyclicity, or external-pin disjointness is immediately rejected
    fail-closed by `checkSvexMachine`! -/
private def checkSvexMachineMutationsRejected (m : SvexMachine) : IO Unit := do
  let zeroNid := m.nodes.size
  let nodesWithZero := m.nodes.push (.quote FourVec.zero)
  -- 1. Corrupt POST "uart_tx" -> constant 0
  let post1 ← replaceAssocNid m.post "uart_tx" zeroNid
  assertSvexMutationRejected "POST uart_tx -> 4vec-zero" { m with nodes := nodesWithZero, post := post1 }
  -- 2. Corrupt PRE "chip/service/busy_Z" -> constant 0
  let pre2 ← replaceAssocNid m.pre "chip/service/busy_Z" zeroNid
  assertSvexMutationRejected "PRE chip/service/busy_Z -> 4vec-zero" { m with nodes := nodesWithZero, pre := pre2 }
  -- 3. Flip bit 0 of pROM 0 `ram_MEM` static parameter
  let prom0Key := hierToSvar (serviceNetlist.proms[0]!.name ++ "/ram_MEM") 0
  let some pIdx := m.params.findIdx? (fun p => p.1 == prom0Key)
    | throw <| IO.userError s!"Regression setup failed: missing pROM param '{prom0Key}'"
  let oldV := m.params[pIdx]!.2
  let flippedV : FourVec := ⟨Int.ofNat (oldV.upper.toNat ^^^ 1), Int.ofNat (oldV.lower.toNat ^^^ 1)⟩
  assertSvexMutationRejected "pROM[0] ram_MEM 1-bit flip"
    { m with params := m.params.set! pIdx (prom0Key, flippedV) }
  -- 4. Corrupt DFF 0 `seq` equation -> constant 0
  let dff0Key := svexDffBindings[0]!.1
  let seq4 ← replaceAssocNid m.seq dff0Key zeroNid
  assertSvexMutationRejected "DFF[0] seq -> 4vec-zero" { m with nodes := nodesWithZero, seq := seq4 }
  -- 5. Corrupt SDPB 0 `ram_MEM` `seq` equation -> constant 0
  let sdpb0Key := hierToSvar (serviceNetlist.sdpbs[0]!.name ++ "/ram_MEM") 1
  let seq5 ← replaceAssocNid m.seq sdpb0Key zeroNid
  assertSvexMutationRejected "SDPB[0] ram_MEM seq -> 4vec-zero" { m with nodes := nodesWithZero, seq := seq5 }
  -- 6. Corrupt RAM16 0 `mem0` `seq` equation -> constant 0
  let ram0Key := hierToSvar (serviceNetlist.ram16s[0]!.name ++ "/mem0") 1
  let seq6 ← replaceAssocNid m.seq ram0Key zeroNid
  assertSvexMutationRejected "RAM16[0] mem0 seq -> 4vec-zero" { m with nodes := nodesWithZero, seq := seq6 }
  -- 7. Inject a DAG self-cycle
  let cycNid := m.nodes.size
  assertSvexMutationRejected "DAG self-cycle" { m with nodes := m.nodes.push (.call .bitnot #[cycNid]) }
  -- 8. Inject external input pin `svexCoreClkKey` (`"\"core_clk\""`) into `m.seq`
  assertSvexMutationRejected "External pin core_clk in seq"
    { m with nodes := nodesWithZero, seq := m.seq.push (svexCoreClkKey, zeroNid) }

/-- Collect all distinct `LUT4` `INIT` values occurring in `serviceNetlist`. -/
private def distinctServiceLut4Inits : Array Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array Nat := #[]
  for cell in serviceNetlist.combCells do
    match cell with
    | .lut4 init _ _ _ _ _ =>
      if !seen.contains init then
        seen := seen.insert init
        out := out.push init
    | _ => pure ()
  return out

private def parseCliArgs (args : List String) :
    IO (System.FilePath × System.FilePath × System.FilePath) := do
  let defaultDir := System.FilePath.mk "/workspace/evidence"
  let defaultPrim := System.FilePath.mk "/workspace/prim_sim.v"
  let defaultSvex := System.FilePath.mk "/workspace/export/hdl/s14-native-machine.dag"
  let rec go (rest : List String) (dir prim svex : System.FilePath) :
      IO (System.FilePath × System.FilePath × System.FilePath) := do
    match rest with
    | [] => pure (dir, prim, svex)
    | "--primitives" :: p :: tl => go tl dir p svex
    | "--svex-machine" :: s :: tl => go tl dir prim s
    | d :: tl =>
      if d.startsWith "--" then throw (IO.userError s!"Invalid or incomplete option {d}")
      go tl d prim svex
  go args defaultDir defaultPrim defaultSvex

def main (args : List String) : IO Unit := do
  let (rootDir, primPath, svexPath) ← parseCliArgs args
  for required in [primPath, svexPath] do
    unless ← required.pathExists do
      throw (IO.userError s!"Full verification requires {required}")

  IO.println "=== Pure-Lean Input, Clock, Primitive, & ACL2 SVEX Verification ==="
  IO.println s!"Input directory: {rootDir}"

  -- 1. Verify raw SHA-256 digests of all 17 pinned public release files in pure Lean
  let vgBytes  ← readAndCheckSha "stories260k.vg"                 (rootDir / "netlist/stories260k.vg")                  expectedNetlistSha256
  let romBytes ← readAndCheckSha "rom-inputs.lisp"                (rootDir / "sources/rom-inputs.lisp")                 expectedRomInputsSha256
  let evBytes  ← readAndCheckSha "event-inputs.lisp"              (rootDir / "sources/event-inputs.lisp")               expectedEventInputsSha256
  let icBytes  ← readAndCheckSha "issue-contacts.lisp"            (rootDir / "sources/issue-contacts.lisp")             expectedIssueContactsSha256
  let pcBytes  ← readAndCheckSha "polarity-inputs.lisp"           (rootDir / "sources/polarity-inputs.lisp")            expectedPolarityInputsSha256
  let _        ← readAndCheckSha "program.lisp"                   (rootDir / "sources/program.lisp")                    expectedProgramLispSha256
  let _        ← readAndCheckSha "service.lisp"                   (rootDir / "sources/service.lisp")                    expectedServiceLispSha256
  let _        ← readAndCheckSha "service-v2.lisp"                (rootDir / "sources/service-v2.lisp")                 expectedServiceV2LispSha256
  let nmiBytes ← readAndCheckSha "native-machine-inputs.lisp"     (rootDir / "sources/native-machine-inputs.lisp")      expectedNativeMachineInputsSha256
  let _        ← readAndCheckSha "native-machine.lisp"            (rootDir / "sources/native-machine.lisp")             expectedNativeMachineSha256
  let _        ← readAndCheckSha "native-history.lisp"            (rootDir / "sources/native-history.lisp")             expectedNativeHistorySha256
  let _        ← readAndCheckSha "observer-lanes.lisp"            (rootDir / "sources/observer-lanes.lisp")             expectedObserverLanesSha256
  let _        ← readAndCheckSha "ordered-observer.lisp"          (rootDir / "sources/ordered-observer.lisp")           expectedOrderedObserverSha256
  let _        ← readAndCheckSha "payload-observer.lisp"          (rootDir / "sources/payload-observer.lisp")           expectedPayloadObserverSha256
  let _        ← readAndCheckSha "powerup-boundary.lisp"          (rootDir / "sources/powerup-boundary.lisp")           expectedPowerupBoundarySha256
  let _        ← readAndCheckSha "fit14-inference-only.lisp"      (rootDir / "sources/fit14-inference-only.lisp")       expectedFit14InferenceOnlySha256
  let _        ← readAndCheckSha "fit14-inference-from-powerup.lisp" (rootDir / "sources/fit14-inference-from-powerup.lisp") expectedFit14FromPowerupSha256

  -- 2. Strictly parse `stories260k.vg` completely in pure Lean
  let mods ← unwrapOrFail (parseVerilogBytes vgBytes)
  IO.println s!"  [OK] Strictly parsed {mods.size} Verilog modules from stories260k.vg"

  -- 3. Elaborate & verify `stories260k_boundary` + `boardWiringModules` + TX cut constants + all clock connections
  let boundaryRes ← unwrapOrFail (flattenModule mods "stories260k_boundary" "" #["stories260k_service"])
  unwrapOrFail (verifyNetlistMatches "stories260k_boundary" boundaryRes.netlist boundaryNetlist)
  let (bwMods, bwLutInit, bwBusyInit, bwShiftInit) ← unwrapOrFail (extractBoardWiring mods)
  checkEq "boardWiringModules" bwMods boardWiringModules
  checkEq "txLutInit" bwLutInit txLutInit
  checkEq "txBusyInit" bwBusyInit txBusyInit
  checkEq "txShift0Init" bwShiftInit txShift0Init
  let boundaryWireChecks : Array (String × WireId) := #[
    ("reset_button_d", Stories260k.Generated.Startup.wire_reset_button_d),
    ("core_clk", Stories260k.Generated.Startup.wire_core_clk),
    ("pll_lock", Stories260k.Generated.Startup.wire_pll_lock),
    ("O_LOCK_3", Stories260k.Generated.Startup.wire_O_LOCK_3),
    ("uart_rx_d", Stories260k.Generated.Startup.wire_uart_rx_d),
    ("service_rst_n", Stories260k.Generated.Startup.wire_service_rst_n),
    ("n9_6", Stories260k.Generated.Startup.wire_n9_6),
    ("button_sync[0]", Stories260k.Generated.Startup.wire_button_sync_0_),
    ("button_sync[1]", Stories260k.Generated.Startup.wire_button_sync_1_),
    ("button_sync_Z[0]", Stories260k.Generated.Startup.wire_button_sync_Z_0_),
    ("button_sync_Z[1]", Stories260k.Generated.Startup.wire_button_sync_Z_1_),
    ("lock_sync[0]", Stories260k.Generated.Startup.wire_lock_sync_0_),
    ("lock_sync[1]", Stories260k.Generated.Startup.wire_lock_sync_1_)
  ]
  for (wname, compiledId) in boundaryWireChecks do
    let some elabId := boundaryRes.wireNames.get? wname
      | throw <| IO.userError s!"Missing boundary wire '{wname}'"
    checkEq s!"boundary.{wname}" elabId compiledId
  IO.println s!"  [OK] stories260k_boundary + boardWiringModules ({bwMods.size} modules, {boundaryRes.netlist.numWires} wires, {boundaryRes.netlist.dffs.size} DFFs, all clocks verified) EXACT!"

  -- 4. Elaborate & verify full 16,102-wire `stories260k_service` + all 169 Gowin pROM INIT tables + all clock connections
  let serviceRes ← unwrapOrFail (flattenModule mods "stories260k_service" "chip/service" #[])
  unwrapOrFail (verifyNetlistMatches "stories260k_service" serviceRes.netlist serviceNetlist)
  if serviceRes.roms != serviceRoms then
    throw <| IO.userError s!"serviceRoms mismatch (elab={serviceRes.roms.size}, compiled={serviceRoms.size})"
  let svcPortChecks : Array (String × WireId) := #[
    ("chip/service/core_clk", Stories260k.Generated.Service.wire_core_clk),
    ("chip/service/service_rst_n", Stories260k.Generated.Service.wire_service_rst_n),
    ("chip/service/uart_rx_d", Stories260k.Generated.Service.wire_uart_rx_d),
    ("chip/service/uart_tx_d", Stories260k.Generated.Service.wire_uart_tx_d)
  ]
  for (wname, compiledId) in svcPortChecks do
    let some elabId := serviceRes.wireNames.get? wname
      | throw <| IO.userError s!"Missing service port wire '{wname}'"
    checkEq wname elabId compiledId
  let rxMetaIdxs := (List.range serviceRes.netlist.dffs.size).filter fun i =>
    serviceRes.netlist.dffs[i]!.name.endsWith "rx/serial_meta_q_s0"
  if rxMetaIdxs != [dffIdx_rx_serial_meta_q] then
    throw <| IO.userError s!"dffIdx_rx_serial_meta_q mismatch: elab={rxMetaIdxs} vs compiled={dffIdx_rx_serial_meta_q}"
  IO.println s!"  [OK] stories260k_service ({serviceRes.netlist.numWires} wires, {serviceRes.netlist.combCells.size} comb, {serviceRes.netlist.dffs.size} DFF, {serviceRes.roms.size} pROMs, {serviceRes.netlist.sdpbs.size} SDPB, {serviceRes.netlist.ram16s.size} RAM16, {serviceRes.netlist.dsps.size} DSP, ALL clocks bound to core_clk) verified EXACT!"

  -- 4b. Live grounded-RAM-clock regression directly on the real `stories260k.vg`
  checkGroundedRamClockRejected vgBytes

  -- 5. Stream-parse `rom-inputs.lisp` and verify all 265,153 words against `Spec.publicRomFn`
  let totalRomWords ← unwrapOrFail (verifyPublicRomBytes romBytes)
  IO.println s!"  [OK] rom-inputs.lisp (*s14-trained-rom*): all {totalRomWords} logical words across 14 tensors match Spec.publicRomFn EXACTLY!"

  -- 6. Parse & resolve all observer contacts against Lean-elaborated `stories260k.vg`
  --    AND verify all SVEX observer contacts against `native-machine-inputs.lisp`
  unwrapOrFail (verifyObserverContactsBytes mods serviceRes.wireNames evBytes icBytes pcBytes)
  IO.println s!"  [OK] ObserverContacts: all {observerLanes.size} lanes, {controlContacts.size} controls, {eventDestIndices.size} dest indices, {physicalIssuePins.size} issue pins, {multiplyPolarityContacts.size} polarity contacts verified EXACT!"
  unwrapOrFail (verifySvexContactsBytes evBytes icBytes pcBytes nmiBytes)
  IO.println s!"  [OK] SvexContacts: all {svexObserverLanes.size} SVEX lanes, {svexControlContacts.size} controls, {svexPhysicalIssuePins.size} issue pins, {svexMultiplyPolarityContacts.size} polarity contacts, {svexPreContacts.size} PRE contacts, {svexPostContacts.size} POST contacts, & {svexDffBindings.size} DFF bindings verified EXACT!"

  -- 7. Pure-Lean Gowin `prim_sim.v` behavioral primitive verification
  let primBytes ← readAndCheckSha "prim_sim.v" primPath expectedPrimSimSha256
  let lut4Inits := distinctServiceLut4Inits
  unwrapOrFail (verifyPrimSimBytes primBytes rom_0 lut4Inits)
  IO.println s!"  [OK] prim_sim.v: ALL 25 Gowin GW5A primitives verified via checkVerilogPrimLib (+ mux2 UDP, MUX2/4/8/16, {lut4Inits.size} fitted LUT4 INITs, ALU 0..3, DFFRE/SE/CE/PE, RAM16SDP4 WRE=X, pROM AD[0]=X -> 16'h4000, SDPB 1/16/32-bit reads & all 4 byte-lane writes, SDPX9B, MULT12X12, MULT27X36, MULTALU27X18; sound in pure kernel via checkVerilogPrimLib_sound)!"
  checkPrimSimMutationsRejected primBytes

  -- 8. Pure-Lean ACL2 SVEX `*s14-native-service-machine*` simulation verification
  let t0 ← IO.monoMsNow
  let svexBytes ← readAndCheckSha "s14-native-machine.dag" svexPath expectedSvexMachineSha256
  let m ← unwrapOrFail (parseSvexMachineBytes svexBytes)
  let t1 ← IO.monoMsNow
  IO.println s!"  [OK] Parsed {svexPath}: {m.nodes.size} DAG nodes, {m.seq.size} seq, {m.pre.size} pre, {m.post.size} post, {m.params.size} params ({t1 - t0}ms)"
  unwrapOrFail (checkSvexMachine m)
  let t2 ← IO.monoMsNow
  IO.println s!"  [OK] checkSvexMachine PASSED! (169 pROM params, 4 Edge-0 cold-start cases, 4 (prevN6, currRst) 2-pass symbolic transitions: 3,379 PRE + 1,808 POST + 1,787 DFF + 22 RAM16 + 169 pROM + 87 SDPB + 1 SDPX9B + 3 DSP verified in {t2 - t1}ms; sound in pure kernel via checkSvexMachine_sound!)"
  checkSvexMachineMutationsRejected m

  IO.println "=== ALL PURE-LEAN INPUT, CLOCK, PRIMITIVE, & SVEX CHECKS PASSED ==="
