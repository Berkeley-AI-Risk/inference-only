/-
  Pure-Lean Behavioral Verilog Parser, Source-Derived Primitive Evaluator,
  and Verified Checker for Gowin `prim_sim.v` (Issue #492).

  1. `parseVerilogPrimLib`: lexes and parses ALL 25 Gowin GW5A primitives used in
     `stories260k.vg` (+ `primitive mux2` and `MUX2`/`MUX4`/`MUX8`/`MUX16`) directly from
     `prim_sim.v` into complete behavioral Verilog ASTs (`VerilogPrimLib`). Zero
     token-fragment shortcuts — every continuous `assign`, `reg`/`wire`/`integer` initializer,
     `initial` block, `always` block, and positional gate/module instantiation is parsed.
  2. `VerilogPrimLib.toPrimSemantics`: defines `PrimSemantics` directly by executing the
     parsed behavioral Verilog ASTs in `VerilogPrimLib` via the total IEEE-1364 interpreter
     (`Stories260k.VerilogSem`).
  3. `checkVerilogPrimLib`: pure-Lean fail-closed checker verifying every active behavioral
     equation across all 25 primitives (exhaustive 4-state evaluation for gates/UDPs/LUTs/
     ALU/DFFs, complete AST & dead-block disjointness checks for `RAM16SDP4`, `pROM`, `SDPB`,
     `SDPX9B`, `MULT12X12`, `MULT27X36`, `MULTALU27X18`).
     Its pure-kernel soundness theorem `checkVerilogPrimLib_sound` (in
     `Stories260k.Proof.PrimVerifySound`) proves:
       `checkVerilogPrimLib lib = .ok () → PrimLibSound lib.toPrimSemantics`.

  NOTE: `prim_sim.v` is a proprietary vendor file and is NEVER committed to Git. It is
  supplied strictly as a read-only external input to `lake exe verify-inputs`.
-/

import Stories260k.Bit4
import Stories260k.Primitives
import Stories260k.Netlist
import Stories260k.VerilogSem
import Stories260k.Proof.GowinSim

namespace Stories260k.PrimVerify

open Stories260k
open Stories260k.Primitives
open Stories260k.Netlist
open Stories260k.VerilogSem
open Stories260k.Proof.GowinSim

def expectedPrimSimSha256 : String :=
  "7109c2568188627465d218bc099cf72f12e90807c21d4d862d2335b499043544"

/-! ## 1. Behavioral Verilog-1995/2001 Lexer & Block Extractor -/

inductive BTok where
  | ident (s : String)
  | num (s : String)
  | str (s : String)
  | sym (s : String)
  deriving DecidableEq, Repr, BEq, Inhabited

private def isWs (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13
private def isAlpha (b : UInt8) : Bool := (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 95 || b == 36
private def isDigit (b : UInt8) : Bool := b >= 48 && b <= 57
private def isAlnum (b : UInt8) : Bool := isAlpha b || isDigit b

private def sliceStr (bs : ByteArray) (lo hi : Nat) : String :=
  String.fromUTF8! (bs.extract lo hi)

/-- Tokenize a behavioral Verilog source file (stripping `//` and `/* ... */` comments). -/
def lexBehVerilog (bs : ByteArray) : Except String (Array BTok) := Id.run do
  let n := bs.size
  let mut i : Nat := 0
  let mut out : Array BTok := #[]
  while i < n do
    let b := bs.get! i
    if isWs b then
      i := i + 1
    else if b == 47 && i + 1 < n && bs.get! (i + 1) == 47 then -- //
      i := i + 2
      while i < n && bs.get! i != 10 do i := i + 1
    else if b == 47 && i + 1 < n && bs.get! (i + 1) == 42 then -- /* ... */
      i := i + 2
      while i + 1 < n && !(bs.get! i == 42 && bs.get! (i + 1) == 47) do i := i + 1
      i := min n (i + 2)
    else if b == 34 then -- "..."
      let s0 := i + 1
      i := i + 1
      while i < n && bs.get! i != 34 do i := i + 1
      out := out.push (.str (sliceStr bs s0 i))
      if i < n then i := i + 1
    else if isAlpha b then
      let s0 := i
      i := i + 1
      while i < n && isAlnum (bs.get! i) do i := i + 1
      out := out.push (.ident (sliceStr bs s0 i))
    else if isDigit b then
      let s0 := i
      i := i + 1
      while i < n && (isAlnum (bs.get! i) || bs.get! i == 39) do i := i + 1
      out := out.push (.num (sliceStr bs s0 i))
    else
      if i + 2 < n && bs.get! i == 61 && bs.get! (i + 1) == 61 && bs.get! (i + 2) == 61 then
        out := out.push (.sym "==="); i := i + 3
      else if i + 2 < n && bs.get! i == 33 && bs.get! (i + 1) == 61 && bs.get! (i + 2) == 61 then
        out := out.push (.sym "!=="); i := i + 3
      else if i + 1 < n && bs.get! i == 61 && bs.get! (i + 1) == 61 then
        out := out.push (.sym "=="); i := i + 2
      else if i + 1 < n && bs.get! i == 33 && bs.get! (i + 1) == 61 then
        out := out.push (.sym "!="); i := i + 2
      else if i + 1 < n && bs.get! i == 60 && bs.get! (i + 1) == 61 then
        out := out.push (.sym "<="); i := i + 2
      else if i + 1 < n && bs.get! i == 62 && bs.get! (i + 1) == 61 then
        out := out.push (.sym ">="); i := i + 2
      else if i + 1 < n && bs.get! i == 38 && bs.get! (i + 1) == 38 then
        out := out.push (.sym "&&"); i := i + 2
      else if i + 1 < n && bs.get! i == 124 && bs.get! (i + 1) == 124 then
        out := out.push (.sym "||"); i := i + 2
      else
        out := out.push (.sym (String.singleton (Char.ofNat b.toNat)))
        i := i + 1
  return .ok out

/-- Extract the raw token array of `module <name> ... endmodule` or
    `primitive <name> ... endprimitive` from a full tokenized Verilog library. -/
def extractNamedBlock (toks : Array BTok) (startKw endKw targetName : String) :
    Except String (Array BTok) := Id.run do
  let n := toks.size
  let mut i : Nat := 0
  while i + 1 < n do
    if toks[i]! == .ident startKw && toks[i + 1]! == .ident targetName then
      let s0 := i
      i := i + 2
      while i < n && toks[i]! != .ident endKw do
        i := i + 1
      if i >= n then
        return .error s!"Unterminated {startKw} {targetName}"
      return .ok (toks.extract s0 (i + 1))
    i := i + 1
  return .error s!"Missing {startKw} {targetName} in prim_sim.v"

/-! ## 2. Complete Behavioral Verilog Expression, LHS, Statement, UDP, and Module Parsers -/

private def parseSizedLit (s : String) : Except String VVal := do
  let parts := s.splitOn "'"
  match parts with
  | [decStr] =>
    let some n := decStr.toNat? | throw s!"Invalid decimal literal '{s}'"
    return Bit4.natToBits 32 n
  | [wStr, rest] =>
    let some w := wStr.toNat? | throw s!"Invalid literal width in '{s}'"
    let chars := rest.toList
    match chars with
    | 'b' :: ds | 'B' :: ds =>
      let bits := ds.filter (· != '_')
      let mut arr : Array Bit4 := Array.replicate w .zero
      let len := bits.length
      for idx in [:min w len] do
        let c := bits[len - 1 - idx]!
        let b : Bit4 := match c with
          | '0' => .zero | '1' => .one | 'x' | 'X' => .x | 'z' | 'Z' => .z | _ => .x
        arr := arr.set! idx b
      return arr
    | 'h' :: ds | 'H' :: ds =>
      let digits := ds.filter (· != '_')
      let mut val : Nat := 0
      for c in digits do
        let d ← match c with
          | '0' => pure 0 | '1' => pure 1 | '2' => pure 2 | '3' => pure 3
          | '4' => pure 4 | '5' => pure 5 | '6' => pure 6 | '7' => pure 7
          | '8' => pure 8 | '9' => pure 9 | 'a' | 'A' => pure 10
          | 'b' | 'B' => pure 11 | 'c' | 'C' => pure 12 | 'd' | 'D' => pure 13
          | 'e' | 'E' => pure 14 | 'f' | 'F' => pure 15
          | _ => throw s!"Unsupported hex digit '{c}' in '{s}'"
        val := val * 16 + d
      return Bit4.natToBits w val
    | 'd' :: ds | 'D' :: ds =>
      let dStr := String.ofList (ds.filter (· != '_'))
      let some n := dStr.toNat? | throw s!"Invalid dec literal '{s}'"
      return Bit4.natToBits w n
    | _ => throw s!"Unsupported literal '{s}'"
  | _ => throw s!"Invalid literal '{s}'"

private abbrev PState := Nat
private abbrev PM := StateT PState (Except String)

private def peekT (toks : Array BTok) : PM (Option BTok) := do
  let i ← get
  return if h : i < toks.size then some toks[i] else none

private def nextT (toks : Array BTok) : PM BTok := do
  let i ← get
  if h : i < toks.size then
    set (i + 1); return toks[i]
  else throw "Unexpected EOF in behavioral Verilog parser"

private def expectT (toks : Array BTok) (expected : BTok) : PM Unit := do
  let t ← nextT toks
  if t != expected then
    throw s!"Expected {reprStr expected}, got {reprStr t}"

private def constNatOfExpr? : VExpr → Option Nat
  | .lit v => Bit4.bitsToOptionNat v
  | _ => none

mutual
  private partial def parseVExprAux (toks : Array BTok) : PM VExpr := do
    let c ← parseLogOr toks
    if (← peekT toks) == some (.sym "?") then
      let _ ← nextT toks
      let t ← parseVExprAux toks
      expectT toks (.sym ":")
      let f ← parseVExprAux toks
      return .ite c t f
    return c

  private partial def parseLogOr (toks : Array BTok) : PM VExpr := do
    let mut lhs ← parseLogAnd toks
    while (← peekT toks) == some (.sym "||") do
      let _ ← nextT toks
      let rhs ← parseLogAnd toks
      lhs := .binOp .logOr lhs rhs
    return lhs

  private partial def parseLogAnd (toks : Array BTok) : PM VExpr := do
    let mut lhs ← parseBitOr toks
    while (← peekT toks) == some (.sym "&&") do
      let _ ← nextT toks
      let rhs ← parseBitOr toks
      lhs := .binOp .logAnd lhs rhs
    return lhs

  private partial def parseBitOr (toks : Array BTok) : PM VExpr := do
    let mut lhs ← parseBitXor toks
    while (← peekT toks) == some (.sym "|") do
      let _ ← nextT toks
      let rhs ← parseBitXor toks
      lhs := .binOp .bitOr lhs rhs
    return lhs

  private partial def parseBitXor (toks : Array BTok) : PM VExpr := do
    let mut lhs ← parseBitAnd toks
    while (← peekT toks) == some (.sym "^") do
      let _ ← nextT toks
      let rhs ← parseBitAnd toks
      lhs := .binOp .bitXor lhs rhs
    return lhs

  private partial def parseBitAnd (toks : Array BTok) : PM VExpr := do
    let mut lhs ← parseEq toks
    while (← peekT toks) == some (.sym "&") do
      let _ ← nextT toks
      let rhs ← parseEq toks
      lhs := .binOp .bitAnd lhs rhs
    return lhs

  private partial def parseEq (toks : Array BTok) : PM VExpr := do
    let mut lhs ← parseAdd toks
    while true do
      match (← peekT toks) with
      | some (.sym "==") => let _ ← nextT toks; lhs := .binOp .logEq lhs (← parseAdd toks)
      | some (.sym "!=") => let _ ← nextT toks; lhs := .binOp .logNeq lhs (← parseAdd toks)
      | some (.sym "===") => let _ ← nextT toks; lhs := .binOp .caseEq lhs (← parseAdd toks)
      | some (.sym "!==") => let _ ← nextT toks; lhs := .binOp .caseNeq lhs (← parseAdd toks)
      | _ => break
    return lhs

  private partial def parseAdd (toks : Array BTok) : PM VExpr := do
    let mut lhs ← parseMul toks
    while true do
      match (← peekT toks) with
      | some (.sym "+") => let _ ← nextT toks; lhs := .binOp .add lhs (← parseMul toks)
      | some (.sym "-") => let _ ← nextT toks; lhs := .binOp .sub lhs (← parseMul toks)
      | _ => break
    return lhs

  private partial def parseMul (toks : Array BTok) : PM VExpr := do
    let mut lhs ← parseUnary toks
    while (← peekT toks) == some (.sym "*") do
      let _ ← nextT toks
      lhs := .binOp .mul lhs (← parseUnary toks)
    return lhs

  private partial def parseUnary (toks : Array BTok) : PM VExpr := do
    match (← peekT toks) with
    | some (.sym "!") => let _ ← nextT toks; return .unOp .logNot (← parseUnary toks)
    | some (.sym "~") => let _ ← nextT toks; return .unOp .bitNot (← parseUnary toks)
    | _ => parsePrimary toks

  private partial def parsePrimary (toks : Array BTok) : PM VExpr := do
    let t ← nextT toks
    let mut base ←
      match t with
      | .num s => return .lit (← liftM (parseSizedLit s))
      | .str s => return .strLit s
      | .sym "(" =>
        let e ← parseVExprAux toks
        expectT toks (.sym ")")
        pure e
      | .sym "{" =>
        let first ← parseVExprAux toks
        if (← peekT toks) == some (.sym "{") then
          let _ ← nextT toks
          let inner ← parseVExprAux toks
          expectT toks (.sym "}")
          expectT toks (.sym "}")
          match constNatOfExpr? first with
          | some n => pure (.repl n inner)
          | none => throw "Expected constant replication count"
        else
          let mut parts : List VExpr := [first]
          while (← peekT toks) == some (.sym ",") do
            let _ ← nextT toks
            parts := parts ++ [← parseVExprAux toks]
          expectT toks (.sym "}")
          pure (.concat parts)
      | .ident name =>
        if (← peekT toks) == some (.sym ".") then
          let _ ← nextT toks
          let fld ← nextT toks
          match fld with
          | .ident f => pure (.var (name ++ "." ++ f))
          | _ => throw s!"Expected field after '{name}.'"
        else
          pure (.var name)
      | other => throw s!"Unexpected token in expr: {reprStr other}"
    while (← peekT toks) == some (.sym "[") do
      let _ ← nextT toks
      let idx1 ← parseVExprAux toks
      if (← peekT toks) == some (.sym ":") then
        let _ ← nextT toks
        let idx2 ← parseVExprAux toks
        expectT toks (.sym "]")
        match constNatOfExpr? idx1, constNatOfExpr? idx2 with
        | some hi, some lo => base := .partSel base hi lo
        | _, _ => base := .dynPartSel base idx1 idx2
      else
        expectT toks (.sym "]")
        base := .bitSel base idx1
    return base
end

private partial def parseVLhsAux (toks : Array BTok) : PM VLhs := do
  match (← peekT toks) with
  | some (.sym "{") =>
    let _ ← nextT toks
    let mut items : List VLhs := [← parseVLhsAux toks]
    while (← peekT toks) == some (.sym ",") do
      let _ ← nextT toks
      items := items ++ [← parseVLhsAux toks]
    expectT toks (.sym "}")
    return .concat items
  | some (.ident name) =>
    let _ ← nextT toks
    if (← peekT toks) == some (.sym "[") then
      let _ ← nextT toks
      let idx1 ← parseVExprAux toks
      if (← peekT toks) == some (.sym ":") then
        let _ ← nextT toks
        let idx2 ← parseVExprAux toks
        expectT toks (.sym "]")
        match constNatOfExpr? idx1, constNatOfExpr? idx2 with
        | some hi, some lo => return .partSel name hi lo
        | _, _ => return .dynPartSel name idx1 idx2
      else
        expectT toks (.sym "]")
        return .bitSel name idx1
    else
      return .var name
  | other => throw s!"Unexpected token in LHS: {reprStr other}"

private partial def parseVStmtAux (toks : Array BTok) : PM VStmt := do
  match (← peekT toks) with
  | some (.sym ";") =>
    let _ ← nextT toks; return .noop
  | some (.ident "begin") =>
    let _ ← nextT toks
    let mut stmts : List VStmt := []
    while (← peekT toks) != some (.ident "end") do
      stmts := stmts ++ [← parseVStmtAux toks]
    expectT toks (.ident "end")
    return .seq stmts
  | some (.ident "if") =>
    let _ ← nextT toks
    expectT toks (.sym "(")
    let c ← parseVExprAux toks
    expectT toks (.sym ")")
    let t ← parseVStmtAux toks
    let f ←
      if (← peekT toks) == some (.ident "else") then
        let _ ← nextT toks
        parseVStmtAux toks
      else pure .noop
    return .ifElse c t f
  | some (.ident "case") =>
    let _ ← nextT toks
    expectT toks (.sym "(")
    let scrut ← parseVExprAux toks
    expectT toks (.sym ")")
    let mut arms : List (VExpr × VStmt) := []
    let mut defBr : VStmt := .noop
    while (← peekT toks) != some (.ident "endcase") do
      if (← peekT toks) == some (.ident "default") then
        let _ ← nextT toks
        expectT toks (.sym ":")
        defBr ← parseVStmtAux toks
      else
        let pat ← parseVExprAux toks
        expectT toks (.sym ":")
        let body ← parseVStmtAux toks
        arms := arms ++ [(pat, body)]
    expectT toks (.ident "endcase")
    return .caseStmt scrut arms defBr
  | some (.ident "assign") =>
    let _ ← nextT toks
    let lhs ← parseVLhsAux toks
    expectT toks (.sym "=")
    let rhs ← parseVExprAux toks
    expectT toks (.sym ";")
    return .blockAssign lhs rhs
  | some (.ident "deassign") =>
    let _ ← nextT toks
    let _ ← parseVLhsAux toks
    expectT toks (.sym ";")
    return .noop
  | _ =>
    let lhs ← parseVLhsAux toks
    let op ← nextT toks
    let rhs ← parseVExprAux toks
    expectT toks (.sym ";")
    if op == .sym "=" then return .blockAssign lhs rhs
    else if op == .sym "<=" then return .nonblockAssign lhs rhs
    else throw s!"Expected '=' or '<=' after LHS {reprStr lhs}, got {reprStr op}"

/-- Parse `primitive mux2 ... table ... endtable endprimitive` into a `UdpTable`. -/
def parseMux2Udp (toks : Array BTok) : Except String UdpTable := do
  -- Verify exact header: `primitive mux2 (O, I0, I1, S); output O; input I0, I1, S; table`
  let mut i : Nat := 0
  if i + 2 >= toks.size || toks[0]! != .ident "primitive" || toks[1]! != .ident "mux2" || toks[2]! != .sym "(" then
    throw "mux2 UDP: malformed primitive header"
  i := 3
  let mut ports : List String := []
  while i < toks.size && toks[i]! != .sym ")" do
    let .ident nm := toks[i]! | throw "mux2 UDP: expected port ident in header"
    ports := ports ++ [nm]
    i := i + 1
    if i < toks.size && toks[i]! == .sym "," then i := i + 1
  if i + 1 >= toks.size || toks[i]! != .sym ")" || toks[i + 1]! != .sym ";" then
    throw "mux2 UDP: expected ');' after header ports"
  if ports != ["O", "I0", "I1", "S"] then
    throw s!"mux2 UDP: unexpected header ports {reprStr ports}"
  i := i + 2
  let mut outPorts : List String := []
  let mut inPorts : List String := []
  while i < toks.size && toks[i]! != .ident "table" do
    match toks[i]! with
    | .ident "output" =>
      i := i + 1
      while i < toks.size && toks[i]! != .sym ";" do
        let .ident nm := toks[i]! | throw "mux2 UDP: expected output port ident"
        outPorts := outPorts ++ [nm]
        i := i + 1
        if i < toks.size && toks[i]! == .sym "," then i := i + 1
      if i >= toks.size || toks[i]! != .sym ";" then throw "mux2 UDP: expected ';' after output"
      i := i + 1
    | .ident "input" =>
      i := i + 1
      while i < toks.size && toks[i]! != .sym ";" do
        let .ident nm := toks[i]! | throw "mux2 UDP: expected input port ident"
        inPorts := inPorts ++ [nm]
        i := i + 1
        if i < toks.size && toks[i]! == .sym "," then i := i + 1
      if i >= toks.size || toks[i]! != .sym ";" then throw "mux2 UDP: expected ';' after input"
      i := i + 1
    | other => throw s!"mux2 UDP: unexpected declaration token {reprStr other}"
  if outPorts != ["O"] || inPorts != ["I0", "I1", "S"] then
    throw s!"mux2 UDP: unexpected port directions out={reprStr outPorts} in={reprStr inPorts}"
  if i >= toks.size || toks[i]! != .ident "table" then throw "mux2 UDP: missing 'table'"
  i := i + 1
  let mut rows : Array UdpRow := #[]
  while i < toks.size && toks[i]! != .ident "endtable" do
    let mut syms : Array UdpSym := #[]
    while i < toks.size && toks[i]! != .sym ":" do
      let sym ← match toks[i]! with
        | .num "0" => pure UdpSym.zero
        | .num "1" => pure UdpSym.one
        | .ident "x" | .ident "X" => pure UdpSym.x
        | .sym "?" => pure UdpSym.any
        | other => throw s!"mux2 UDP: unexpected symbol {reprStr other}"
      syms := syms.push sym
      i := i + 1
    if i >= toks.size || toks[i]! != .sym ":" then throw "mux2 UDP: expected ':'"
    i := i + 1
    let out ← match toks[i]! with
      | .num "0" => pure Bit4.zero
      | .num "1" => pure Bit4.one
      | .ident "x" | .ident "X" => pure Bit4.x
      | other => throw s!"mux2 UDP: unexpected output {reprStr other}"
    i := i + 1
    if i >= toks.size || toks[i]! != .sym ";" then throw "mux2 UDP: expected ';'"
    i := i + 1
    rows := rows.push { inputs := syms, output := out }
  if i + 1 >= toks.size || toks[i]! != .ident "endtable" || toks[i + 1]! != .ident "endprimitive" then
    throw "mux2 UDP: expected 'endtable endprimitive'"
  if rows.isEmpty then throw "mux2 UDP: empty table"
  return { name := "mux2", rows := rows }

private def btokToStr : BTok → String
  | .ident s | .num s | .sym s => s
  | .str s => s

private def parseVRange (modName : String) (toks : Array BTok) (start : Nat) :
    Except String (VRange × Nat) := do
  if start >= toks.size || toks[start]! != .sym "[" then
    return (.scalar, start)
  let (hiExpr, afterHi) ← (parseVExprAux toks).run (start + 1)
  if afterHi >= toks.size || toks[afterHi]! != .sym ":" then
    throw s!"{modName}: expected ':' in packed range"
  let (loExpr, afterLo) ← (parseVExprAux toks).run (afterHi + 1)
  if afterLo >= toks.size || toks[afterLo]! != .sym "]" then
    throw s!"{modName}: expected ']' in packed range"
  let rng ← match hiExpr, loExpr with
    | .lit hv, .lit lv =>
      match Bit4.bitsToOptionNat hv, Bit4.bitsToOptionNat lv with
      | some hi, some lo => pure (VRange.const hi lo)
      | _, _ => throw s!"{modName}: non-binary literal in packed range"
    | .binOp .sub (.var p) (.lit oneV), .lit zeroV =>
      if Bit4.bitsToOptionNat oneV == some 1 && Bit4.bitsToOptionNat zeroV == some 0 then
        pure (VRange.paramSub1 p)
      else
        throw s!"{modName}: unsupported parametric packed range"
    | _, _ => throw s!"{modName}: unsupported packed range [{reprStr hiExpr}:{reprStr loExpr}]"
  return (rng, afterLo + 1)

private def parseParamStmt (modName : String) (toks : Array BTok) (start : Nat) :
    Except String (List VParam × Nat) := do
  let mut j := start
  let mut rngOpt : Option VRange := none
  if j < toks.size && toks[j]! == .sym "[" then
    let (rng, afterRng) ← parseVRange modName toks j
    rngOpt := some rng
    j := afterRng
  let mut out : List VParam := []
  while j < toks.size do
    let .ident nm := toks[j]! | throw s!"{modName}: expected ident in parameter"
    j := j + 1
    if j >= toks.size || toks[j]! != .sym "=" then
      throw s!"{modName}: expected '=' in parameter {nm}"
    let (rhs, afterRhs) ← (parseVExprAux toks).run (j + 1)
    out := out ++ [{ name := nm, range := rngOpt, value := rhs }]
    j := afterRhs
    if j < toks.size && toks[j]! == .sym "," then
      j := j + 1
    else if j < toks.size && toks[j]! == .sym ";" then
      return (out, j + 1)
    else
      throw s!"{modName}: expected ',' or ';' after parameter {nm}"
  throw s!"{modName}: unexpected EOF in parameter declaration"

private def parseDeclStmt (modName : String) (kind : VDeclKind) (toks : Array BTok) (start : Nat) :
    Except String (List VDecl × List (String × VExpr) × List (String × VExpr) × Nat) := do
  let mut j := start
  let mut subKind : Option VDeclKind := none
  if kind == .input || kind == .output || kind == .inout then
    if j < toks.size then
      match toks[j]! with
      | .ident "wire" => subKind := some .wire; j := j + 1
      | .ident "reg"  => subKind := some .reg;  j := j + 1
      | _ => pure ()
  let (rng, afterRng) ← parseVRange modName toks j
  j := afterRng
  let mut outDecls : List VDecl := []
  let mut outRegInits : List (String × VExpr) := []
  let mut outWireInits : List (String × VExpr) := []
  while j < toks.size do
    let .ident nm := toks[j]! | throw s!"{modName}: expected ident in declaration"
    j := j + 1
    if j < toks.size && toks[j]! == .sym "[" then
      throw s!"{modName}: unsupported unpacked array declaration on '{nm}'"
    outDecls := outDecls ++ [{ kind := kind, name := nm, range := rng }]
    if let some sk := subKind then
      outDecls := outDecls ++ [{ kind := sk, name := nm, range := rng }]
    if j < toks.size && toks[j]! == .sym "=" then
      let (rhs, afterRhs) ← (parseVExprAux toks).run (j + 1)
      if kind == .reg || kind == .integer || subKind == some .reg then
        outRegInits := outRegInits ++ [(nm, rhs)]
      else
        outWireInits := outWireInits ++ [(nm, rhs)]
      j := afterRhs
    if j < toks.size && toks[j]! == .sym "," then
      j := j + 1
    else if j < toks.size && toks[j]! == .sym ";" then
      return (outDecls, outRegInits, outWireInits, j + 1)
    else
      throw s!"{modName}: expected ',' or ';' after declaration of '{nm}'"
  throw s!"{modName}: unexpected EOF in declaration"

private def instGateKinds : List String :=
  ["buf", "mux2", "MUX2", "MUX4", "MUX8", "MUX16"]

/-- Parse an entire `module <modName> ... endmodule` into a complete `VModParsed` AST.
    Every module port header, `parameter`/`localparam`, `input`/`output`/`inout`/`wire`/`reg`/
    `integer` declaration (with exact packed range), continuous `assign`, net/reg initializer,
    `initial` block, `always` block (with exact sensitivity list), and gate/sub-primitive
    instantiation is parsed — failing closed on any unrecognized construct. -/
def parseVMod (allToks : Array BTok) (modName : String) : Except String VModParsed := do
  let toks ← extractNamedBlock allToks "module" "endmodule" modName
  -- Parse module header `module <modName> ( p1 , p2 , ... ) ;`
  if toks.size < 3 || toks[0]! != .ident "module" || toks[1]! != .ident modName then
    throw s!"{modName}: malformed module header"
  let mut i : Nat := 2
  let mut ports : List String := []
  if i < toks.size && toks[i]! == .sym "(" then
    i := i + 1
    while i < toks.size && toks[i]! != .sym ")" do
      let .ident pnm := toks[i]! | throw s!"{modName}: expected port ident in module header"
      ports := ports ++ [pnm]
      i := i + 1
      if i < toks.size && toks[i]! == .sym "," then i := i + 1
      else if i < toks.size && toks[i]! != .sym ")" then
        throw s!"{modName}: expected ',' or ')' in module header"
    if i >= toks.size || toks[i]! != .sym ")" then
      throw s!"{modName}: missing ')' in module header"
    i := i + 1
  if i >= toks.size || toks[i]! != .sym ";" then
    throw s!"{modName}: expected ';' after module header"
  i := i + 1
  let mut decls : List VDecl := []
  let mut params : List VParam := []
  let mut assigns : List (VLhs × VExpr) := []
  let mut regInits : List (String × VExpr) := []
  let mut wireInits : List (String × VExpr) := []
  let mut inits : List VStmt := []
  let mut alwaysBlks : List (List String × VStmt) := []
  let mut insts : List (String × List String) := []
  while i < toks.size do
    match toks[i]! with
    | .ident "endmodule" => break
    | .ident "parameter" | .ident "localparam" =>
      let (ps, nextI) ← parseParamStmt modName toks (i + 1)
      params := params ++ ps
      i := nextI
    | .ident "input" =>
      let (ds, rs, ws, nextI) ← parseDeclStmt modName .input toks (i + 1)
      decls := decls ++ ds; regInits := regInits ++ rs; wireInits := wireInits ++ ws; i := nextI
    | .ident "output" =>
      let (ds, rs, ws, nextI) ← parseDeclStmt modName .output toks (i + 1)
      decls := decls ++ ds; regInits := regInits ++ rs; wireInits := wireInits ++ ws; i := nextI
    | .ident "inout" =>
      let (ds, rs, ws, nextI) ← parseDeclStmt modName .inout toks (i + 1)
      decls := decls ++ ds; regInits := regInits ++ rs; wireInits := wireInits ++ ws; i := nextI
    | .ident "wire" =>
      let (ds, rs, ws, nextI) ← parseDeclStmt modName .wire toks (i + 1)
      decls := decls ++ ds; regInits := regInits ++ rs; wireInits := wireInits ++ ws; i := nextI
    | .ident "reg" =>
      let (ds, rs, ws, nextI) ← parseDeclStmt modName .reg toks (i + 1)
      decls := decls ++ ds; regInits := regInits ++ rs; wireInits := wireInits ++ ws; i := nextI
    | .ident "integer" =>
      let (ds, rs, ws, nextI) ← parseDeclStmt modName .integer toks (i + 1)
      decls := decls ++ ds; regInits := regInits ++ rs; wireInits := wireInits ++ ws; i := nextI
    | .ident "assign" =>
      let (lhs, afterLhs) ← (parseVLhsAux toks).run (i + 1)
      if afterLhs >= toks.size || toks[afterLhs]! != .sym "=" then
        throw s!"{modName}: expected '=' in assign {reprStr lhs}"
      let (rhs, afterRhs) ← (parseVExprAux toks).run (afterLhs + 1)
      if afterRhs >= toks.size || toks[afterRhs]! != .sym ";" then
        throw s!"{modName}: expected ';' after assign {reprStr lhs}"
      assigns := assigns ++ [(lhs, rhs)]
      i := afterRhs + 1
    | .ident "initial" =>
      let (body, afterBody) ← (parseVStmtAux toks).run (i + 1)
      inits := inits ++ [body]
      i := afterBody
    | .ident "always" =>
      let mut j := i + 1
      if j >= toks.size || toks[j]! != .sym "@" then
        throw s!"{modName}: expected '@' after always"
      j := j + 1
      if j >= toks.size || toks[j]! != .sym "(" then
        throw s!"{modName}: expected '(' in always @"
      let sensStart := j + 1
      let mut p := 1; j := j + 1
      while j < toks.size && p > 0 do
        if toks[j]! == .sym "(" then p := p + 1
        else if toks[j]! == .sym ")" then p := p - 1
        j := j + 1
      let sens := (toks.extract sensStart (j - 1)).toList.map btokToStr
      let (body, afterBody) ← (parseVStmtAux toks).run j
      alwaysBlks := alwaysBlks ++ [(sens, body)]
      i := afterBody
    | .ident kind =>
      if instGateKinds.contains kind then
        let mut j := i + 1
        -- Optional plain instance identifier before '(' (rejects `#(...)` delays/overrides)
        if j < toks.size then
          match toks[j]! with
          | .ident _ => j := j + 1
          | .sym "(" => pure ()
          | other => throw s!"{modName}: unexpected token {reprStr other} in {kind} instantiation"
        if j >= toks.size || toks[j]! != .sym "(" then
          throw s!"{modName}: expected '(' in {kind} instantiation"
        j := j + 1
        let mut args : List String := []
        while j < toks.size && toks[j]! != .sym ")" do
          let mut argStr := ""
          while j < toks.size && toks[j]! != .sym "," && toks[j]! != .sym ")" do
            argStr := argStr ++ btokToStr toks[j]!
            j := j + 1
          args := args ++ [argStr]
          if j < toks.size && toks[j]! == .sym "," then j := j + 1
        if j >= toks.size || toks[j]! != .sym ")" then
          throw s!"{modName}: missing ')' in {kind} instantiation"
        j := j + 1
        if j >= toks.size || toks[j]! != .sym ";" then
          throw s!"{modName}: missing ';' in {kind} instantiation"
        insts := insts ++ [(kind, args)]
        i := j + 1
      else
        throw s!"{modName}: unexpected top-level statement starting with '{kind}'"
    | other =>
      throw s!"{modName}: unexpected top-level token {reprStr other}"
  return {
    name := modName, ports := ports, decls := decls, params := params,
    assigns := assigns, regInits := regInits, wireInits := wireInits,
    inits := inits, always := alwaysBlks, insts := insts
  }

/-! ## 3. Parsed Primitive Library (`VerilogPrimLib`) & Source-Derived AST Evaluator -/

/-- Complete parsed Verilog AST collection for all 25 Gowin GW5A primitives used in
    `stories260k.vg` (plus `primitive mux2` and `MUX2`/`MUX4`/`MUX8`/`MUX16`). -/
structure VerilogPrimLib where
  mux2Udp     : UdpTable
  mux2Mod     : VModParsed
  mux4Mod     : VModParsed
  mux8Mod     : VModParsed
  mux16Mod    : VModParsed
  mux2Lut5Mod : VModParsed
  mux2Lut6Mod : VModParsed
  mux2Lut7Mod : VModParsed
  lut2Mod     : VModParsed
  lut3Mod     : VModParsed
  lut4Mod     : VModParsed
  vccMod      : VModParsed
  gndMod      : VModParsed
  ibufMod     : VModParsed
  obufMod     : VModParsed
  invMod      : VModParsed
  aluMod      : VModParsed
  dffreMod    : VModParsed
  dffseMod    : VModParsed
  dffceMod    : VModParsed
  dffpeMod    : VModParsed
  ram16Mod    : VModParsed
  promMod     : VModParsed
  sdpbMod     : VModParsed
  sdpx9bMod   : VModParsed
  mult12Mod   : VModParsed
  mult27Mod   : VModParsed
  multAluMod  : VModParsed
  deriving Repr, BEq, Inhabited

/-- Parse all 25 Gowin GW5A primitives directly from raw `prim_sim.v` bytes. -/
def parseVerilogPrimLib (bs : ByteArray) : Except String VerilogPrimLib := do
  let toks ← lexBehVerilog bs
  let mux2UdpToks ← extractNamedBlock toks "primitive" "endprimitive" "mux2"
  let mux2Udp ← parseMux2Udp mux2UdpToks
  return {
    mux2Udp     := mux2Udp
    mux2Mod     := ← parseVMod toks "MUX2"
    mux4Mod     := ← parseVMod toks "MUX4"
    mux8Mod     := ← parseVMod toks "MUX8"
    mux16Mod    := ← parseVMod toks "MUX16"
    mux2Lut5Mod := ← parseVMod toks "MUX2_LUT5"
    mux2Lut6Mod := ← parseVMod toks "MUX2_LUT6"
    mux2Lut7Mod := ← parseVMod toks "MUX2_LUT7"
    lut2Mod     := ← parseVMod toks "LUT2"
    lut3Mod     := ← parseVMod toks "LUT3"
    lut4Mod     := ← parseVMod toks "LUT4"
    vccMod      := ← parseVMod toks "VCC"
    gndMod      := ← parseVMod toks "GND"
    ibufMod     := ← parseVMod toks "IBUF"
    obufMod     := ← parseVMod toks "OBUF"
    invMod      := ← parseVMod toks "INV"
    aluMod      := ← parseVMod toks "ALU"
    dffreMod    := ← parseVMod toks "DFFRE"
    dffseMod    := ← parseVMod toks "DFFSE"
    dffceMod    := ← parseVMod toks "DFFCE"
    dffpeMod    := ← parseVMod toks "DFFPE"
    ram16Mod    := ← parseVMod toks "RAM16SDP4"
    promMod     := ← parseVMod toks "pROM"
    sdpbMod     := ← parseVMod toks "SDPB"
    sdpx9bMod   := ← parseVMod toks "SDPX9B"
    mult12Mod   := ← parseVMod toks "MULT12X12"
    mult27Mod   := ← parseVMod toks "MULT27X36"
    multAluMod  := ← parseVMod toks "MULTALU27X18"
  }

/-! ### Source-Derived AST Evaluators (Executing `VModParsed` Directly via `VerilogSem`) -/

def findAssign? (m : VModParsed) (lhs : VLhs) : Option VExpr :=
  match m.assigns.find? (fun p => p.1 == lhs) with
  | some (_, e) => some e
  | none => none

def findAlwaysBySens? (m : VModParsed) (sens : List String) : Option VStmt :=
  match m.always.find? (fun p => p.1 == sens) with
  | some (_, body) => some body
  | none => none

/-- Evaluate a 1-bit continuous assign `assign <outName> = <rhs>;` on `env`. -/
def evalAssignBit (m : VModParsed) (outName : String) (env : VEnv) : Bit4 :=
  match findAssign? m (.var outName) with
  | some e => (evalVExpr env e).getD 0 .x
  | none => .x

/-- Evaluate a `buf(O, I)` primitive module (`IBUF`/`OBUF`). -/
def evalBufMod (m : VModParsed) (a : Bit4) : Bit4 :=
  if m.insts == [("buf", ["O", "I"])] then toLogic1 a else .x

/-- Evaluate a hierarchical `MUX2/4/8/16` gate tree directly from parsed instantiations
    down to `evalUdp lib.mux2Udp`. -/
def evalMuxInsts (lib : VerilogPrimLib) : Nat → String → List (String × Bit4) → Bit4
  | 0, _, _ => .x
  | fuel + 1, modKind, env0 =>
    let getB (env : List (String × Bit4)) (k : String) : Bit4 :=
      match env.find? (fun p => p.1 == k) with
      | some (_, v) => v
      | none => .x
    let insts :=
      match modKind with
      | "MUX2" => lib.mux2Mod.insts
      | "MUX4" => lib.mux4Mod.insts
      | "MUX8" => lib.mux8Mod.insts
      | "MUX16" => lib.mux16Mod.insts
      | "MUX2_LUT5" => lib.mux2Lut5Mod.insts
      | "LUT2" => lib.lut2Mod.insts
      | "LUT3" => lib.lut3Mod.insts
      | "LUT4" => lib.lut4Mod.insts
      | _ => []
    let envF := insts.foldl (fun env (ck, args) =>
      match args with
      | [] => env
      | outNm :: inArgs =>
        let ov :=
          if ck == "mux2" then
            match inArgs with
            | [a0, a1, s0] => evalUdp lib.mux2Udp #[getB env a0, getB env a1, getB env s0]
            | _ => .x
          else
            let nIn := match ck with | "MUX2" => 2 | "MUX4" => 4 | "MUX8" => 8 | "MUX16" => 16 | _ => 0
            let childIns := (inArgs.take nIn).zipIdx.map (fun (nm, k) => (s!"I{k}", getB env nm))
            let childSels := (inArgs.drop nIn).zipIdx.map (fun (nm, k) => (s!"S{k}", getB env nm))
            evalMuxInsts lib fuel ck (childIns ++ childSels)
        (outNm, ov) :: env
    ) env0
    match modKind with
    | "LUT2" | "LUT3" | "LUT4" => getB envF "F"
    | _ => getB envF "O"

def evalMux2FromLib (lib : VerilogPrimLib) (a b s : Bit4) : Bit4 :=
  evalMuxInsts lib 4 "MUX2_LUT5" [("I0", a), ("I1", b), ("S0", s)]

def evalLut2FromLib (lib : VerilogPrimLib) (init : Nat) (a b : Bit4) : Bit4 :=
  let initEnv := (List.range 4).map (fun k => (s!"INIT[{k}]", Bit4.ofBool (init.testBit k)))
  evalMuxInsts lib 5 "LUT2" (initEnv ++ [("I0", a), ("I1", b)])

def evalLut3FromLib (lib : VerilogPrimLib) (init : Nat) (a b c : Bit4) : Bit4 :=
  let initEnv := (List.range 8).map (fun k => (s!"INIT[{k}]", Bit4.ofBool (init.testBit k)))
  evalMuxInsts lib 6 "LUT3" (initEnv ++ [("I0", a), ("I1", b), ("I2", c)])

def evalLut4FromLib (lib : VerilogPrimLib) (init : Nat) (a b c d : Bit4) : Bit4 :=
  let initEnv := (List.range 16).map (fun k => (s!"INIT[{k}]", Bit4.ofBool (init.testBit k)))
  evalMuxInsts lib 7 "LUT4" (initEnv ++ [("I0", a), ("I1", b), ("I2", c), ("I3", d)])

/-- Evaluate `ALU` directly from `m : VModParsed`. -/
def evalAluFromMod (m : VModParsed) (mode : Nat) (i0 i1 i3 cin : Bit4) : Bit4 × Bit4 :=
  match m.always with
  | [(_, body)] =>
    let env0 : VEnv := [
      ("I0", #[i0]), ("I1", #[i1]), ("I3", #[i3]), ("CIN", #[cin]),
      ("ALU_MODE", Bit4.natToBits 32 mode),
      ("ADD", Bit4.natToBits 32 0), ("SUB", Bit4.natToBits 32 1),
      ("ADDSUB", Bit4.natToBits 32 2), ("NE", Bit4.natToBits 32 3),
      ("GE", Bit4.natToBits 32 4), ("LE", Bit4.natToBits 32 5),
      ("CUP", Bit4.natToBits 32 6), ("CDN", Bit4.natToBits 32 7),
      ("CUPCDN", Bit4.natToBits 32 8),
      ("S", #[.x]), ("C", #[.x])
    ]
    let env1 := evalCombAlways env0 body
    (evalAssignBit m "SUM" env1, evalAssignBit m "COUT" env1)
  | _ => (.x, .x)

/-- Evaluate synchronous `DFFRE`/`DFFSE` directly from `m : VModParsed`. -/
def evalDffSyncFromMod (m : VModParsed) (ctrlPin : String) (rstVal : Bool)
    (q d ce ctrl : Bit4) : Bit4 :=
  match m.always with
  | [_, (_, clkBody)] =>
    let env0 : VEnv := [
      ("gsrt", #[.one]), ("INIT", #[Bit4.ofBool rstVal]),
      ("Q_reg", #[q]), ("D", #[d]), ("CE", #[ce]), (ctrlPin, #[ctrl])
    ]
    let (e1, nb1) := evalVStmt env0 [] clkBody
    let envPost := commitNB e1 nb1
    evalAssignBit m "Q" envPost
  | _ => .x

/-- Evaluate async phase of `DFFCE`/`DFFPE` directly from `m : VModParsed`. -/
def evalDffAsyncPhFromMod (m : VModParsed) (ctrlPin : String) (rstVal : Bool)
    (q ctrl : Bit4) : Bit4 :=
  match m.always with
  | [(_, asyncBody), _] =>
    let env0 : VEnv := [
      ("gsrt", #[.one]), ("INIT", #[Bit4.ofBool rstVal]),
      ("Q_reg", #[q]), (ctrlPin, #[ctrl])
    ]
    let (envPost, _) := evalVStmt env0 [] asyncBody
    evalAssignBit m "Q" envPost
  | _ => .x

/-- Evaluate rising edge of `DFFCE`/`DFFPE` directly from `m : VModParsed`. -/
def evalDffAsyncRsFromMod (m : VModParsed) (ctrlPin : String) (rstVal : Bool)
    (q d ce ctrl : Bit4) : Bit4 :=
  match m.always with
  | [(_, asyncBody), (_, clkBody)] =>
    let env0 : VEnv := [
      ("gsrt", #[.one]), ("INIT", #[Bit4.ofBool rstVal]),
      ("Q_reg", #[q]), ("D", #[d]), ("CE", #[ce]), (ctrlPin, #[ctrl])
    ]
    let (e1, nb1) := evalVStmt env0 [] clkBody
    let e2 := commitNB e1 nb1
    let (envPost, _) := evalVStmt e2 [] asyncBody
    evalAssignBit m "Q" envPost
  | _ => .x

/-- Unpack 64-bit `RAM16SDP4` flat memory into four 16-bit bit-planes `mem0..mem3`. -/
def unpackRam16 (mem : Array Bit4) : Array Bit4 × Array Bit4 × Array Bit4 × Array Bit4 :=
  (Array.ofFn (n := 16) fun a => mem.getD (a.val * 4 + 0) .x,
   Array.ofFn (n := 16) fun a => mem.getD (a.val * 4 + 1) .x,
   Array.ofFn (n := 16) fun a => mem.getD (a.val * 4 + 2) .x,
   Array.ofFn (n := 16) fun a => mem.getD (a.val * 4 + 3) .x)

/-- Repack four 16-bit bit-planes `mem0..mem3` into 64-bit flat memory. -/
def repackRam16 (m0 m1 m2 m3 : Array Bit4) : Array Bit4 :=
  Array.ofFn (n := 64) fun i =>
    let a := i.val / 4
    match i.val % 4 with
    | 0 => m0.getD a .x
    | 1 => m1.getD a .x
    | 2 => m2.getD a .x
    | _ => m3.getD a .x

/-- Evaluate `RAM16SDP4` combinational read directly from `m : VModParsed`. -/
def evalRam16RdFromMod (m : VModParsed) (mem rad : Array Bit4) : Array Bit4 :=
  let (m0, m1, m2, m3) := unpackRam16 mem
  let env : VEnv := [("mem0", m0), ("mem1", m1), ("mem2", m2), ("mem3", m3), ("RAD", rad)]
  Array.ofFn (n := 4) fun k =>
    match findAssign? m (.bitSel "DO" (.lit (Bit4.natToBits 32 k.val))) with
    | some e => (evalVExpr env e).getD 0 .x
    | none => .x

/-- Evaluate `RAM16SDP4` rising-edge write directly from `m : VModParsed`. -/
def evalRam16WrFromMod (m : VModParsed) (mem : Array Bit4) (wre : Bit4)
    (wad di : Array Bit4) : Array Bit4 :=
  match m.always with
  | [(_, body)] =>
    let (m0, m1, m2, m3) := unpackRam16 mem
    let env0 : VEnv := [
      ("mem0", m0), ("mem1", m1), ("mem2", m2), ("mem3", m3),
      ("WRE", #[wre]), ("WAD", wad), ("DI", di)
    ]
    let (e1, nb1) := evalVStmt env0 [] body
    let envPost := commitNB e1 nb1
    repackRam16 (vEnvGet envPost "mem0") (vEnvGet envPost "mem1")
                (vEnvGet envPost "mem2") (vEnvGet envPost "mem3")
  | _ => Bit4.allX 64

/-- Unpack 64 × 256-bit `INIT_RAM_*` rows into a 16,384-bit `ram_MEM` vector
    (`{INIT_RAM_3F, ..., INIT_RAM_00}`, LSB-first). -/
def unpackRomRows (rows : Array Nat) : Array Bit4 :=
  Array.ofFn (n := 16384) fun i =>
    let r := rows.getD (i.val / 256) 0
    Bit4.ofBool (r.testBit (i.val % 256))

/-- Evaluate `pROM` rising edge directly from `m : VModParsed` (fitted `READ_MODE=0`,
    `RESET_MODE="SYNC"`, `OCE=0`, `grstn=1`). -/
def evalPromFromMod (m : VModParsed) (rows : Array Nat) (bw : Nat) (bp : Array Bit4)
    (ce rst : Bit4) (ad : Array Bit4) : Array Bit4 :=
  match m.inits, m.always with
  | [_, widthInit], [(_, combBody), (_, rstMuxBody), _, (_, syncClkBody)] =>
    let env0 : VEnv := [
      ("BIT_WIDTH", Bit4.natToBits 32 bw),
      ("dwidth", Bit4.natToBits 32 bw),
      ("awidth", Bit4.natToBits 32 0),
      ("READ_MODE", #[.zero]),
      ("RESET_MODE", strToVVal "SYNC"),
      ("OCE", #[.zero]),
      ("grstn", #[.one]),
      ("CE", #[ce]),
      ("RESET", #[rst]),
      ("AD", ad),
      ("ram_MEM", unpackRomRows rows),
      ("bp_reg_sync", vResize 32 bp),
      ("bp_reg", vResize 32 bp),
      ("pl_reg_sync", Bit4.natToBits 32 0),
      ("pl_reg", Bit4.natToBits 32 0),
      ("addr", Bit4.natToBits 14 0),
      ("mem_t", Bit4.allX 32)
    ]
    let envW := evalCombAlways env0 widthInit
    let envPre := evalCombAlways envW combBody
    let (eClk, nbClk) := evalVStmt envPre [] syncClkBody
    let envAfterClk := commitNB eClk nbClk
    let envMux := evalCombAlways envAfterClk rstMuxBody
    let doVal := match findAssign? m (.var "DO") with
      | some e => evalVExpr envMux e
      | none => Bit4.allX 32
    vSlice doVal (bw - 1) 0
  | _, _ => Bit4.allX bw

/-- Evaluate `SDPB` rising edge directly from `m : VModParsed` (fitted `READ_MODE=0`,
    `RESET_MODE="SYNC"`, `OCE=0`, `BLKSELA=BLKSELB=BLK_SEL_0=BLK_SEL_1=3'b000`, `grstn=1`,
    shared `CLKA = CLKB = core_clk`). -/
def evalSdpbFromMod (m : VModParsed) (bw : Nat) (st : SdpbState)
    (cea ceb rst : Bit4) (ada adb di : Array Bit4) : SdpbState :=
  match m.inits, m.always with
  | [_, widthInit], [(_, bsBody), (_, combBody), (_, clkABody), (_, rstMuxBody), _, (_, clkBSyncBody)] =>
    let env0 : VEnv := [
      ("BIT_WIDTH_0", Bit4.natToBits 32 bw),
      ("BIT_WIDTH_1", Bit4.natToBits 32 bw),
      ("bit_width_d0", Bit4.natToBits 32 bw),
      ("bit_width_d1", Bit4.natToBits 32 bw),
      ("bit_width_a0", Bit4.natToBits 32 0),
      ("bit_width_a1", Bit4.natToBits 32 0),
      ("READ_MODE", #[.zero]),
      ("RESET_MODE", strToVVal "SYNC"),
      ("BLK_SEL_0", Bit4.natToBits 3 0),
      ("BLK_SEL_1", Bit4.natToBits 3 0),
      ("BLKSELA", Bit4.natToBits 3 0),
      ("BLKSELB", Bit4.natToBits 3 0),
      ("OCE", #[.zero]),
      ("grstn", #[.one]),
      ("CEA", #[cea]),
      ("CEB", #[ceb]),
      ("RESET", #[rst]),
      ("ADA", ada),
      ("ADB", adb),
      ("DI", vResize 32 di),
      ("ram_MEM", st.mem),
      ("bp_reg_sync", vResize 32 st.bpReg),
      ("bp_reg", vResize 32 st.bpReg),
      ("pl_reg_sync", Bit4.natToBits 32 0),
      ("pl_reg", Bit4.natToBits 32 0),
      ("addr_a", Bit4.natToBits 14 0),
      ("addr_b", Bit4.natToBits 14 0),
      ("mem_a", Bit4.allX 32),
      ("mem_b", Bit4.allX 32),
      ("bs_ena", #[.x]),
      ("bs_enb", #[.x]),
      ("mc", #[.zero])
    ]
    let envW := evalCombAlways env0 widthInit
    let envBs := evalCombAlways envW bsBody
    let envPcea := match findAssign? m (.var "pcea") with
      | some e => vEnvSet envBs "pcea" (evalVExpr envBs e)
      | none => envBs
    let envPceb := match findAssign? m (.var "pceb") with
      | some e => vEnvSet envPcea "pceb" (evalVExpr envPcea e)
      | none => envPcea
    let envPre := evalCombAlways envPceb combBody
    -- Simultaneous rising edge on shared `CLKA = CLKB = core_clk` (IEEE-1364 NBA):
    let (_, nbA) := evalVStmt envPre [] clkABody
    let (_, nbAB) := evalVStmt envPre nbA clkBSyncBody
    let envAfterClk := commitNB envPre nbAB
    let envMux := evalCombAlways envAfterClk rstMuxBody
    let doVal := match findAssign? m (.var "DO") with
      | some e => evalVExpr envMux e
      | none => Bit4.allX 32
    { mem := vEnvGet envAfterClk "ram_MEM", bpReg := vSlice doVal (bw - 1) 0 }
  | _, _ => sdpbAllX bw

/-- Evaluate `SDPX9B` rising edge directly from `m : VModParsed` (fitted `BIT_WIDTH=9`,
    `READ_MODE=0`, `RESET_MODE="SYNC"`, `OCE=0`, `BLKSELA=BLKSELB=3'b000`, `grstn=1`,
    shared `CLKA = CLKB = core_clk`). -/
def evalSdpx9bFromMod (m : VModParsed) (st : Sdpx9bState)
    (cea ceb rst : Bit4) (ada adb di : Array Bit4) : Sdpx9bState :=
  match m.inits, m.always with
  | [_, widthInit], [(_, bsBody), (_, combBody), (_, clkABody), (_, rstMuxBody), _, (_, clkBSyncBody)] =>
    let env0 : VEnv := [
      ("BIT_WIDTH_0", Bit4.natToBits 32 9),
      ("BIT_WIDTH_1", Bit4.natToBits 32 9),
      ("bit_width_d0", Bit4.natToBits 32 9),
      ("bit_width_d1", Bit4.natToBits 32 9),
      ("bit_width_a0", Bit4.natToBits 32 0),
      ("bit_width_a1", Bit4.natToBits 32 0),
      ("READ_MODE", #[.zero]),
      ("RESET_MODE", strToVVal "SYNC"),
      ("BLK_SEL_0", Bit4.natToBits 3 0),
      ("BLK_SEL_1", Bit4.natToBits 3 0),
      ("BLKSELA", Bit4.natToBits 3 0),
      ("BLKSELB", Bit4.natToBits 3 0),
      ("OCE", #[.zero]),
      ("grstn", #[.one]),
      ("CEA", #[cea]),
      ("CEB", #[ceb]),
      ("RESET", #[rst]),
      ("ADA", ada),
      ("ADB", adb),
      ("DI", vResize 36 di),
      ("ram_MEM", st.mem),
      ("bp_reg_sync", vResize 36 st.bpReg),
      ("bp_reg", vResize 36 st.bpReg),
      ("pl_reg_sync", Bit4.natToBits 36 0),
      ("pl_reg", Bit4.natToBits 36 0),
      ("addr_a", Bit4.natToBits 15 0),
      ("addr_b", Bit4.natToBits 15 0),
      ("mem_a", Bit4.allX 36),
      ("mem_b", Bit4.allX 36),
      ("bs_ena", #[.x]),
      ("bs_enb", #[.x]),
      ("mc", #[.zero])
    ]
    let envW := evalCombAlways env0 widthInit
    let envBs := evalCombAlways envW bsBody
    let envPcea := match findAssign? m (.var "pcea") with
      | some e => vEnvSet envBs "pcea" (evalVExpr envBs e)
      | none => envBs
    let envPceb := match findAssign? m (.var "pceb") with
      | some e => vEnvSet envPcea "pceb" (evalVExpr envPcea e)
      | none => envPcea
    let envPre := evalCombAlways envPceb combBody
    let (_, nbA) := evalVStmt envPre [] clkABody
    let (_, nbAB) := evalVStmt envPre nbA clkBSyncBody
    let envAfterClk := commitNB envPre nbAB
    let envMux := evalCombAlways envAfterClk rstMuxBody
    let doVal := match findAssign? m (.var "DO") with
      | some e => evalVExpr envMux e
      | none => Bit4.allX 36
    { mem := vEnvGet envAfterClk "ram_MEM", bpReg := vSlice doVal 8 0 }
  | _, _ => sdpx9bAllX

/-- Helper: execute a named `always` block if present in `m`. -/
def runAlwaysBySens (m : VModParsed) (sens : List String) (env : VEnv) : VEnv :=
  match findAlwaysBySens? m sens with
  | some body => evalCombAlways env body
  | none => env

def runAssignByLhs (m : VModParsed) (lhs : VLhs) (env : VEnv) : VEnv :=
  match findAssign? m lhs with
  | some e => evalAssign env lhs e
  | none => env

/-- Evaluate `MULT12X12` combinational path (all BYPASS) directly from `m : VModParsed`. -/
def evalMult12FromMod (m : VModParsed) (a b : Array Bit4) : Array Bit4 :=
  let env0 : VEnv := [
    ("AREG_CLK", strToVVal "BYPASS"), ("BREG_CLK", strToVVal "BYPASS"),
    ("PREG_CLK", strToVVal "BYPASS"), ("OREG_CLK", strToVVal "BYPASS"),
    ("A", a), ("B", b),
    ("ina", Bit4.allX 12), ("inb", Bit4.allX 12),
    ("a0", Bit4.allX 24), ("b0", Bit4.allX 24), ("mult_out0", Bit4.allX 24),
    ("out0", Bit4.allX 24), ("d_out", Bit4.allX 24)
  ]
  let e1 := runAlwaysBySens m ["A", "or", "ina_reg"] env0
  let e2 := runAlwaysBySens m ["B", "or", "inb_reg"] e1
  let e3 := runAssignByLhs m (.partSel "a0" 23 0) e2
  let e4 := runAssignByLhs m (.partSel "b0" 23 0) e3
  let e5 := runAssignByLhs m (.var "mult_out0") e4
  let e6 := runAlwaysBySens m ["mult_out0", "or", "out0_reg"] e5
  let e7 := runAlwaysBySens m ["out0", "or", "out_reg"] e6
  match findAssign? m (.var "DOUT") with
  | some e => evalVExpr e7 e
  | none => Bit4.allX 24

/-- Evaluate `MULT27X36` combinational output from `(regA, regB)` directly from `m : VModParsed`. -/
def evalMult27CombFromMod (m : VModParsed) (regA regB : Array Bit4) : Array Bit4 :=
  let env0 : VEnv := [
    ("MULT_RESET_MODE", strToVVal "SYNC"),
    ("AREG_CLK", strToVVal "CLK0"), ("BREG_CLK", strToVVal "CLK0"),
    ("DREG_CLK", strToVVal "BYPASS"), ("PSEL_IREG_CLK", strToVVal "BYPASS"),
    ("PADDSUB_IREG_CLK", strToVVal "BYPASS"),
    ("PREG_CLK", strToVVal "BYPASS"), ("OREG_CLK", strToVVal "BYPASS"),
    ("DYN_P_SEL", strToVVal "FALSE"), ("P_SEL", #[.zero]),
    ("ina_reg_sync", regA), ("inb_reg_sync", regB),
    ("ina_reg", Bit4.allX 27), ("inb_reg", Bit4.allX 36),
    ("ina", Bit4.allX 27), ("inb", Bit4.allX 36),
    ("psel_0", #[.x]), ("a_in", Bit4.allX 27),
    ("a0", Bit4.allX 63), ("b0", Bit4.allX 63), ("mult_out0", Bit4.allX 63),
    ("out0", Bit4.allX 63), ("d_out", Bit4.allX 63)
  ]
  -- Reset-mode mux is always[0]
  let e1 := match m.always with
    | (_, rstMux) :: _ => evalCombAlways env0 rstMux
    | _ => env0
  let e2 := runAlwaysBySens m ["A", "or", "ina_reg"] e1
  let e3 := runAlwaysBySens m ["B", "or", "inb_reg"] e2
  let e4 := runAssignByLhs m (.var "preadd_en") e3
  let e5 := runAlwaysBySens m ["preadd_en", "or", "psel_reg"] e4
  let e6 := runAlwaysBySens m ["ina_ext", "or", "ind_ext", "or", "ina", "or", "psel_0", "or", "paddsub_0"] e5
  let e7 := runAssignByLhs m (.partSel "a0" 62 0) e6
  let e8 := runAssignByLhs m (.partSel "b0" 62 0) e7
  let e9 := runAssignByLhs m (.var "mult_out0") e8
  let e10 := runAlwaysBySens m ["mult_out0", "or", "out0_reg"] e9
  let e11 := runAlwaysBySens m ["out0", "or", "out_reg"] e10
  match findAssign? m (.var "DOUT") with
  | some e => evalVExpr e11 e
  | none => Bit4.allX 63

/-- Evaluate `MULT27X36` input register update `(ina_reg_sync, inb_reg_sync)` directly from `m`. -/
def evalMult27RegFromMod (m : VModParsed) (st : DspRegState) (ce rst : Bit4)
    (a b : Array Bit4) : DspRegState :=
  let env0 : VEnv := [
    ("AREG_CLK", strToVVal "CLK0"), ("AREG_CE", strToVVal "CE0"), ("AREG_RESET", strToVVal "RESET0"),
    ("BREG_CLK", strToVVal "CLK0"), ("BREG_CE", strToVVal "CE0"), ("BREG_RESET", strToVVal "RESET0"),
    ("CE", #[ce, .zero]), ("RESET", #[rst, .zero]), ("grstn", #[.one]),
    ("A", a), ("B", b),
    ("A_CE", #[.x]), ("A_RESET", #[.x]), ("B_CE", #[.x]), ("B_RESET", #[.x]),
    ("ina_reg_sync", st.regA), ("inb_reg_sync", st.regB)
  ]
  -- Run all CE/RESET mux blocks
  let envMux := m.always.foldl (fun e (sens, body) =>
    if sens == ["CE"] || sens == ["RESET"] then evalCombAlways e body else e) env0
  let nbA := match findAlwaysBySens? m ["posedge", "A_CLK", "or", "negedge", "grstn"] with
    | some body => (evalVStmt envMux [] body).2
    | none => []
  let nbAB := match findAlwaysBySens? m ["posedge", "B_CLK", "or", "negedge", "grstn"] with
    | some body => (evalVStmt envMux nbA body).2
    | none => nbA
  let envPost := commitNB envMux nbAB
  { regA := vEnvGet envPost "ina_reg_sync", regB := vEnvGet envPost "inb_reg_sync" }

/-- Evaluate `MULTALU27X18` combinational output from `(regA, regB)` directly from `m : VModParsed`. -/
def evalMultAluCombFromMod (m : VModParsed) (regA regB : Array Bit4) : Array Bit4 :=
  let env0 : VEnv := [
    ("MULT_RESET_MODE", strToVVal "SYNC"),
    ("MULT12X12_EN", strToVVal "FALSE"),
    ("AREG_CLK", strToVVal "CLK0"), ("BREG_CLK", strToVVal "CLK0"),
    ("DREG_CLK", strToVVal "BYPASS"), ("C_IREG_CLK", strToVVal "BYPASS"),
    ("C_PREG_CLK", strToVVal "BYPASS"), ("PSEL_IREG_CLK", strToVVal "BYPASS"),
    ("PADDSUB_IREG_CLK", strToVVal "BYPASS"),
    ("ADDSUB0_IREG_CLK", strToVVal "BYPASS"), ("ADDSUB1_IREG_CLK", strToVVal "BYPASS"),
    ("ADDSUB0_PREG_CLK", strToVVal "BYPASS"), ("ADDSUB1_PREG_CLK", strToVVal "BYPASS"),
    ("CSEL_IREG_CLK", strToVVal "BYPASS"), ("CSEL_PREG_CLK", strToVVal "BYPASS"),
    ("CASISEL_IREG_CLK", strToVVal "BYPASS"), ("CASISEL_PREG_CLK", strToVVal "BYPASS"),
    ("ACCSEL_IREG_CLK", strToVVal "BYPASS"), ("ACCSEL_PREG_CLK", strToVVal "BYPASS"),
    ("PREG_CLK", strToVVal "BYPASS"), ("OREG_CLK", strToVVal "BYPASS"),
    ("DYN_P_SEL", strToVVal "FALSE"), ("P_SEL", #[.zero]),
    ("DYN_A_SEL", strToVVal "FALSE"), ("A_SEL", #[.zero]),
    ("DYN_ADD_SUB_0", strToVVal "FALSE"), ("ADD_SUB_0", #[.zero]),
    ("DYN_ADD_SUB_1", strToVVal "FALSE"), ("ADD_SUB_1", #[.zero]),
    ("DYN_C_SEL", strToVVal "FALSE"), ("C_SEL", #[.zero]),
    ("DYN_CASI_SEL", strToVVal "FALSE"), ("CASI_SEL", #[.zero]),
    ("DYN_ACC_SEL", strToVVal "FALSE"), ("ACC_SEL", #[.zero]),
    ("PRE_LOAD", Bit4.natToBits 48 0),
    ("ina_reg_sync", regA), ("inb_reg_sync", regB),
    ("ina_reg", Bit4.allX 27), ("inb_reg", Bit4.allX 18),
    ("ina", Bit4.allX 27), ("inb", Bit4.allX 18),
    ("psel_0", #[.x]), ("a_in", Bit4.allX 27),
    ("a0", Bit4.allX 45), ("b0", Bit4.allX 45), ("mult_out", Bit4.allX 45),
    ("out0", Bit4.allX 45), ("m_out0", Bit4.allX 48),
    ("accsel_int", Bit4.allX 2), ("accsel_0", #[.x]), ("accsel_int0", Bit4.allX 2),
    ("accsel_1", #[.x]), ("accsel_int1", Bit4.allX 2),
    ("casisel_0", #[.x]), ("casisel_1", #[.x]),
    ("csel_0", #[.x]), ("csel_1", #[.x]),
    ("addsub0_0", #[.x]), ("addsub0_1", #[.x]),
    ("addsub1_0", #[.x]), ("addsub1_1", #[.x]),
    ("acc_load", Bit4.allX 48), ("d_casi", Bit4.allX 48), ("c_sig", Bit4.allX 48),
    ("alu_out", Bit4.allX 49), ("d_out", Bit4.allX 49)
  ]
  let e1 := match m.always with
    | (_, rstMux) :: _ => evalCombAlways env0 rstMux
    | _ => env0
  let e2 := runAlwaysBySens m ["a_src", "or", "ina_reg"] e1
  let e3 := runAlwaysBySens m ["B", "or", "inb_reg"] e2
  let e4 := runAssignByLhs m (.var "preadd_en") e3
  let e5 := runAlwaysBySens m ["preadd_en", "or", "psel_reg"] e4
  let e6 := runAlwaysBySens m ["ina_ext", "or", "ind_ext", "or", "ina", "or", "psel_0", "or", "paddsub_0", "or", "ina_12_ext", "or", "ind_12_ext"] e5
  let e7 := runAssignByLhs m (.partSel "a0" 44 0) e6
  let e8 := runAssignByLhs m (.partSel "b0" 44 0) e7
  let e9 := runAssignByLhs m (.var "mult_out") e8
  let e10 := runAlwaysBySens m ["mult_out", "or", "out0_reg"] e9
  let e11 := runAssignByLhs m (.var "m_out0") e10
  let e12 := runAssignByLhs m (.var "accsel_sig") e11
  let e13 := runAssignByLhs m (.var "casisel_sig") e12
  let e14 := runAssignByLhs m (.var "csel_sig") e13
  let e15 := runAssignByLhs m (.var "addsub0_sig") e14
  let e16 := runAssignByLhs m (.var "addsub1_sig") e15
  let e17 := runAlwaysBySens m ["accsel_sig"] e16
  let e18 := runAlwaysBySens m ["accsel_sig", "or", "accsel0_reg", "or", "accsel_int", "or", "accsel_int0_reg"] e17
  let e19 := runAlwaysBySens m ["accsel_0", "or", "accsel1_reg", "or", "accsel_int0", "or", "accsel_int1_reg"] e18
  let e20 := runAlwaysBySens m ["casisel_sig", "or", "casisel0_reg"] e19
  let e21 := runAlwaysBySens m ["casisel_0", "or", "casisel1_reg"] e20
  let e22 := runAlwaysBySens m ["csel_sig", "or", "csel0_reg"] e21
  let e23 := runAlwaysBySens m ["csel_0", "or", "csel1_reg"] e22
  let e24 := runAlwaysBySens m ["addsub0_sig", "or", "addsub0_reg0"] e23
  let e25 := runAlwaysBySens m ["addsub0_0", "or", "addsub0_reg1"] e24
  let e26 := runAlwaysBySens m ["addsub1_sig", "or", "addsub1_reg0"] e25
  let e27 := runAlwaysBySens m ["addsub1_0", "or", "addsub1_reg1"] e26
  let e28 := runAssignByLhs m (.var "acc_load") e27
  let e29 := runAssignByLhs m (.var "d_casi") e28
  let e30 := runAssignByLhs m (.var "c_sig") e29
  let e31 := runAlwaysBySens m ["acc_load", "or", "m_out0", "or", "d_casi", "or", "c_sig", "or", "addsub0_1", "or", "addsub1_1"] e30
  let e32 := runAlwaysBySens m ["alu_out", "or", "out_reg"] e31
  match findAssign? m (.var "DOUT") with
  | some e => evalVExpr e32 e
  | none => Bit4.allX 48

/-- Evaluate `MULTALU27X18` input register update `(ina_reg_sync, inb_reg_sync)` directly from `m`. -/
def evalMultAluRegFromMod (m : VModParsed) (st : DspRegState) (ce rst : Bit4)
    (a b : Array Bit4) : DspRegState :=
  let env0 : VEnv := [
    ("AREG_CLK", strToVVal "CLK0"), ("AREG_CE", strToVVal "CE0"), ("AREG_RESET", strToVVal "RESET0"),
    ("BREG_CLK", strToVVal "CLK0"), ("BREG_CE", strToVVal "CE0"), ("BREG_RESET", strToVVal "RESET0"),
    ("DYN_A_SEL", strToVVal "FALSE"), ("A_SEL", #[.zero]),
    ("CE", #[ce, .zero]), ("RESET", #[rst, .zero]), ("grstn", #[.one]),
    ("A", a), ("B", b), ("a_src", Bit4.allX 27),
    ("A_CE", #[.x]), ("A_RESET", #[.x]), ("B_CE", #[.x]), ("B_RESET", #[.x]),
    ("ina_reg_sync", st.regA), ("inb_reg_sync", st.regB)
  ]
  let eAsel := runAssignByLhs m (.var "a_sel_sig") env0
  let eAsrc := runAlwaysBySens m ["A", "or", "SIA", "or", "a_sel_sig"] eAsel
  let envMux := m.always.foldl (fun e (sens, body) =>
    if sens == ["CE"] || sens == ["RESET"] then evalCombAlways e body else e) eAsrc
  let nbA := match findAlwaysBySens? m ["posedge", "A_CLK", "or", "negedge", "grstn"] with
    | some body => (evalVStmt envMux [] body).2
    | none => []
  let nbAB := match findAlwaysBySens? m ["posedge", "B_CLK", "or", "negedge", "grstn"] with
    | some body => (evalVStmt envMux nbA body).2
    | none => nbA
  let envPost := commitNB envMux nbAB
  { regA := vEnvGet envPost "ina_reg_sync", regB := vEnvGet envPost "inb_reg_sync" }

/-- **Source-Derived Primitive Semantics**:
    Instantiates `PrimSemantics` directly by executing the parsed behavioral Verilog ASTs
    in `lib : VerilogPrimLib` via the total IEEE-1364 interpreter (`VerilogSem`). -/
def VerilogPrimLib.toPrimSemantics (lib : VerilogPrimLib) : PrimSemantics where
  vccVal       := evalAssignBit lib.vccMod "V" []
  gndVal       := evalAssignBit lib.gndMod "G" []
  bufFn        := evalBufMod lib.ibufMod
  ibufFn       := evalBufMod lib.ibufMod
  obufFn       := evalBufMod lib.obufMod
  invFn        := fun a => evalAssignBit lib.invMod "O" [("I", #[a])]
  lut2Fn       := evalLut2FromLib lib
  lut3Fn       := evalLut3FromLib lib
  lut4Fn       := evalLut4FromLib lib
  mux2Fn       := evalMux2FromLib lib
  aluFn        := evalAluFromMod lib.aluMod
  mult12Fn     := evalMult12FromMod lib.mult12Mod
  mult27Fn     := evalMult27CombFromMod lib.mult27Mod
  multAluFn    := evalMultAluCombFromMod lib.multAluMod
  dffSyncFn    := fun rv q d ce ctrl =>
    if rv then evalDffSyncFromMod lib.dffseMod "SET" true q d ce ctrl
    else evalDffSyncFromMod lib.dffreMod "RESET" false q d ce ctrl
  dffAsyncPh   := fun av q ctrl =>
    if av then evalDffAsyncPhFromMod lib.dffpeMod "PRESET" true q ctrl
    else evalDffAsyncPhFromMod lib.dffceMod "CLEAR" false q ctrl
  dffAsyncRs   := fun av q d ce ctrl =>
    if av then evalDffAsyncRsFromMod lib.dffpeMod "PRESET" true q d ce ctrl
    else evalDffAsyncRsFromMod lib.dffceMod "CLEAR" false q d ce ctrl
  ram16RdFn    := evalRam16RdFromMod lib.ram16Mod
  ram16WrFn    := evalRam16WrFromMod lib.ram16Mod
  promNextFn   := evalPromFromMod lib.promMod
  sdpbNextFn   := evalSdpbFromMod lib.sdpbMod
  sdpx9bNextFn := evalSdpx9bFromMod lib.sdpx9bMod
  dspNextFn    := fun wa wb st ce rst a b =>
    if wa == 27 && wb == 36 then evalMult27RegFromMod lib.mult27Mod st ce rst a b
    else evalMultAluRegFromMod lib.multAluMod st ce rst a b

/-! ## 4. Complete Fail-Closed Verified Checker (`checkVerilogPrimLib`) -/

def allBit4List : List Bit4 := [.zero, .one, .x, .z]

/-- Build MSB-first `[mem[addr+off+(n-1)], ..., mem[addr+off]]` expression list. -/
def mkMemReadConcat (memNm addrNm : String) (off : Nat) : Nat → List VExpr
  | 0 => []
  | k + 1 =>
    let idx := if off + k == 0 then .var addrNm
               else .binOp .add (.var addrNm) (.lit (Bit4.natToBits 32 (off + k)))
    .bitSel (.var memNm) idx :: mkMemReadConcat memNm addrNm off k

/-- Build MSB-first `[mem[addr+off+(n-1)], ..., mem[addr+off]]` LHS list. -/
def mkMemWriteConcat (memNm addrNm : String) (off : Nat) : Nat → List VLhs
  | 0 => []
  | k + 1 =>
    let idx := if off + k == 0 then .var addrNm
               else .binOp .add (.var addrNm) (.lit (Bit4.natToBits 32 (off + k)))
    .bitSel memNm idx :: mkMemWriteConcat memNm addrNm off k

private def formatHex2Upper (n : Nat) : String :=
  let hexDigit (d : Nat) : Char :=
    if d < 10 then Char.ofNat (48 + d) else Char.ofNat (55 + d)
  String.ofList [hexDigit (n / 16), hexDigit (n % 16)]

/-- Expected `{INIT_RAM_3F, INIT_RAM_3E, ..., INIT_RAM_00}` initializer expression. -/
def expectedInitRamConcat : VExpr :=
  .concat ((List.range 64).reverse.map fun k => .var ("INIT_RAM_" ++ formatHex2Upper k))

/-- Helper: check `cond` or throw `msg`. -/
@[inline] def checkCond (b : Bool) (msg : String) : Except String Unit :=
  if b then .ok () else .error msg

/-- Check that a list of statements writes ONLY to variables disjoint from `activeVars`. -/
def stmtDisjointFrom (activeVars : List String) (s : VStmt) : Bool :=
  (vStmtAssignedVars s).all fun v => !(activeVars.contains v)

/-- Check that EVERY declaration of `nm` in `m.decls` agrees on packed range `rng`. -/
def declWidthConsistent (m : VModParsed) (nm : String) (rng : VRange) : Bool :=
  m.decls.all fun d => d.name != nm || d.range == rng

/-- Check that `m.decls` contains a unique declaration of `(kind, nm)` with exact range `rng`,
    and that any secondary declaration of `nm` (e.g. `output` + `wire`/`reg`) has the same `rng`. -/
def hasDecl (m : VModParsed) (kind : VDeclKind) (nm : String) (rng : VRange) : Bool :=
  (m.decls.filter fun d => d.name == nm && d.kind == kind) == [{ kind := kind, name := nm, range := rng }] &&
  declWidthConsistent m nm rng

/-- Check a list of `(VDeclKind, name, VRange)` declaration obligations on `m`. -/
def checkDecls (m : VModParsed) (specs : List (VDeclKind × String × VRange)) : Bool :=
  specs.all fun (k, nm, r) => hasDecl m k nm r

/-- Check that EVERY parameter declared in `m.params` is unranged (`range == none`, i.e.,
    no narrowing packed bound `[hi:lo]` that could truncate fitted `defparam` overrides). -/
def allParamsUnranged (m : VModParsed) : Bool :=
  m.params.all fun p => p.range == none

/-- Check that `m.params` declares parameter `nm` uniquely and without a narrowing packed range. -/
def hasParam (m : VModParsed) (nm : String) : Bool :=
  match m.params.filter fun p => p.name == nm with
  | [p] => p.range == none
  | _ => false

/-- Check that `m.params` declares parameter `nm` uniquely, unranged (`range == none`),
    and with exact default value `v`. -/
def hasParamVal (m : VModParsed) (nm : String) (v : VExpr) : Bool :=
  (m.params.filter fun p => p.name == nm) == [{ name := nm, range := none, value := v }]

/-- Check that all 64 `INIT_RAM_00..INIT_RAM_3F` parameters exist uniquely, unranged, with
    `rowWidth`-bit zero defaults. -/
def checkInitRamParams (m : VModParsed) (rowWidth : Nat) : Bool :=
  (List.range 64).all fun r =>
    let hi := r / 16
    let lo := r % 16
    let hexD (n : Nat) : Char :=
      if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('A'.toNat + n - 10)
    let nm := "INIT_RAM_" ++ String.ofList [hexD hi, hexD lo]
    hasParamVal m nm (.lit (Bit4.natToBits rowWidth 0))

/-- Exact `pROM` `init0` AST (zeroing bypass & pipeline regs without touching `ram_MEM`). -/
def expectedPromInit0 : VStmt :=
  .seq [
    .blockAssign (.var "bp_reg") (.lit (Bit4.natToBits 32 0)),
    .blockAssign (.var "pl_reg") (.lit (Bit4.natToBits 32 0)),
    .blockAssign (.var "bp_reg_async") (.lit (Bit4.natToBits 32 0)),
    .blockAssign (.var "bp_reg_sync") (.lit (Bit4.natToBits 32 0)),
    .blockAssign (.var "pl_reg_async") (.lit (Bit4.natToBits 32 0)),
    .blockAssign (.var "pl_reg_sync") (.lit (Bit4.natToBits 32 0))
  ]

/-- Exact `SDPB` / `SDPX9B` `init0` AST (zeroing bypass/pipeline regs AND `mc = 1'b0`!). -/
def expectedSdpbInit0 : VStmt :=
  .seq [
    .blockAssign (.var "bp_reg") (.lit (Bit4.natToBits 32 0)),
    .blockAssign (.var "pl_reg") (.lit (Bit4.natToBits 32 0)),
    .blockAssign (.var "bp_reg_async") (.lit (Bit4.natToBits 32 0)),
    .blockAssign (.var "bp_reg_sync") (.lit (Bit4.natToBits 32 0)),
    .blockAssign (.var "pl_reg_async") (.lit (Bit4.natToBits 32 0)),
    .blockAssign (.var "pl_reg_sync") (.lit (Bit4.natToBits 32 0)),
    .blockAssign (.var "mc") (.lit #[.zero])
  ]

/-- Count `always` blocks with exact sensitivity list `sens`. -/
def countAlwaysBySens (m : VModParsed) (sens : List String) : Nat :=
  (m.always.filter fun p => p.1 == sens).length

/-- Count continuous `assign`s with exact LHS `lhs`. -/
def countAssignByLhs (m : VModParsed) (lhs : VLhs) : Nat :=
  (m.assigns.filter fun p => p.1 == lhs).length

/-- Check that every `always` block with sensitivity `sens` AFTER the first matching block
    writes only to variables disjoint from `activeVars`. -/
def extraAlwaysWithSensDisjoint (m : VModParsed) (sens : List String) (activeVars : List String) : Bool :=
  let matching := m.always.filter fun p => p.1 == sens
  match matching with
  | [] => false
  | _ :: rest => rest.all fun (_, body) => stmtDisjointFrom activeVars body

/-- Standard BRAM (`pROM`/`SDPB`/`SDPX9B`) reset-mode mux sensitivity list. -/
def expectedBramRstSens : List String :=
  ["bp_reg_async", "or", "bp_reg_sync", "or", "pl_reg_async", "or", "pl_reg_sync"]

/-- Standard `SDPB`/`SDPX9B` combinational address & read sensitivity list (requires `mc`!). -/
def expectedSdpbCombSens : List String :=
  ["ADA", ",", "ADB", ",", "bit_width_a0", ",", "bit_width_a1", ",", "mc"]

/-- Check `VCC`, `GND`, `IBUF`, `OBUF`, `INV` (ports, directions, widths, ALL drivers). -/
def checkSimpleCombLib (lib : VerilogPrimLib) : Except String Unit := do
  checkCond (lib.vccMod.ports == ["V"] && allParamsUnranged lib.vccMod &&
    checkDecls lib.vccMod [(.output, "V", .scalar)] &&
    lib.vccMod.wireInits.isEmpty && lib.vccMod.regInits.isEmpty && lib.vccMod.inits.isEmpty &&
    lib.vccMod.always.isEmpty && lib.vccMod.insts.isEmpty && lib.vccMod.assigns.length == 1 &&
    evalAssignBit lib.vccMod "V" [] == .one) "VCC check failed"
  checkCond (lib.gndMod.ports == ["G"] && allParamsUnranged lib.gndMod &&
    checkDecls lib.gndMod [(.output, "G", .scalar)] &&
    lib.gndMod.wireInits.isEmpty && lib.gndMod.regInits.isEmpty && lib.gndMod.inits.isEmpty &&
    lib.gndMod.always.isEmpty && lib.gndMod.insts.isEmpty && lib.gndMod.assigns.length == 1 &&
    evalAssignBit lib.gndMod "G" [] == .zero) "GND check failed"
  checkCond (lib.ibufMod.ports == ["O", "I"] && allParamsUnranged lib.ibufMod &&
    checkDecls lib.ibufMod [(.input, "I", .scalar), (.output, "O", .scalar)] &&
    lib.ibufMod.wireInits.isEmpty && lib.ibufMod.regInits.isEmpty && lib.ibufMod.inits.isEmpty &&
    lib.ibufMod.insts == [("buf", ["O", "I"])] &&
    lib.ibufMod.assigns.isEmpty && lib.ibufMod.always.isEmpty) "IBUF check failed"
  checkCond (lib.obufMod.ports == ["O", "I"] && allParamsUnranged lib.obufMod &&
    checkDecls lib.obufMod [(.input, "I", .scalar), (.output, "O", .scalar)] &&
    lib.obufMod.wireInits.isEmpty && lib.obufMod.regInits.isEmpty && lib.obufMod.inits.isEmpty &&
    lib.obufMod.insts == [("buf", ["O", "I"])] &&
    lib.obufMod.assigns.isEmpty && lib.obufMod.always.isEmpty) "OBUF check failed"
  checkCond (lib.invMod.ports == ["O", "I"] && allParamsUnranged lib.invMod &&
    checkDecls lib.invMod [(.input, "I", .scalar), (.output, "O", .scalar)] &&
    lib.invMod.wireInits.isEmpty && lib.invMod.regInits.isEmpty && lib.invMod.inits.isEmpty &&
    lib.invMod.always.isEmpty && lib.invMod.insts.isEmpty && lib.invMod.assigns.length == 1 &&
    allBit4List.all (fun a => evalAssignBit lib.invMod "O" [("I", #[a])] == Bit4.not a))
    "INV check failed"

/-- Check `mux2` UDP (all 64 4-state triples) and complete declarations/drivers/parameters/wiring of
    `MUX2/4/8/16`, `MUX2_LUT5/6/7`, `LUT2/3/4`. -/
def checkMuxAndLutLib (lib : VerilogPrimLib) : Except String Unit := do
  let noSideDrivers (m : VModParsed) :=
    allParamsUnranged m && m.assigns.isEmpty && m.always.isEmpty && m.wireInits.isEmpty && m.regInits.isEmpty && m.inits.isEmpty
  checkCond (allBit4List.all fun a => allBit4List.all fun b => allBit4List.all fun s =>
    evalUdp lib.mux2Udp #[a, b, s] == Bit4.mux2 a b s) "mux2 UDP check failed"
  checkCond (lib.mux2Mod.ports == ["O", "I0", "I1", "S0"] &&
    checkDecls lib.mux2Mod [(.output, "O", .scalar), (.input, "I0", .scalar), (.input, "I1", .scalar), (.input, "S0", .scalar)] &&
    noSideDrivers lib.mux2Mod &&
    lib.mux2Mod.insts == [("mux2", ["O", "I0", "I1", "S0"])]) "MUX2 wiring failed"
  checkCond (lib.mux4Mod.ports == ["O", "I0", "I1", "I2", "I3", "S0", "S1"] &&
    checkDecls lib.mux4Mod ([(.output, "O", .scalar), (.wire, "O1", .scalar), (.wire, "O2", .scalar),
      (.input, "S0", .scalar), (.input, "S1", .scalar)] ++
      (List.range 4).map fun k => (.input, s!"I{k}", .scalar)) &&
    noSideDrivers lib.mux4Mod &&
    lib.mux4Mod.insts == [
      ("MUX2", ["O1", "I0", "I1", "S0"]),
      ("MUX2", ["O2", "I2", "I3", "S0"]),
      ("MUX2", ["O", "O1", "O2", "S1"])
    ]) "MUX4 wiring failed"
  checkCond (lib.mux8Mod.ports == (["O"] ++ (List.range 8).map (fun k => s!"I{k}") ++ ["S0", "S1", "S2"]) &&
    checkDecls lib.mux8Mod ([(.output, "O", .scalar), (.wire, "O1", .scalar), (.wire, "O2", .scalar),
      (.input, "S0", .scalar), (.input, "S1", .scalar), (.input, "S2", .scalar)] ++
      (List.range 8).map fun k => (.input, s!"I{k}", .scalar)) &&
    noSideDrivers lib.mux8Mod &&
    lib.mux8Mod.insts == [
      ("MUX4", ["O1", "I0", "I1", "I2", "I3", "S0", "S1"]),
      ("MUX4", ["O2", "I4", "I5", "I6", "I7", "S0", "S1"]),
      ("MUX2", ["O", "O1", "O2", "S2"])
    ]) "MUX8 wiring failed"
  checkCond (lib.mux16Mod.ports == (["O"] ++ (List.range 16).map (fun k => s!"I{k}") ++ ["S0", "S1", "S2", "S3"]) &&
    checkDecls lib.mux16Mod ([(.output, "O", .scalar), (.wire, "O1", .scalar), (.wire, "O2", .scalar),
      (.input, "S0", .scalar), (.input, "S1", .scalar), (.input, "S2", .scalar), (.input, "S3", .scalar)] ++
      (List.range 16).map fun k => (.input, s!"I{k}", .scalar)) &&
    noSideDrivers lib.mux16Mod &&
    lib.mux16Mod.insts == [
      ("MUX8", ["O1", "I0", "I1", "I2", "I3", "I4", "I5", "I6", "I7", "S0", "S1", "S2"]),
      ("MUX8", ["O2", "I8", "I9", "I10", "I11", "I12", "I13", "I14", "I15", "S0", "S1", "S2"]),
      ("MUX2", ["O", "O1", "O2", "S3"])
    ]) "MUX16 wiring failed"
  for (nm, m) in [("MUX2_LUT5", lib.mux2Lut5Mod), ("MUX2_LUT6", lib.mux2Lut6Mod), ("MUX2_LUT7", lib.mux2Lut7Mod)] do
    checkCond (m.ports == ["O", "I0", "I1", "S0"] &&
      checkDecls m [(.output, "O", .scalar), (.input, "I0", .scalar), (.input, "I1", .scalar), (.input, "S0", .scalar)] &&
      noSideDrivers m &&
      m.insts == [("MUX2", ["O", "I0", "I1", "S0"])]) s!"{nm} wiring failed"
  checkCond (lib.lut2Mod.ports == ["F", "I0", "I1"] &&
    hasParamVal lib.lut2Mod "INIT" (.lit (Bit4.natToBits 4 0)) &&
    checkDecls lib.lut2Mod [(.output, "F", .scalar), (.input, "I0", .scalar), (.input, "I1", .scalar)] &&
    noSideDrivers lib.lut2Mod &&
    lib.lut2Mod.insts == [("MUX4", ["F", "INIT[0]", "INIT[1]", "INIT[2]", "INIT[3]", "I0", "I1"])])
    "LUT2 wiring/param check failed"
  checkCond (lib.lut3Mod.ports == ["F", "I0", "I1", "I2"] &&
    hasParamVal lib.lut3Mod "INIT" (.lit (Bit4.natToBits 8 0)) &&
    checkDecls lib.lut3Mod [(.output, "F", .scalar), (.input, "I0", .scalar), (.input, "I1", .scalar), (.input, "I2", .scalar)] &&
    noSideDrivers lib.lut3Mod &&
    lib.lut3Mod.insts == [("MUX8", ["F"] ++ (List.range 8).map (fun k => s!"INIT[{k}]") ++ ["I0", "I1", "I2"])])
    "LUT3 wiring/param check failed"
  checkCond (lib.lut4Mod.ports == ["F", "I0", "I1", "I2", "I3"] &&
    hasParamVal lib.lut4Mod "INIT" (.lit (Bit4.natToBits 16 0)) &&
    checkDecls lib.lut4Mod [(.output, "F", .scalar), (.input, "I0", .scalar), (.input, "I1", .scalar), (.input, "I2", .scalar), (.input, "I3", .scalar)] &&
    noSideDrivers lib.lut4Mod &&
    lib.lut4Mod.insts == [("MUX16", ["F"] ++ (List.range 16).map (fun k => s!"INIT[{k}]") ++ ["I0", "I1", "I2", "I3"])])
    "LUT4 wiring/param check failed"

/-- Check `ALU` declarations, parameters, sensitivity, drivers, and all `4 × 4^4 = 1,024` 4-state combinations. -/
def checkAluMod (m : VModParsed) : Except String Unit := do
  checkCond (m.ports == ["SUM", "COUT", "I0", "I1", "I3", "CIN"] && allParamsUnranged m &&
    checkDecls m [
      (.input, "I0", .scalar), (.input, "I1", .scalar), (.input, "I3", .scalar), (.input, "CIN", .scalar),
      (.output, "SUM", .scalar), (.output, "COUT", .scalar),
      (.reg, "S", .scalar), (.reg, "C", .scalar)
    ] &&
    hasParamVal m "ADD" (.lit (Bit4.natToBits 32 0)) &&
    hasParamVal m "SUB" (.lit (Bit4.natToBits 32 1)) &&
    hasParamVal m "ADDSUB" (.lit (Bit4.natToBits 32 2)) &&
    hasParamVal m "NE" (.lit (Bit4.natToBits 32 3)) &&
    hasParam m "ALU_MODE" &&
    m.wireInits.isEmpty && m.regInits.isEmpty && m.inits.isEmpty && m.insts.isEmpty &&
    m.assigns.map (·.1) == [.var "SUM", .var "COUT"] &&
    (match m.always with
     | [(["I0", ",", "I1", ",", "I3", ",", "CIN"], _)] => true
     | _ => false)) "ALU structure/decls/sensitivity failed"
  checkCond ([0, 1, 2, 3].all fun mode =>
    allBit4List.all fun i0 => allBit4List.all fun i1 =>
    allBit4List.all fun i3 => allBit4List.all fun cin =>
      evalAluFromMod m mode i0 i1 i3 cin == evalAluGowin mode i0 i1 i3 cin)
    "ALU exhaustive 4-state check failed"

/-- Check `DFFRE`, `DFFSE`, `DFFCE`, `DFFPE` declarations, parameters, drivers, sensitivities, and all `4 × 4^4 = 1,024` 4-state combinations. -/
def checkDffLib (lib : VerilogPrimLib) : Except String Unit := do
  let checkSync (nm ctrlPin : String) (rv : Bool) (m : VModParsed) : Except String Unit := do
    checkCond (m.ports == ["Q", "D", "CLK", "CE", ctrlPin] && allParamsUnranged m &&
      checkDecls m [
        (.input, "D", .scalar), (.input, "CLK", .scalar), (.input, "CE", .scalar), (.input, ctrlPin, .scalar),
        (.output, "Q", .scalar), (.reg, "Q_reg", .scalar), (.wire, "gsrt", .scalar)
      ] &&
      hasParamVal m "INIT" (.lit #[Bit4.ofBool rv]) &&
      m.regInits.isEmpty && m.insts.isEmpty &&
      m.wireInits == [("gsrt", .var "GSR.GSRO")] &&
      m.assigns == [(.var "Q", .var "Q_reg")] &&
      m.inits == [.blockAssign (.var "Q_reg") (.var "INIT")] &&
      (match m.always with
       | [(["gsrt"], _), (["posedge", "CLK"], _)] => true
       | _ => false)) s!"{nm} structure/decls/sensitivity failed"
    checkCond (allBit4List.all fun q => allBit4List.all fun d =>
      allBit4List.all fun ce => allBit4List.all fun ctrl =>
        evalDffSyncFromMod m ctrlPin rv q d ce ctrl == dffSyncNextGowin rv q d ce ctrl)
      s!"{nm} exhaustive 4-state check failed"
  let checkAsync (nm ctrlPin : String) (av : Bool) (m : VModParsed) : Except String Unit := do
    checkCond (m.ports == ["Q", "D", "CLK", "CE", ctrlPin] && allParamsUnranged m &&
      checkDecls m [
        (.input, "D", .scalar), (.input, "CLK", .scalar), (.input, "CE", .scalar), (.input, ctrlPin, .scalar),
        (.output, "Q", .scalar), (.reg, "Q_reg", .scalar), (.wire, "gsrt", .scalar)
      ] &&
      hasParamVal m "INIT" (.lit #[Bit4.ofBool av]) &&
      m.regInits.isEmpty && m.insts.isEmpty &&
      m.wireInits == [("gsrt", .var "GSR.GSRO")] &&
      m.assigns == [(.var "Q", .var "Q_reg")] &&
      m.inits == [.blockAssign (.var "Q_reg") (.var "INIT")] &&
      (match m.always with
       | [(["gsrt", "or", cp], _), (["posedge", "CLK"], _)] => cp == ctrlPin
       | _ => false)) s!"{nm} structure/decls/sensitivity failed"
    checkCond (allBit4List.all fun q => allBit4List.all fun ctrl =>
      evalDffAsyncPhFromMod m ctrlPin av q ctrl == dffAsyncPhaseGowin av q ctrl)
      s!"{nm} async phase check failed"
    checkCond (allBit4List.all fun q => allBit4List.all fun d =>
      allBit4List.all fun ce => allBit4List.all fun ctrl =>
        evalDffAsyncRsFromMod m ctrlPin av q d ce ctrl == dffAsyncRiseGowin av q d ce ctrl)
      s!"{nm} async rise check failed"
  checkSync "DFFRE" "RESET" false lib.dffreMod
  checkSync "DFFSE" "SET" true lib.dffseMod
  checkAsync "DFFCE" "CLEAR" false lib.dffceMod
  checkAsync "DFFPE" "PRESET" true lib.dffpeMod

/-- Expected `RAM16SDP4` continuous assigns `DO[0..3] = mem{k}[RAD]`. -/
def expectedRam16Assigns : List (VLhs × VExpr) :=
  [ (.bitSel "DO" (.lit (Bit4.natToBits 32 0)), .bitSel (.var "mem0") (.var "RAD")),
    (.bitSel "DO" (.lit (Bit4.natToBits 32 1)), .bitSel (.var "mem1") (.var "RAD")),
    (.bitSel "DO" (.lit (Bit4.natToBits 32 2)), .bitSel (.var "mem2") (.var "RAD")),
    (.bitSel "DO" (.lit (Bit4.natToBits 32 3)), .bitSel (.var "mem3") (.var "RAD")) ]

/-- Expected `RAM16SDP4` `initial` block. -/
def expectedRam16Init : VStmt :=
  .seq [
    .blockAssign (.var "mem0") (.var "INIT_0"),
    .blockAssign (.var "mem1") (.var "INIT_1"),
    .blockAssign (.var "mem2") (.var "INIT_2"),
    .blockAssign (.var "mem3") (.var "INIT_3")
  ]

/-- Expected `RAM16SDP4` clocked write body `always @(posedge CLK)`. -/
def expectedRam16AlwaysBody : VStmt :=
  .seq [
    .ifElse (.var "WRE")
      (.seq [
        .nonblockAssign (.bitSel "mem0" (.var "WAD")) (.bitSel (.var "DI") (.lit (Bit4.natToBits 32 0))),
        .nonblockAssign (.bitSel "mem1" (.var "WAD")) (.bitSel (.var "DI") (.lit (Bit4.natToBits 32 1))),
        .nonblockAssign (.bitSel "mem2" (.var "WAD")) (.bitSel (.var "DI") (.lit (Bit4.natToBits 32 2))),
        .nonblockAssign (.bitSel "mem3" (.var "WAD")) (.bitSel (.var "DI") (.lit (Bit4.natToBits 32 3)))
      ])
      .noop
  ]

def checkRam16Mod (m : VModParsed) : Except String Unit := do
  checkCond (m.ports == ["DO", "DI", "WAD", "RAD", "WRE", "CLK"] && allParamsUnranged m &&
    checkDecls m [
      (.input, "CLK", .scalar), (.input, "WRE", .scalar),
      (.input, "WAD", .const 3 0), (.input, "DI", .const 3 0), (.input, "RAD", .const 3 0),
      (.output, "DO", .const 3 0),
      (.reg, "mem0", .const 15 0), (.reg, "mem1", .const 15 0),
      (.reg, "mem2", .const 15 0), (.reg, "mem3", .const 15 0)
    ] &&
    hasParamVal m "INIT_0" (.lit (Bit4.natToBits 16 0)) &&
    hasParamVal m "INIT_1" (.lit (Bit4.natToBits 16 0)) &&
    hasParamVal m "INIT_2" (.lit (Bit4.natToBits 16 0)) &&
    hasParamVal m "INIT_3" (.lit (Bit4.natToBits 16 0)) &&
    m.wireInits.isEmpty && m.regInits.isEmpty && m.insts.isEmpty &&
    m.inits == [expectedRam16Init] &&
    m.assigns == expectedRam16Assigns &&
    m.always == [(["posedge", "CLK"], expectedRam16AlwaysBody)])
    "RAM16SDP4 exact AST/decls/drivers check failed"

/-- Check that a `case` statement maps every required `(key, targetVar, val)` pair
    using pure constant patterns and pure constant assignments to `targetVar` (so execution
    leaves every other variable in `env` untouched!). -/
def isConstAssignTo (targetVar : String) (val : Nat) : VStmt → Bool
  | .blockAssign (.var v) (.lit lv) => v == targetVar && lv == Bit4.natToBits 32 val
  | .seq [.blockAssign (.var v) (.lit lv)] => v == targetVar && lv == Bit4.natToBits 32 val
  | _ => false

def checkCaseArmsAux (targetVar : String) (req : List (Nat × Nat))
    (seen : List Nat) : List (VExpr × VStmt) → Bool
  | [] => req.all fun (k, _) => seen.contains k
  | (pat, body) :: rest =>
    match pat with
    | .lit kv =>
      match Bit4.bitsToOptionNat kv with
      | some k =>
        if kv.size != 32 || seen.contains k then false
        else
          let bodyOk := match req.find? (fun p => p.1 == k) with
            | some (_, v) => isConstAssignTo targetVar v body
            | none => true
          bodyOk && checkCaseArmsAux targetVar req (k :: seen) rest
      | none => false
    | _ => false

def checkCaseMap (scrutVar targetVar : String) (req : List (Nat × Nat)) (s : VStmt) : Bool :=
  match s with
  | .caseStmt (.var sv) arms _ =>
    sv == scrutVar && checkCaseArmsAux targetVar req [] arms
  | _ => false

/-- Check an `if/else-if` chain on `varNm == k` for the required fitted keys `req : List (Nat × VStmt)`,
    ensuring every intermediate branch condition is strictly `varNm == otherKey` (disjoint!). -/
def checkWidthIfChainAux (varNm : String) (req : List (Nat × VStmt))
    (found : List Nat) : VStmt → Bool
  | .ifElse (.binOp .logEq (.var vn) (.lit kv)) thenBr elseBr =>
    if vn != varNm || kv.size != 32 then false
    else match Bit4.bitsToOptionNat kv with
    | none => false
    | some k =>
      if found.contains k then false
      else
        let brOk := match req.find? (fun p => p.1 == k) with
          | some (_, expBody) => thenBr == expBody
          | none => true
        brOk && checkWidthIfChainAux varNm req (k :: found) elseBr
  | .noop => req.all fun (k, _) => found.contains k
  | _ => false

def checkWidthIfChain (varNm : String) (req : List (Nat × VStmt)) (s : VStmt) : Bool :=
  checkWidthIfChainAux varNm req [] s

/-- Expected `pROM` combinational read branches for fitted `awidth ∈ {14, 12, 10}`. -/
def expectedPromReadBranches : List (Nat × VStmt) :=
  [ (14, .seq [
      .blockAssign (.partSel "addr" 13 0) (.partSel (.var "AD") 13 0),
      .blockAssign (.bitSel "mem_t" (.lit (Bit4.natToBits 32 0))) (.bitSel (.var "ram_MEM") (.var "addr"))
    ]),
    (12, .seq [
      .blockAssign (.partSel "addr" 13 0) (.concat [.partSel (.var "AD") 13 2, .lit (Bit4.natToBits 2 0)]),
      .blockAssign (.partSel "mem_t" 3 0) (.concat (mkMemReadConcat "ram_MEM" "addr" 0 4))
    ]),
    (10, .seq [
      .blockAssign (.partSel "addr" 13 0) (.concat [.partSel (.var "AD") 13 4, .lit (Bit4.natToBits 4 0)]),
      .blockAssign (.partSel "mem_t" 15 0) (.concat (mkMemReadConcat "ram_MEM" "addr" 0 16))
    ]) ]

/-- Expected `pROM` / `SDPB` reset-mode mux `else` branch (`RESET_MODE = "SYNC"`). -/
def expectedSyncResetMuxElse : VStmt :=
  .seq [
    .nonblockAssign (.var "bp_reg") (.var "bp_reg_sync"),
    .nonblockAssign (.var "pl_reg") (.var "pl_reg_sync")
  ]

/-- Expected `pROM` clocked sync block (`always @(posedge CLK or negedge grstn)`). -/
def expectedPromSyncClk : VStmt :=
  .seq [
    .ifElse (.unOp .logNot (.var "grstn"))
      (.seq [
        .nonblockAssign (.var "pl_reg_sync") (.lit (Bit4.natToBits 32 0)),
        .nonblockAssign (.var "bp_reg_sync") (.lit (Bit4.natToBits 32 0))
      ])
      (.ifElse (.var "RESET")
        (.seq [
          .nonblockAssign (.var "pl_reg_sync") (.lit (Bit4.natToBits 32 0)),
          .nonblockAssign (.var "bp_reg_sync") (.lit (Bit4.natToBits 32 0))
        ])
        (.seq [
          .ifElse (.var "OCE") (.seq [.nonblockAssign (.var "pl_reg_sync") (.var "bp_reg")]) .noop,
          .ifElse (.var "CE")
            (.seq [.nonblockAssign
              (.dynPartSel "bp_reg_sync" (.binOp .sub (.var "BIT_WIDTH") (.lit (Bit4.natToBits 32 1))) (.lit (Bit4.natToBits 32 0)))
              (.dynPartSel (.var "mem_t") (.binOp .sub (.var "BIT_WIDTH") (.lit (Bit4.natToBits 32 1))) (.lit (Bit4.natToBits 32 0)))])
            .noop
        ]))
  ]

def checkPromMod (m : VModParsed) : Except String Unit := do
  checkCond (m.ports == ["DO", "AD", "CLK", "CE", "OCE", "RESET"] && allParamsUnranged m &&
    checkDecls m [
      (.input, "CLK", .scalar), (.input, "CE", .scalar), (.input, "OCE", .scalar), (.input, "RESET", .scalar),
      (.input, "AD", .const 13 0), (.output, "DO", .const 31 0),
      (.reg, "bp_reg", .const 31 0), (.reg, "bp_reg_async", .const 31 0), (.reg, "bp_reg_sync", .const 31 0),
      (.reg, "pl_reg", .const 31 0), (.reg, "pl_reg_async", .const 31 0), (.reg, "pl_reg_sync", .const 31 0),
      (.reg, "mem_t", .paramSub1 "BIT_WIDTH"), (.reg, "addr", .const 13 0),
      (.reg, "ram_MEM", .const 16383 0),
      (.integer, "dwidth", .scalar), (.integer, "awidth", .scalar),
      (.wire, "grstn", .scalar)
    ] &&
    hasParam m "READ_MODE" && hasParam m "BIT_WIDTH" && hasParam m "RESET_MODE" &&
    checkInitRamParams m 256 &&
    m.insts.isEmpty && m.wireInits == [("grstn", .var "GSR.GSRO")]) "pROM header/decls/wireInits failed"
  checkCond (m.regInits == [("ram_MEM", expectedInitRamConcat), ("dwidth", .var "BIT_WIDTH")])
    "pROM ram_MEM/dwidth regInits failed"
  checkCond (m.assigns == [(.var "DO", .ite (.binOp .caseEq (.var "READ_MODE") (.lit #[.zero])) (.var "bp_reg") (.var "pl_reg"))])
    "pROM assign DO failed"
  match m.inits, m.always with
  | [init0, .seq [widthCase]], [(s0, combBody), (sRst, rstMuxBody), (sAsync, asyncClkBody), (s3, syncClkBody)] =>
    checkCond (init0 == expectedPromInit0) "pROM initial zero AST check failed"
    checkCond (checkCaseMap "dwidth" "awidth" [(1, 14), (4, 12), (16, 10)] widthCase)
      "pROM width case check failed"
    checkCond (s0 == ["AD", ",", "awidth"]) "pROM comb sensitivity failed"
    match combBody with
    | .seq [ifChain] =>
      checkCond (checkWidthIfChain "awidth" expectedPromReadBranches ifChain)
        "pROM combinational read branches (1/4/16-bit) failed"
    | _ => throw "pROM comb body shape failed"
    match rstMuxBody with
    | .seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) _ elseBr] =>
      checkCond (sRst == expectedBramRstSens && elseBr == expectedSyncResetMuxElse) "pROM SYNC reset mux/sens failed"
    | _ => throw "pROM reset mux shape failed"
    checkCond (sAsync == ["posedge", "CLK", "or", "posedge", "RESET", "or", "negedge", "grstn"] &&
      stmtDisjointFrom ["DO", "bp_reg", "bp_reg_sync", "ram_MEM", "addr", "mem_t"] asyncClkBody)
      "pROM async block touches active state"
    checkCond (s3 == ["posedge", "CLK", "or", "negedge", "grstn"] && syncClkBody == expectedPromSyncClk)
      "pROM clocked sync block AST check failed"
  | _, _ => throw "pROM inits/always block count failed"

/-- Expected `SDPB` `always @(BLKSELA, BLKSELB)` body. -/
def expectedBlkSelBody : VStmt :=
  .seq [
    .ifElse (.binOp .logEq (.var "BLKSELA") (.var "BLK_SEL_0"))
      (.seq [.blockAssign (.var "bs_ena") (.lit (Bit4.natToBits 32 1))])
      (.seq [.blockAssign (.var "bs_ena") (.lit (Bit4.natToBits 32 0))]),
    .ifElse (.binOp .logEq (.var "BLKSELB") (.var "BLK_SEL_1"))
      (.seq [.blockAssign (.var "bs_enb") (.lit (Bit4.natToBits 32 1))])
      (.seq [.blockAssign (.var "bs_enb") (.lit (Bit4.natToBits 32 0))])
  ]

/-- Expected `SDPB` port-A address calculation branches for fitted `bit_width_a0 ∈ {14, 10, 9}`. -/
def expectedSdpbAddrABranches : List (Nat × VStmt) :=
  [ (14, .seq [
      .blockAssign (.partSel "addr_a" 13 0) (.partSel (.var "ADA") 13 0),
      .blockAssign (.bitSel "mem_a" (.lit (Bit4.natToBits 32 0))) (.bitSel (.var "ram_MEM") (.var "addr_a"))
    ]),
    (10, .seq [
      .blockAssign (.partSel "addr_a" 13 0) (.concat [.partSel (.var "ADA") 13 4, .lit (Bit4.natToBits 4 0)]),
      .blockAssign (.partSel "mem_a" 15 0) (.concat (mkMemReadConcat "ram_MEM" "addr_a" 0 16))
    ]),
    (9, .seq [
      .blockAssign (.partSel "addr_a" 13 0) (.concat [.partSel (.var "ADA") 13 5, .lit (Bit4.natToBits 5 0)]),
      .blockAssign (.partSel "mem_a" 31 0) (.concat (mkMemReadConcat "ram_MEM" "addr_a" 0 32))
    ]) ]

/-- Expected `SDPB` port-B address + word read branches for fitted `bit_width_a1 ∈ {14, 10, 9}`
    (including COMPLETE `mem_b[31:0] = {ram_MEM[addr_b+31], ..., ram_MEM[addr_b]}`!). -/
def expectedSdpbAddrBBranches : List (Nat × VStmt) :=
  [ (14, .seq [
      .blockAssign (.partSel "addr_b" 13 0) (.partSel (.var "ADB") 13 0),
      .blockAssign (.bitSel "mem_b" (.lit (Bit4.natToBits 32 0))) (.bitSel (.var "ram_MEM") (.var "addr_b"))
    ]),
    (10, .seq [
      .blockAssign (.partSel "addr_b" 13 0) (.concat [.partSel (.var "ADB") 13 4, .lit (Bit4.natToBits 4 0)]),
      .blockAssign (.partSel "mem_b" 15 0) (.concat (mkMemReadConcat "ram_MEM" "addr_b" 0 16))
    ]),
    (9, .seq [
      .blockAssign (.partSel "addr_b" 13 0) (.concat [.partSel (.var "ADB") 13 5, .lit (Bit4.natToBits 5 0)]),
      .blockAssign (.partSel "mem_b" 31 0) (.concat (mkMemReadConcat "ram_MEM" "addr_b" 0 32))
    ]) ]

/-- Expected `SDPB` byte-lane write statement for lane `bi` (`0..3`). -/
def expectedSdpbByteWrite (bi : Nat) : VStmt :=
  .ifElse (.binOp .logEq (.bitSel (.var "ADA") (.lit (Bit4.natToBits 32 bi))) (.lit #[.one]))
    (.nonblockAssign (.concat (mkMemWriteConcat "ram_MEM" "addr_a" (bi * 8) 8))
                     (.partSel (.var "DI") (bi * 8 + 7) (bi * 8)))
    .noop

/-- Expected `SDPB` write branches for fitted `bit_width_d0 ∈ {1, 16, 32}` (ALL byte lanes!). -/
def expectedSdpbWriteBranches : List (Nat × VStmt) :=
  [ (1, .nonblockAssign (.bitSel "ram_MEM" (.var "addr_a")) (.bitSel (.var "DI") (.lit (Bit4.natToBits 32 0)))),
    (16, .seq [expectedSdpbByteWrite 0, expectedSdpbByteWrite 1]),
    (32, .seq [expectedSdpbByteWrite 0, expectedSdpbByteWrite 1, expectedSdpbByteWrite 2, expectedSdpbByteWrite 3]) ]

/-- Expected `SDPB` clocked port-B sync block (`always @(posedge CLKB or negedge grstn)`). -/
def expectedSdpbSyncClkB : VStmt :=
  .seq [
    .ifElse (.unOp .logNot (.var "grstn"))
      (.seq [
        .nonblockAssign (.var "pl_reg_sync") (.lit (Bit4.natToBits 32 0)),
        .nonblockAssign (.var "bp_reg_sync") (.lit (Bit4.natToBits 32 0))
      ])
      (.ifElse (.var "RESET")
        (.seq [
          .nonblockAssign (.var "pl_reg_sync") (.lit (Bit4.natToBits 32 0)),
          .nonblockAssign (.var "bp_reg_sync") (.lit (Bit4.natToBits 32 0))
        ])
        (.seq [
          .ifElse (.var "OCE") (.seq [.nonblockAssign (.var "pl_reg_sync") (.var "bp_reg")]) .noop,
          .ifElse (.var "pceb")
            (.seq [.nonblockAssign
              (.dynPartSel "bp_reg_sync" (.binOp .sub (.var "BIT_WIDTH_1") (.lit (Bit4.natToBits 32 1))) (.lit (Bit4.natToBits 32 0)))
              (.dynPartSel (.var "mem_b") (.binOp .sub (.var "BIT_WIDTH_1") (.lit (Bit4.natToBits 32 1))) (.lit (Bit4.natToBits 32 0)))])
            .noop
        ]))
  ]

def checkSdpbMod (m : VModParsed) : Except String Unit := do
  checkCond (m.ports == ["DO", "DI", "BLKSELA", "BLKSELB", "ADA", "ADB", "CLKA", "CLKB", "CEA", "CEB", "OCE", "RESET"] &&
    allParamsUnranged m &&
    checkDecls m [
      (.input, "CLKA", .scalar), (.input, "CEA", .scalar), (.input, "CLKB", .scalar), (.input, "CEB", .scalar),
      (.input, "OCE", .scalar), (.input, "RESET", .scalar),
      (.input, "ADA", .const 13 0), (.input, "ADB", .const 13 0),
      (.input, "DI", .const 31 0),
      (.input, "BLKSELA", .const 2 0), (.input, "BLKSELB", .const 2 0),
      (.output, "DO", .const 31 0),
      (.reg, "bp_reg", .const 31 0), (.reg, "bp_reg_async", .const 31 0), (.reg, "bp_reg_sync", .const 31 0),
      (.reg, "pl_reg", .const 31 0), (.reg, "pl_reg_async", .const 31 0), (.reg, "pl_reg_sync", .const 31 0),
      (.reg, "mem_a", .paramSub1 "BIT_WIDTH_0"), (.reg, "mem_b", .paramSub1 "BIT_WIDTH_1"),
      (.reg, "addr_a", .const 13 0), (.reg, "addr_b", .const 13 0),
      (.reg, "ram_MEM", .const 16383 0),
      (.reg, "mc", .scalar), (.reg, "bs_ena", .scalar), (.reg, "bs_enb", .scalar),
      (.wire, "pcea", .scalar), (.wire, "pceb", .scalar), (.wire, "grstn", .scalar),
      (.integer, "bit_width_d0", .scalar), (.integer, "bit_width_d1", .scalar),
      (.integer, "bit_width_a0", .scalar), (.integer, "bit_width_a1", .scalar)
    ] &&
    hasParam m "READ_MODE" && hasParam m "BIT_WIDTH_0" && hasParam m "BIT_WIDTH_1" &&
    hasParam m "BLK_SEL_0" && hasParam m "BLK_SEL_1" && hasParam m "RESET_MODE" &&
    checkInitRamParams m 256 &&
    m.insts.isEmpty && m.wireInits == [("grstn", .var "GSR.GSRO")]) "SDPB header/decls/wireInits failed"
  checkCond (m.regInits == [
    ("ram_MEM", expectedInitRamConcat),
    ("bit_width_d0", .var "BIT_WIDTH_0"),
    ("bit_width_d1", .var "BIT_WIDTH_1")
  ]) "SDPB regInits failed"
  checkCond (m.assigns == [
    (.var "DO", .ite (.binOp .logEq (.var "READ_MODE") (.lit #[.zero])) (.var "bp_reg") (.var "pl_reg")),
    (.var "pcea", .binOp .logAnd (.binOp .logAnd (.var "CEA") (.var "bs_ena")) (.var "grstn")),
    (.var "pceb", .binOp .logAnd (.var "CEB") (.var "bs_enb"))
  ]) "SDPB continuous assigns failed"
  match m.inits, m.always with
  | [init0, .seq [case0, case1]], [(sBs, bsBody), (sComb, combBody), (sA, clkABody), (sRst, rstMuxBody), (sAsyncB, asyncB), (sB, syncB)] =>
    checkCond (init0 == expectedSdpbInit0) "SDPB initial zero/mc AST check failed"
    checkCond (checkCaseMap "bit_width_d0" "bit_width_a0" [(1, 14), (16, 10), (32, 9)] case0 &&
               checkCaseMap "bit_width_d1" "bit_width_a1" [(1, 14), (16, 10), (32, 9)] case1)
      "SDPB width case check failed"
    checkCond (sBs == ["BLKSELA", ",", "BLKSELB"] && bsBody == expectedBlkSelBody)
      "SDPB BLKSEL check failed"
    match combBody with
    | .seq [chainA, chainB] =>
      checkCond (sComb == expectedSdpbCombSens &&
        checkWidthIfChain "bit_width_a0" expectedSdpbAddrABranches chainA)
        "SDPB port-A address/read chain or sensitivity (must include mc) failed"
      checkCond (checkWidthIfChain "bit_width_a1" expectedSdpbAddrBBranches chainB)
        "SDPB port-B address/read chain (1/16/32-bit incl. mem_b[31:0]) failed"
    | _ => throw "SDPB comb body shape failed"
    checkCond (sA == ["posedge", "CLKA"]) "SDPB CLKA sensitivity failed"
    match clkABody with
    | .seq [.ifElse (.var "pcea") (.seq [wrChain, .nonblockAssign (.var "mc") (.unOp .bitNot (.var "mc"))]) .noop] =>
      checkCond (checkWidthIfChain "bit_width_d0" expectedSdpbWriteBranches wrChain)
        "SDPB port-A write chain (1/16/32-bit incl. all byte lanes) failed"
    | _ => throw "SDPB CLKA write body shape failed"
    match rstMuxBody with
    | .seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) _ elseBr] =>
      checkCond (sRst == expectedBramRstSens && elseBr == expectedSyncResetMuxElse) "SDPB SYNC reset mux/sens failed"
    | _ => throw "SDPB reset mux shape failed"
    checkCond (sAsyncB == ["posedge", "CLKB", "or", "posedge", "RESET", "or", "negedge", "grstn"] &&
      stmtDisjointFrom ["DO", "bp_reg", "bp_reg_sync", "ram_MEM", "addr_a", "addr_b", "mem_b", "pcea", "pceb"] asyncB)
      "SDPB async CLKB block touches active state"
    checkCond (sB == ["posedge", "CLKB", "or", "negedge", "grstn"] && syncB == expectedSdpbSyncClkB)
      "SDPB clocked sync CLKB block AST check failed"
  | _, _ => throw "SDPB inits/always block count failed"

/-- Expected `SDPX9B` 9-bit address & read/write ASTs. -/
def expectedSdpx9bAddrABranches : List (Nat × VStmt) :=
  [ (11, .seq [
      .blockAssign (.partSel "addr_a" 14 0) (.binOp .mul (.partSel (.var "ADA") 13 3) (.var "bit_width_d0")),
      .blockAssign (.partSel "mem_a" 8 0) (.concat (mkMemReadConcat "ram_MEM" "addr_a" 0 9))
    ]) ]

def expectedSdpx9bAddrBBranches : List (Nat × VStmt) :=
  [ (11, .seq [
      .blockAssign (.partSel "addr_b" 14 0) (.binOp .mul (.partSel (.var "ADB") 13 3) (.var "bit_width_d1")),
      .blockAssign (.partSel "mem_b" 8 0) (.concat (mkMemReadConcat "ram_MEM" "addr_b" 0 9))
    ]) ]

def expectedSdpx9bWriteBranches : List (Nat × VStmt) :=
  [ (9, .seq [
      .nonblockAssign (.concat (mkMemWriteConcat "ram_MEM" "addr_a" 0 9))
                      (.partSel (.var "DI") 8 0)
    ]) ]

/-- Expected `SDPX9B` clocked port-B sync block (`bp_reg_sync` before `pl_reg_sync` in `prim_sim.v`). -/
def expectedSdpx9bSyncClkB : VStmt :=
  .seq [
    .ifElse (.unOp .logNot (.var "grstn"))
      (.seq [
        .nonblockAssign (.var "bp_reg_sync") (.lit (Bit4.natToBits 32 0)),
        .nonblockAssign (.var "pl_reg_sync") (.lit (Bit4.natToBits 32 0))
      ])
      (.ifElse (.var "RESET")
        (.seq [
          .nonblockAssign (.var "bp_reg_sync") (.lit (Bit4.natToBits 32 0)),
          .nonblockAssign (.var "pl_reg_sync") (.lit (Bit4.natToBits 32 0))
        ])
        (.seq [
          .ifElse (.var "OCE") (.seq [.nonblockAssign (.var "pl_reg_sync") (.var "bp_reg")]) .noop,
          .ifElse (.var "pceb")
            (.seq [.nonblockAssign
              (.dynPartSel "bp_reg_sync" (.binOp .sub (.var "BIT_WIDTH_1") (.lit (Bit4.natToBits 32 1))) (.lit (Bit4.natToBits 32 0)))
              (.dynPartSel (.var "mem_b") (.binOp .sub (.var "BIT_WIDTH_1") (.lit (Bit4.natToBits 32 1))) (.lit (Bit4.natToBits 32 0)))])
            .noop
        ]))
  ]

def checkSdpx9bMod (m : VModParsed) : Except String Unit := do
  checkCond (m.ports == ["DO", "DI", "BLKSELA", "BLKSELB", "ADA", "ADB", "CLKA", "CLKB", "CEA", "CEB", "OCE", "RESET"] &&
    allParamsUnranged m &&
    checkDecls m [
      (.input, "CLKA", .scalar), (.input, "CEA", .scalar), (.input, "CLKB", .scalar), (.input, "CEB", .scalar),
      (.input, "OCE", .scalar), (.input, "RESET", .scalar),
      (.input, "ADA", .const 13 0), (.input, "ADB", .const 13 0),
      (.input, "BLKSELA", .const 2 0), (.input, "BLKSELB", .const 2 0),
      (.input, "DI", .const 35 0), (.output, "DO", .const 35 0),
      (.reg, "bp_reg", .const 35 0), (.reg, "bp_reg_async", .const 35 0), (.reg, "bp_reg_sync", .const 35 0),
      (.reg, "pl_reg", .const 35 0), (.reg, "pl_reg_async", .const 35 0), (.reg, "pl_reg_sync", .const 35 0),
      (.reg, "mem_a", .paramSub1 "BIT_WIDTH_0"), (.reg, "mem_b", .paramSub1 "BIT_WIDTH_1"),
      (.reg, "addr_a", .const 14 0), (.reg, "addr_b", .const 14 0),
      (.reg, "ram_MEM", .const 18431 0),
      (.reg, "mc", .scalar), (.reg, "bs_ena", .scalar), (.reg, "bs_enb", .scalar),
      (.wire, "pcea", .scalar), (.wire, "pceb", .scalar), (.wire, "grstn", .scalar),
      (.integer, "bit_width_d0", .scalar), (.integer, "bit_width_d1", .scalar),
      (.integer, "bit_width_a0", .scalar), (.integer, "bit_width_a1", .scalar)
    ] &&
    hasParam m "READ_MODE" && hasParam m "BIT_WIDTH_0" && hasParam m "BIT_WIDTH_1" &&
    hasParam m "BLK_SEL_0" && hasParam m "BLK_SEL_1" && hasParam m "RESET_MODE" &&
    checkInitRamParams m 288 &&
    m.insts.isEmpty && m.wireInits == [("grstn", .var "GSR.GSRO")]) "SDPX9B header/decls/wireInits failed"
  checkCond (m.regInits == [
    ("ram_MEM", expectedInitRamConcat),
    ("bit_width_d0", .var "BIT_WIDTH_0"),
    ("bit_width_d1", .var "BIT_WIDTH_1")
  ]) "SDPX9B regInits failed"
  checkCond (m.assigns == [
    (.var "DO", .ite (.binOp .logEq (.var "READ_MODE") (.lit #[.zero])) (.var "bp_reg") (.var "pl_reg")),
    (.var "pcea", .binOp .logAnd (.binOp .logAnd (.var "CEA") (.var "bs_ena")) (.var "grstn")),
    (.var "pceb", .binOp .logAnd (.var "CEB") (.var "bs_enb"))
  ]) "SDPX9B continuous assigns failed"
  match m.inits, m.always with
  | [init0, .seq [case0, case1]], [(sBs, bsBody), (sComb, combBody), (sA, clkABody), (sRst, rstMuxBody), (sAsyncB, asyncB), (sB, syncB)] =>
    checkCond (init0 == expectedSdpbInit0) "SDPX9B initial zero/mc AST check failed"
    checkCond (checkCaseMap "bit_width_d0" "bit_width_a0" [(9, 11)] case0 &&
               checkCaseMap "bit_width_d1" "bit_width_a1" [(9, 11)] case1)
      "SDPX9B width case check failed"
    checkCond (sBs == ["BLKSELA", ",", "BLKSELB"] && bsBody == expectedBlkSelBody)
      "SDPX9B BLKSEL check failed"
    match combBody with
    | .seq [chainA, chainB] =>
      checkCond (sComb == expectedSdpbCombSens &&
        checkWidthIfChain "bit_width_a0" expectedSdpx9bAddrABranches chainA)
        "SDPX9B port-A address/read chain or sensitivity (must include mc) failed"
      checkCond (checkWidthIfChain "bit_width_a1" expectedSdpx9bAddrBBranches chainB)
        "SDPX9B port-B address/read chain (9-bit) failed"
    | _ => throw "SDPX9B comb body shape failed"
    checkCond (sA == ["posedge", "CLKA"]) "SDPX9B CLKA sensitivity failed"
    match clkABody with
    | .seq [.ifElse (.var "pcea") (.seq [wrChain, .nonblockAssign (.var "mc") (.unOp .bitNot (.var "mc"))]) .noop] =>
      checkCond (checkWidthIfChain "bit_width_d0" expectedSdpx9bWriteBranches wrChain)
        "SDPX9B port-A write chain (9-bit) failed"
    | _ => throw "SDPX9B CLKA write body shape failed"
    match rstMuxBody with
    | .seq [.ifElse (.binOp .logEq (.var "RESET_MODE") (.strLit "ASYNC")) _ elseBr] =>
      checkCond (sRst == expectedBramRstSens && elseBr == expectedSyncResetMuxElse) "SDPX9B SYNC reset mux/sens failed"
    | _ => throw "SDPX9B reset mux shape failed"
    checkCond (sAsyncB == ["posedge", "CLKB", "or", "posedge", "RESET", "or", "negedge", "grstn"] &&
      stmtDisjointFrom ["DO", "bp_reg", "bp_reg_sync", "ram_MEM", "addr_a", "addr_b", "mem_b", "pcea", "pceb"] asyncB)
      "SDPX9B async CLKB block touches active state"
    checkCond (sB == ["posedge", "CLKB", "or", "negedge", "grstn"] && syncB == expectedSdpx9bSyncClkB)
      "SDPX9B clocked sync CLKB block AST check failed"
  | _, _ => throw "SDPX9B inits/always block count failed"

/-! ### Complete AST Checkers for `MULT12X12`, `MULT27X36`, `MULTALU27X18` -/

/-- Check that a DSP bypass mux `always` has `if (param == "BYPASS") out =/<= bypassSrc else out =/<= regSrc`. -/
def isDspBypassMux (param outVar bypassSrc regSrc : String) (isNb : Bool) (body : VStmt) : Bool :=
  let mkA (rhs : String) := if isNb then VStmt.nonblockAssign (.var outVar) (.var rhs)
                            else VStmt.blockAssign (.var outVar) (.var rhs)
  body == .seq [.ifElse (.binOp .logEq (.var param) (.strLit "BYPASS"))
                        (.seq [mkA bypassSrc]) (.seq [mkA regSrc])]

/-- Check that a DSP CLK/CE/RESET mux `always` assigns `target = bus[0]` when `param == val0`. -/
def isDspPinMux0 (param val0 val1 target bus : String) (body : VStmt) : Bool :=
  body == .seq [.ifElse (.binOp .logEq (.var param) (.strLit val0))
    (.blockAssign (.var target) (.bitSel (.var bus) (.lit (Bit4.natToBits 32 0))))
    (.ifElse (.binOp .logEq (.var param) (.strLit val1))
      (.blockAssign (.var target) (.bitSel (.var bus) (.lit (Bit4.natToBits 32 1))))
      .noop)]

/-- Check that a DSP sync input register `always @(posedge clk or negedge grstn)` has exact reset/CE NBA. -/
def isDspSyncReg (rstVar ceVar regVar srcVar : String) (body : VStmt) : Bool :=
  body == .seq [
    .ifElse (.unOp .logNot (.var "grstn"))
      (.seq [.nonblockAssign (.var regVar) (.lit (Bit4.natToBits 32 0))])
      (.ifElse (.binOp .logEq (.var rstVar) (.lit #[.one]))
        (.seq [.nonblockAssign (.var regVar) (.lit (Bit4.natToBits 32 0))])
        (.ifElse (.binOp .logEq (.var ceVar) (.lit #[.one]))
          (.seq [.nonblockAssign (.var regVar) (.var srcVar)])
          .noop))
  ]

/-- Check that EVERY `always` block not in `checkedIndices` writes ONLY to variables
    disjoint from `activeVars` (guarantees no hidden block interferes with the active datapath). -/
def otherAlwaysDisjoint (m : VModParsed) (checkedSens : List (List String))
    (skipHead : Bool) (activeVars : List String) : Bool :=
  let blks := if skipHead then m.always.drop 1 else m.always
  blks.all fun (sens, body) =>
    checkedSens.contains sens || stmtDisjointFrom activeVars body

/-- Expected sign-extension expression `{{nRepl{src[msb]}}, src[msb:0]}`. -/
def mkSignExtExpr (nRepl : Nat) (src : String) (msb : Nat) : VExpr :=
  .concat [.repl nRepl (.bitSel (.var src) (.lit (Bit4.natToBits 32 msb))),
           .partSel (.var src) msb 0]

def checkMult12Mod (m : VModParsed) : Except String Unit := do
  checkCond (m.ports == ["DOUT", "A", "B", "CLK", "CE", "RESET"] && allParamsUnranged m &&
    checkDecls m [
      (.output, "DOUT", .const 23 0),
      (.input, "A", .const 11 0), (.input, "B", .const 11 0),
      (.input, "CLK", .const 1 0), (.input, "CE", .const 1 0), (.input, "RESET", .const 1 0),
      (.reg, "ina", .const 11 0), (.reg, "inb", .const 11 0),
      (.wire, "a0", .const 23 0), (.wire, "b0", .const 23 0), (.wire, "mult_out0", .const 23 0),
      (.reg, "out0", .const 23 0), (.reg, "d_out", .const 23 0),
      (.wire, "grstn", .scalar)
    ] &&
    m.regInits.isEmpty && m.insts.isEmpty && m.inits.isEmpty && m.wireInits == [("grstn", .var "GSR.GSRO")])
    "MULT12X12 header/decls/inits failed"
  checkCond (m.assigns == [
    (.partSel "a0" 23 0, mkSignExtExpr 12 "ina" 11),
    (.partSel "b0" 23 0, mkSignExtExpr 12 "inb" 11),
    (.var "mult_out0", .binOp .mul (.var "a0") (.var "b0")),
    (.var "DOUT", .partSel (.var "d_out") 23 0)
  ]) "MULT12X12 continuous assigns failed"
  let checkBypass (sens : List String) (p o b r : String) :=
    countAlwaysBySens m sens == 1 &&
    match findAlwaysBySens? m sens with
    | some body => isDspBypassMux p o b r false body
    | none => false
  checkCond (checkBypass ["A", "or", "ina_reg"] "AREG_CLK" "ina" "A" "ina_reg") "MULT12X12 A bypass failed"
  checkCond (checkBypass ["B", "or", "inb_reg"] "BREG_CLK" "inb" "B" "inb_reg") "MULT12X12 B bypass failed"
  checkCond (checkBypass ["mult_out0", "or", "out0_reg"] "PREG_CLK" "out0" "mult_out0" "out0_reg") "MULT12X12 P bypass failed"
  checkCond (checkBypass ["out0", "or", "out_reg"] "OREG_CLK" "d_out" "out0" "out_reg") "MULT12X12 O bypass failed"
  let checked := [["A", "or", "ina_reg"], ["B", "or", "inb_reg"],
                  ["mult_out0", "or", "out0_reg"], ["out0", "or", "out_reg"]]
  let active := ["ina", "inb", "a0", "b0", "mult_out0", "out0", "d_out", "DOUT"]
  checkCond (otherAlwaysDisjoint m checked false active) "MULT12X12 extra always interferes with active datapath"

/-- Helper: check that `rstMuxBody` (the module's first `always` block) has
    `if (MULT_RESET_MODE == "ASYNC") _ else if (MULT_RESET_MODE == "SYNC") syncStmts`
    where `syncStmts` maps `ina_reg <= ina_reg_sync` and `inb_reg <= inb_reg_sync`
    without touching `ina_reg_sync` or `inb_reg_sync`. -/
def checkDspSyncResetMux (body : VStmt) (protectedVars : List String) : Bool :=
  match body with
  | .seq [.ifElse (.binOp .logEq (.var "MULT_RESET_MODE") (.strLit "ASYNC")) _
                  (.ifElse (.binOp .logEq (.var "MULT_RESET_MODE") (.strLit "SYNC")) (.seq syncStmts) .noop)] =>
    syncStmts.contains (.nonblockAssign (.var "ina_reg") (.var "ina_reg_sync")) &&
    syncStmts.contains (.nonblockAssign (.var "inb_reg") (.var "inb_reg_sync")) &&
    syncStmts.all (fun s => match s with
      | .nonblockAssign (.var dst) (.var src) =>
        (dst != "ina_reg" || src == "ina_reg_sync") &&
        (dst != "inb_reg" || src == "inb_reg_sync") &&
        !(protectedVars.contains dst)
      | _ => false)
  | _ => false

def mult27ProtectedVars : List String :=
  ["MULT_RESET_MODE", "AREG_CLK", "BREG_CLK", "DREG_CLK", "PSEL_IREG_CLK", "PADDSUB_IREG_CLK",
   "PREG_CLK", "OREG_CLK", "DYN_P_SEL", "P_SEL", "ina_reg_sync", "inb_reg_sync",
   "ina", "inb", "psel_0", "a_in", "a0", "b0", "mult_out0", "out0", "d_out", "DOUT"]

def multAluProtectedVars : List String :=
  ["MULT_RESET_MODE", "MULT12X12_EN", "AREG_CLK", "BREG_CLK", "DREG_CLK",
   "C_IREG_CLK", "C_PREG_CLK", "PSEL_IREG_CLK", "PADDSUB_IREG_CLK",
   "ADDSUB0_IREG_CLK", "ADDSUB1_IREG_CLK", "ADDSUB0_PREG_CLK", "ADDSUB1_PREG_CLK",
   "CSEL_IREG_CLK", "CSEL_PREG_CLK", "CASISEL_IREG_CLK", "CASISEL_PREG_CLK",
   "ACCSEL_IREG_CLK", "ACCSEL_PREG_CLK", "PREG_CLK", "OREG_CLK",
   "DYN_P_SEL", "P_SEL", "DYN_A_SEL", "A_SEL", "DYN_ADD_SUB_0", "ADD_SUB_0",
   "DYN_ADD_SUB_1", "ADD_SUB_1", "DYN_C_SEL", "C_SEL", "DYN_CASI_SEL", "CASI_SEL",
   "DYN_ACC_SEL", "ACC_SEL", "PRE_LOAD", "ina_reg_sync", "inb_reg_sync",
   "ina", "inb", "psel_0", "a_in", "a0", "b0", "mult_out", "out0", "m_out0",
   "accsel_int", "accsel_0", "accsel_int0", "accsel_1", "accsel_int1",
   "casisel_0", "casisel_1", "csel_0", "csel_1", "addsub0_0", "addsub0_1",
   "addsub1_0", "addsub1_1", "acc_load", "d_casi", "c_sig", "alu_out", "d_out", "DOUT"]

def checkMult27Mod (m : VModParsed) : Except String Unit := do
  -- `m.inits.isEmpty` enforces NO `initial` block on `ina_reg_sync`/`inb_reg_sync` (cold X!)
  checkCond (m.ports == ["DOUT", "A", "B", "D", "PSEL", "PADDSUB", "CLK", "CE", "RESET"] && allParamsUnranged m &&
    checkDecls m [
      (.output, "DOUT", .const 62 0),
      (.input, "A", .const 26 0), (.input, "B", .const 35 0), (.input, "D", .const 25 0),
      (.input, "CLK", .const 1 0), (.input, "CE", .const 1 0), (.input, "RESET", .const 1 0),
      (.input, "PSEL", .scalar), (.input, "PADDSUB", .scalar),
      (.reg, "A_CLK", .scalar), (.reg, "A_CE", .scalar), (.reg, "A_RESET", .scalar),
      (.reg, "B_CLK", .scalar), (.reg, "B_CE", .scalar), (.reg, "B_RESET", .scalar),
      (.reg, "ina_reg_sync", .const 26 0), (.reg, "ina_reg", .const 26 0), (.reg, "ina", .const 26 0), (.reg, "a_in", .const 26 0),
      (.reg, "inb_reg_sync", .const 35 0), (.reg, "inb_reg", .const 35 0), (.reg, "inb", .const 35 0),
      (.wire, "a0", .const 62 0), (.wire, "b0", .const 62 0), (.wire, "mult_out0", .const 62 0),
      (.reg, "out0", .const 62 0), (.reg, "d_out", .const 62 0),
      (.wire, "preadd_en", .scalar), (.reg, "psel_0", .scalar),
      (.wire, "grstn", .scalar)
    ] &&
    m.regInits.isEmpty && m.insts.isEmpty && m.inits.isEmpty && m.wireInits == [("grstn", .var "GSR.GSRO")])
    "MULT27X36 header/decls/no-init failed"
  checkCond (findAssign? m (.var "preadd_en") ==
    some (.ite (.binOp .logEq (.var "DYN_P_SEL") (.strLit "TRUE")) (.var "PSEL")
      (.ite (.binOp .logEq (.var "P_SEL") (.lit #[.one])) (.lit #[.one]) (.lit #[.zero]))))
    "MULT27X36 preadd_en assign failed"
  checkCond (findAssign? m (.partSel "a0" 62 0) == some (mkSignExtExpr 36 "a_in" 26))
    "MULT27X36 a0 sign-ext failed"
  checkCond (findAssign? m (.partSel "b0" 62 0) == some (mkSignExtExpr 27 "inb" 35))
    "MULT27X36 b0 sign-ext failed"
  checkCond (findAssign? m (.var "mult_out0") == some (.binOp .mul (.var "a0") (.var "b0")))
    "MULT27X36 mult_out0 failed"
  checkCond (findAssign? m (.var "DOUT") == some (.partSel (.var "d_out") 62 0))
    "MULT27X36 DOUT assign failed"
  -- Check NO other or duplicate assign writes active signals
  let active := ["ina_reg_sync", "inb_reg_sync", "ina_reg", "inb_reg", "ina", "inb",
                 "preadd_en", "psel_0", "a_in", "a0", "b0", "mult_out0", "out0", "d_out", "DOUT",
                 "A_CLK", "A_CE", "A_RESET", "B_CLK", "B_CE", "B_RESET"]
  checkCond (countAssignByLhs m (.var "preadd_en") == 1 && countAssignByLhs m (.partSel "a0" 62 0) == 1 &&
    countAssignByLhs m (.partSel "b0" 62 0) == 1 && countAssignByLhs m (.var "mult_out0") == 1 &&
    countAssignByLhs m (.var "DOUT") == 1 &&
    m.assigns.all fun (lhs, _) =>
      lhs == .var "preadd_en" || lhs == .partSel "a0" 62 0 || lhs == .partSel "b0" 62 0 ||
      lhs == .var "mult_out0" || lhs == .var "DOUT" ||
      (vLhsVars lhs).all (fun v => !(active.contains v)))
    "MULT27X36 unexpected or duplicate continuous assign to active signal"
  match m.always with
  | (sRst, rstMuxBody) :: _ =>
    checkCond (sRst.contains "ina_reg_sync" && sRst.contains "inb_reg_sync" &&
      checkDspSyncResetMux rstMuxBody mult27ProtectedVars) "MULT27X36 SYNC reset mux/sens failed"
  | [] => throw "MULT27X36 missing reset mux always"
  -- Check CLK/CE/RESET muxes for AREG and BREG
  let hasMux (sens : List String) (p v0 v1 t b : String) :=
    m.always.any fun (s, body) => s == sens && isDspPinMux0 p v0 v1 t b body
  checkCond (hasMux ["CLK"] "AREG_CLK" "CLK0" "CLK1" "A_CLK" "CLK") "MULT27X36 A_CLK mux failed"
  checkCond (hasMux ["CE"] "AREG_CE" "CE0" "CE1" "A_CE" "CE") "MULT27X36 A_CE mux failed"
  checkCond (hasMux ["RESET"] "AREG_RESET" "RESET0" "RESET1" "A_RESET" "RESET") "MULT27X36 A_RESET mux failed"
  checkCond (hasMux ["CLK"] "BREG_CLK" "CLK0" "CLK1" "B_CLK" "CLK") "MULT27X36 B_CLK mux failed"
  checkCond (hasMux ["CE"] "BREG_CE" "CE0" "CE1" "B_CE" "CE") "MULT27X36 B_CE mux failed"
  checkCond (hasMux ["RESET"] "BREG_RESET" "RESET0" "RESET1" "B_RESET" "RESET") "MULT27X36 B_RESET mux failed"
  -- Check clocked sync input regs A and B (unique!)
  checkCond (countAlwaysBySens m ["posedge", "A_CLK", "or", "negedge", "grstn"] == 1 &&
    match findAlwaysBySens? m ["posedge", "A_CLK", "or", "negedge", "grstn"] with
    | some b => isDspSyncReg "A_RESET" "A_CE" "ina_reg_sync" "A" b | none => false)
    "MULT27X36 ina_reg_sync failed"
  checkCond (countAlwaysBySens m ["posedge", "B_CLK", "or", "negedge", "grstn"] == 1 &&
    match findAlwaysBySens? m ["posedge", "B_CLK", "or", "negedge", "grstn"] with
    | some b => isDspSyncReg "B_RESET" "B_CE" "inb_reg_sync" "B" b | none => false)
    "MULT27X36 inb_reg_sync failed"
  -- Check datapath muxes (each unique!)
  let checkMux (sens : List String) (p o b r : String) (isNb : Bool) :=
    countAlwaysBySens m sens == 1 &&
    match findAlwaysBySens? m sens with
    | some body => isDspBypassMux p o b r isNb body | none => false
  checkCond (checkMux ["A", "or", "ina_reg"] "AREG_CLK" "ina" "A" "ina_reg" false) "MULT27X36 ina mux failed"
  checkCond (checkMux ["B", "or", "inb_reg"] "BREG_CLK" "inb" "B" "inb_reg" false) "MULT27X36 inb mux failed"
  checkCond (checkMux ["preadd_en", "or", "psel_reg"] "PSEL_IREG_CLK" "psel_0" "preadd_en" "psel_reg" true) "MULT27X36 psel_0 mux failed"
  checkCond (checkMux ["mult_out0", "or", "out0_reg"] "PREG_CLK" "out0" "mult_out0" "out0_reg" false) "MULT27X36 P bypass failed"
  checkCond (checkMux ["out0", "or", "out_reg"] "OREG_CLK" "d_out" "out0" "out_reg" false) "MULT27X36 O bypass failed"
  -- Check preadder bypass branch (`psel_0 == 1'b1 ? ... : a_in = ina`, unique!)
  let pselSens := ["ina_ext", "or", "ind_ext", "or", "ina", "or", "psel_0", "or", "paddsub_0"]
  checkCond (countAlwaysBySens m pselSens == 1 &&
    match findAlwaysBySens? m pselSens with
    | some (.seq [.ifElse c _ eb]) =>
      c == .binOp .logEq (.var "psel_0") (.lit #[.one]) &&
      eb == .seq [.blockAssign (.var "a_in") (.var "ina")]
    | _ => false) "MULT27X36 a_in preadder bypass failed"
  -- Check EVERY remaining always block (besides CLK/CE/RESET pin muxes & checked blocks) is disjoint!
  let checkedSens := [
    ["CLK"], ["CE"], ["RESET"],
    ["posedge", "A_CLK", "or", "negedge", "grstn"],
    ["posedge", "B_CLK", "or", "negedge", "grstn"],
    ["A", "or", "ina_reg"], ["B", "or", "inb_reg"],
    ["preadd_en", "or", "psel_reg"], pselSens,
    ["mult_out0", "or", "out0_reg"], ["out0", "or", "out_reg"]
  ]
  checkCond (otherAlwaysDisjoint m checkedSens true active &&
    m.always.all fun (s, body) =>
      if s == ["CLK"] then
        isDspPinMux0 "AREG_CLK" "CLK0" "CLK1" "A_CLK" "CLK" body ||
        isDspPinMux0 "BREG_CLK" "CLK0" "CLK1" "B_CLK" "CLK" body ||
        stmtDisjointFrom ["A_CLK", "B_CLK", "ina_reg_sync", "inb_reg_sync"] body
      else true) "MULT27X36 extra always interferes with active datapath"
  -- Also ensure NO other CE/RESET mux block writes active reg-update variables
  let pinTargets := ["A_CE", "A_RESET", "B_CE", "B_RESET",
                     "AREG_CE", "AREG_RESET", "BREG_CE", "BREG_RESET",
                     "CE", "RESET", "grstn", "A", "B", "ina_reg_sync", "inb_reg_sync"]
  checkCond (m.always.all fun (s, body) =>
    if s == ["CE"] || s == ["RESET"] then
      isDspPinMux0 "AREG_CE" "CE0" "CE1" "A_CE" "CE" body ||
      isDspPinMux0 "AREG_RESET" "RESET0" "RESET1" "A_RESET" "RESET" body ||
      isDspPinMux0 "BREG_CE" "CE0" "CE1" "B_CE" "CE" body ||
      isDspPinMux0 "BREG_RESET" "RESET0" "RESET1" "B_RESET" "RESET" body ||
      stmtDisjointFrom pinTargets body
    else true) "MULT27X36 conflicting CE/RESET mux"

def checkMultAluMod (m : VModParsed) : Except String Unit := do
  checkCond (m.ports == ["DOUT", "CASO", "SOA", "A", "B", "C", "D", "SIA", "CASI", "PSEL", "ASEL", "CSEL", "CASISEL", "PADDSUB", "ACCSEL", "ADDSUB", "CLK", "CE", "RESET"] && allParamsUnranged m &&
    checkDecls m [
      (.output, "DOUT", .const 47 0),
      (.input, "A", .const 26 0), (.input, "SIA", .const 26 0), (.input, "B", .const 17 0),
      (.input, "C", .const 47 0), (.input, "D", .const 25 0), (.input, "CASI", .const 47 0),
      (.input, "CLK", .const 1 0), (.input, "CE", .const 1 0), (.input, "RESET", .const 1 0),
      (.input, "PSEL", .scalar), (.input, "ASEL", .scalar), (.input, "CSEL", .scalar),
      (.input, "CASISEL", .scalar), (.input, "PADDSUB", .scalar), (.input, "ACCSEL", .scalar),
      (.input, "ADDSUB", .const 1 0),
      (.reg, "A_CLK", .scalar), (.reg, "A_CE", .scalar), (.reg, "A_RESET", .scalar),
      (.reg, "B_CLK", .scalar), (.reg, "B_CE", .scalar), (.reg, "B_RESET", .scalar),
      (.reg, "a_src", .const 26 0), (.reg, "ina_reg_sync", .const 26 0), (.reg, "ina_reg", .const 26 0),
      (.reg, "ina", .const 26 0), (.reg, "a_in", .const 26 0),
      (.reg, "inb_reg_sync", .const 17 0), (.reg, "inb_reg", .const 17 0), (.reg, "inb", .const 17 0),
      (.wire, "a0", .const 44 0), (.wire, "b0", .const 44 0), (.wire, "mult_out", .const 44 0),
      (.reg, "out0", .const 44 0), (.wire, "m_out0", .const 47 0),
      (.wire, "acc_load", .const 47 0), (.wire, "d_casi", .const 47 0), (.wire, "c_sig", .const 47 0),
      (.reg, "alu_out", .const 48 0), (.reg, "d_out", .const 48 0),
      (.wire, "a_sel_sig", .scalar), (.wire, "preadd_en", .scalar), (.reg, "psel_0", .scalar),
      (.wire, "accsel_sig", .scalar), (.wire, "casisel_sig", .scalar), (.wire, "csel_sig", .scalar),
      (.wire, "addsub0_sig", .scalar), (.wire, "addsub1_sig", .scalar),
      (.reg, "accsel_int", .const 1 0), (.reg, "accsel_int0", .const 1 0), (.reg, "accsel_int1", .const 1 0),
      (.reg, "accsel_0", .scalar), (.reg, "accsel_1", .scalar),
      (.reg, "casisel_0", .scalar), (.reg, "casisel_1", .scalar),
      (.reg, "csel_0", .scalar), (.reg, "csel_1", .scalar),
      (.reg, "addsub0_0", .scalar), (.reg, "addsub0_1", .scalar),
      (.reg, "addsub1_0", .scalar), (.reg, "addsub1_1", .scalar),
      (.wire, "grstn", .scalar)
    ] &&
    m.regInits.isEmpty && m.insts.isEmpty && m.inits.isEmpty && m.wireInits == [("grstn", .var "GSR.GSRO")])
    "MULTALU27X18 header/decls/no-init failed"
  checkCond (findAssign? m (.var "a_sel_sig") ==
    some (.ite (.binOp .logEq (.var "DYN_A_SEL") (.strLit "TRUE")) (.var "ASEL") (.var "A_SEL")))
    "MULTALU27X18 a_sel_sig failed"
  checkCond (findAssign? m (.var "preadd_en") ==
    some (.ite (.binOp .logEq (.var "DYN_P_SEL") (.strLit "TRUE")) (.var "PSEL") (.var "P_SEL")))
    "MULTALU27X18 preadd_en failed"
  checkCond (findAssign? m (.var "accsel_sig") ==
    some (.ite (.binOp .logEq (.var "DYN_ACC_SEL") (.strLit "FALSE")) (.var "ACC_SEL") (.var "ACCSEL")))
    "MULTALU27X18 accsel_sig failed"
  checkCond (findAssign? m (.var "casisel_sig") ==
    some (.ite (.binOp .logEq (.var "DYN_CASI_SEL") (.strLit "FALSE")) (.var "CASI_SEL") (.var "CASISEL")))
    "MULTALU27X18 casisel_sig failed"
  checkCond (findAssign? m (.var "csel_sig") ==
    some (.ite (.binOp .logEq (.var "DYN_C_SEL") (.strLit "FALSE")) (.var "C_SEL") (.var "CSEL")))
    "MULTALU27X18 csel_sig failed"
  checkCond (findAssign? m (.var "addsub0_sig") ==
    some (.ite (.binOp .logEq (.var "DYN_ADD_SUB_0") (.strLit "FALSE")) (.var "ADD_SUB_0") (.bitSel (.var "ADDSUB") (.lit (Bit4.natToBits 32 0)))))
    "MULTALU27X18 addsub0_sig failed"
  checkCond (findAssign? m (.var "addsub1_sig") ==
    some (.ite (.binOp .logEq (.var "DYN_ADD_SUB_1") (.strLit "FALSE")) (.var "ADD_SUB_1") (.bitSel (.var "ADDSUB") (.lit (Bit4.natToBits 32 1)))))
    "MULTALU27X18 addsub1_sig failed"
  checkCond (findAssign? m (.partSel "a0" 44 0) ==
    some (.ite (.binOp .logEq (.var "MULT12X12_EN") (.strLit "FALSE"))
               (mkSignExtExpr 18 "a_in" 26) (mkSignExtExpr 33 "a_12_in" 11)))
    "MULTALU27X18 a0 sign-ext failed"
  checkCond (findAssign? m (.partSel "b0" 44 0) ==
    some (.ite (.binOp .logEq (.var "MULT12X12_EN") (.strLit "FALSE"))
               (mkSignExtExpr 27 "inb" 17) (mkSignExtExpr 33 "inb" 11)))
    "MULTALU27X18 b0 sign-ext failed"
  checkCond (findAssign? m (.var "mult_out") == some (.binOp .mul (.var "a0") (.var "b0")))
    "MULTALU27X18 mult_out failed"
  checkCond (findAssign? m (.var "m_out0") == some (mkSignExtExpr 3 "out0" 44))
    "MULTALU27X18 m_out0 failed"
  checkCond (findAssign? m (.var "acc_load") ==
    some (.ite (.binOp .logOr (.binOp .logEq (.var "accsel_int1") (.lit (Bit4.natToBits 2 2)))
                              (.binOp .logEq (.var "accsel_int1") (.lit (Bit4.natToBits 2 3))))
               (.var "dout_reg")
               (.ite (.binOp .logEq (.var "accsel_int1") (.lit (Bit4.natToBits 2 1)))
                     (.var "PRE_LOAD") (.lit (Bit4.natToBits 48 0)))))
    "MULTALU27X18 acc_load failed"
  checkCond (findAssign? m (.var "d_casi") ==
    some (.ite (.binOp .logEq (.var "casisel_1") (.lit #[.one])) (.var "CASI") (.lit (Bit4.natToBits 48 0))))
    "MULTALU27X18 d_casi failed"
  checkCond (findAssign? m (.var "c_sig") ==
    some (.ite (.binOp .logEq (.var "csel_1") (.lit #[.one])) (.var "inc_1") (.lit (Bit4.natToBits 48 0))))
    "MULTALU27X18 c_sig failed"
  checkCond (findAssign? m (.var "DOUT") == some (.partSel (.var "d_out") 47 0))
    "MULTALU27X18 DOUT failed"
  match m.always with
  | (sRst, rstMuxBody) :: _ =>
    checkCond (sRst.contains "ina_reg_sync" && sRst.contains "inb_reg_sync" &&
      checkDspSyncResetMux rstMuxBody multAluProtectedVars) "MULTALU27X18 SYNC reset mux/sens failed"
  | [] => throw "MULTALU27X18 missing reset mux"
  let hasMux (sens : List String) (p v0 v1 t b : String) :=
    m.always.any fun (s, body) => s == sens && isDspPinMux0 p v0 v1 t b body
  checkCond (hasMux ["CLK"] "AREG_CLK" "CLK0" "CLK1" "A_CLK" "CLK") "MULTALU27X18 A_CLK failed"
  checkCond (hasMux ["CE"] "AREG_CE" "CE0" "CE1" "A_CE" "CE") "MULTALU27X18 A_CE failed"
  checkCond (hasMux ["RESET"] "AREG_RESET" "RESET0" "RESET1" "A_RESET" "RESET") "MULTALU27X18 A_RESET failed"
  checkCond (hasMux ["CLK"] "BREG_CLK" "CLK0" "CLK1" "B_CLK" "CLK") "MULTALU27X18 B_CLK failed"
  checkCond (hasMux ["CE"] "BREG_CE" "CE0" "CE1" "B_CE" "CE") "MULTALU27X18 B_CE failed"
  checkCond (hasMux ["RESET"] "BREG_RESET" "RESET0" "RESET1" "B_RESET" "RESET") "MULTALU27X18 B_RESET failed"
  checkCond (countAlwaysBySens m ["A", "or", "SIA", "or", "a_sel_sig"] == 1 &&
    findAlwaysBySens? m ["A", "or", "SIA", "or", "a_sel_sig"] ==
    some (.seq [.ifElse (.binOp .logEq (.var "a_sel_sig") (.lit #[.zero]))
                        (.seq [.blockAssign (.var "a_src") (.var "A")])
                        (.seq [.blockAssign (.var "a_src") (.var "SIA")])]))
    "MULTALU27X18 a_src mux failed"
  checkCond (match findAlwaysBySens? m ["posedge", "A_CLK", "or", "negedge", "grstn"] with
    | some b => isDspSyncReg "A_RESET" "A_CE" "ina_reg_sync" "a_src" b | none => false)
    "MULTALU27X18 ina_reg_sync failed"
  checkCond (countAlwaysBySens m ["posedge", "B_CLK", "or", "negedge", "grstn"] == 1 &&
    match findAlwaysBySens? m ["posedge", "B_CLK", "or", "negedge", "grstn"] with
    | some b => isDspSyncReg "B_RESET" "B_CE" "inb_reg_sync" "B" b | none => false)
    "MULTALU27X18 inb_reg_sync failed"
  let checkMux (sens : List String) (p o b r : String) (isNb : Bool) :=
    countAlwaysBySens m sens == 1 &&
    match findAlwaysBySens? m sens with
    | some body => isDspBypassMux p o b r isNb body | none => false
  checkCond (checkMux ["a_src", "or", "ina_reg"] "AREG_CLK" "ina" "a_src" "ina_reg" false) "MULTALU27X18 ina mux failed"
  checkCond (checkMux ["B", "or", "inb_reg"] "BREG_CLK" "inb" "B" "inb_reg" false) "MULTALU27X18 inb mux failed"
  checkCond (checkMux ["preadd_en", "or", "psel_reg"] "PSEL_IREG_CLK" "psel_0" "preadd_en" "psel_reg" true) "MULTALU27X18 psel_0 mux failed"
  checkCond (checkMux ["mult_out", "or", "out0_reg"] "PREG_CLK" "out0" "mult_out" "out0_reg" false) "MULTALU27X18 P bypass failed"
  checkCond (checkMux ["alu_out", "or", "out_reg"] "OREG_CLK" "d_out" "alu_out" "out_reg" false) "MULTALU27X18 O bypass failed"
  checkCond (checkMux ["casisel_sig", "or", "casisel0_reg"] "CASISEL_IREG_CLK" "casisel_0" "casisel_sig" "casisel0_reg" true) "MULTALU27X18 casisel_0 failed"
  checkCond (checkMux ["casisel_0", "or", "casisel1_reg"] "CASISEL_PREG_CLK" "casisel_1" "casisel_0" "casisel1_reg" true) "MULTALU27X18 casisel_1 failed"
  checkCond (checkMux ["csel_sig", "or", "csel0_reg"] "CSEL_IREG_CLK" "csel_0" "csel_sig" "csel0_reg" true) "MULTALU27X18 csel_0 failed"
  checkCond (checkMux ["csel_0", "or", "csel1_reg"] "CSEL_PREG_CLK" "csel_1" "csel_0" "csel1_reg" true) "MULTALU27X18 csel_1 failed"
  checkCond (checkMux ["addsub0_sig", "or", "addsub0_reg0"] "ADDSUB0_IREG_CLK" "addsub0_0" "addsub0_sig" "addsub0_reg0" true) "MULTALU27X18 addsub0_0 failed"
  checkCond (checkMux ["addsub0_0", "or", "addsub0_reg1"] "ADDSUB0_PREG_CLK" "addsub0_1" "addsub0_0" "addsub0_reg1" true) "MULTALU27X18 addsub0_1 failed"
  checkCond (checkMux ["addsub1_sig", "or", "addsub1_reg0"] "ADDSUB1_IREG_CLK" "addsub1_0" "addsub1_sig" "addsub1_reg0" true) "MULTALU27X18 addsub1_0 failed"
  checkCond (checkMux ["addsub1_0", "or", "addsub1_reg1"] "ADDSUB1_PREG_CLK" "addsub1_1" "addsub1_0" "addsub1_reg1" true) "MULTALU27X18 addsub1_1 failed"
  -- Check accsel_int / accsel_int0 / accsel_int1 (each unique!)
  checkCond (countAlwaysBySens m ["accsel_sig"] == 1 &&
    match findAlwaysBySens? m ["accsel_sig"] with
    | some (.seq [.ifElse c tb _]) =>
      c == .binOp .logEq (.var "accsel_sig") (.lit #[.zero]) &&
      tb == .seq [.blockAssign (.var "accsel_int") (.lit #[.one, .zero])]
    | _ => false) "MULTALU27X18 accsel_int failed"
  checkCond (countAlwaysBySens m ["accsel_sig", "or", "accsel0_reg", "or", "accsel_int", "or", "accsel_int0_reg"] == 1 &&
    match findAlwaysBySens? m ["accsel_sig", "or", "accsel0_reg", "or", "accsel_int", "or", "accsel_int0_reg"] with
    | some (.seq [.ifElse c tb _]) =>
      c == .binOp .logEq (.var "ACCSEL_IREG_CLK") (.strLit "BYPASS") &&
      tb == .seq [.nonblockAssign (.var "accsel_0") (.var "accsel_sig"),
                  .nonblockAssign (.var "accsel_int0") (.var "accsel_int")]
    | _ => false) "MULTALU27X18 accsel_int0 failed"
  checkCond (countAlwaysBySens m ["accsel_0", "or", "accsel1_reg", "or", "accsel_int0", "or", "accsel_int1_reg"] == 1 &&
    match findAlwaysBySens? m ["accsel_0", "or", "accsel1_reg", "or", "accsel_int0", "or", "accsel_int1_reg"] with
    | some (.seq [.ifElse c tb _]) =>
      c == .binOp .logEq (.var "ACCSEL_PREG_CLK") (.strLit "BYPASS") &&
      tb == .seq [.nonblockAssign (.var "accsel_1") (.var "accsel_0"),
                  .nonblockAssign (.var "accsel_int1") (.var "accsel_int0")]
    | _ => false) "MULTALU27X18 accsel_int1 failed"
  -- Check preadder bypass (`MULT12X12_EN == "FALSE"`, `psel_0 == 1'b0` -> `a_in = ina`, unique!)
  let pselSens := ["ina_ext", "or", "ind_ext", "or", "ina", "or", "psel_0", "or", "paddsub_0", "or", "ina_12_ext", "or", "ind_12_ext"]
  checkCond (countAlwaysBySens m pselSens == 1 &&
    match findAlwaysBySens? m pselSens with
    | some (.seq [.ifElse c1 (.seq [.ifElse c2 _ eb2]) _]) =>
      c1 == .binOp .logEq (.var "MULT12X12_EN") (.strLit "FALSE") &&
      c2 == .binOp .logEq (.var "psel_0") (.lit #[.one]) &&
      eb2 == .seq [.blockAssign (.var "a_in") (.var "ina")]
    | _ => false) "MULTALU27X18 a_in preadder bypass failed"
  -- Check ALU `addsub0_1 == 0 && addsub1_1 == 0` -> `alu_out = acc_load + m_out0 + c_sig + d_casi` (unique!)
  let aluSens := ["acc_load", "or", "m_out0", "or", "d_casi", "or", "c_sig", "or", "addsub0_1", "or", "addsub1_1"]
  checkCond (countAlwaysBySens m aluSens == 1 &&
    match findAlwaysBySens? m aluSens with
    | some (.seq [.ifElse c tb _]) =>
      c == .binOp .logAnd (.binOp .logEq (.var "addsub0_1") (.lit #[.zero]))
                          (.binOp .logEq (.var "addsub1_1") (.lit #[.zero])) &&
      tb == .seq [.blockAssign (.var "alu_out")
        (.binOp .add (.binOp .add (.binOp .add (.var "acc_load") (.var "m_out0"))
                                  (.var "c_sig"))
                     (.var "d_casi"))]
    | _ => false) "MULTALU27X18 alu_out 00 branch failed"
  -- Disjointness check on all other always blocks & assigns (incl. no duplicate assigns & no extra A_CLK driver!)
  let active := [
    "a_sel_sig", "a_src", "ina_reg_sync", "inb_reg_sync", "ina_reg", "inb_reg", "ina", "inb",
    "preadd_en", "psel_0", "a_in", "a0", "b0", "mult_out", "out0", "m_out0",
    "accsel_sig", "accsel_int", "accsel_0", "accsel_int0", "accsel_1", "accsel_int1",
    "casisel_sig", "casisel_0", "casisel_1", "csel_sig", "csel_0", "csel_1",
    "addsub0_sig", "addsub0_0", "addsub0_1", "addsub1_sig", "addsub1_0", "addsub1_1",
    "acc_load", "d_casi", "c_sig", "alu_out", "d_out", "DOUT",
    "A_CLK", "A_CE", "A_RESET", "B_CLK", "B_CE", "B_RESET"
  ]
  let expectedAssignLhss : List VLhs := [
    .var "a_sel_sig", .var "preadd_en", .var "accsel_sig", .var "casisel_sig", .var "csel_sig",
    .var "addsub0_sig", .var "addsub1_sig", .partSel "a0" 44 0, .partSel "b0" 44 0,
    .var "mult_out", .var "m_out0", .var "acc_load", .var "d_casi", .var "c_sig", .var "DOUT"
  ]
  let checkedSens := [
    ["CLK"], ["CE"], ["RESET"],
    ["A", "or", "SIA", "or", "a_sel_sig"],
    ["posedge", "A_CLK", "or", "negedge", "grstn"],
    ["posedge", "B_CLK", "or", "negedge", "grstn"],
    ["a_src", "or", "ina_reg"], ["B", "or", "inb_reg"],
    ["preadd_en", "or", "psel_reg"], pselSens,
    ["mult_out", "or", "out0_reg"], ["alu_out", "or", "out_reg"],
    ["accsel_sig"],
    ["accsel_sig", "or", "accsel0_reg", "or", "accsel_int", "or", "accsel_int0_reg"],
    ["accsel_0", "or", "accsel1_reg", "or", "accsel_int0", "or", "accsel_int1_reg"],
    ["casisel_sig", "or", "casisel0_reg"], ["casisel_0", "or", "casisel1_reg"],
    ["csel_sig", "or", "csel0_reg"], ["csel_0", "or", "csel1_reg"],
    ["addsub0_sig", "or", "addsub0_reg0"], ["addsub0_0", "or", "addsub0_reg1"],
    ["addsub1_sig", "or", "addsub1_reg0"], ["addsub1_0", "or", "addsub1_reg1"],
    aluSens
  ]
  checkCond (otherAlwaysDisjoint m checkedSens true active &&
    extraAlwaysWithSensDisjoint m ["posedge", "A_CLK", "or", "negedge", "grstn"] active &&
    expectedAssignLhss.all (fun lhs => countAssignByLhs m lhs == 1) &&
    m.assigns.all (fun (lhs, _) => expectedAssignLhss.contains lhs || (vLhsVars lhs).all (fun v => !(active.contains v))) &&
    m.always.all fun (s, body) =>
      if s == ["CLK"] then
        isDspPinMux0 "AREG_CLK" "CLK0" "CLK1" "A_CLK" "CLK" body ||
        isDspPinMux0 "BREG_CLK" "CLK0" "CLK1" "B_CLK" "CLK" body ||
        stmtDisjointFrom ["A_CLK", "B_CLK", "ina_reg_sync", "inb_reg_sync"] body
      else true) "MULTALU27X18 extra always/assign interferes with active datapath"
  let pinTargets := ["A_CE", "A_RESET", "B_CE", "B_RESET",
                     "AREG_CE", "AREG_RESET", "BREG_CE", "BREG_RESET",
                     "CE", "RESET", "grstn", "A", "a_src", "B", "ina_reg_sync", "inb_reg_sync"]
  checkCond (m.always.all fun (s, body) =>
    if s == ["CE"] || s == ["RESET"] then
      isDspPinMux0 "AREG_CE" "CE0" "CE1" "A_CE" "CE" body ||
      isDspPinMux0 "AREG_RESET" "RESET0" "RESET1" "A_RESET" "RESET" body ||
      isDspPinMux0 "BREG_CE" "CE0" "CE1" "B_CE" "CE" body ||
      isDspPinMux0 "BREG_RESET" "RESET0" "RESET1" "B_RESET" "RESET" body ||
      stmtDisjointFrom pinTargets body
    else true) "MULTALU27X18 conflicting CE/RESET mux"

/-- **Master Pure-Lean Verified Checker for ALL 25 Gowin GW5A Primitives**:
    Proved sound inside the Lean kernel (`checkVerilogPrimLib_sound`):
    `checkVerilogPrimLib lib = .ok () → PrimLibSound lib.toPrimSemantics`! -/
def checkVerilogPrimLib (lib : VerilogPrimLib) : Except String Unit := do
  checkSimpleCombLib lib
  checkMuxAndLutLib lib
  checkAluMod lib.aluMod
  checkDffLib lib
  checkRam16Mod lib.ram16Mod
  checkPromMod lib.promMod
  checkSdpbMod lib.sdpbMod
  checkSdpx9bMod lib.sdpx9bMod
  checkMult12Mod lib.mult12Mod
  checkMult27Mod lib.mult27Mod
  checkMultAluMod lib.multAluMod

/-- Full end-to-end parser + verified checker entry point for `verify-inputs` on raw
    `prim_sim.v` bytes (plus runtime rotary `pROM` `AD[0]=X -> 16'h4000` & 301-INIT `LUT4` checks). -/
def verifyPrimSimBytes (bs : ByteArray) (rom0 : Array Nat)
    (serviceLut4Inits : Array Nat := #[]) : Except String Unit := do
  let lib ← parseVerilogPrimLib bs
  checkVerilogPrimLib lib
  -- Extra runtime witness checks directly through `lib.toPrimSemantics`!
  let sem := lib.toPrimSemantics
  -- 1. Fitted 16-bit rotary pROM with AD[13:1]=0, AD[0]=X returns 16'h4000
  let adX0 := (Array.replicate 14 Bit4.zero).set! 0 .x
  let gotProm := sem.promNextFn rom0 16 (Array.replicate 16 .zero) .one .zero adX0
  if gotProm != Bit4.natToBits 16 0x4000 then
    throw s!"Source-derived pROM BIT_WIDTH=16 AD[0]=X mismatch: got {reprStr gotProm}"
  -- 2. Fitted 32-bit SDPB write-then-read witness (exact reviewer scenario: 32'h1234abcd!)
  let st0 : SdpbState := { mem := Array.replicate 16384 .zero, bpReg := Array.replicate 32 .zero }
  let st1 := sem.sdpbNextFn 32 st0 .one .zero .zero (Bit4.natToBits 14 0x000F) (Bit4.natToBits 14 0) (Bit4.natToBits 32 0x1234ABCD)
  let st2 := sem.sdpbNextFn 32 st1 .zero .one .zero (Bit4.natToBits 14 0) (Bit4.natToBits 14 0) (Bit4.natToBits 32 0)
  if st2.bpReg != Bit4.natToBits 32 0x1234ABCD then
    throw s!"Source-derived SDPB 32-bit write-then-read mismatch: got {reprStr st2.bpReg}"
  -- 3. Spot-check all distinct fitted LUT4 INITs in stories260k_service via `lib.toPrimSemantics`
  for init in serviceLut4Inits do
    for a in allBit4List do
      for b in allBit4List do
        for c in allBit4List do
          for d in allBit4List do
            if sem.lut4Fn init a b c d != Bit4.lut4 init a b c d then
              throw s!"Source-derived LUT4 mismatch at INIT={init}"
  return ()

end Stories260k.PrimVerify
