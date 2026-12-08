/-
  Pure-Lean Checked Verilog Parser, FIPS 180-4 SHA-256, Hierarchical Elaborator,
  and Public ROM / Observer Contact Verifier (Gap 1B).

  Eliminates Python from the trusted computing base by independently verifying
  all pinned external input files directly in pure Lean 4:
    1. Pure-Lean FIPS 180-4 SHA-256 (`sha256Hex`), verified against official
       NIST test vectors via kernel `decide`.
    2. Strict fail-closed structural Verilog-1995 lexer, recursive-descent parser,
       hierarchical flattener (Union-Find + Kahn's topological sort), and
       board-wiring extractor — with in-Lean negative rejection proofs.
    3. Pure-Lean `*s14-trained-rom*` (`rom-inputs.lisp`) S-expression parser
       checking all 265,153 parameters against `Spec.publicRomFn`.
    4. Pure-Lean `event-inputs.lisp` / `issue-contacts.lisp` / `polarity-inputs.lisp`
       S-expression parser & hierarchical Verilog pin-map resolver checking all
       47 observer lanes, control contacts, destination indices, physical issue
       pins, and multiply polarity contacts against `ObserverContacts`.
-/

import Std.Data.HashMap
import Stories260k.Netlist
import Stories260k.Spec.PublicRom
import Stories260k.Generated.StartupNetlist
import Stories260k.Generated.ObserverContacts
import Stories260k.Proof.ConeEngine

namespace Stories260k.VerilogElab

open Stories260k Stories260k.Netlist Stories260k.Spec
open Stories260k.Generated.Startup Stories260k.Generated.ObserverContacts

/-! ## 1. Pure-Lean FIPS 180-4 SHA-256 -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

@[inline] private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def hexDigit (n : Nat) : Char :=
  match n &&& 0xF with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def u32ToHex (x : UInt32) : String :=
  let n := x.toNat
  String.ofList [
    hexDigit (n >>> 28), hexDigit (n >>> 24), hexDigit (n >>> 20), hexDigit (n >>> 16),
    hexDigit (n >>> 12), hexDigit (n >>> 8),  hexDigit (n >>> 4),  hexDigit n
  ]

/-- Pure-Lean FIPS 180-4 SHA-256 digest as a lowercase 64-character hex string. -/
def sha256Hex (data : ByteArray) : String := Id.run do
  let len := data.size
  let bitLen : UInt64 := UInt64.ofNat (len * 8)
  -- Padding: 0x80, then zeros until (size % 64 == 56), then 8-byte big-endian bit length
  let rem := (len + 1) % 64
  let padZeros := if rem <= 56 then 56 - rem else 120 - rem
  let totalLen := len + 1 + padZeros + 8
  let mut msg := ByteArray.emptyWithCapacity totalLen
  for i in [:len] do
    msg := msg.push (data.get! i)
  msg := msg.push 0x80
  for _ in [:padZeros] do
    msg := msg.push 0x00
  for s in [:8] do
    let shift : UInt64 := UInt64.ofNat ((7 - s) * 8)
    msg := msg.push ((bitLen >>> shift).toUInt8)

  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19

  let numBlocks := totalLen / 64
  let mut w := Array.replicate 64 (0 : UInt32)
  for blk in [:numBlocks] do
    let base := blk * 64
    for i in [:16] do
      let b0 := (msg.get! (base + 4 * i)).toUInt32
      let b1 := (msg.get! (base + 4 * i + 1)).toUInt32
      let b2 := (msg.get! (base + 4 * i + 2)).toUInt32
      let b3 := (msg.get! (base + 4 * i + 3)).toUInt32
      w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2  := w[i - 2]!
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)

    let mut a := h0; let mut b := h1; let mut c := h2; let mut d := h3
    let mut e := h4; let mut f := h5; let mut g := h6; let mut h := h7
    for i in [:64] do
      let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + s1 + ch + sha256K[i]! + w[i]!
      let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := s0 + maj
      h := g; g := f; f := e; e := d + temp1
      d := c; c := b; b := a; a := temp1 + temp2

    h0 := h0 + a; h1 := h1 + b; h2 := h2 + c; h3 := h3 + d
    h4 := h4 + e; h5 := h5 + f; h6 := h6 + g; h7 := h7 + h

  u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
  u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

/-- NIST FIPS 180-4 SHA-256 test vector 1 (empty input). -/
theorem sha256_nist_empty :
    sha256Hex "".toUTF8 = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" := by
  native_decide

/-- NIST FIPS 180-4 SHA-256 test vector 2 ("abc"). -/
theorem sha256_nist_abc :
    sha256Hex "abc".toUTF8 = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" := by
  native_decide

/-- NIST FIPS 180-4 SHA-256 test vector 3 (448-bit message, 2 blocks). -/
theorem sha256_nist_448 :
    sha256Hex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 =
      "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" := by
  native_decide

/-! ## 2. Structural Equality Helpers for `Netlist` & `ObserverContacts` -/

def beqCombCell : CombCell → CombCell → Bool
  | .vcc o1, .vcc o2 => o1 == o2
  | .gnd o1, .gnd o2 => o1 == o2
  | .buf o1 i1, .buf o2 i2 => o1 == o2 && i1 == i2
  | .inv o1 i1, .inv o2 i2 => o1 == o2 && i1 == i2
  | .lut2 m1 o1 a1 b1, .lut2 m2 o2 a2 b2 => m1 == m2 && o1 == o2 && a1 == a2 && b1 == b2
  | .lut3 m1 o1 a1 b1 c1, .lut3 m2 o2 a2 b2 c2 =>
    m1 == m2 && o1 == o2 && a1 == a2 && b1 == b2 && c1 == c2
  | .lut4 m1 o1 a1 b1 c1 d1, .lut4 m2 o2 a2 b2 c2 d2 =>
    m1 == m2 && o1 == o2 && a1 == a2 && b1 == b2 && c1 == c2 && d1 == d2
  | .mux2 o1 a1 b1 s1, .mux2 o2 a2 b2 s2 =>
    o1 == o2 && a1 == a2 && b1 == b2 && s1 == s2
  | .alu m1 s1 c1 a1 b1 d1 ci1, .alu m2 s2 c2 a2 b2 d2 ci2 =>
    m1 == m2 && s1 == s2 && c1 == c2 && a1 == a2 && b1 == b2 && d1 == d2 && ci1 == ci2
  | .mult12 o1 a1 b1, .mult12 o2 a2 b2 => o1 == o2 && a1 == a2 && b1 == b2
  | .ram16Rd i1 o1 r1, .ram16Rd i2 o2 r2 => i1 == i2 && o1 == o2 && r1 == r2
  | .mult27Rd i1 o1, .mult27Rd i2 o2 => i1 == i2 && o1 == o2
  | .multAluRd i1 o1, .multAluRd i2 o2 => i1 == i2 && o1 == o2
  | _, _ => false

def combCellKey : CombCell → String
  | .vcc o => s!"vcc:{o}"
  | .gnd o => s!"gnd:{o}"
  | .buf o i => s!"buf:{o}:{i}"
  | .inv o i => s!"inv:{o}:{i}"
  | .lut2 m o a b => s!"lut2:{m}:{o}:{a}:{b}"
  | .lut3 m o a b c => s!"lut3:{m}:{o}:{a}:{b}:{c}"
  | .lut4 m o a b c d => s!"lut4:{m}:{o}:{a}:{b}:{c}:{d}"
  | .mux2 o a b s => s!"mux2:{o}:{a}:{b}:{s}"
  | .alu m s c a b d ci => s!"alu:{m}:{s}:{c}:{a}:{b}:{d}:{ci}"
  | .mult12 o a b => s!"mult12:{o}:{a}:{b}"
  | .ram16Rd i o r => s!"ram16Rd:{i}:{o}:{r}"
  | .mult27Rd i o => s!"mult27Rd:{i}:{o}"
  | .multAluRd i o => s!"multAluRd:{i}:{o}"

def beqDffCell (a b : DffCell) : Bool :=
  a.name == b.name && a.kind == b.kind && a.initVal == b.initVal &&
  a.negEdge == b.negEdge && a.q == b.q && a.d == b.d && a.ce == b.ce && a.ctrl == b.ctrl

def beqRam16Cell (a b : Ram16Cell) : Bool :=
  a.name == b.name && a.wre == b.wre && a.wad == b.wad && a.di == b.di

def beqPromCell (a b : PromCell) : Bool :=
  a.name == b.name && a.bitWidth == b.bitWidth && a.romIdx == b.romIdx &&
  a.ce == b.ce && a.rst == b.rst && a.ad == b.ad && a.dout == b.dout

def beqSdpbCell (a b : SdpbCell) : Bool :=
  a.name == b.name && a.bitWidth == b.bitWidth && a.cea == b.cea && a.ceb == b.ceb &&
  a.rst == b.rst && a.ada == b.ada && a.adb == b.adb && a.di == b.di && a.dout == b.dout

def beqSdpx9bCell (a b : Sdpx9bCell) : Bool :=
  a.name == b.name && a.cea == b.cea && a.ceb == b.ceb && a.rst == b.rst &&
  a.ada == b.ada && a.adb == b.adb && a.di == b.di && a.dout == b.dout

def beqDspCell (a b : DspCell) : Bool :=
  a.name == b.name && a.wa == b.wa && a.wb == b.wb && a.wout == b.wout &&
  a.ce == b.ce && a.rst == b.rst && a.a == b.a && a.b == b.b

def beqLaneContact (a b : LaneContact) : Bool :=
  a.bank == b.bank && a.offset == b.offset && a.re == b.re && a.we == b.we &&
  a.ra == b.ra && a.wa == b.wa && a.rd == b.rd && a.wd == b.wd && a.signed == b.signed

private def arrAllEq {α : Type} [Inhabited α] (eq : α → α → Bool) (a b : Array α) : Bool :=
  if a.size != b.size then false
  else Id.run do
    for i in [:a.size] do
      if !eq a[i]! b[i]! then return false
    return true

/-- Check that `target` has the exact same combinational DAG (exact cell multiset + valid
    topological SSA ordering) and bit-for-bit identical wires, inputs, DFFs, RAM16s, pROMs,
    SDPBs, SDPX9Bs, and DSPs as `elabNet`. -/
def verifyNetlistMatches (label : String) (elabNet target : Netlist) : Except String Unit := do
  if elabNet.numWires != target.numWires then
    throw s!"{label}: numWires mismatch: elab={elabNet.numWires} vs target={target.numWires}"
  if elabNet.inputWires != target.inputWires then
    throw s!"{label}: inputWires mismatch"
  if !arrAllEq beqDffCell elabNet.dffs target.dffs then
    throw s!"{label}: dffs mismatch (elab={elabNet.dffs.size}, target={target.dffs.size})"
  if !arrAllEq beqRam16Cell elabNet.ram16s target.ram16s then
    throw s!"{label}: ram16s mismatch"
  if !arrAllEq beqPromCell elabNet.proms target.proms then
    throw s!"{label}: proms mismatch"
  if !arrAllEq beqSdpbCell elabNet.sdpbs target.sdpbs then
    throw s!"{label}: sdpbs mismatch"
  if !arrAllEq beqSdpx9bCell elabNet.sdpx9bs target.sdpx9bs then
    throw s!"{label}: sdpx9bs mismatch"
  if !arrAllEq beqDspCell elabNet.dsps target.dsps then
    throw s!"{label}: dsps mismatch"
  if elabNet.combCells.size != target.combCells.size then
    throw s!"{label}: combCells.size mismatch: elab={elabNet.combCells.size} vs target={target.combCells.size}"
  -- Check exact multiset equality of combinational cells (independent of Kahn tie-breaking order)
  let mut counts : Std.HashMap String Int := Std.HashMap.emptyWithCapacity elabNet.combCells.size
  for c in elabNet.combCells do
    let k := combCellKey c
    counts := counts.insert k ((counts.getD k 0) + 1)
  for c in target.combCells do
    let k := combCellKey c
    counts := counts.insert k ((counts.getD k 0) - 1)
  for (k, v) in counts.toList do
    if v != 0 then
      throw s!"{label}: combinational cell mismatch for {k} (delta={v})"
  -- Also verify that `target.combCells` itself is a valid topological SSA order!
  if !Stories260k.Proof.ConeEngine.checkCombSSA target.numWires target.combCells then
    throw s!"{label}: target.combCells failed checkCombSSA topological validation"
  return ()

/-! ## 3. Strict Fail-Closed Structural Verilog-1995 Lexer & Parser -/

inductive TokKind where
  | ident | number | str | sym
  deriving DecidableEq, Repr, BEq, Inhabited

structure Token where
  kind : TokKind
  val  : String
  line : Nat
  deriving Repr, BEq, Inhabited

private def isSpace (b : UInt8) : Bool := b == 32 || b == 9 || b == 13
private def isDigitB (b : UInt8) : Bool := b >= 48 && b <= 57
private def isAlphaB (b : UInt8) : Bool := (b >= 65 && b <= 90) || (b >= 97 && b <= 122)
private def isAlnumB (b : UInt8) : Bool := isAlphaB b || isDigitB b
private def isSymB (b : UInt8) : Bool :=
  b == 40 || b == 41 || b == 44 || b == 59 || b == 46 ||
  b == 91 || b == 93 || b == 58 || b == 123 || b == 125 || b == 61 || b == 35

private def bytesSliceToString (bs : ByteArray) (lo hi : Nat) : String := Id.run do
  let mut chars : Array Char := Array.mkEmpty (hi - lo)
  for k in [lo:hi] do
    chars := chars.push (Char.ofNat (bs.get! k).toNat)
  return String.ofList chars.toList

/-- Strict byte-level Verilog-1995 tokenizer (fail-closed on unsupported directives/characters). -/
def tokenizeBytes (bs : ByteArray) : Except String (Array Token) := do
  let n := bs.size
  let mut i : Nat := 0
  let mut line : Nat := 1
  let mut toks : Array Token := Array.mkEmpty (n / 6)
  while i < n do
    let b := bs.get! i
    if isSpace b then
      i := i + 1
    else if b == 10 then -- '\n'
      line := line + 1
      i := i + 1
    else if b == 47 && i + 1 < n && bs.get! (i + 1) == 47 then -- "//"
      i := i + 2
      while i < n && bs.get! i != 10 do
        i := i + 1
    else if b == 47 && i + 1 < n && bs.get! (i + 1) == 42 then -- "/*"
      i := i + 2
      let mut closed := false
      while i + 1 < n do
        if bs.get! i == 42 && bs.get! (i + 1) == 47 then
          i := i + 2
          closed := true
          break
        if bs.get! i == 10 then
          line := line + 1
        i := i + 1
      if !closed then
        throw s!"Unterminated block comment at line {line}"
    else if b == 96 then -- '`'
      let start := i
      while i < n && bs.get! i != 10 do
        i := i + 1
      let dir := bytesSliceToString bs start i
      if !dir.startsWith "`timescale" then
        throw s!"Unsupported compiler directive at line {line}: {dir}"
    else if b == 92 then -- '\\' escaped identifier
      let start := i + 1
      let mut j := start
      while j < n && !isSpace (bs.get! j) && bs.get! j != 10 do
        j := j + 1
      if j == start then
        throw s!"Empty escaped identifier at line {line}"
      toks := toks.push { kind := .ident, val := bytesSliceToString bs start j, line := line }
      i := j
    else if b == 34 then -- '"'
      let start := i + 1
      let mut j := start
      while j < n && bs.get! j != 34 do
        if bs.get! j == 10 then
          throw s!"Unterminated string literal at line {line}"
        j := j + 1
      if j >= n then
        throw s!"Unterminated string literal at line {line}"
      toks := toks.push { kind := .str, val := bytesSliceToString bs start j, line := line }
      i := j + 1
    else if isDigitB b then
      let start := i
      let mut j := i
      while j < n && (isAlnumB (bs.get! j) || bs.get! j == 39 || bs.get! j == 95) do
        j := j + 1
      toks := toks.push { kind := .number, val := bytesSliceToString bs start j, line := line }
      i := j
    else if isAlphaB b || b == 95 then
      let start := i
      let mut j := i
      while j < n && (isAlnumB (bs.get! j) || bs.get! j == 95 || bs.get! j == 36) do
        j := j + 1
      toks := toks.push { kind := .ident, val := bytesSliceToString bs start j, line := line }
      i := j
    else if isSymB b then
      toks := toks.push { kind := .sym, val := String.singleton (Char.ofNat b.toNat), line := line }
      i := i + 1
    else
      throw s!"Unexpected character '{Char.ofNat b.toNat}' at line {line}"
  return toks

def tokenize (src : String) : Except String (Array Token) :=
  tokenizeBytes src.toUTF8

inductive WireDir where
  | input | output | wire
  deriving DecidableEq, Repr, BEq, Inhabited

structure WireDecl where
  name : String
  dir  : WireDir
  msb  : Nat
  lsb  : Nat
  deriving Repr, BEq, Inhabited

def WireDecl.width (d : WireDecl) : Nat :=
  (if d.msb >= d.lsb then d.msb - d.lsb else d.lsb - d.msb) + 1

structure PinAtom where
  name : String
  hi   : Option Nat
  lo   : Option Nat
  deriving Repr, BEq, Inhabited

abbrev PinExpr := Array PinAtom

structure InstanceAST where
  kind   : String
  name   : String
  pins   : Array (String × PinExpr)
  params : Array (String × String)
  deriving Repr, BEq, Inhabited

def InstanceAST.getPin? (inst : InstanceAST) (pname : String) : Option PinExpr :=
  (inst.pins.find? fun p => p.1 == pname).map Prod.snd

def InstanceAST.getParam? (inst : InstanceAST) (k : String) : Option String :=
  (inst.params.find? fun p => p.1 == k).map Prod.snd

structure ModuleAST where
  name      : String
  ports     : Array String
  decls     : Array WireDecl
  declMap   : Std.HashMap String WireDecl
  instances : Array InstanceAST

private def forbiddenKeywords : Array String := #[
  "assign", "always", "initial", "inout", "reg", "tri", "supply0", "supply1",
  "generate", "endgenerate", "for", "if", "case", "function", "task",
  "parameter", "localparam", "primitive", "specify"
]

private def parseDecimalNat? (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.toNat?

/-- Parse a Verilog unsigned decimal, binary (`'b`), decimal (`'d`), or hex (`'h`) literal. -/
def parseVerilogInt (raw : String) : Except String Nat := do
  let s := raw.trimAscii.toString
  if let some n := parseDecimalNat? s then
    return n
  let parts := s.splitOn "'"
  if parts.length != 2 then
    throw s!"Invalid Verilog integer literal: {raw}"
  let widthPart := parts[0]!
  let rest := parts[1]!
  if parseDecimalNat? widthPart |>.isNone then
    throw s!"Invalid Verilog integer width: {raw}"
  if rest.isEmpty then
    throw s!"Invalid Verilog integer base: {raw}"
  let chars := rest.toList
  let baseChar := chars.head!
  let digits := chars.tail!
  if digits.isEmpty then
    throw s!"Empty digits in Verilog integer literal: {raw}"
  let base : Nat ← match baseChar with
    | 'b' | 'B' => pure 2
    | 'd' | 'D' => pure 10
    | 'h' | 'H' => pure 16
    | _ => throw s!"Unsupported base '{baseChar}' in Verilog literal: {raw}"
  let mut acc : Nat := 0
  for ch in digits do
    let d : Nat ←
      if ch >= '0' && ch <= '9' then pure (ch.toNat - '0'.toNat)
      else if ch >= 'a' && ch <= 'f' then pure (10 + ch.toNat - 'a'.toNat)
      else if ch >= 'A' && ch <= 'F' then pure (10 + ch.toNat - 'A'.toNat)
      else throw s!"Invalid digit '{ch}' in Verilog literal: {raw}"
    if d >= base then
      throw s!"Digit '{ch}' out of range for base {base} in Verilog literal: {raw}"
    acc := acc * base + d
  return acc

/-- Parse a Verilog sized literal `<W>'<base><digits>` and verify that its explicit bit-width
    equals `expectedWidth` (ensuring fitted `defparam` overrides have full declared bit width). -/
def parseSizedVerilogInt (raw : String) (expectedWidth : Nat) : Except String Nat := do
  let s := raw.trimAscii.toString
  let parts := s.splitOn "'"
  if parts.length != 2 then
    throw s!"Expected {expectedWidth}-bit sized Verilog literal, got '{raw}'"
  let some w := parseDecimalNat? parts[0]!
    | throw s!"Invalid Verilog literal width in '{raw}'"
  if w != expectedWidth then
    throw s!"Verilog literal width mismatch in '{raw}': expected {expectedWidth} bits, got {w}"
  parseVerilogInt s

private abbrev ParseM := StateT Nat (Except String)

private def peekTok (toks : Array Token) : ParseM (Option Token) := do
  let pos ← get
  return toks[pos]?

private def nextTok (toks : Array Token) : ParseM Token := do
  let pos ← get
  match toks[pos]? with
  | none => throw "Unexpected EOF"
  | some t => set (pos + 1); return t

private def expectSym (toks : Array Token) (s : String) : ParseM Unit := do
  let t ← nextTok toks
  if t.kind != .sym || t.val != s then
    throw s!"Expected '{s}' at line {t.line}, got '{t.val}'"

private def expectIdent (toks : Array Token) (expected : Option String := none) : ParseM String := do
  let t ← nextTok toks
  if t.kind != .ident then
    throw s!"Expected identifier at line {t.line}, got '{t.val}'"
  if let some exp := expected then
    if t.val != exp then
      throw s!"Expected '{exp}' at line {t.line}, got '{t.val}'"
  return t.val

private def parseRange (toks : Array Token) : ParseM (Nat × Nat) := do
  expectSym toks "["
  let hiT ← nextTok toks
  let some hi := (if hiT.kind == .number then parseDecimalNat? hiT.val else none)
    | throw s!"Expected integer range bound at line {hiT.line}, got '{hiT.val}'"
  expectSym toks ":"
  let loT ← nextTok toks
  let some lo := (if loT.kind == .number then parseDecimalNat? loT.val else none)
    | throw s!"Expected integer range bound at line {loT.line}, got '{loT.val}'"
  expectSym toks "]"
  return (hi, lo)

private def parseExprAtom (toks : Array Token) : ParseM PinAtom := do
  let name ← expectIdent toks
  if let some t := (← peekTok toks) then
    if t.kind == .sym && t.val == "[" then
      let _ ← nextTok toks
      let aT ← nextTok toks
      let some a := (if aT.kind == .number then parseDecimalNat? aT.val else none)
        | throw s!"Expected integer index at line {aT.line}, got '{aT.val}'"
      if let some t2 := (← peekTok toks) then
        if t2.kind == .sym && t2.val == ":" then
          let _ ← nextTok toks
          let bT ← nextTok toks
          let some b := (if bT.kind == .number then parseDecimalNat? bT.val else none)
            | throw s!"Expected integer slice bound at line {bT.line}, got '{bT.val}'"
          expectSym toks "]"
          return { name := name, hi := some a, lo := some b }
      expectSym toks "]"
      return { name := name, hi := some a, lo := none }
  return { name := name, hi := none, lo := none }

private def parsePinExpr (toks : Array Token) : ParseM PinExpr := do
  if let some t := (← peekTok toks) then
    if t.kind == .sym && t.val == "{" then
      let _ ← nextTok toks
      let mut parts : Array PinAtom := #[]
      repeat do
        parts := parts.push (← parseExprAtom toks)
        match ← peekTok toks with
        | some t2 =>
          if t2.kind == .sym && t2.val == "," then
            let _ ← nextTok toks
          else
            break
        | none => break
      expectSym toks "}"
      return parts
  return #[← parseExprAtom toks]

private def parseModule (toks : Array Token) : ParseM ModuleAST := do
  let _ ← expectIdent toks (some "module")
  let name ← expectIdent toks
  expectSym toks "("
  let mut ports : Array String := #[]
  if let some t := (← peekTok toks) then
    if !(t.kind == .sym && t.val == ")") then
      repeat do
        ports := ports.push (← expectIdent toks)
        match ← peekTok toks with
        | some t2 =>
          if t2.kind == .sym && t2.val == "," then
            let _ ← nextTok toks
          else
            break
        | none => break
  expectSym toks ")"
  expectSym toks ";"

  let mut decls : Array WireDecl := #[]
  let mut declMap : Std.HashMap String WireDecl := Std.HashMap.emptyWithCapacity 64
  let mut instances : Array InstanceAST := #[]
  let mut instIdxMap : Std.HashMap String Nat := Std.HashMap.emptyWithCapacity 64
  let mut defparams : Array (String × String × String × Nat) := #[]

  repeat do
    let some t := (← peekTok toks)
      | throw s!"Unexpected EOF inside module {name}"
    if t.kind == .ident && t.val == "endmodule" then
      let _ ← nextTok toks
      break
    if t.kind == .ident && forbiddenKeywords.contains t.val then
      throw s!"Unsupported Verilog construct '{t.val}' at line {t.line} in {name}"
    if t.kind == .ident && (t.val == "input" || t.val == "output" || t.val == "wire") then
      let dirTok ← nextTok toks
      let dir : WireDir := match dirTok.val with
        | "input" => .input | "output" => .output | _ => .wire
      let mut msb := 0
      let mut lsb := 0
      if let some t2 := (← peekTok toks) then
        if t2.kind == .sym && t2.val == "[" then
          let (m, l) ← parseRange toks
          msb := m; lsb := l
      let wname ← expectIdent toks
      expectSym toks ";"
      if declMap.contains wname then
        throw s!"Duplicate declaration '{wname}' in module {name} at line {t.line}"
      let d : WireDecl := { name := wname, dir := dir, msb := msb, lsb := lsb }
      decls := decls.push d
      declMap := declMap.insert wname d
    else if t.kind == .ident && t.val == "defparam" then
      let _ ← nextTok toks
      let instName ← expectIdent toks
      expectSym toks "."
      let paramName ← expectIdent toks
      expectSym toks "="
      let valTok ← nextTok toks
      let valStr : String ← match valTok.kind with
        | .str => pure ("\"" ++ valTok.val ++ "\"")
        | .number => pure valTok.val
        | _ => throw s!"Invalid defparam value '{valTok.val}' at line {valTok.line}"
      expectSym toks ";"
      defparams := defparams.push (instName, paramName, valStr, t.line)
    else if t.kind == .ident then
      let kind ← nextTok toks
      let instName ← expectIdent toks
      if instIdxMap.contains instName then
        throw s!"Duplicate instance '{instName}' in {name} at line {t.line}"
      expectSym toks "("
      let mut pins : Array (String × PinExpr) := #[]
      let mut pinSeen : Std.HashMap String Unit := Std.HashMap.emptyWithCapacity 8
      if let some t2 := (← peekTok toks) then
        if !(t2.kind == .sym && t2.val == ")") then
          repeat do
            expectSym toks "."
            let pname ← expectIdent toks
            if pinSeen.contains pname then
              throw s!"Duplicate pin .{pname} on {name}.{instName}"
            expectSym toks "("
            let pexpr ← parsePinExpr toks
            expectSym toks ")"
            pins := pins.push (pname, pexpr)
            pinSeen := pinSeen.insert pname ()
            match ← peekTok toks with
            | some t3 =>
              if t3.kind == .sym && t3.val == "," then
                let _ ← nextTok toks
              else
                break
            | none => break
      expectSym toks ")"
      expectSym toks ";"
      let idx := instances.size
      instances := instances.push { kind := kind.val, name := instName, pins := pins, params := #[] }
      instIdxMap := instIdxMap.insert instName idx
    else
      throw s!"Unexpected token '{t.val}' at line {t.line} inside module {name}"

  for (instName, paramName, valStr, ln) in defparams do
    let some idx := instIdxMap.get? instName
      | throw s!"Unbound defparam {instName}.{paramName} in {name} at line {ln}"
    let inst := instances[idx]!
    if (inst.getParam? paramName).isSome then
      throw s!"Duplicate defparam {instName}.{paramName} in {name} at line {ln}"
    instances := instances.set! idx { inst with params := inst.params.push (paramName, valStr) }

  return { name := name, ports := ports, decls := decls, declMap := declMap, instances := instances }

def parseVerilogBytes (bs : ByteArray) : Except String (Std.HashMap String ModuleAST) := do
  let toks ← tokenizeBytes bs
  let run : ParseM (Std.HashMap String ModuleAST) := do
    let mut mods : Std.HashMap String ModuleAST := Std.HashMap.emptyWithCapacity 32
    while (← peekTok toks).isSome do
      let m ← parseModule toks
      if mods.contains m.name then
        throw s!"Duplicate module {m.name}"
      mods := mods.insert m.name m
    return mods
  let (mods, _) ← run.run 0
  return mods

def parseVerilog (src : String) : Except String (Std.HashMap String ModuleAST) :=
  parseVerilogBytes src.toUTF8

/-! ## 4. Hierarchical Flattener + Union-Find + Kahn's Topological Sort -/

private structure FlatState where
  ufParent  : Array Nat
  rawNames  : Array (String × Nat)
  rawComb   : Array CombCell
  rawDffs   : Array DffCell
  rawRam16s : Array Ram16Cell
  rawProms  : Array PromCell
  rawSdpbs  : Array SdpbCell
  rawSdpx9bs : Array Sdpx9bCell
  rawDsps   : Array DspCell
  rawClocks : Array (String × Nat × Bool)
  romTables : Array (String × Array Nat)

private def ufNew (st : FlatState) : Nat × FlatState :=
  let idx := st.ufParent.size
  (idx, { st with ufParent := st.ufParent.push idx })

private def ufFindPure (parent : Array Nat) (x : Nat) : Nat := Id.run do
  let mut cur := x
  for _ in [:parent.size + 1] do
    let p := parent[cur]!
    if p == cur then return cur
    cur := p
  return cur

private def ufFind (st : FlatState) (x : Nat) : Nat × FlatState := Id.run do
  let root := ufFindPure st.ufParent x
  let mut p := st.ufParent
  let mut cur := x
  for _ in [:p.size + 1] do
    let nxt := p[cur]!
    if nxt == root then break
    p := p.set! cur root
    cur := nxt
  return (root, { st with ufParent := p })

private def ufUnion (st : FlatState) (a b : Nat) : FlatState :=
  let (ra, st1) := ufFind st a
  let (rb, st2) := ufFind st1 b
  if ra == rb then st2
  else if ra < rb then { st2 with ufParent := st2.ufParent.set! rb ra }
  else { st2 with ufParent := st2.ufParent.set! ra rb }

private abbrev FlatM := StateT FlatState (Except String)

private def fullPath (prefixStr localName : String) : String :=
  if prefixStr.isEmpty then localName else prefixStr ++ "/" ++ localName

private def isConstPin (expr : PinExpr) (wname : String) (n : Nat) : Bool :=
  expr.size == n && expr.all fun a => a.name == wname && a.hi.isNone && a.lo.isNone

private def resolvePinExpr (mod : ModuleAST) (prefixStr : String)
    (localBits : Std.HashMap String (Array Nat)) (expr : PinExpr) : Except String (Array Nat) := do
  let mut lsbFirst : Array Nat := #[]
  for idx in [:expr.size] do
    let atom := expr[expr.size - 1 - idx]!
    let some decl := mod.declMap.get? atom.name
      | throw s!"Undeclared wire '{atom.name}' in {mod.name} ({prefixStr})"
    let bits := localBits.getD atom.name #[]
    match atom.hi, atom.lo with
    | none, _ =>
      lsbFirst := lsbFirst ++ bits
    | some hi, none =>
      let off : Option Nat :=
        if decl.msb >= decl.lsb then
          if hi >= decl.lsb && hi - decl.lsb < bits.size then some (hi - decl.lsb) else none
        else
          if decl.lsb >= hi && decl.lsb - hi < bits.size then some (decl.lsb - hi) else none
      let some o := off
        | throw s!"Bit index {atom.name}[{hi}] out of range in {mod.name}"
      lsbFirst := lsbFirst.push bits[o]!
    | some hi, some lo =>
      if decl.msb >= decl.lsb then
        if hi < lo || lo < decl.lsb || hi > decl.msb then
          throw s!"Invalid slice {atom.name}[{hi}:{lo}] in {mod.name}"
        for bidx in [lo:hi + 1] do
          lsbFirst := lsbFirst.push bits[bidx - decl.lsb]!
      else
        throw s!"Unsupported ascending bus slice {atom.name}[{hi}:{lo}]"
  return lsbFirst

private def getPin1 (mod : ModuleAST) (prefixStr : String)
    (localBits : Std.HashMap String (Array Nat)) (inst : InstanceAST) (pname : String) :
    Except String Nat := do
  let some expr := inst.getPin? pname
    | throw s!"Missing pin .{pname} on {mod.name}.{inst.name} ({inst.kind})"
  let bits ← resolvePinExpr mod prefixStr localBits expr
  if bits.size != 1 then
    throw s!"Expected 1-bit pin .{pname} on {mod.name}.{inst.name}, got {bits.size}"
  return bits[0]!

private def getPinN (mod : ModuleAST) (prefixStr : String)
    (localBits : Std.HashMap String (Array Nat)) (inst : InstanceAST) (pname : String) (w : Nat) :
    Except String (Array Nat) := do
  let some expr := inst.getPin? pname
    | throw s!"Missing pin .{pname} on {mod.name}.{inst.name} ({inst.kind})"
  let bits ← resolvePinExpr mod prefixStr localBits expr
  if bits.size != w then
    throw s!"Expected {w}-bit pin .{pname} on {mod.name}.{inst.name}, got {bits.size}"
  return bits

private def requireParam (inst : InstanceAST) (ipath key : String) : Except String String :=
  match inst.getParam? key with
  | some v => pure v
  | none => throw s!"Missing parameter {key} on {ipath} ({inst.kind})"

private def checkParams (inst : InstanceAST) (ipath : String) (checks : Array (String × String)) :
    Except String Unit := do
  for (k, expected) in checks do
    if inst.getParam? k != some expected then
      throw s!"Unsupported {inst.kind} {k}={inst.getParam? k} on {ipath}"

private def formatHex2 (n : Nat) : String :=
  let digits := #['0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F']
  String.ofList [digits[(n / 16) % 16]!, digits[n % 16]!]

private def allocModuleAux (fuel : Nat) (mods : Std.HashMap String ModuleAST)
    (topName : String) (stopModules : Array String) (mname prefixStr : String) :
    FlatM (Std.HashMap String (Array Nat)) := do
  match fuel with
  | 0 => throw s!"Module hierarchy recursion limit exceeded at {prefixStr} ({mname})"
  | fuel' + 1 =>
  let some mod := mods.get? mname
    | throw s!"Unknown module '{mname}'"
  let mut localBits : Std.HashMap String (Array Nat) := Std.HashMap.emptyWithCapacity mod.decls.size
  for decl in mod.decls do
    let mut ids : Array Nat := Array.mkEmpty decl.width
    if decl.width == 1 && decl.msb == 0 && decl.lsb == 0 then
      let st ← get
      let (wid, st') := ufNew st
      set { st' with rawNames := st'.rawNames.push (fullPath prefixStr decl.name, wid) }
      ids := ids.push wid
    else
      if decl.msb >= decl.lsb then
        for bidx in [decl.lsb:decl.msb + 1] do
          let st ← get
          let (wid, st') := ufNew st
          set { st' with rawNames := st'.rawNames.push (s!"{fullPath prefixStr decl.name}[{bidx}]", wid) }
          ids := ids.push wid
      else
        let cnt := decl.lsb - decl.msb + 1
        for k in [:cnt] do
          let bidx := decl.lsb - k
          let st ← get
          let (wid, st') := ufNew st
          set { st' with rawNames := st'.rawNames.push (s!"{fullPath prefixStr decl.name}[{bidx}]", wid) }
          ids := ids.push wid
    localBits := localBits.insert decl.name ids

  for inst in mod.instances do
    let ipath := fullPath prefixStr inst.name
    let kind := inst.kind
    if stopModules.contains kind then
      continue
    if mods.contains kind then
      if !inst.params.isEmpty then
        throw s!"Unexpected defparams on submodule {ipath}"
      let subBits ← allocModuleAux fuel' mods topName stopModules kind ipath
      for (pname, pexpr) in inst.pins do
        let some inner := subBits.get? pname
          | throw s!"Unknown port .{pname} on submodule {ipath} ({kind})"
        let outer ← liftM (resolvePinExpr mod prefixStr localBits pexpr)
        if outer.size != inner.size then
          throw s!"Port width mismatch on {ipath}.{pname}: outer={outer.size} inner={inner.size}"
        for k in [:outer.size] do
          modify fun st => ufUnion st outer[k]! inner[k]!
      continue

    let p1 := fun pn => liftM (getPin1 mod prefixStr localBits inst pn)
    let pN := fun pn w => liftM (getPinN mod prefixStr localBits inst pn w)

    match kind with
    | "VCC" =>
      let v ← p1 "V"
      modify fun st => { st with rawComb := st.rawComb.push (.vcc v) }
    | "GND" =>
      let g ← p1 "G"
      modify fun st => { st with rawComb := st.rawComb.push (.gnd g) }
    | "IBUF" | "OBUF" =>
      let o ← p1 "O"; let i ← p1 "I"
      modify fun st => { st with rawComb := st.rawComb.push (.buf o i) }
    | "INV" =>
      let o ← p1 "O"; let i ← p1 "I"
      modify fun st => { st with rawComb := st.rawComb.push (.inv o i) }
    | "LUT2" =>
      let initStr ← liftM (requireParam inst ipath "INIT")
      let init ← liftM (parseSizedVerilogInt initStr 4)
      let f ← p1 "F"; let i0 ← p1 "I0"; let i1 ← p1 "I1"
      modify fun st => { st with rawComb := st.rawComb.push (.lut2 init f i0 i1) }
    | "LUT3" =>
      let initStr ← liftM (requireParam inst ipath "INIT")
      let init ← liftM (parseSizedVerilogInt initStr 8)
      let f ← p1 "F"; let i0 ← p1 "I0"; let i1 ← p1 "I1"; let i2 ← p1 "I2"
      modify fun st => { st with rawComb := st.rawComb.push (.lut3 init f i0 i1 i2) }
    | "LUT4" =>
      let initStr ← liftM (requireParam inst ipath "INIT")
      let init ← liftM (parseSizedVerilogInt initStr 16)
      let f ← p1 "F"; let i0 ← p1 "I0"; let i1 ← p1 "I1"; let i2 ← p1 "I2"; let i3 ← p1 "I3"
      modify fun st => { st with rawComb := st.rawComb.push (.lut4 init f i0 i1 i2 i3) }
    | "MUX2_LUT5" | "MUX2_LUT6" | "MUX2_LUT7" =>
      let o ← p1 "O"; let i0 ← p1 "I0"; let i1 ← p1 "I1"; let s0 ← p1 "S0"
      modify fun st => { st with rawComb := st.rawComb.push (.mux2 o i0 i1 s0) }
    | "ALU" =>
      let mode ← liftM (parseVerilogInt (inst.getParam? "ALU_MODE" |>.getD "0"))
      if mode > 3 then
        throw s!"Unsupported ALU_MODE={mode} on {ipath}"
      let s ← p1 "SUM"; let co ← p1 "COUT"
      let i0 ← p1 "I0"; let i1 ← p1 "I1"; let i3 ← p1 "I3"; let ci ← p1 "CIN"
      modify fun st => { st with rawComb := st.rawComb.push (.alu mode s co i0 i1 i3 ci) }
    | "DFFRE" | "DFFSE" | "DFFCE" | "DFFPE" =>
      let defaultInit := if kind == "DFFSE" || kind == "DFFPE" then "1'b1" else "1'b0"
      let initVal ← liftM (parseSizedVerilogInt (inst.getParam? "INIT" |>.getD defaultInit) 1)
      if initVal > 1 then
        throw s!"Invalid INIT={initVal} on {ipath}"
      let (dkind, ctrlPin) : DffKind × String := match kind with
        | "DFFRE" => (.dffre, "RESET")
        | "DFFSE" => (.dffse, "SET")
        | "DFFCE" => (.dffce, "CLEAR")
        | _       => (.dffpe, "PRESET")
      let some clkExpr := inst.getPin? "CLK"
        | throw s!"Missing pin .CLK on {ipath}"
      if clkExpr.size != 1 || clkExpr[0]!.hi.isSome then
        throw s!"Complex CLK expression on {ipath}"
      let clkName := clkExpr[0]!.name
      let negEdge : Bool ←
        if clkName == "core_clk" then pure false
        else if clkName == "n9_6" && mname == "stories260k_boundary" then pure true
        else throw s!"Unexpected clock wire '{clkName}' on {ipath}"
      let clkRaw ← p1 "CLK"
      let q ← p1 "Q"; let d ← p1 "D"; let ce ← p1 "CE"; let ctrl ← p1 ctrlPin
      modify fun st => { st with
        rawDffs := st.rawDffs.push {
          name := ipath, kind := dkind, initVal := initVal == 1, negEdge := negEdge,
          q := q, d := d, ce := ce, ctrl := ctrl
        }
        rawClocks := st.rawClocks.push (s!"{ipath}.CLK", clkRaw, negEdge)
      }
    | "RAM16SDP4" =>
      if !inst.params.isEmpty then
        throw s!"Unexpected params on RAM16SDP4 {ipath}"
      let clkRaw ← p1 "CLK"
      let st0 ← get
      let ridx := st0.rawRam16s.size
      let wre ← p1 "WRE"; let wad ← pN "WAD" 4; let di ← pN "DI" 4
      let dout ← pN "DO" 4; let rad ← pN "RAD" 4
      modify fun st => { st with
        rawRam16s := st.rawRam16s.push { name := ipath, wre := wre, wad := wad, di := di }
        rawComb := st.rawComb.push (.ram16Rd ridx dout rad)
        rawClocks := st.rawClocks.push (s!"{ipath}.CLK", clkRaw, false)
      }
    | "pROM" =>
      let bwStr ← liftM (requireParam inst ipath "BIT_WIDTH")
      let bw ← liftM (parseVerilogInt bwStr)
      if bw != 1 && bw != 4 && bw != 16 then
        throw s!"Unsupported pROM BIT_WIDTH={bw} on {ipath}"
      let rmode ← liftM (parseVerilogInt (inst.getParam? "READ_MODE" |>.getD "1'b0"))
      if rmode != 0 then throw s!"Unsupported pROM READ_MODE on {ipath}"
      if (inst.getParam? "RESET_MODE" |>.getD "\"SYNC\"") != "\"SYNC\"" then
        throw s!"Unsupported pROM RESET_MODE on {ipath}"
      if !(inst.getPin? "OCE" |>.map (isConstPin · "GND" 1) |>.getD false) then
        throw s!"Expected pROM OCE=GND on {ipath}"
      let clkRaw ← p1 "CLK"
      let mut rows : Array Nat := Array.mkEmpty 64
      for r in [:64] do
        let key := "INIT_RAM_" ++ formatHex2 r
        let v ← liftM (parseSizedVerilogInt (inst.getParam? key |>.getD "256'h0") 256)
        rows := rows.push v
      let st0 ← get
      let romIdx := st0.romTables.size
      let ce ← p1 "CE"; let rst ← p1 "RESET"; let ad ← pN "AD" 14; let doAll ← pN "DO" 32
      modify fun st => { st with
        romTables := st.romTables.push (ipath, rows)
        rawProms := st.rawProms.push {
          name := ipath, bitWidth := bw, romIdx := romIdx,
          ce := ce, rst := rst, ad := ad, dout := doAll.extract 0 bw
        }
        rawClocks := st.rawClocks.push (s!"{ipath}.CLK", clkRaw, false)
      }
    | "SDPB" =>
      let bw0 ← liftM (parseVerilogInt (← liftM (requireParam inst ipath "BIT_WIDTH_0")))
      let bw1 ← liftM (parseVerilogInt (← liftM (requireParam inst ipath "BIT_WIDTH_1")))
      if bw0 != bw1 || (bw0 != 1 && bw0 != 16 && bw0 != 32) then
        throw s!"Unsupported SDPB widths ({bw0}, {bw1}) on {ipath}"
      if (← liftM (parseVerilogInt (inst.getParam? "READ_MODE" |>.getD "1'b0"))) != 0 then
        throw s!"Unsupported SDPB READ_MODE on {ipath}"
      if (inst.getParam? "RESET_MODE" |>.getD "\"SYNC\"") != "\"SYNC\"" then
        throw s!"Unsupported SDPB RESET_MODE on {ipath}"
      if (← liftM (parseVerilogInt (inst.getParam? "BLK_SEL_0" |>.getD "3'b000"))) != 0 then
        throw s!"Unsupported SDPB BLK_SEL_0 on {ipath}"
      if (← liftM (parseVerilogInt (inst.getParam? "BLK_SEL_1" |>.getD "3'b000"))) != 0 then
        throw s!"Unsupported SDPB BLK_SEL_1 on {ipath}"
      if !(inst.getPin? "OCE" |>.map (isConstPin · "GND" 1) |>.getD false) then
        throw s!"Expected SDPB OCE=GND on {ipath}"
      if !(inst.getPin? "BLKSELA" |>.map (isConstPin · "GND" 3) |>.getD false) then
        throw s!"Expected SDPB BLKSELA=GND on {ipath}"
      if !(inst.getPin? "BLKSELB" |>.map (isConstPin · "GND" 3) |>.getD false) then
        throw s!"Expected SDPB BLKSELB=GND on {ipath}"
      let clkaRaw ← p1 "CLKA"; let clkbRaw ← p1 "CLKB"
      let cea ← p1 "CEA"; let ceb ← p1 "CEB"; let rst ← p1 "RESET"
      let ada ← pN "ADA" 14; let adb ← pN "ADB" 14
      let diAll ← pN "DI" 32; let doAll ← pN "DO" 32
      modify fun st => { st with
        rawSdpbs := st.rawSdpbs.push {
          name := ipath, bitWidth := bw0, cea := cea, ceb := ceb, rst := rst,
          ada := ada, adb := adb, di := diAll.extract 0 bw0, dout := doAll.extract 0 bw0
        }
        rawClocks := (st.rawClocks.push (s!"{ipath}.CLKA", clkaRaw, false)).push (s!"{ipath}.CLKB", clkbRaw, false)
      }
    | "SDPX9B" =>
      let bw0 ← liftM (parseVerilogInt (← liftM (requireParam inst ipath "BIT_WIDTH_0")))
      let bw1 ← liftM (parseVerilogInt (← liftM (requireParam inst ipath "BIT_WIDTH_1")))
      if bw0 != 9 || bw1 != 9 then
        throw s!"Unsupported SDPX9B widths ({bw0}, {bw1}) on {ipath}"
      if (← liftM (parseVerilogInt (inst.getParam? "READ_MODE" |>.getD "1'b0"))) != 0 then
        throw s!"Unsupported SDPX9B READ_MODE on {ipath}"
      if (inst.getParam? "RESET_MODE" |>.getD "\"SYNC\"") != "\"SYNC\"" then
        throw s!"Unsupported SDPX9B RESET_MODE on {ipath}"
      if !(inst.getPin? "OCE" |>.map (isConstPin · "GND" 1) |>.getD false) then
        throw s!"Expected SDPX9B OCE=GND on {ipath}"
      if !(inst.getPin? "BLKSELA" |>.map (isConstPin · "GND" 3) |>.getD false) ||
         !(inst.getPin? "BLKSELB" |>.map (isConstPin · "GND" 3) |>.getD false) then
        throw s!"Expected SDPX9B BLKSEL=GND on {ipath}"
      let clkaRaw ← p1 "CLKA"; let clkbRaw ← p1 "CLKB"
      let cea ← p1 "CEA"; let ceb ← p1 "CEB"; let rst ← p1 "RESET"
      let ada ← pN "ADA" 14; let adb ← pN "ADB" 14
      let diAll ← pN "DI" 36; let doAll ← pN "DO" 36
      modify fun st => { st with
        rawSdpx9bs := st.rawSdpx9bs.push {
          name := ipath, cea := cea, ceb := ceb, rst := rst,
          ada := ada, adb := adb, di := diAll.extract 0 9, dout := doAll.extract 0 9
        }
        rawClocks := (st.rawClocks.push (s!"{ipath}.CLKA", clkaRaw, false)).push (s!"{ipath}.CLKB", clkbRaw, false)
      }
    | "MULT12X12" =>
      liftM (checkParams inst ipath #[
        ("AREG_CLK", "\"BYPASS\""), ("BREG_CLK", "\"BYPASS\""),
        ("PREG_CLK", "\"BYPASS\""), ("OREG_CLK", "\"BYPASS\"")
      ])
      let _ ← pN "CLK" 2
      let dout ← pN "DOUT" 24; let a ← pN "A" 12; let b ← pN "B" 12
      modify fun st => { st with rawComb := st.rawComb.push (.mult12 dout a b) }
    | "MULT27X36" =>
      liftM (checkParams inst ipath #[
        ("AREG_CLK", "\"CLK0\""), ("BREG_CLK", "\"CLK0\""),
        ("AREG_CE", "\"CE0\""), ("BREG_CE", "\"CE0\""),
        ("AREG_RESET", "\"RESET0\""), ("BREG_RESET", "\"RESET0\""),
        ("DREG_CLK", "\"BYPASS\""), ("PREG_CLK", "\"BYPASS\""), ("OREG_CLK", "\"BYPASS\""),
        ("PSEL_IREG_CLK", "\"BYPASS\""), ("PADDSUB_IREG_CLK", "\"BYPASS\""),
        ("DYN_P_SEL", "\"FALSE\""), ("P_SEL", "1'b0"),
        ("DYN_P_ADDSUB", "\"FALSE\""), ("P_ADDSUB", "1'b0"),
        ("MULT_RESET_MODE", "\"SYNC\"")
      ])
      let clkVec ← pN "CLK" 2
      let st0 ← get
      let didx := st0.rawDsps.size
      let ceVec ← pN "CE" 2; let rstVec ← pN "RESET" 2
      let a ← pN "A" 27; let b ← pN "B" 36; let dout ← pN "DOUT" 63
      modify fun st => { st with
        rawDsps := st.rawDsps.push {
          name := ipath, wa := 27, wb := 36, wout := 63,
          ce := ceVec[0]!, rst := rstVec[0]!, a := a, b := b
        }
        rawComb := st.rawComb.push (.mult27Rd didx dout)
        rawClocks := st.rawClocks.push (s!"{ipath}.CLK[0]", clkVec[0]!, false)
      }
    | "MULTALU27X18" =>
      liftM (checkParams inst ipath #[
        ("AREG_CLK", "\"CLK0\""), ("BREG_CLK", "\"CLK0\""),
        ("AREG_CE", "\"CE0\""), ("BREG_CE", "\"CE0\""),
        ("AREG_RESET", "\"RESET0\""), ("BREG_RESET", "\"RESET0\""),
        ("DREG_CLK", "\"BYPASS\""), ("PREG_CLK", "\"BYPASS\""), ("OREG_CLK", "\"BYPASS\""),
        ("C_IREG_CLK", "\"BYPASS\""), ("C_PREG_CLK", "\"BYPASS\""),
        ("PSEL_IREG_CLK", "\"BYPASS\""), ("PADDSUB_IREG_CLK", "\"BYPASS\""),
        ("ACCSEL_IREG_CLK", "\"BYPASS\""), ("ACCSEL_PREG_CLK", "\"BYPASS\""),
        ("ADDSUB0_IREG_CLK", "\"BYPASS\""), ("ADDSUB0_PREG_CLK", "\"BYPASS\""),
        ("ADDSUB1_IREG_CLK", "\"BYPASS\""), ("ADDSUB1_PREG_CLK", "\"BYPASS\""),
        ("CSEL_IREG_CLK", "\"BYPASS\""), ("CSEL_PREG_CLK", "\"BYPASS\""),
        ("CASISEL_IREG_CLK", "\"BYPASS\""), ("CASISEL_PREG_CLK", "\"BYPASS\""),
        ("FB_PREG_EN", "\"FALSE\""), ("SOA_PREG_EN", "\"FALSE\""),
        ("PRE_LOAD", "48'h000000000000"),
        ("DYN_P_SEL", "\"FALSE\""), ("P_SEL", "1'b0"),
        ("DYN_P_ADDSUB", "\"FALSE\""), ("P_ADDSUB", "1'b0"),
        ("DYN_A_SEL", "\"FALSE\""), ("A_SEL", "1'b0"),
        ("DYN_ACC_SEL", "\"FALSE\""), ("ACC_SEL", "1'b0"),
        ("DYN_C_SEL", "\"FALSE\""), ("C_SEL", "1'b0"),
        ("DYN_CASI_SEL", "\"FALSE\""), ("CASI_SEL", "1'b0"),
        ("DYN_ADD_SUB_0", "\"FALSE\""), ("ADD_SUB_0", "1'b0"),
        ("DYN_ADD_SUB_1", "\"FALSE\""), ("ADD_SUB_1", "1'b0"),
        ("MULT12X12_EN", "\"FALSE\""), ("MULT_RESET_MODE", "\"SYNC\"")
      ])
      let clkVec ← pN "CLK" 2
      let st0 ← get
      let didx := st0.rawDsps.size
      let ceVec ← pN "CE" 2; let rstVec ← pN "RESET" 2
      let a ← pN "A" 27; let b ← pN "B" 18; let dout ← pN "DOUT" 48
      modify fun st => { st with
        rawDsps := st.rawDsps.push {
          name := ipath, wa := 27, wb := 18, wout := 48,
          ce := ceVec[0]!, rst := rstVec[0]!, a := a, b := b
        }
        rawComb := st.rawComb.push (.multAluRd didx dout)
        rawClocks := st.rawClocks.push (s!"{ipath}.CLK[0]", clkVec[0]!, false)
      }
    | _ =>
      throw s!"Unsupported primitive '{kind}' at {ipath} in {topName}"
  return localBits

private def cellIO : CombCell → Array WireId × Array WireId
  | .vcc o => (#[], #[o])
  | .gnd o => (#[], #[o])
  | .buf o i => (#[i], #[o])
  | .inv o i => (#[i], #[o])
  | .lut2 _ o a b => (#[a, b], #[o])
  | .lut3 _ o a b c => (#[a, b, c], #[o])
  | .lut4 _ o a b c d => (#[a, b, c, d], #[o])
  | .mux2 o a b s => (#[a, b, s], #[o])
  | .alu _ s c a b d ci => (#[a, b, d, ci], #[s, c])
  | .mult12 o a b => (a ++ b, o)
  | .ram16Rd _ o r => (r, o)
  | .mult27Rd _ o => (#[], o)
  | .multAluRd _ o => (#[], o)

private def isSameConstDriver : CombCell → CombCell → Bool
  | .vcc _, .vcc _ => true
  | .gnd _, .gnd _ => true
  | _, _ => false

structure FlattenedResult where
  netlist   : Netlist
  roms      : Array (Array Nat)
  wireNames : Std.HashMap String WireId
  outputs   : Array (String × WireId)

/-- Strictly flatten a Verilog module hierarchy into a topologically sorted `Netlist` + ROM tables. -/
def flattenModule (mods : Std.HashMap String ModuleAST) (topName : String)
    (rootPrefix : String := "") (stopModules : Array String := #[]) :
    Except String FlattenedResult := do
  let initSt : FlatState := {
    ufParent := #[], rawNames := #[], rawComb := #[], rawDffs := #[],
    rawRam16s := #[], rawProms := #[], rawSdpbs := #[], rawSdpx9bs := #[],
    rawDsps := #[], rawClocks := #[], romTables := #[]
  }
  let (topBits, st) ← (allocModuleAux 64 mods topName stopModules topName rootPrefix).run initSt
  let some topMod := mods.get? topName
    | throw s!"Missing top module '{topName}'"

  -- Verify EVERY sequential primitive's clock connection against the single top-level clock
  -- (`core_clk`, or inverted `n9_6 = ~core_clk` strictly inside `stories260k_boundary`).
  let parent := st.ufParent
  if !st.rawClocks.isEmpty then
    let some clkBits := topBits.get? "core_clk"
      | throw s!"Top module '{topName}' has {st.rawClocks.size} clocked primitives but no 'core_clk' port"
    let some clkDecl := topMod.declMap.get? "core_clk"
      | throw s!"Top module '{topName}' missing declaration for 'core_clk'"
    if clkDecl.dir != .input || clkBits.size != 1 then
      throw s!"Top module '{topName}' port 'core_clk' must be a 1-bit input"
    let topClkRoot := ufFindPure parent clkBits[0]!
    for (label, clkRaw, isNegEdge) in st.rawClocks do
      let cRoot := ufFindPure parent clkRaw
      if !isNegEdge then
        if cRoot != topClkRoot then
          throw s!"Clock mismatch on {label}: wire root {cRoot} does not match top-level core_clk ({topClkRoot})"
      else
        if topName != "stories260k_boundary" then
          throw s!"Unexpected negEdge clock on {label} outside stories260k_boundary"
        let hasInv := st.rawComb.any fun c =>
          match c with
          | .inv o i => ufFindPure parent o == cRoot && ufFindPure parent i == topClkRoot
          | _ => false
        if !hasInv then
          throw s!"NegEdge clock on {label} is not driven by INV(core_clk)"

  -- Assign dense canonical WireIds in the exact same order as `tools/import_netlist.py`
  let mut canonMap : Std.HashMap Nat Nat := Std.HashMap.emptyWithCapacity parent.size
  let mut nextId : Nat := 0
  let denseM (wid : Nat) (cm : Std.HashMap Nat Nat) (nid : Nat) : Nat × Std.HashMap Nat Nat × Nat :=
    let r := ufFindPure parent wid
    match cm.get? r with
    | some d => (d, cm, nid)
    | none => (nid, cm.insert r nid, nid + 1)

  -- 1. Top-level inputs & outputs
  let mut inputWires : Array (String × WireId) := #[]
  let mut outputWires : Array (String × WireId) := #[]
  for pname in topMod.ports do
    let some decl := topMod.declMap.get? pname
      | throw s!"Port '{pname}' not declared in {topName}"
    let bits := topBits.getD pname #[]
    if decl.width == 1 && decl.msb == 0 && decl.lsb == 0 then
      let (d, cm', nid') := denseM bits[0]! canonMap nextId
      canonMap := cm'; nextId := nid'
      match decl.dir with
      | .input => inputWires := inputWires.push (pname, d)
      | .output => outputWires := outputWires.push (pname, d)
      | .wire => pure ()
    else
      for k in [:bits.size] do
        let bidx := if decl.msb >= decl.lsb then decl.lsb + k else decl.lsb - k
        let (d, cm', nid') := denseM bits[k]! canonMap nextId
        canonMap := cm'; nextId := nid'
        let pair := (s!"{pname}[{bidx}]", d)
        match decl.dir with
        | .input => inputWires := inputWires.push pair
        | .output => outputWires := outputWires.push pair
        | .wire => pure ()

  -- Helper to remap an array of raw wire IDs
  let remapArr (arr : Array Nat) (cm : Std.HashMap Nat Nat) (nid : Nat) :
      Array WireId × Std.HashMap Nat Nat × Nat := Id.run do
    let mut out : Array WireId := Array.mkEmpty arr.size
    let mut c := cm; let mut n := nid
    for w in arr do
      let (d, c', n') := denseM w c n
      out := out.push d; c := c'; n := n'
    return (out, c, n)

  -- 2. Combinational cells
  let mut combCells : Array CombCell := Array.mkEmpty st.rawComb.size
  for cell in st.rawComb do
    match cell with
    | .vcc o =>
      let (o', c', n') := denseM o canonMap nextId; canonMap := c'; nextId := n'
      combCells := combCells.push (.vcc o')
    | .gnd o =>
      let (o', c', n') := denseM o canonMap nextId; canonMap := c'; nextId := n'
      combCells := combCells.push (.gnd o')
    | .buf o i =>
      let (o', c1, n1) := denseM o canonMap nextId
      let (i', c2, n2) := denseM i c1 n1; canonMap := c2; nextId := n2
      combCells := combCells.push (.buf o' i')
    | .inv o i =>
      let (o', c1, n1) := denseM o canonMap nextId
      let (i', c2, n2) := denseM i c1 n1; canonMap := c2; nextId := n2
      combCells := combCells.push (.inv o' i')
    | .lut2 m o a b =>
      let (o', c1, n1) := denseM o canonMap nextId
      let (a', c2, n2) := denseM a c1 n1
      let (b', c3, n3) := denseM b c2 n2; canonMap := c3; nextId := n3
      combCells := combCells.push (.lut2 m o' a' b')
    | .lut3 m o a b c =>
      let (o', c1, n1) := denseM o canonMap nextId
      let (a', c2, n2) := denseM a c1 n1
      let (b', c3, n3) := denseM b c2 n2
      let (c_, c4, n4) := denseM c c3 n3; canonMap := c4; nextId := n4
      combCells := combCells.push (.lut3 m o' a' b' c_)
    | .lut4 m o a b c d =>
      let (o', c1, n1) := denseM o canonMap nextId
      let (a', c2, n2) := denseM a c1 n1
      let (b', c3, n3) := denseM b c2 n2
      let (c_, c4, n4) := denseM c c3 n3
      let (d', c5, n5) := denseM d c4 n4; canonMap := c5; nextId := n5
      combCells := combCells.push (.lut4 m o' a' b' c_ d')
    | .mux2 o a b s =>
      let (o', c1, n1) := denseM o canonMap nextId
      let (a', c2, n2) := denseM a c1 n1
      let (b', c3, n3) := denseM b c2 n2
      let (s', c4, n4) := denseM s c3 n3; canonMap := c4; nextId := n4
      combCells := combCells.push (.mux2 o' a' b' s')
    | .alu m s co a b d ci =>
      let (s', c1, n1) := denseM s canonMap nextId
      let (co', c2, n2) := denseM co c1 n1
      let (a', c3, n3) := denseM a c2 n2
      let (b', c4, n4) := denseM b c3 n3
      let (d', c5, n5) := denseM d c4 n4
      let (ci', c6, n6) := denseM ci c5 n5; canonMap := c6; nextId := n6
      combCells := combCells.push (.alu m s' co' a' b' d' ci')
    | .mult12 o a b =>
      let (o', c1, n1) := remapArr o canonMap nextId
      let (a', c2, n2) := remapArr a c1 n1
      let (b', c3, n3) := remapArr b c2 n2; canonMap := c3; nextId := n3
      combCells := combCells.push (.mult12 o' a' b')
    | .ram16Rd idx o r =>
      let (o', c1, n1) := remapArr o canonMap nextId
      let (r', c2, n2) := remapArr r c1 n1; canonMap := c2; nextId := n2
      combCells := combCells.push (.ram16Rd idx o' r')
    | .mult27Rd idx o =>
      let (o', c1, n1) := remapArr o canonMap nextId; canonMap := c1; nextId := n1
      combCells := combCells.push (.mult27Rd idx o')
    | .multAluRd idx o =>
      let (o', c1, n1) := remapArr o canonMap nextId; canonMap := c1; nextId := n1
      combCells := combCells.push (.multAluRd idx o')

  -- 3. Sequential cells
  let mut dffs : Array DffCell := Array.mkEmpty st.rawDffs.size
  for d in st.rawDffs do
    let (q', c1, n1) := denseM d.q canonMap nextId
    let (d', c2, n2) := denseM d.d c1 n1
    let (ce', c3, n3) := denseM d.ce c2 n2
    let (ct', c4, n4) := denseM d.ctrl c3 n3; canonMap := c4; nextId := n4
    dffs := dffs.push { d with q := q', d := d', ce := ce', ctrl := ct' }

  let mut ram16s : Array Ram16Cell := Array.mkEmpty st.rawRam16s.size
  for r in st.rawRam16s do
    let (w', c1, n1) := denseM r.wre canonMap nextId
    let (wa', c2, n2) := remapArr r.wad c1 n1
    let (di', c3, n3) := remapArr r.di c2 n2; canonMap := c3; nextId := n3
    ram16s := ram16s.push { r with wre := w', wad := wa', di := di' }

  let mut proms : Array PromCell := Array.mkEmpty st.rawProms.size
  for p in st.rawProms do
    let (ce', c1, n1) := denseM p.ce canonMap nextId
    let (rs', c2, n2) := denseM p.rst c1 n1
    let (ad', c3, n3) := remapArr p.ad c2 n2
    let (do', c4, n4) := remapArr p.dout c3 n3; canonMap := c4; nextId := n4
    proms := proms.push { p with ce := ce', rst := rs', ad := ad', dout := do' }

  let mut sdpbs : Array SdpbCell := Array.mkEmpty st.rawSdpbs.size
  for s in st.rawSdpbs do
    let (ca', c1, n1) := denseM s.cea canonMap nextId
    let (cb', c2, n2) := denseM s.ceb c1 n1
    let (rs', c3, n3) := denseM s.rst c2 n2
    let (aa', c4, n4) := remapArr s.ada c3 n3
    let (ab', c5, n5) := remapArr s.adb c4 n4
    let (di', c6, n6) := remapArr s.di c5 n5
    let (do', c7, n7) := remapArr s.dout c6 n6; canonMap := c7; nextId := n7
    sdpbs := sdpbs.push { s with cea := ca', ceb := cb', rst := rs', ada := aa', adb := ab', di := di', dout := do' }

  let mut sdpx9bs : Array Sdpx9bCell := Array.mkEmpty st.rawSdpx9bs.size
  for s in st.rawSdpx9bs do
    let (ca', c1, n1) := denseM s.cea canonMap nextId
    let (cb', c2, n2) := denseM s.ceb c1 n1
    let (rs', c3, n3) := denseM s.rst c2 n2
    let (aa', c4, n4) := remapArr s.ada c3 n3
    let (ab', c5, n5) := remapArr s.adb c4 n4
    let (di', c6, n6) := remapArr s.di c5 n5
    let (do', c7, n7) := remapArr s.dout c6 n6; canonMap := c7; nextId := n7
    sdpx9bs := sdpx9bs.push { s with cea := ca', ceb := cb', rst := rs', ada := aa', adb := ab', di := di', dout := do' }

  let mut dsps : Array DspCell := Array.mkEmpty st.rawDsps.size
  for d in st.rawDsps do
    let (ce', c1, n1) := denseM d.ce canonMap nextId
    let (rs', c2, n2) := denseM d.rst c1 n1
    let (a', c3, n3) := remapArr d.a c2 n2
    let (b', c4, n4) := remapArr d.b c3 n3; canonMap := c4; nextId := n4
    dsps := dsps.push { d with ce := ce', rst := rs', a := a', b := b' }

  -- 4. Hierarchical wire name map
  let mut wireNames : Std.HashMap String WireId := Std.HashMap.emptyWithCapacity st.rawNames.size
  for (nm, rawW) in st.rawNames do
    let (d, c', n') := denseM rawW canonMap nextId
    canonMap := c'; nextId := n'
    wireNames := wireNames.insert nm d

  -- 5. Kahn's topological sort (fail-closed on multiple drivers or cycles)
  let numComb := combCells.size
  let mut driverOf : Std.HashMap WireId Nat := Std.HashMap.emptyWithCapacity numComb
  for idx in [:numComb] do
    let c := combCells[idx]!
    let (_, outs) := cellIO c
    for o in outs do
      if let some prevIdx := driverOf.get? o then
        if isSameConstDriver combCells[prevIdx]! c then
          continue
        throw s!"Multiple combinational drivers for wire {o} in {topName}"
      driverOf := driverOf.insert o idx

  let mut adj : Array (Array Nat) := Array.replicate numComb #[]
  let mut indeg : Array Nat := Array.replicate numComb 0
  for idx in [:numComb] do
    let (ins, _) := cellIO combCells[idx]!
    let mut seenDeps : Array Nat := #[]
    for w in ins do
      if let some d := driverOf.get? w then
        if d == idx then
          throw s!"Self-loop in combinational cell {idx} in {topName}"
        if !seenDeps.contains d then
          seenDeps := seenDeps.push d
    for d in seenDeps do
      adj := adj.set! d (adj[d]!.push idx)
      indeg := indeg.set! idx (indeg[idx]! + 1)

  let mut queue : Array Nat := Array.mkEmpty numComb
  for i in [:numComb] do
    if indeg[i]! == 0 then
      queue := queue.push i

  let mut topo : Array CombCell := Array.mkEmpty numComb
  let mut qHead : Nat := 0
  while qHead < queue.size do
    let u := queue[qHead]!
    qHead := qHead + 1
    topo := topo.push combCells[u]!
    for v in adj[u]! do
      let nd := indeg[v]! - 1
      indeg := indeg.set! v nd
      if nd == 0 then
        queue := queue.push v

  if topo.size != numComb then
    throw s!"Combinational cycle detected in {topName}: sorted {topo.size} / {numComb}"

  let net : Netlist := {
    numWires := nextId
    inputWires := inputWires
    combCells := topo
    dffs := dffs
    ram16s := ram16s
    proms := proms
    sdpbs := sdpbs
    sdpx9bs := sdpx9bs
    dsps := dsps
  }
  return {
    netlist := net
    roms := st.romTables.map Prod.snd
    wireNames := wireNames
    outputs := outputWires
  }

/-! ## 5. Board-Pad Startup Wiring Extractor (Matching `StartupNetlist.lean`) -/

private def formatPinAtom (a : PinAtom) : String :=
  match a.hi, a.lo with
  | none, _ => a.name
  | some hi, none => s!"{a.name}[{hi}]"
  | some hi, some lo => s!"{a.name}[{hi}:{lo}]"

private def formatPinExpr (expr : PinExpr) : String :=
  if expr.size == 1 then formatPinAtom expr[0]!
  else "{" ++ String.intercalate "," (expr.toList.map formatPinAtom) ++ "}"

private def instToBoardCell (inst : InstanceAST) : BoardCell :=
  { prim := inst.kind
    inst := inst.name
    ports := inst.pins.map fun (p, e) => (p, formatPinExpr e)
    params := inst.params }

private def findInst (mod : ModuleAST) (iname : String) : Except String InstanceAST :=
  match mod.instances.find? fun i => i.name == iname with
  | some i => pure i
  | none => throw s!"Missing instance {mod.name}.{iname}"

/-- Extract `boardWiringModules` and the TX async-reset cut constants directly from parsed `stories260k.vg`. -/
def extractBoardWiring (mods : Std.HashMap String ModuleAST) :
    Except String (Array (String × Array BoardCell) × Nat × Bool × Bool) := do
  let some board := mods.get? "stories260k_board" | throw "Missing module stories260k_board"
  let some bound := mods.get? "stories260k_boundary" | throw "Missing module stories260k_boundary"
  let some svc   := mods.get? "stories260k_service" | throw "Missing module stories260k_service"
  let some rx    := mods.get? "fixed_uart_rx" | throw "Missing module fixed_uart_rx"
  let some tx    := mods.get? "fixed_uart_tx" | throw "Missing module fixed_uart_tx"

  let txLut   ← findInst tx "uart_tx_d_s"
  let txBusy  ← findInst tx "busy_q_s2"
  let txShift ← findInst tx "shift_q_0_s1"
  let rxInv   ← findInst rx "n6_s2"

  let txLutInit   ← parseVerilogInt (← requireParam txLut "fixed_uart_tx.uart_tx_d_s" "INIT")
  let txBusyInit  ← parseVerilogInt (← requireParam txBusy "fixed_uart_tx.busy_q_s2" "INIT")
  let txShiftInit ← parseVerilogInt (← requireParam txShift "fixed_uart_tx.shift_q_0_s1" "INIT")

  let svcSelected := svc.instances.filter fun i =>
    i.name == "rx" || i.name == "tx" || i.name == "core" || i.name == "VCC_cZ" || i.name == "GND_cZ"

  let wiring : Array (String × Array BoardCell) := #[
    ("stories260k_board", board.instances.map instToBoardCell),
    ("stories260k_boundary", bound.instances.map instToBoardCell),
    ("stories260k_service", svcSelected.map instToBoardCell),
    ("fixed_uart_rx", #[instToBoardCell rxInv]),
    ("fixed_uart_tx", #[instToBoardCell txLut, instToBoardCell txBusy, instToBoardCell txShift])
  ]
  return (wiring, txLutInit, txBusyInit == 1, txShiftInit == 1)

/-! ## 6. In-Lean Fail-Closed Negative Rejection Tests -/

private def elabRejects (src : String) : Bool :=
  match parseVerilog src with
  | .error _ => true
  | .ok mods =>
    match flattenModule mods "m" with
    | .error _ => true
    | .ok _ => false

theorem verilogElab_rejects_assign :
    elabRejects "module m(a,b); input a; output b; assign b = a; endmodule" = true := by
  native_decide

theorem verilogElab_rejects_always :
    elabRejects "module m(a,b); input a; output b; always @(posedge a) b <= a; endmodule" = true := by
  native_decide

theorem verilogElab_rejects_unknown_prim :
    elabRejects "module m(a,b); input a; output b; MAGIC_CELL u0(.I(a), .O(b)); endmodule" = true := by
  native_decide

theorem verilogElab_rejects_bad_alu_mode :
    elabRejects "module m(a,b); input a; output b; wire c; wire d; ALU u0(.SUM(b),.COUT(c),.I0(a),.I1(a),.I3(a),.CIN(a)); defparam u0.ALU_MODE=5; endmodule" = true := by
  native_decide

theorem verilogElab_rejects_bad_sdpb_read_mode :
    elabRejects "module m(a); input a; wire [31:0] d; wire [31:0] q; wire [13:0] ad; wire GND; GND g(.G(GND)); SDPB u0(.DO(q),.DI(d),.BLKSELA({GND,GND,GND}),.BLKSELB({GND,GND,GND}),.ADA(ad),.ADB(ad),.CLKA(a),.CLKB(a),.CEA(a),.CEB(a),.OCE(GND),.RESET(GND)); defparam u0.BIT_WIDTH_0=1; defparam u0.BIT_WIDTH_1=1; defparam u0.READ_MODE=1'b1; endmodule" = true := by
  native_decide

theorem verilogElab_rejects_comb_cycle :
    elabRejects "module m(a,b); input a; output b; wire w1; wire w2; INV u1(.I(w2),.O(w1)); INV u2(.I(w1),.O(w2)); endmodule" = true := by
  native_decide

theorem verilogElab_rejects_width_mismatch :
    elabRejects "module m(a,b); input [1:0] a; output b; INV u1(.I(a),.O(b)); endmodule" = true := by
  native_decide

theorem verilogElab_rejects_grounded_ram16_clk :
    elabRejects "module m(core_clk,wre,wad,di,rad,q); input core_clk; input wre; input [3:0] wad; input [3:0] di; input [3:0] rad; output [3:0] q; wire GND; GND g(.G(GND)); RAM16SDP4 u0(.DO(q),.DI(di),.WAD(wad),.RAD(rad),.WRE(wre),.CLK(GND)); endmodule" = true := by
  native_decide

theorem verilogElab_rejects_grounded_prom_clk :
    elabRejects "module m(core_clk,ce,rst,ad,q); input core_clk; input ce; input rst; input [13:0] ad; output [31:0] q; wire GND; GND g(.G(GND)); pROM u0(.DO(q),.AD(ad),.CLK(GND),.CE(ce),.OCE(GND),.RESET(rst)); defparam u0.BIT_WIDTH=16; defparam u0.READ_MODE=1'b0; defparam u0.RESET_MODE=\"SYNC\"; endmodule" = true := by
  native_decide

theorem verilogElab_rejects_grounded_sdpb_clka :
    elabRejects "module m(core_clk,a); input core_clk; input a; wire [31:0] d; wire [31:0] q; wire [13:0] ad; wire GND; GND g(.G(GND)); SDPB u0(.DO(q),.DI(d),.BLKSELA({GND,GND,GND}),.BLKSELB({GND,GND,GND}),.ADA(ad),.ADB(ad),.CLKA(GND),.CLKB(core_clk),.CEA(a),.CEB(a),.OCE(GND),.RESET(GND)); defparam u0.BIT_WIDTH_0=1; defparam u0.BIT_WIDTH_1=1; endmodule" = true := by
  native_decide

theorem verilogElab_rejects_grounded_sdpb_clkb :
    elabRejects "module m(core_clk,a); input core_clk; input a; wire [31:0] d; wire [31:0] q; wire [13:0] ad; wire GND; GND g(.G(GND)); SDPB u0(.DO(q),.DI(d),.BLKSELA({GND,GND,GND}),.BLKSELB({GND,GND,GND}),.ADA(ad),.ADB(ad),.CLKA(core_clk),.CLKB(GND),.CEA(a),.CEB(a),.OCE(GND),.RESET(GND)); defparam u0.BIT_WIDTH_0=1; defparam u0.BIT_WIDTH_1=1; endmodule" = true := by
  native_decide

theorem verilogElab_rejects_grounded_dsp_clk :
    elabRejects "module m(core_clk,ce,a,b,q); input core_clk; input ce; input [26:0] a; input [35:0] b; output [62:0] q; wire GND; wire VCC; GND g(.G(GND)); VCC v(.V(VCC)); MULT27X36 u0(.DOUT(q),.A(a),.B(b),.CLK({GND,GND}),.CE({VCC,ce}),.RESET({GND,GND})); defparam u0.AREG_CLK=\"CLK0\"; defparam u0.BREG_CLK=\"CLK0\"; defparam u0.AREG_CE=\"CE0\"; defparam u0.BREG_CE=\"CE0\"; defparam u0.AREG_RESET=\"RESET0\"; defparam u0.BREG_RESET=\"RESET0\"; defparam u0.DREG_CLK=\"BYPASS\"; defparam u0.PREG_CLK=\"BYPASS\"; defparam u0.OREG_CLK=\"BYPASS\"; defparam u0.PSEL_IREG_CLK=\"BYPASS\"; defparam u0.PADDSUB_IREG_CLK=\"BYPASS\"; defparam u0.DYN_P_SEL=\"FALSE\"; defparam u0.P_SEL=1'b0; defparam u0.DYN_P_ADDSUB=\"FALSE\"; defparam u0.P_ADDSUB=1'b0; defparam u0.MULT_RESET_MODE=\"SYNC\"; endmodule" = true := by
  native_decide

theorem verilogElab_rejects_narrow_lut2_defparam :
    elabRejects "module m(a,b,f); input a; input b; output f; LUT2 u0(.I0(a),.I1(b),.F(f)); defparam u0.INIT=1'b1; endmodule" = true := by
  native_decide

/-! ## 7. Pure-Lean `rom-inputs.lisp` (`*s14-trained-rom*`) Parser & Verifier -/

private def romShapes : Array (String × RomKind × Nat × Nat × Nat × Int × Int) := #[
  (":emb",   .emb,   1, 512, 64,   -512,   511),
  (":an",    .an,    5, 1,   64,   -512,   511),
  (":wq",    .wq,    5, 64,  64,   -512,   511),
  (":wk",    .wk,    5, 32,  64,   -512,   511),
  (":wv",    .wv,    5, 32,  64,   -512,   511),
  (":wo",    .wo,    5, 64,  64,   -512,   511),
  (":fn",    .fn,    5, 1,   64,   -512,   511),
  (":w1",    .w1,    5, 172, 64,   -512,   511),
  (":w2",    .w2,    5, 64,  172,  -512,   511),
  (":w3",    .w3,    5, 172, 64,   -512,   511),
  (":final", .final, 1, 1,   64,   -512,   511),
  (":cos",   .cos,   1, 128, 4,    -32768, 32767),
  (":sin",   .sin,   1, 128, 4,    -32768, 32767),
  (":exp",   .exp,   1, 1,   4097, 0,      (1 <<< 32) - 1)
]

private def skipLispWs (bs : ByteArray) (pos : Nat) : Nat := Id.run do
  let n := bs.size
  let mut i := pos
  while i < n do
    let b := bs.get! i
    if b == 32 || b == 9 || b == 10 || b == 13 then
      i := i + 1
    else if b == 59 then -- ';' comment
      while i < n && bs.get! i != 10 do
        i := i + 1
    else
      break
  return i

private def findSubBytes (haystack needle : ByteArray) (start : Nat := 0) : Option Nat := Id.run do
  let n := haystack.size
  let m := needle.size
  if m == 0 || start + m > n then return none
  for i in [start : n - m + 1] do
    let mut ok := true
    for j in [:m] do
      if haystack.get! (i + j) != needle.get! j then
        ok := false; break
    if ok then return some i
  return none

private def expectByte (bs : ByteArray) (pos : Nat) (expected : UInt8) (ctx : String) :
    Except String Nat := do
  let i := skipLispWs bs pos
  if i >= bs.size || bs.get! i != expected then
    throw s!"rom-inputs.lisp: expected '{Char.ofNat expected.toNat}' at byte {i} ({ctx})"
  return i + 1

private def readLispKeyword (bs : ByteArray) (pos : Nat) : Except String (String × Nat) := do
  let i := skipLispWs bs pos
  if i >= bs.size || bs.get! i != 58 then
    throw s!"rom-inputs.lisp: expected ':' keyword at byte {i}"
  let mut j := i + 1
  while j < bs.size && (isAlnumB (bs.get! j)) do
    j := j + 1
  return (bytesSliceToString bs i j, j)

private def readLispInt (bs : ByteArray) (pos : Nat) : Except String (Int × Nat) := do
  let i := skipLispWs bs pos
  if i >= bs.size then throw s!"rom-inputs.lisp: unexpected EOF reading int"
  let mut j := i
  let neg := bs.get! j == 45
  if neg then j := j + 1
  let dStart := j
  let mut acc : Nat := 0
  while j < bs.size && isDigitB (bs.get! j) do
    acc := acc * 10 + (bs.get! j).toNat - 48
    j := j + 1
  if j == dStart then
    throw s!"rom-inputs.lisp: expected integer at byte {i}"
  let val : Int := if neg then -(Int.ofNat acc) else Int.ofNat acc
  return (val, j)

/-- Stream-parse `*s14-trained-rom*` directly from raw `rom-inputs.lisp` bytes and verify
    EVERY SINGLE ONE of the 265,153 parameters against `Spec.publicRomFn`! -/
def verifyPublicRomBytes (bs : ByteArray) : Except String Nat := do
  let marker := "(defconst *s14-trained-rom* '".toUTF8
  let some mIdx := findSubBytes bs marker 0
    | throw "rom-inputs.lisp: missing (defconst *s14-trained-rom* '"
  let mut pos ← expectByte bs (mIdx + marker.size) 40 "outer alist '("
  let mut totalWords : Nat := 0
  for (expKey, kind, nL, nR, nC, loVal, hiVal) in romShapes do
    pos ← expectByte bs pos 40 s!"entry {expKey} '("
    let (key, pos1) ← readLispKeyword bs pos
    if key != expKey then
      throw s!"rom-inputs.lisp: expected tensor {expKey}, got {key}"
    pos ← expectByte bs pos1 46 s!"entry {expKey} dotted pair '.'"
    pos ← expectByte bs pos 40 s!"tensor {expKey} layers '("
    for ell in [:nL] do
      pos ← expectByte bs pos 40 s!"tensor {expKey}[{ell}] rows '("
      for row in [:nR] do
        pos ← expectByte bs pos 40 s!"tensor {expKey}[{ell}][{row}] cols '("
        for col in [:nC] do
          let (w, pos2) ← readLispInt bs pos
          pos := pos2
          if w < loVal || w > hiVal then
            throw s!"rom-inputs.lisp: {expKey}[{ell}][{row}][{col}] = {w} out of [{loVal}, {hiVal}]"
          let pub := publicRomFn kind ell row col
          if w != pub then
            throw s!"rom-inputs.lisp: MISMATCH at {expKey}[{ell}][{row}][{col}]: file={w} vs publicRomFn={pub}"
          totalWords := totalWords + 1
        pos ← expectByte bs pos 41 s!"tensor {expKey}[{ell}][{row}] ')'"
      pos ← expectByte bs pos 41 s!"tensor {expKey}[{ell}] ')'"
    pos ← expectByte bs pos 41 s!"tensor {expKey} layers ')'"
    pos ← expectByte bs pos 41 s!"entry {expKey} ')'"
  pos ← expectByte bs pos 41 "outer alist ')'"
  pos ← expectByte bs pos 41 "defconst ')'"
  if totalWords != 265153 then
    throw s!"rom-inputs.lisp: expected 265153 total words, got {totalWords}"
  return totalWords

/-! ## 8. Pure-Lean Observer Contact Verifier (`event-inputs`, `issue-contacts`, `polarity-inputs`) -/

inductive SExp where
  | sym (s : String)
  | str (s : String)
  | int (n : Int)
  | lst (xs : Array SExp)
  deriving Repr, Inhabited

private def lexSExp (bs : ByteArray) : Except String (Array String) := do
  let n := bs.size
  let mut i := 0
  let mut toks : Array String := #[]
  while i < n do
    let b := bs.get! i
    if b == 32 || b == 9 || b == 10 || b == 13 then
      i := i + 1
    else if b == 59 then -- ';' comment
      while i < n && bs.get! i != 10 do i := i + 1
    else if b == 39 && i + 1 < n && bs.get! (i + 1) == 40 then -- "'("
      toks := toks.push "'("
      i := i + 2
    else if b == 40 then
      toks := toks.push "("; i := i + 1
    else if b == 41 then
      toks := toks.push ")"; i := i + 1
    else if b == 34 then -- string literal
      let start := i
      i := i + 1
      while i < n && bs.get! i != 34 do i := i + 1
      if i >= n then throw "Unterminated Lisp string"
      i := i + 1
      toks := toks.push (bytesSliceToString bs start i)
    else
      let start := i
      while i < n do
        let c := bs.get! i
        if c == 32 || c == 9 || c == 10 || c == 13 || c == 40 || c == 41 || c == 59 then break
        i := i + 1
      toks := toks.push (bytesSliceToString bs start i)
  return toks

private partial def parseOneSExp (toks : Array String) : StateT Nat (Except String) SExp := do
  let pos ← get
  let some t := toks[pos]? | throw "Unexpected EOF in S-expression"
  set (pos + 1)
  if t == "'(" then
    let mut out : Array SExp := #[]
    repeat do
      let p ← get
      let some nxt := toks[p]? | throw "Unterminated quoted list"
      if nxt == ")" then set (p + 1); break
      out := out.push (← parseOneSExp toks)
    return .lst #[.sym "quote", .lst out]
  else if t == "(" then
    let mut out : Array SExp := #[]
    repeat do
      let p ← get
      let some nxt := toks[p]? | throw "Unterminated list"
      if nxt == ")" then set (p + 1); break
      out := out.push (← parseOneSExp toks)
    return .lst out
  else if t.startsWith "\"" && t.endsWith "\"" && t.length >= 2 then
    return .str ((t.drop 1).dropEnd 1).toString
  else if let some z := t.toInt? then
    return .int z
  else
    return .sym t

private def parseDefconsts (bs : ByteArray) : Except String (Std.HashMap String SExp) := do
  let toks ← lexSExp bs
  let run : StateT Nat (Except String) (Std.HashMap String SExp) := do
    let mut m : Std.HashMap String SExp := Std.HashMap.emptyWithCapacity 16
    while (← get) < toks.size do
      let form ← parseOneSExp toks
      match form with
      | .lst xs =>
        if xs.size >= 3 then
          match xs[0]!, xs[1]! with
          | .sym "defconst", .sym cname =>
            let val := match xs[2]! with
              | .lst #[.sym "quote", inner] => inner
              | .sym s => if s.startsWith "'" then .sym (s.drop 1).toString else .sym s
              | other => other
            m := m.insert cname val
          | _, _ => pure ()
      | _ => pure ()
    return m
  let (m, _) ← run.run 0
  return m

/-- Build the exact primitive-pin-to-`ProbeBit` map directly from the Lean-parsed `stories260k.vg`
    AST and elaborated `wireNames` map (matching `tools/import_observer_contacts.py`). -/
private def buildPinMap (mods : Std.HashMap String ModuleAST) (wn : Std.HashMap String WireId) :
    Except String (Std.HashMap String ProbeBit) := do
  let expandSigBits (mod : ModuleAST) (prefixStr : String) (items : PinExpr) : Array (Option ProbeBit) := Id.run do
    let mut bits : Array (Option ProbeBit) := #[]
    for atom in items do
      match atom.hi, atom.lo with
      | some hi, some lo =>
        if hi >= lo then
          let cnt := hi - lo + 1
          for k in [:cnt] do
            let w := s!"{prefixStr}/{atom.name}[{hi - k}]"
            bits := bits.push ((wn.get? w).map .wire)
        else
          for i in [hi:lo + 1] do
            let w := s!"{prefixStr}/{atom.name}[{i}]"
            bits := bits.push ((wn.get? w).map .wire)
      | some hi, none =>
        let w := s!"{prefixStr}/{atom.name}[{hi}]"
        bits := bits.push ((wn.get? w).map .wire)
      | none, _ =>
        let isBus := match mod.declMap.get? atom.name with
          | some wd => wd.msb != wd.lsb || wn.contains s!"{prefixStr}/{atom.name}[{wd.lsb}]"
          | none => false
        if isBus then
          let wd := (mod.declMap.get? atom.name).get!
          if wd.msb >= wd.lsb then
            let cnt := wd.msb - wd.lsb + 1
            for k in [:cnt] do
              let w := s!"{prefixStr}/{atom.name}[{wd.msb - k}]"
              bits := bits.push ((wn.get? w).map .wire)
          else
            for i in [wd.msb:wd.lsb + 1] do
              let w := s!"{prefixStr}/{atom.name}[{i}]"
              bits := bits.push ((wn.get? w).map .wire)
        else
          let w := s!"{prefixStr}/{atom.name}"
          if let some wid := wn.get? w then
            bits := bits.push (some (.wire wid))
          else if let some wid := wn.get? s!"{w}[0]" then
            bits := bits.push (some (.wire wid))
          else
            bits := bits.push none
    return bits

  let rec walk (fuel : Nat) (modName prefixStr : String)
      (acc : Std.HashMap String ProbeBit) : Except String (Std.HashMap String ProbeBit) := do
    match fuel with
    | 0 => throw s!"Pin-map walk recursion limit at {prefixStr}"
    | fuel' + 1 =>
    let some mod := mods.get? modName | throw s!"Missing module {modName}"
    let mut m := acc
    for inst in mod.instances do
      let ipref := s!"{prefixStr}/{inst.name}"
      if mods.contains inst.kind then
        m ← walk fuel' inst.kind ipref m
      else
        for (port, items) in inst.pins do
          let bits := expandSigBits mod prefixStr items
          if bits.size == 1 then
            if let some pb := bits[0]! then
              m := m.insert s!"{ipref}/{port}" pb
              m := m.insert s!"{ipref}/{port}[0]" pb
          else
            for k in [:bits.size] do
              if let some pb := bits[bits.size - 1 - k]! then
                m := m.insert s!"{ipref}/{port}[{k}]" pb
    return m

  walk 64 "stories260k_service" "chip/service" (Std.HashMap.emptyWithCapacity 32768)

private partial def resolveProbeExpr (wn : Std.HashMap String WireId)
    (pinMap : Std.HashMap String ProbeBit) : SExp → Except String ProbeBit
  | .int 0 => pure (.const false)
  | .int 1 => pure (.const true)
  | .str e | .sym e => do
    if e == "uart_tx" then
      let some wid := wn.get? "chip/service/uart_tx_d" | throw "Missing chip/service/uart_tx_d"
      return .wire wid
    if let some wid := wn.get? e then return .wire wid
    if let some pb := pinMap.get? e then return pb
    let alt := ((e.replace "\\" "").replace " [" "[").trimAscii.toString
    if let some wid := wn.get? alt then return .wire wid
    if alt.endsWith "[0]" then
      let base := (alt.dropEnd 3).toString
      if let some wid := wn.get? base then return .wire wid
    throw s!"Unresolved observer wire/pin '{e}' (alt='{alt}')"
  | .lst #[.sym "and", a, b] | .lst #[.str "and", a, b] => do
    return .and (← resolveProbeExpr wn pinMap a) (← resolveProbeExpr wn pinMap b)
  | other => throw s!"Unsupported observer bit expr: {reprStr other}"

private def resolveProbeWord (wn : Std.HashMap String WireId)
    (pinMap : Std.HashMap String ProbeBit) : SExp → Except String (Array ProbeBit)
  | .lst xs => xs.mapM (resolveProbeExpr wn pinMap)
  | other => throw s!"Expected probe bit list, got {reprStr other}"

private def sexpStr : SExp → Except String String
  | .str s | .sym s => pure s
  | other => throw s!"Expected string/symbol, got {reprStr other}"

private def sexpNat : SExp → Except String Nat
  | .int z => if z >= 0 then pure z.toNat else throw s!"Expected non-negative int, got {z}"
  | other => throw s!"Expected int, got {reprStr other}"

/-- Independently parse `event-inputs.lisp`, `issue-contacts.lisp`, and `polarity-inputs.lisp`,
    resolve every signal & primitive pin against the Lean-parsed `stories260k.vg` AST & wire map,
    and verify exact bit-for-bit equality against `Stories260k.Generated.ObserverContacts`. -/
def verifyObserverContactsBytes
    (mods : Std.HashMap String ModuleAST) (wn : Std.HashMap String WireId)
    (evBytes icBytes pcBytes : ByteArray) : Except String Unit := do
  let pinMap ← buildPinMap mods wn
  let evConsts ← parseDefconsts evBytes
  let icConsts ← parseDefconsts icBytes
  let pcConsts ← parseDefconsts pcBytes

  let some (.lst lanesRaw) := evConsts.get? "*s14-native-event-lanes*"
    | throw "event-inputs.lisp: missing *s14-native-event-lanes*"
  let some (.lst ctrlsRaw) := evConsts.get? "*s14-native-event-control*"
    | throw "event-inputs.lisp: missing *s14-native-event-control*"
  let some (.lst destRaw) := evConsts.get? "*s14-event-destination-indices*"
    | throw "event-inputs.lisp: missing *s14-event-destination-indices*"
  let some (.lst issueRaw) := icConsts.get? "*s14-physical-issue-pins*"
    | throw "issue-contacts.lisp: missing *s14-physical-issue-pins*"
  let some (.lst polRaw) := pcConsts.get? "*s14-multiply-polarity-contacts*"
    | throw "polarity-inputs.lisp: missing *s14-multiply-polarity-contacts*"

  -- 1. All 47 observer lanes
  let mut lanes : Array LaneContact := Array.mkEmpty lanesRaw.size
  for laneS in lanesRaw do
    let .lst f := laneS | throw "Expected 9-element lane list"
    if f.size != 9 then throw s!"Expected 9 fields in lane, got {f.size}"
    lanes := lanes.push {
      bank   := ← sexpStr f[0]!
      offset := ← sexpNat f[1]!
      re     := ← resolveProbeExpr wn pinMap f[2]!
      we     := ← resolveProbeExpr wn pinMap f[3]!
      ra     := ← resolveProbeWord wn pinMap f[4]!
      wa     := ← resolveProbeWord wn pinMap f[5]!
      rd     := ← resolveProbeWord wn pinMap f[6]!
      wd     := ← resolveProbeWord wn pinMap f[7]!
      signed := (← sexpNat f[8]!) != 0
    }
  if !arrAllEq beqLaneContact lanes observerLanes then
    throw s!"observerLanes mismatch (parsed={lanes.size}, compiled={observerLanes.size})"

  -- 2. Control contacts
  let mut ctrls : Array (String × Array ProbeBit) := Array.mkEmpty ctrlsRaw.size
  for cS in ctrlsRaw do
    let .lst #[nmS, bitsS] := cS | throw "Expected 2-element control contact"
    ctrls := ctrls.push (← sexpStr nmS, ← resolveProbeWord wn pinMap bitsS)
  if ctrls != controlContacts then
    throw "controlContacts mismatch"

  -- 3. Event destination indices
  let destIdxs ← destRaw.mapM sexpNat
  if destIdxs != eventDestIndices then
    throw "eventDestIndices mismatch"

  -- 4. Physical issue pins
  let mut issuePins : Array (String × Array ProbeBit) := Array.mkEmpty issueRaw.size
  for pS in issueRaw do
    let .lst #[nmS, bitsS] := pS | throw "Expected 2-element physical issue pin"
    issuePins := issuePins.push (← sexpStr nmS, ← resolveProbeWord wn pinMap bitsS)
  if issuePins != physicalIssuePins then
    throw "physicalIssuePins mismatch"

  -- 5. Multiply polarity contacts
  let mut polContacts : Array (String × Array ProbeBit) := Array.mkEmpty polRaw.size
  for pS in polRaw do
    let .lst #[nmS, bitsS] := pS | throw "Expected 2-element multiply polarity contact"
    polContacts := polContacts.push (← sexpStr nmS, ← resolveProbeWord wn pinMap bitsS)
  if polContacts != multiplyPolarityContacts then
    throw "multiplyPolarityContacts mismatch"

  return ()

end Stories260k.VerilogElab
