/-
  General IEEE-1364 4-State Behavioral Verilog Semantics & Parametric Circuit Evaluator.

  Defines:
  1. Textbook IEEE-1364 4-state vector operations (`0`, `1`, `X`, `Z`), total combinational
     UDP table lookup (`evalUdp`), total behavioral expressions (`VExpr`), LHS targets
     (`VLhs`, including bit-select, part-select, dynamic part-select, and MSB-first
     concatenation LHS), and total behavioral statements (`VStmt`) with exact Verilog
     `if (cond)` (`cond === 1'b1`), ternary merge `c ? t : e`, blocking `=`, nonblocking
     `<=`, and X-indexed memory write no-op semantics.
     Every evaluator is total (non-`partial`), so the Lean kernel reasons directly about
     executing parsed behavioral Verilog ASTs (`VModParsed`).
  2. `PrimSemantics`: a first-class record of primitive transition functions (instantiated
     directly from parsed `prim_sim.v` ASTs via `VerilogPrimLib.toPrimSemantics` in
     `Stories260k.PrimVerify`, as well as `gowinPrimSemantics`).
  3. `NetlistFitted`: the exact fitted-configuration predicate for `stories260k.vg`
     (ALU modes 0..3, pROM widths 1/4/16, SDPB widths 1/16/32, SDPX9B width 9, DSP widths
     (27,36)/(27,18), exact port widths, and no internal `.buf` cells).
  4. `evalObservedRiseVerilog (lib : PrimSemantics)` & `PrimLibSound (lib : PrimSemantics)`:
     the exact per-primitive 4-state soundness obligation under which our pure-kernel
     theorem `evalObservedRise_simulates_verilog` transfers ALL startup, post-reset, and
     all-history inference-only theorems to `lib`.
-/

import Stories260k.Bit4
import Stories260k.Primitives
import Stories260k.Netlist
import Stories260k.Proof.Monotonicity
import Stories260k.Proof.GowinSim

namespace Stories260k.VerilogSem

open Stories260k
open Stories260k.Primitives
open Stories260k.Netlist
open Stories260k.Proof.Monotonicity
open Stories260k.Proof.GowinSim

/-! ## 1. IEEE-1364 4-State Vector Operations & Total Combinational UDP Evaluation -/

/-- A 4-state Verilog bit-vector (little-endian: index `0` is LSB). -/
abbrev VVal := Array Bit4

/-- Normalize a 1-bit `Bit4` under Verilog logic operations (`Z → X`). -/
@[inline] def toLogic1 : Bit4 → Bit4
  | .zero => .zero
  | .one  => .one
  | _     => .x

/-- Verilog truth test for `if (cond)`: true iff `cond` has at least one `1` bit
    (for 1-bit `cond`, iff `cond === 1'b1`; `0`, `X`, `Z` take the `else` branch). -/
@[inline] def verilogIsTrue (v : VVal) : Bool :=
  v.any (· == .one)

/-- Resize a 4-state vector to width `w` (zero-extending MSBs as in IEEE 1364 unsigned resize). -/
def vResize (w : Nat) (v : VVal) : VVal :=
  Array.ofFn (n := w) fun i => v.getD i.val .zero

/-- IEEE-1364 string literal encoded as an `8 * chars`-bit 2-state vector (MSB-first ASCII).
    Uses `String.toList` so string parameter comparisons (`"SYNC"`, `"BYPASS"`, `"CLK0"`, …)
    reduce directly inside the pure Lean kernel. -/
def strToVVal (s : String) : VVal :=
  let cs := s.toList.toArray
  let n := cs.size
  Array.ofFn (n := n * 8) fun i =>
    let byteIdx := n - 1 - (i.val / 8)
    let bitIdx := i.val % 8
    Bit4.ofBool ((((cs.getD byteIdx '\x00').toNat >>> bitIdx) &&& 1) == 1)

/-- Sign-extend a 4-state vector `v` to width `w` using its MSB. -/
def vSignExt (w : Nat) (v : VVal) : VVal :=
  let msb := if v.size == 0 then .zero else v[v.size - 1]!
  Array.ofFn (n := w) fun i => if i.val < v.size then v[i.val]! else msb

/-- IEEE-1364 logical negation `!v`: `1` if all bits `0`, `0` if any bit `1`, else `X`. -/
def vLogNot (v : VVal) : VVal :=
  if v.any (· == .one) then #[.zero]
  else if v.all (· == .zero) then #[.one]
  else #[.x]

/-- IEEE-1364 bitwise negation `~v`. -/
def vBitNot (v : VVal) : VVal :=
  v.map Bit4.not

/-- IEEE-1364 bitwise binary operator on two vectors (resized to max width). -/
def vBitBin (op : Bit4 → Bit4 → Bit4) (a b : VVal) : VVal :=
  let w := max a.size b.size
  Array.ofFn (n := w) fun i => op (a.getD i.val .zero) (b.getD i.val .zero)

/-- IEEE-1364 logical AND `a && b`. -/
def vLogAnd (a b : VVal) : VVal :=
  let ta := if a.any (· == .one) then Bit4.one else if a.all (· == .zero) then .zero else .x
  let tb := if b.any (· == .one) then Bit4.one else if b.all (· == .zero) then .zero else .x
  #[Bit4.and ta tb]

/-- IEEE-1364 logical OR `a || b`. -/
def vLogOr (a b : VVal) : VVal :=
  let ta := if a.any (· == .one) then Bit4.one else if a.all (· == .zero) then .zero else .x
  let tb := if b.any (· == .one) then Bit4.one else if b.all (· == .zero) then .zero else .x
  #[Bit4.or ta tb]

/-- IEEE-1364 logical equality `a == b`: returns `1'bx` if any bit is `X`/`Z`. -/
def vLogEq (a b : VVal) : VVal :=
  let w := max a.size b.size
  match Bit4.bitsToOptionNat (vResize w a), Bit4.bitsToOptionNat (vResize w b) with
  | some av, some bv => #[Bit4.ofBool (av == bv)]
  | _, _ => #[.x]

/-- IEEE-1364 case equality `a === b`: exact 4-state equality. -/
def vCaseEq (a b : VVal) : VVal :=
  let w := max a.size b.size
  #[Bit4.ofBool (vResize w a == vResize w b)]

/-- IEEE-1364 4-state conditional `c ? t : e`:
    if `c` is true → `t`; if `c` is false → `e`; if `c` is `X`/`Z` → bit-by-bit merge
    (`0,0 → 0`, `1,1 → 1`, else `X`). -/
def vIte (c t e : VVal) : VVal :=
  let w := max t.size e.size
  let tr := vResize w t
  let er := vResize w e
  if c.any (· == .one) then tr
  else if c.all (· == .zero) then er
  else Array.ofFn (n := w) fun i => Bit4.mux2 (er.getD i.val .x) (tr.getD i.val .x) .x

/-- IEEE-1364 4-state unsigned vector addition mod `2^w` (`allX` if any operand bit is X/Z). -/
def vAdd (w : Nat) (a b : VVal) : VVal :=
  match Bit4.bitsToOptionNat (vResize w a), Bit4.bitsToOptionNat (vResize w b) with
  | some av, some bv => Bit4.natToBits w ((av + bv) % (2 ^ w))
  | _, _ => Bit4.allX w

/-- IEEE-1364 4-state unsigned vector subtraction mod `2^w` (`allX` if any operand bit is X/Z). -/
def vSub (w : Nat) (a b : VVal) : VVal :=
  match Bit4.bitsToOptionNat (vResize w a), Bit4.bitsToOptionNat (vResize w b) with
  | some av, some bv => Bit4.natToBits w (((2 ^ w) + av - (bv % (2 ^ w))) % (2 ^ w))
  | _, _ => Bit4.allX w

/-- IEEE-1364 4-state unsigned vector multiplication mod `2^w` (`allX` if any operand bit is X/Z). -/
def vMul (w : Nat) (a b : VVal) : VVal :=
  match Bit4.bitsToOptionNat (vResize w a), Bit4.bitsToOptionNat (vResize w b) with
  | some av, some bv => Bit4.natToBits w ((av * bv) % (2 ^ w))
  | _, _ => Bit4.allX w

/-- Verilog concatenation `{msbPart, ..., lsbPart}` (input list is MSB-first). -/
def vConcat (msbFirst : List VVal) : VVal :=
  msbFirst.reverse.foldl (fun acc v => acc ++ v) #[]

/-- Verilog part-select `v[hi:lo]` (where `hi >= lo`, LSB-first). -/
def vSlice (v : VVal) (hi lo : Nat) : VVal :=
  Array.ofFn (n := hi - lo + 1) fun i => v.getD (lo + i.val) .x

/-- Verilog dynamic bit-select `v[idx]`: returns `#[.x]` if `idx` has any X/Z bit or is OOB. -/
def vDynBitSelect (v : VVal) (idx : VVal) : VVal :=
  match Bit4.bitsToOptionNat idx with
  | some k => #[v.getD k .x]
  | none   => #[.x]

/-- Write `rhs` into bit slice `[hi:lo]` of `cur`, preserving `cur.size`. -/
def vWriteSlice (cur rhs : VVal) (hi lo : Nat) : VVal :=
  if lo ≤ hi then
    Array.ofFn (n := cur.size) fun i =>
      if lo ≤ i.val ∧ i.val ≤ hi then rhs.getD (i.val - lo) .zero
      else cur[i.val]
  else cur

/-- Write 1-bit `bit` at dynamic index `idx` of `cur` (`X`-indexed write is a no-op). -/
def vWriteBit (cur idx : VVal) (bit : Bit4) : VVal :=
  match Bit4.bitsToOptionNat idx with
  | some k => if k < cur.size then cur.set! k bit else cur
  | none   => cur

/-- One row of an IEEE-1364 combinational User-Defined Primitive (`primitive ... table ...`). -/
inductive UdpSym where
  | zero | one | x | any
  deriving DecidableEq, Repr, BEq, Inhabited

structure UdpRow where
  inputs : Array UdpSym
  output : Bit4
  deriving DecidableEq, Repr, BEq, Inhabited

structure UdpTable where
  name : String
  rows : Array UdpRow
  deriving DecidableEq, Repr, BEq, Inhabited

/-- IEEE-1364 combinational UDP matching: Z on an input is treated as X. -/
def udpSymMatches (pat : UdpSym) (b : Bit4) : Bool :=
  let b' := toLogic1 b
  match pat with
  | .any  => true
  | .zero => b' == .zero
  | .one  => b' == .one
  | .x    => b' == .x

def udpRowMatchesAux (pats : Array UdpSym) (args : Array Bit4) : Nat → Bool
  | 0 => true
  | k + 1 =>
    udpSymMatches (pats.getD k .x) (args.getD k .x) && udpRowMatchesAux pats args k

def udpRowMatches (row : UdpRow) (args : Array Bit4) : Bool :=
  row.inputs.size == args.size && udpRowMatchesAux row.inputs args args.size

def evalUdpRows (rows : List UdpRow) (args : Array Bit4) : Bit4 :=
  match rows with
  | [] => .x
  | r :: rest => if udpRowMatches r args then r.output else evalUdpRows rest args

def evalUdp (tbl : UdpTable) (args : Array Bit4) : Bit4 :=
  evalUdpRows tbl.rows.toList args

/-! ## 2. Total Kernel-Reducible IEEE-1364 Behavioral Verilog AST & Interpreter -/

inductive VUnOp where
  | logNot | bitNot
  deriving DecidableEq, Repr, BEq, Inhabited

inductive VBinOp where
  | bitAnd | bitOr | bitXor | logAnd | logOr
  | logEq | logNeq | caseEq | caseNeq
  | add | sub | mul
  deriving DecidableEq, Repr, BEq, Inhabited

inductive VExpr where
  | lit (val : VVal)
  | strLit (s : String)
  | var (name : String)
  | bitSel (base : VExpr) (idx : VExpr)
  | partSel (base : VExpr) (hi lo : Nat)
  | dynPartSel (base : VExpr) (hi lo : VExpr)
  | concat (parts : List VExpr)          -- MSB-first
  | repl (count : Nat) (inner : VExpr)
  | unOp (op : VUnOp) (arg : VExpr)
  | binOp (op : VBinOp) (lhs rhs : VExpr)
  | ite (cond t f : VExpr)
  deriving Repr, Inhabited

mutual
def decEqVExpr (a b : VExpr) : Decidable (a = b) :=
  match a, b with
  | .lit v1, .lit v2 => if h : v1 = v2 then isTrue (h ▸ rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .strLit s1, .strLit s2 => if h : s1 = s2 then isTrue (h ▸ rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .var n1, .var n2 => if h : n1 = n2 then isTrue (h ▸ rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .bitSel a1 i1, .bitSel a2 i2 =>
    match decEqVExpr a1 a2, decEqVExpr i1 i2 with
    | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
    | isFalse h1, _ => isFalse (by intro he; cases he; exact h1 rfl)
    | _, isFalse h2 => isFalse (by intro he; cases he; exact h2 rfl)
  | .partSel a1 h1 l1, .partSel a2 h2 l2 =>
    if hh : h1 = h2 then if hl : l1 = l2 then
      match decEqVExpr a1 a2 with
      | isTrue ha => isTrue (by rw [ha, hh, hl])
      | isFalse ha => isFalse (by intro he; cases he; exact ha rfl)
    else isFalse (by intro he; cases he; exact hl rfl)
    else isFalse (by intro he; cases he; exact hh rfl)
  | .dynPartSel a1 h1 l1, .dynPartSel a2 h2 l2 =>
    match decEqVExpr a1 a2, decEqVExpr h1 h2, decEqVExpr l1 l2 with
    | isTrue ha, isTrue hh, isTrue hl => isTrue (by rw [ha, hh, hl])
    | isFalse ha, _, _ => isFalse (by intro he; cases he; exact ha rfl)
    | _, isFalse hh, _ => isFalse (by intro he; cases he; exact hh rfl)
    | _, _, isFalse hl => isFalse (by intro he; cases he; exact hl rfl)
  | .concat p1, .concat p2 =>
    match decEqVExprList p1 p2 with
    | isTrue hp => isTrue (by rw [hp])
    | isFalse hp => isFalse (by intro he; cases he; exact hp rfl)
  | .repl c1 i1, .repl c2 i2 =>
    if hc : c1 = c2 then
      match decEqVExpr i1 i2 with
      | isTrue hi => isTrue (by rw [hc, hi])
      | isFalse hi => isFalse (by intro he; cases he; exact hi rfl)
    else isFalse (by intro he; cases he; exact hc rfl)
  | .unOp o1 a1, .unOp o2 a2 =>
    if ho : o1 = o2 then
      match decEqVExpr a1 a2 with
      | isTrue ha => isTrue (by rw [ho, ha])
      | isFalse ha => isFalse (by intro he; cases he; exact ha rfl)
    else isFalse (by intro he; cases he; exact ho rfl)
  | .binOp o1 l1 r1, .binOp o2 l2 r2 =>
    if ho : o1 = o2 then
      match decEqVExpr l1 l2, decEqVExpr r1 r2 with
      | isTrue hl, isTrue hr => isTrue (by rw [ho, hl, hr])
      | isFalse hl, _ => isFalse (by intro he; cases he; exact hl rfl)
      | _, isFalse hr => isFalse (by intro he; cases he; exact hr rfl)
    else isFalse (by intro he; cases he; exact ho rfl)
  | .ite c1 t1 f1, .ite c2 t2 f2 =>
    match decEqVExpr c1 c2, decEqVExpr t1 t2, decEqVExpr f1 f2 with
    | isTrue hc, isTrue ht, isTrue hf => isTrue (by rw [hc, ht, hf])
    | isFalse hc, _, _ => isFalse (by intro he; cases he; exact hc rfl)
    | _, isFalse ht, _ => isFalse (by intro he; cases he; exact ht rfl)
    | _, _, isFalse hf => isFalse (by intro he; cases he; exact hf rfl)
  | .lit _, .strLit _ | .lit _, .var _ | .lit _, .bitSel _ _ | .lit _, .partSel _ _ _ | .lit _, .dynPartSel _ _ _ | .lit _, .concat _ | .lit _, .repl _ _ | .lit _, .unOp _ _ | .lit _, .binOp _ _ _ | .lit _, .ite _ _ _
  | .strLit _, .lit _ | .strLit _, .var _ | .strLit _, .bitSel _ _ | .strLit _, .partSel _ _ _ | .strLit _, .dynPartSel _ _ _ | .strLit _, .concat _ | .strLit _, .repl _ _ | .strLit _, .unOp _ _ | .strLit _, .binOp _ _ _ | .strLit _, .ite _ _ _
  | .var _, .lit _ | .var _, .strLit _ | .var _, .bitSel _ _ | .var _, .partSel _ _ _ | .var _, .dynPartSel _ _ _ | .var _, .concat _ | .var _, .repl _ _ | .var _, .unOp _ _ | .var _, .binOp _ _ _ | .var _, .ite _ _ _
  | .bitSel _ _, .lit _ | .bitSel _ _, .strLit _ | .bitSel _ _, .var _ | .bitSel _ _, .partSel _ _ _ | .bitSel _ _, .dynPartSel _ _ _ | .bitSel _ _, .concat _ | .bitSel _ _, .repl _ _ | .bitSel _ _, .unOp _ _ | .bitSel _ _, .binOp _ _ _ | .bitSel _ _, .ite _ _ _
  | .partSel _ _ _, .lit _ | .partSel _ _ _, .strLit _ | .partSel _ _ _, .var _ | .partSel _ _ _, .bitSel _ _ | .partSel _ _ _, .dynPartSel _ _ _ | .partSel _ _ _, .concat _ | .partSel _ _ _, .repl _ _ | .partSel _ _ _, .unOp _ _ | .partSel _ _ _, .binOp _ _ _ | .partSel _ _ _, .ite _ _ _
  | .dynPartSel _ _ _, .lit _ | .dynPartSel _ _ _, .strLit _ | .dynPartSel _ _ _, .var _ | .dynPartSel _ _ _, .bitSel _ _ | .dynPartSel _ _ _, .partSel _ _ _ | .dynPartSel _ _ _, .concat _ | .dynPartSel _ _ _, .repl _ _ | .dynPartSel _ _ _, .unOp _ _ | .dynPartSel _ _ _, .binOp _ _ _ | .dynPartSel _ _ _, .ite _ _ _
  | .concat _, .lit _ | .concat _, .strLit _ | .concat _, .var _ | .concat _, .bitSel _ _ | .concat _, .partSel _ _ _ | .concat _, .dynPartSel _ _ _ | .concat _, .repl _ _ | .concat _, .unOp _ _ | .concat _, .binOp _ _ _ | .concat _, .ite _ _ _
  | .repl _ _, .lit _ | .repl _ _, .strLit _ | .repl _ _, .var _ | .repl _ _, .bitSel _ _ | .repl _ _, .partSel _ _ _ | .repl _ _, .dynPartSel _ _ _ | .repl _ _, .concat _ | .repl _ _, .unOp _ _ | .repl _ _, .binOp _ _ _ | .repl _ _, .ite _ _ _
  | .unOp _ _, .lit _ | .unOp _ _, .strLit _ | .unOp _ _, .var _ | .unOp _ _, .bitSel _ _ | .unOp _ _, .partSel _ _ _ | .unOp _ _, .dynPartSel _ _ _ | .unOp _ _, .concat _ | .unOp _ _, .repl _ _ | .unOp _ _, .binOp _ _ _ | .unOp _ _, .ite _ _ _
  | .binOp _ _ _, .lit _ | .binOp _ _ _, .strLit _ | .binOp _ _ _, .var _ | .binOp _ _ _, .bitSel _ _ | .binOp _ _ _, .partSel _ _ _ | .binOp _ _ _, .dynPartSel _ _ _ | .binOp _ _ _, .concat _ | .binOp _ _ _, .repl _ _ | .binOp _ _ _, .unOp _ _ | .binOp _ _ _, .ite _ _ _
  | .ite _ _ _, .lit _ | .ite _ _ _, .strLit _ | .ite _ _ _, .var _ | .ite _ _ _, .bitSel _ _ | .ite _ _ _, .partSel _ _ _ | .ite _ _ _, .dynPartSel _ _ _ | .ite _ _ _, .concat _ | .ite _ _ _, .repl _ _ | .ite _ _ _, .unOp _ _ | .ite _ _ _, .binOp _ _ _ =>
    isFalse (by intro h; cases h)

def decEqVExprList (a b : List VExpr) : Decidable (a = b) :=
  match a, b with
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    match decEqVExpr x y, decEqVExprList xs ys with
    | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
    | isFalse h1, _ => isFalse (by intro he; cases he; exact h1 rfl)
    | _, isFalse h2 => isFalse (by intro he; cases he; exact h2 rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)
end

instance : DecidableEq VExpr := decEqVExpr

inductive VLhs where
  | var (name : String)
  | bitSel (name : String) (idx : VExpr)
  | partSel (name : String) (hi lo : Nat)
  | dynPartSel (name : String) (hi lo : VExpr)
  | concat (items : List VLhs)           -- MSB-first
  deriving Repr, Inhabited

mutual
def decEqVLhs (a b : VLhs) : Decidable (a = b) :=
  match a, b with
  | .var n1, .var n2 => if h : n1 = n2 then isTrue (h ▸ rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .bitSel n1 i1, .bitSel n2 i2 =>
    if hn : n1 = n2 then if hi : i1 = i2 then isTrue (by rw [hn, hi]) else isFalse (by intro he; cases he; exact hi rfl)
    else isFalse (by intro he; cases he; exact hn rfl)
  | .partSel n1 h1 l1, .partSel n2 h2 l2 =>
    if hn : n1 = n2 then if hh : h1 = h2 then if hl : l1 = l2 then isTrue (by rw [hn, hh, hl])
      else isFalse (by intro he; cases he; exact hl rfl)
      else isFalse (by intro he; cases he; exact hh rfl)
    else isFalse (by intro he; cases he; exact hn rfl)
  | .dynPartSel n1 h1 l1, .dynPartSel n2 h2 l2 =>
    if hn : n1 = n2 then if hh : h1 = h2 then if hl : l1 = l2 then isTrue (by rw [hn, hh, hl])
      else isFalse (by intro he; cases he; exact hl rfl)
      else isFalse (by intro he; cases he; exact hh rfl)
    else isFalse (by intro he; cases he; exact hn rfl)
  | .concat p1, .concat p2 =>
    match decEqVLhsList p1 p2 with
    | isTrue hp => isTrue (by rw [hp])
    | isFalse hp => isFalse (by intro he; cases he; exact hp rfl)
  | .var _, .bitSel _ _ | .var _, .partSel _ _ _ | .var _, .dynPartSel _ _ _ | .var _, .concat _
  | .bitSel _ _, .var _ | .bitSel _ _, .partSel _ _ _ | .bitSel _ _, .dynPartSel _ _ _ | .bitSel _ _, .concat _
  | .partSel _ _ _, .var _ | .partSel _ _ _, .bitSel _ _ | .partSel _ _ _, .dynPartSel _ _ _ | .partSel _ _ _, .concat _
  | .dynPartSel _ _ _, .var _ | .dynPartSel _ _ _, .bitSel _ _ | .dynPartSel _ _ _, .partSel _ _ _ | .dynPartSel _ _ _, .concat _
  | .concat _, .var _ | .concat _, .bitSel _ _ | .concat _, .partSel _ _ _ | .concat _, .dynPartSel _ _ _ =>
    isFalse (by intro h; cases h)

def decEqVLhsList (a b : List VLhs) : Decidable (a = b) :=
  match a, b with
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    match decEqVLhs x y, decEqVLhsList xs ys with
    | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
    | isFalse h1, _ => isFalse (by intro he; cases he; exact h1 rfl)
    | _, isFalse h2 => isFalse (by intro he; cases he; exact h2 rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)
end

instance : DecidableEq VLhs := decEqVLhs

inductive VStmt where
  | noop
  | seq (stmts : List VStmt)
  | blockAssign (lhs : VLhs) (rhs : VExpr)
  | nonblockAssign (lhs : VLhs) (rhs : VExpr)
  | ifElse (cond : VExpr) (thenBr elseBr : VStmt)
  | caseStmt (scrut : VExpr) (arms : List (VExpr × VStmt)) (defaultBr : VStmt)
  deriving Repr, Inhabited

mutual
def decEqVStmt (a b : VStmt) : Decidable (a = b) :=
  match a, b with
  | .noop, .noop => isTrue rfl
  | .seq s1, .seq s2 =>
    match decEqVStmtList s1 s2 with
    | isTrue hs => isTrue (by rw [hs])
    | isFalse hs => isFalse (by intro he; cases he; exact hs rfl)
  | .blockAssign l1 r1, .blockAssign l2 r2 =>
    if hl : l1 = l2 then if hr : r1 = r2 then isTrue (by rw [hl, hr]) else isFalse (by intro he; cases he; exact hr rfl)
    else isFalse (by intro he; cases he; exact hl rfl)
  | .nonblockAssign l1 r1, .nonblockAssign l2 r2 =>
    if hl : l1 = l2 then if hr : r1 = r2 then isTrue (by rw [hl, hr]) else isFalse (by intro he; cases he; exact hr rfl)
    else isFalse (by intro he; cases he; exact hl rfl)
  | .ifElse c1 t1 f1, .ifElse c2 t2 f2 =>
    if hc : c1 = c2 then
      match decEqVStmt t1 t2, decEqVStmt f1 f2 with
      | isTrue ht, isTrue hf => isTrue (by rw [hc, ht, hf])
      | isFalse ht, _ => isFalse (by intro he; cases he; exact ht rfl)
      | _, isFalse hf => isFalse (by intro he; cases he; exact hf rfl)
    else isFalse (by intro he; cases he; exact hc rfl)
  | .caseStmt s1 a1 d1, .caseStmt s2 a2 d2 =>
    if hs : s1 = s2 then
      match decEqVStmtArms a1 a2, decEqVStmt d1 d2 with
      | isTrue ha, isTrue hd => isTrue (by rw [hs, ha, hd])
      | isFalse ha, _ => isFalse (by intro he; cases he; exact ha rfl)
      | _, isFalse hd => isFalse (by intro he; cases he; exact hd rfl)
    else isFalse (by intro he; cases he; exact hs rfl)
  | .noop, .seq _ | .noop, .blockAssign _ _ | .noop, .nonblockAssign _ _ | .noop, .ifElse _ _ _ | .noop, .caseStmt _ _ _
  | .seq _, .noop | .seq _, .blockAssign _ _ | .seq _, .nonblockAssign _ _ | .seq _, .ifElse _ _ _ | .seq _, .caseStmt _ _ _
  | .blockAssign _ _, .noop | .blockAssign _ _, .seq _ | .blockAssign _ _, .nonblockAssign _ _ | .blockAssign _ _, .ifElse _ _ _ | .blockAssign _ _, .caseStmt _ _ _
  | .nonblockAssign _ _, .noop | .nonblockAssign _ _, .seq _ | .nonblockAssign _ _, .blockAssign _ _ | .nonblockAssign _ _, .ifElse _ _ _ | .nonblockAssign _ _, .caseStmt _ _ _
  | .ifElse _ _ _, .noop | .ifElse _ _ _, .seq _ | .ifElse _ _ _, .blockAssign _ _ | .ifElse _ _ _, .nonblockAssign _ _ | .ifElse _ _ _, .caseStmt _ _ _
  | .caseStmt _ _ _, .noop | .caseStmt _ _ _, .seq _ | .caseStmt _ _ _, .blockAssign _ _ | .caseStmt _ _ _, .nonblockAssign _ _ | .caseStmt _ _ _, .ifElse _ _ _ =>
    isFalse (by intro h; cases h)

def decEqVStmtList (a b : List VStmt) : Decidable (a = b) :=
  match a, b with
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    match decEqVStmt x y, decEqVStmtList xs ys with
    | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
    | isFalse h1, _ => isFalse (by intro he; cases he; exact h1 rfl)
    | _, isFalse h2 => isFalse (by intro he; cases he; exact h2 rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)

def decEqVStmtArms (a b : List (VExpr × VStmt)) : Decidable (a = b) :=
  match a, b with
  | [], [] => isTrue rfl
  | (e1, s1) :: xs, (e2, s2) :: ys =>
    if he : e1 = e2 then
      match decEqVStmt s1 s2, decEqVStmtArms xs ys with
      | isTrue hs, isTrue hxs => isTrue (by rw [he, hs, hxs])
      | isFalse hs, _ => isFalse (by intro h; cases h; exact hs rfl)
      | _, isFalse hxs => isFalse (by intro h; cases h; exact hxs rfl)
    else isFalse (by intro h; cases h; exact he rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)
end

instance : DecidableEq VStmt := decEqVStmt

/-- Association-list environment for primitive-level Verilog execution.
    Reduces directly in the Lean kernel with trivial lookup/shadowing lemmas. -/
abbrev VEnv := List (String × VVal)

def vEnvGet? : VEnv → String → Option VVal
  | [], _ => none
  | (k', v) :: rest, k => if k == k' then some v else vEnvGet? rest k

def vEnvGet (env : VEnv) (k : String) : VVal :=
  (vEnvGet? env k).getD #[.x]

@[inline] def vEnvSet (env : VEnv) (k : String) (v : VVal) : VEnv :=
  (k, v) :: env

/-- Apply pending nonblocking assignments atomically onto `env`. -/
@[inline] def commitNB (env nb : VEnv) : VEnv :=
  nb ++ env

theorem vEnvGet?_cons_self (k : String) (v : VVal) (env : VEnv) :
    vEnvGet? ((k, v) :: env) k = some v := by
  simp [vEnvGet?]

theorem vEnvGet_cons_self (k : String) (v : VVal) (env : VEnv) :
    vEnvGet ((k, v) :: env) k = v := by
  simp [vEnvGet, vEnvGet?]

theorem vEnvGet?_cons_ne {k k' : String} (h : (k == k') = false) (v : VVal) (env : VEnv) :
    vEnvGet? ((k', v) :: env) k = vEnvGet? env k := by
  simp [vEnvGet?, h]

theorem vEnvGet_cons_ne {k k' : String} (h : (k == k') = false) (v : VVal) (env : VEnv) :
    vEnvGet ((k', v) :: env) k = vEnvGet env k := by
  simp [vEnvGet, vEnvGet?, h]

theorem vEnvGet?_append (nb env : VEnv) (k : String) :
    vEnvGet? (nb ++ env) k = (vEnvGet? nb k <|> vEnvGet? env k) := by
  induction nb with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', v⟩
    simp only [List.cons_append, vEnvGet?]
    by_cases h : (k == k') = true
    · simp [h]
    · simp [h, ih]

mutual
def evalVExpr (env : VEnv) : VExpr → VVal
  | .lit v => v
  | .strLit s => strToVVal s
  | .var name => vEnvGet env name
  | .bitSel base idx => vDynBitSelect (evalVExpr env base) (evalVExpr env idx)
  | .partSel base hi lo => vSlice (evalVExpr env base) hi lo
  | .dynPartSel base hiE loE =>
    match Bit4.bitsToOptionNat (evalVExpr env hiE), Bit4.bitsToOptionNat (evalVExpr env loE) with
    | some hi, some lo => vSlice (evalVExpr env base) hi lo
    | _, _ => #[]
  | .concat parts => vConcat (evalVExprList env parts)
  | .repl count inner =>
    let iv := evalVExpr env inner
    vConcat (List.replicate count iv)
  | .unOp .logNot a => vLogNot (evalVExpr env a)
  | .unOp .bitNot a => vBitNot (evalVExpr env a)
  | .binOp op a b =>
    let av := evalVExpr env a
    let bv := evalVExpr env b
    let w := max av.size bv.size
    match op with
    | .bitAnd => vBitBin Bit4.and av bv
    | .bitOr  => vBitBin Bit4.or av bv
    | .bitXor => vBitBin Bit4.xor av bv
    | .logAnd => vLogAnd av bv
    | .logOr  => vLogOr av bv
    | .logEq  => vLogEq av bv
    | .logNeq => vLogNot (vLogEq av bv)
    | .caseEq => vCaseEq av bv
    | .caseNeq => vLogNot (vCaseEq av bv)
    | .add    => vAdd w av bv
    | .sub    => vSub w av bv
    | .mul    => vMul w av bv
  | .ite c t f => vIte (evalVExpr env c) (evalVExpr env t) (evalVExpr env f)

def evalVExprList (env : VEnv) : List VExpr → List VVal
  | [] => []
  | e :: rest => evalVExpr env e :: evalVExprList env rest
end

mutual
def vLhsWidth (env : VEnv) : VLhs → Nat
  | .var name => (vEnvGet env name).size
  | .bitSel _ _ => 1
  | .partSel _ hi lo => if lo ≤ hi then hi - lo + 1 else 0
  | .dynPartSel _ hiE loE =>
    match Bit4.bitsToOptionNat (evalVExpr env hiE), Bit4.bitsToOptionNat (evalVExpr env loE) with
    | some hi, some lo => if lo ≤ hi then hi - lo + 1 else 0
    | _, _ => 0
  | .concat items => vLhsWidthList env items

def vLhsWidthList (env : VEnv) : List VLhs → Nat
  | [] => 0
  | item :: rest => vLhsWidth env item + vLhsWidthList env rest
end

mutual
def writeVLhs (baseEnv curMap : VEnv) (lhs : VLhs) (rhsVal : VVal) : VEnv :=
  match lhs with
  | .var name =>
    match vEnvGet? curMap name <|> vEnvGet? baseEnv name with
    | some cur => vEnvSet curMap name (vResize cur.size rhsVal)
    | none     => vEnvSet curMap name rhsVal
  | .bitSel name idxE =>
    let cur := (vEnvGet? curMap name <|> vEnvGet? baseEnv name).getD #[]
    vEnvSet curMap name (vWriteBit cur (evalVExpr baseEnv idxE) (rhsVal.getD 0 .x))
  | .partSel name hi lo =>
    let cur := (vEnvGet? curMap name <|> vEnvGet? baseEnv name).getD (Bit4.allX (hi + 1))
    vEnvSet curMap name (vWriteSlice cur rhsVal hi lo)
  | .dynPartSel name hiE loE =>
    match Bit4.bitsToOptionNat (evalVExpr baseEnv hiE), Bit4.bitsToOptionNat (evalVExpr baseEnv loE) with
    | some hi, some lo =>
      let cur := (vEnvGet? curMap name <|> vEnvGet? baseEnv name).getD (Bit4.allX (hi + 1))
      vEnvSet curMap name (vWriteSlice cur rhsVal hi lo)
    | _, _ => curMap
  | .concat items =>
    (writeVLhsListMsb baseEnv curMap rhsVal items).1

/-- Walk MSB-first LHS concat right-to-left (LSB-first), returning `(updatedMap, bitsConsumed)`. -/
def writeVLhsListMsb (baseEnv curMap : VEnv) (rhsVal : VVal) : List VLhs → VEnv × Nat
  | [] => (curMap, 0)
  | item :: rest =>
    let (m1, off) := writeVLhsListMsb baseEnv curMap rhsVal rest
    let w := vLhsWidth baseEnv item
    let slice := Array.ofFn (n := w) fun i => rhsVal.getD (off + i.val) .zero
    (writeVLhs baseEnv m1 item slice, off + w)
end

/-- Find the first matching arm body in a Verilog `case` statement (or `defaultBr`). -/
def findCaseBody (env : VEnv) (sv : VVal) : List (VExpr × VStmt) → VStmt → VStmt
  | [], defBr => defBr
  | (pat, body) :: rest, defBr =>
    if vCaseEq sv (evalVExpr env pat) == #[.one] then body
    else findCaseBody env sv rest defBr

theorem sizeOf_findCaseBody (env : VEnv) (sv : VVal) (arms : List (VExpr × VStmt)) (defBr : VStmt) :
    sizeOf (findCaseBody env sv arms defBr) ≤ sizeOf arms + sizeOf defBr := by
  induction arms with
  | nil => simp [findCaseBody]
  | cons arm rest ih =>
    rcases arm with ⟨pat, body⟩
    unfold findCaseBody
    split
    · simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega
    · simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega

mutual
/-- Total IEEE-1364 behavioral statement evaluator returning `(blockingEnv, pendingNB)`. -/
def evalVStmt (env nb : VEnv) (s : VStmt) : VEnv × VEnv :=
  match s with
  | .noop => (env, nb)
  | .seq stmts => evalVStmtSeq env nb stmts
  | .blockAssign lhs rhs =>
    let v := evalVExpr env rhs
    (writeVLhs env env lhs v, nb)
  | .nonblockAssign lhs rhs =>
    let v := evalVExpr env rhs
    (env, writeVLhs env nb lhs v)
  | .ifElse cond t f =>
    if verilogIsTrue (evalVExpr env cond) then evalVStmt env nb t else evalVStmt env nb f
  | .caseStmt scrut arms defBr =>
    evalVStmt env nb (findCaseBody env (evalVExpr env scrut) arms defBr)
termination_by sizeOf s
decreasing_by
  all_goals simp_wf
  all_goals try (have := sizeOf_findCaseBody env (evalVExpr env scrut) arms defBr; omega)
  all_goals omega

def evalVStmtSeq (env nb : VEnv) (stmts : List VStmt) : VEnv × VEnv :=
  match stmts with
  | [] => (env, nb)
  | s :: rest =>
    let (e1, n1) := evalVStmt env nb s
    evalVStmtSeq e1 n1 rest
termination_by sizeOf stmts
end

/-- Execute a combinational `always` block (committing any NBAs immediately). -/
@[inline] def evalCombAlways (env : VEnv) (body : VStmt) : VEnv :=
  let (e1, nb1) := evalVStmt env [] body
  commitNB e1 nb1

/-- Execute a continuous `assign lhs = rhs;` onto `env`. -/
@[inline] def evalAssign (env : VEnv) (lhs : VLhs) (rhs : VExpr) : VEnv :=
  writeVLhs env env lhs (evalVExpr env rhs)

mutual
/-- Collect every variable name written by a `VLhs`. -/
def vLhsVars : VLhs → List String
  | .var name => [name]
  | .bitSel name _ => [name]
  | .partSel name _ _ => [name]
  | .dynPartSel name _ _ => [name]
  | .concat items => vLhsVarsList items

def vLhsVarsList : List VLhs → List String
  | [] => []
  | i :: rest => vLhsVars i ++ vLhsVarsList rest
end

mutual
/-- Collect every variable name written anywhere in a `VStmt` (used to verify
    inactive/async blocks are completely disjoint from the active datapath). -/
def vStmtAssignedVars : VStmt → List String
  | .noop => []
  | .seq stmts => vStmtListAssignedVars stmts
  | .blockAssign lhs _ => vLhsVars lhs
  | .nonblockAssign lhs _ => vLhsVars lhs
  | .ifElse _ t f => vStmtAssignedVars t ++ vStmtAssignedVars f
  | .caseStmt _ arms defBr => vStmtCaseAssignedVars arms ++ vStmtAssignedVars defBr

def vStmtListAssignedVars : List VStmt → List String
  | [] => []
  | s :: rest => vStmtAssignedVars s ++ vStmtListAssignedVars rest

def vStmtCaseAssignedVars : List (VExpr × VStmt) → List String
  | [] => []
  | (_, b) :: rest => vStmtAssignedVars b ++ vStmtCaseAssignedVars rest
end

/-- Kind of Verilog port/net/register declaration. -/
inductive VDeclKind where
  | input
  | output
  | inout
  | wire
  | reg
  | integer
  deriving DecidableEq, Repr, Inhabited

/-- Packed vector range in a Verilog declaration:
    - `scalar`: implicit 1-bit scalar (no `[hi:lo]`)
    - `const hi lo`: literal `[hi:lo]` (packed width `hi - lo + 1` for `hi ≥ lo`)
    - `paramSub1 param`: `[param - 1 : 0]` (e.g. `reg [BIT_WIDTH_1-1:0] mem_b`) -/
inductive VRange where
  | scalar
  | const (hi lo : Nat)
  | paramSub1 (param : String)
  deriving DecidableEq, Repr, Inhabited

/-- Single parsed Verilog port, wire, reg, or integer declaration. -/
structure VDecl where
  kind  : VDeclKind
  name  : String
  range : VRange
  deriving DecidableEq, Repr, Inhabited

/-- Single parsed Verilog `parameter` / `localparam` declaration, retaining its optional
    packed range (`none` = unranged IEEE-1364 parameter taking the override's width;
    `some rng` = explicitly bounded packed range `[hi:lo]`). -/
structure VParam where
  name  : String
  range : Option VRange
  value : VExpr
  deriving DecidableEq, Repr, Inhabited

/-- Complete parsed representation of one behavioral Verilog module from `prim_sim.v`,
    including module header ports, port/net/register declarations with exact packed ranges,
    parameters with optional packed ranges, continuous assignments, net/reg initializers,
    `initial` blocks, `always` blocks (with exact sensitivity lists), and primitive/submodule
    instantiations. -/
structure VModParsed where
  name      : String
  ports     : List String := []
  decls     : List VDecl := []
  params    : List VParam := []
  assigns   : List (VLhs × VExpr)
  regInits  : List (String × VExpr)
  wireInits : List (String × VExpr)
  inits     : List VStmt
  always    : List (List String × VStmt)
  insts     : List (String × List String)
  deriving DecidableEq, Repr, Inhabited

/-! ## 3. Fitted Netlist Invariants & Parametric Primitive Semantics -/

/-- Exact fitted-configuration invariant satisfied by `stories260k_boundary` and
    `stories260k_service`: all ALU modes `< 4`, all pROM widths in `{1, 4, 16}`,
    all SDPB widths in `{1, 16, 32}`, all DSPs `(27, 36)` or `(27, 18)`, exact port
    bus widths, and no internal `.buf` cells (`IBUF`/`OBUF` live only on board pads). -/
structure NetlistFitted (net : Netlist) : Prop where
  combFitted : ∀ i (hi : i < net.combCells.size),
    match net.combCells[i] with
    | .buf _ _ => False
    | .alu mode _ _ _ _ _ _ => mode < 4
    | .mult12 _ aW bW => aW.size = 12 ∧ bW.size = 12
    | .ram16Rd _ _ radW => radW.size = 4
    | .mult27Rd idx _ => ∀ h : idx < net.dsps.size, (net.dsps[idx]).wa = 27 ∧ (net.dsps[idx]).wb = 36
    | .multAluRd idx _ => ∀ h : idx < net.dsps.size, (net.dsps[idx]).wa = 27 ∧ (net.dsps[idx]).wb = 18
    | _ => True
  ram16Fitted : ∀ i (hi : i < net.ram16s.size),
    (net.ram16s[i]).wad.size = 4 ∧ (net.ram16s[i]).di.size = 4
  promFitted : ∀ i (hi : i < net.proms.size),
    ((net.proms[i]).bitWidth = 1 ∨ (net.proms[i]).bitWidth = 4 ∨ (net.proms[i]).bitWidth = 16) ∧
    (net.proms[i]).ad.size = 14
  sdpbFitted : ∀ i (hi : i < net.sdpbs.size),
    ((net.sdpbs[i]).bitWidth = 1 ∨ (net.sdpbs[i]).bitWidth = 16 ∨ (net.sdpbs[i]).bitWidth = 32) ∧
    (net.sdpbs[i]).ada.size = 14 ∧ (net.sdpbs[i]).adb.size = 14 ∧
    (net.sdpbs[i]).di.size = (net.sdpbs[i]).bitWidth
  sdpx9bFitted : ∀ i (hi : i < net.sdpx9bs.size),
    (net.sdpx9bs[i]).ada.size = 14 ∧ (net.sdpx9bs[i]).adb.size = 14 ∧ (net.sdpx9bs[i]).di.size = 9
  dspFitted : ∀ i (hi : i < net.dsps.size),
    (((net.dsps[i]).wa = 27 ∧ (net.dsps[i]).wb = 36) ∨
     ((net.dsps[i]).wa = 27 ∧ (net.dsps[i]).wb = 18)) ∧
    (net.dsps[i]).a.size = (net.dsps[i]).wa ∧ (net.dsps[i]).b.size = (net.dsps[i]).wb

theorem NetlistFitted.toDspWellFormed {net : Netlist} (h : NetlistFitted net) :
    NetlistDspWellFormed net :=
  fun i hi => ⟨(h.dspFitted i hi).2.1, (h.dspFitted i hi).2.2⟩

/-- Decidable Bool check for `NetlistFitted`. -/
def combCellFittedBool (dsps : Array DspCell) : CombCell → Bool
  | .buf _ _ => false
  | .alu mode _ _ _ _ _ _ => decide (mode < 4)
  | .mult12 _ aW bW => aW.size == 12 && bW.size == 12
  | .ram16Rd _ _ radW => radW.size == 4
  | .mult27Rd idx _ =>
    if h : idx < dsps.size then (dsps[idx]).wa == 27 && (dsps[idx]).wb == 36 else true
  | .multAluRd idx _ =>
    if h : idx < dsps.size then (dsps[idx]).wa == 27 && (dsps[idx]).wb == 18 else true
  | _ => true

def netlistFittedBool (net : Netlist) : Bool :=
  (net.combCells.all (combCellFittedBool net.dsps)) &&
  (net.ram16s.all fun r => r.wad.size == 4 && r.di.size == 4) &&
  (net.proms.all fun p => (p.bitWidth == 1 || p.bitWidth == 4 || p.bitWidth == 16) && p.ad.size == 14) &&
  (net.sdpbs.all fun s =>
    (s.bitWidth == 1 || s.bitWidth == 16 || s.bitWidth == 32) &&
    s.ada.size == 14 && s.adb.size == 14 && s.di.size == s.bitWidth) &&
  (net.sdpx9bs.all fun x => x.ada.size == 14 && x.adb.size == 14 && x.di.size == 9) &&
  (net.dsps.all fun d =>
    ((d.wa == 27 && d.wb == 36) || (d.wa == 27 && d.wb == 18)) &&
    d.a.size == d.wa && d.b.size == d.wb)

theorem netlistFitted_of_bool (net : Netlist) (hb : netlistFittedBool net = true) :
    NetlistFitted net := by
  unfold netlistFittedBool at hb
  simp only [Bool.and_eq_true, Array.all_eq_true] at hb
  rcases hb with ⟨⟨⟨⟨⟨hc, hr⟩, hp⟩, hsb⟩, hx⟩, hd⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hci := hc i hi
    cases hcell : net.combCells[i] with
    | buf _ _ => simp [hcell, combCellFittedBool] at hci
    | alu mode _ _ _ _ _ _ => simpa [hcell, combCellFittedBool] using hci
    | mult12 _ aW bW =>
      simp only [hcell, combCellFittedBool, Bool.and_eq_true, beq_iff_eq] at hci; exact hci
    | ram16Rd _ _ radW =>
      simp only [hcell, combCellFittedBool, beq_iff_eq] at hci; exact hci
    | mult27Rd idx _ =>
      intro hidx
      simp only [hcell, combCellFittedBool, hidx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hci
      exact hci
    | multAluRd idx _ =>
      intro hidx
      simp only [hcell, combCellFittedBool, hidx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hci
      exact hci
    | _ => trivial
  · intro i hi
    have hri := hr i hi
    simp only [beq_iff_eq] at hri; exact hri
  · intro i hi
    have hpi := hp i hi
    simp only [Bool.or_eq_true, beq_iff_eq] at hpi
    exact ⟨by rcases hpi.1 with (h1 | h4) | h16; exact Or.inl h1; exact Or.inr (Or.inl h4); exact Or.inr (Or.inr h16), hpi.2⟩
  · intro i hi
    have hsbi := hsb i hi
    simp only [Bool.or_eq_true, beq_iff_eq] at hsbi
    exact ⟨by rcases hsbi.1.1.1 with (h1 | h16) | h32; exact Or.inl h1; exact Or.inr (Or.inl h16); exact Or.inr (Or.inr h32),
           hsbi.1.1.2, hsbi.1.2, hsbi.2⟩
  · intro i hi
    have hxi := hx i hi
    simp only [beq_iff_eq] at hxi
    exact ⟨hxi.1.1, hxi.1.2, hxi.2⟩
  · intro i hi
    have hdi := hd i hi
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hdi
    exact ⟨hdi.1.1, hdi.1.2, hdi.2⟩

/-- First-class primitive semantics record for the 25 Gowin GW5A primitives used in
    `stories260k.vg`. Can be instantiated directly from parsed `prim_sim.v` ASTs
    (`VerilogPrimLib.toPrimSemantics`) or by `gowinPrimSemantics`. -/
structure PrimSemantics where
  vccVal       : Bit4
  gndVal       : Bit4
  bufFn        : Bit4 → Bit4
  ibufFn       : Bit4 → Bit4
  obufFn       : Bit4 → Bit4
  invFn        : Bit4 → Bit4
  lut2Fn       : Nat → Bit4 → Bit4 → Bit4
  lut3Fn       : Nat → Bit4 → Bit4 → Bit4 → Bit4
  lut4Fn       : Nat → Bit4 → Bit4 → Bit4 → Bit4 → Bit4
  mux2Fn       : Bit4 → Bit4 → Bit4 → Bit4
  aluFn        : Nat → Bit4 → Bit4 → Bit4 → Bit4 → Bit4 × Bit4
  mult12Fn     : Array Bit4 → Array Bit4 → Array Bit4
  mult27Fn     : Array Bit4 → Array Bit4 → Array Bit4
  multAluFn    : Array Bit4 → Array Bit4 → Array Bit4
  dffSyncFn    : Bool → Bit4 → Bit4 → Bit4 → Bit4 → Bit4
  dffAsyncPh   : Bool → Bit4 → Bit4 → Bit4
  dffAsyncRs   : Bool → Bit4 → Bit4 → Bit4 → Bit4 → Bit4
  ram16RdFn    : Array Bit4 → Array Bit4 → Array Bit4
  ram16WrFn    : Array Bit4 → Bit4 → Array Bit4 → Array Bit4 → Array Bit4
  promNextFn   : Array Nat → Nat → Array Bit4 → Bit4 → Bit4 → Array Bit4 → Array Bit4
  sdpbNextFn   : Nat → SdpbState → Bit4 → Bit4 → Bit4 → Array Bit4 → Array Bit4 → Array Bit4 → SdpbState
  sdpx9bNextFn : Sdpx9bState → Bit4 → Bit4 → Bit4 → Array Bit4 → Array Bit4 → Array Bit4 → Sdpx9bState
  dspNextFn    : Nat → Nat → DspRegState → Bit4 → Bit4 → Array Bit4 → Array Bit4 → DspRegState

/-- Exact IEEE-1364 1-bit ternary `s ? t : f` (preserves `.z` on binary `s`, unlike `mux2` UDP). -/
@[inline] def ite4Verilog (s t f : Bit4) : Bit4 :=
  match s with
  | .one  => t
  | .zero => f
  | _     => Bit4.mux2 f t .x

private theorem ite4_le_ite4Verilog (s t f : Bit4) : Bit4.ite4 s t f ≤ ite4Verilog s t f := by
  cases s <;> cases t <;> cases f <;> decide

private theorem ite4Verilog_mono {s1 s2 t1 t2 f1 f2 : Bit4}
    (hs : s1 ≤ s2) (ht : t1 ≤ t2) (hf : f1 ≤ f2) :
    ite4Verilog s1 t1 f1 ≤ ite4Verilog s2 t2 f2 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hf with rfl | rfl
  · exact Bit4.x_le _
  · cases f1 <;> exact Bit4.x_le _
  · cases t1 <;> exact Bit4.x_le _
  · cases t1 <;> cases f1 <;> cases s2 <;> decide
  · cases s1 <;> exact Bit4.x_le _
  · cases s1 <;> cases f1 <;> cases t2 <;> decide
  · cases s1 <;> cases t1 <;> cases f2 <;> decide
  · exact Bit4.le_refl _

/-- Exact Gowin `prim_sim.v` `ALU` (`SUM = S ^ CIN; COUT = S ? CIN : C;`). -/
@[inline] def evalAluGowin (mode : Nat) (i0 i1 i3 cin : Bit4) : Bit4 × Bit4 :=
  let (s, c) :=
    match mode with
    | 0 => (Bit4.xor i0 i1, i0)
    | 1 => (Bit4.xor i0 i1.not, i0)
    | 2 => (ite4Verilog i3 (Bit4.xor i0 i1) (Bit4.xor i0 i1.not), i0)
    | 3 => (Bit4.xor i0 i1.not, .one)
    | _ => (.x, .x)
  (Bit4.xor s cin, ite4Verilog s cin c)

theorem evalAlu_le_gowin (mode : Nat) (a b d ci : Bit4) :
    (evalAlu mode a b d ci).1 ≤ (evalAluGowin mode a b d ci).1 ∧
    (evalAlu mode a b d ci).2 ≤ (evalAluGowin mode a b d ci).2 := by
  match mode with
  | 0 =>
    dsimp only [evalAlu, evalAluGowin]
    exact ⟨Bit4.le_refl _, ite4_le_ite4Verilog _ _ _⟩
  | 1 =>
    dsimp only [evalAlu, evalAluGowin]
    exact ⟨Bit4.le_refl _, ite4_le_ite4Verilog _ _ _⟩
  | 2 =>
    dsimp only [evalAlu, evalAluGowin]
    have hs := ite4_le_ite4Verilog d (Bit4.xor a b) (Bit4.xor a b.not)
    exact ⟨Bit4.xor_mono hs (Bit4.le_refl _),
           Bit4.le_trans (ite4_le_ite4Verilog _ _ _) (ite4Verilog_mono hs (Bit4.le_refl _) (Bit4.le_refl _))⟩
  | 3 =>
    dsimp only [evalAlu, evalAluGowin]
    exact ⟨Bit4.le_refl _, ite4_le_ite4Verilog _ _ _⟩
  | _ + 4 =>
    dsimp only [evalAlu, evalAluGowin]
    exact ⟨Bit4.le_refl _, Bit4.le_refl _⟩

/-- Exact Gowin `prim_sim.v` instantiation of `PrimSemantics`. -/
def gowinPrimSemantics : PrimSemantics where
  vccVal       := .one
  gndVal       := .zero
  bufFn        := toLogic1
  ibufFn       := toLogic1
  obufFn       := toLogic1
  invFn        := Bit4.not
  lut2Fn       := Bit4.lut2
  lut3Fn       := Bit4.lut3
  lut4Fn       := Bit4.lut4
  mux2Fn       := fun a b s => Bit4.ite4 s b a
  aluFn        := evalAluGowin
  mult12Fn     := signedMul4 12 12 24
  mult27Fn     := signedMul4 27 36 63
  multAluFn    := signedMul4 27 18 48
  dffSyncFn    := dffSyncNextGowin
  dffAsyncPh   := dffAsyncPhaseGowin
  dffAsyncRs   := dffAsyncRiseGowin
  ram16RdFn    := ram16Read
  ram16WrFn    := ram16WriteGowin
  promNextFn   := promNextGowin
  sdpbNextFn   := sdpbNextGowin
  sdpx9bNextFn := sdpx9bNextGowin
  dspNextFn    := dspNextGowin

/-- Evaluate one combinational cell using primitive library `lib`. -/
def evalCombCellVerilog (lib : PrimSemantics) (st : CircuitState) (wires : Array Bit4)
    (cell : CombCell) : Array Bit4 :=
  match cell with
  | .vcc o => if o < wires.size then wires.set! o lib.vccVal else wires
  | .gnd o => if o < wires.size then wires.set! o lib.gndVal else wires
  | .buf o i =>
    let v := lib.bufFn (wires.getD i .x)
    if o < wires.size then wires.set! o v else wires
  | .inv o i =>
    let v := lib.invFn (wires.getD i .x)
    if o < wires.size then wires.set! o v else wires
  | .lut2 init o i0 i1 =>
    let v := lib.lut2Fn init (wires.getD i0 .x) (wires.getD i1 .x)
    if o < wires.size then wires.set! o v else wires
  | .lut3 init o i0 i1 i2 =>
    let v := lib.lut3Fn init (wires.getD i0 .x) (wires.getD i1 .x) (wires.getD i2 .x)
    if o < wires.size then wires.set! o v else wires
  | .lut4 init o i0 i1 i2 i3 =>
    let v := lib.lut4Fn init (wires.getD i0 .x) (wires.getD i1 .x) (wires.getD i2 .x) (wires.getD i3 .x)
    if o < wires.size then wires.set! o v else wires
  | .mux2 o i0 i1 s0 =>
    let v := lib.mux2Fn (wires.getD i0 .x) (wires.getD i1 .x) (wires.getD s0 .x)
    if o < wires.size then wires.set! o v else wires
  | .alu mode sumW coutW i0 i1 i3 cin =>
    let (s, c) := lib.aluFn mode (wires.getD i0 .x) (wires.getD i1 .x) (wires.getD i3 .x) (wires.getD cin .x)
    let w1 := if sumW < wires.size then wires.set! sumW s else wires
    if coutW < w1.size then w1.set! coutW c else w1
  | .mult12 outW aW bW =>
    setWires wires outW (lib.mult12Fn (getWires wires aW) (getWires wires bW))
  | .ram16Rd idx outW radW =>
    let mem := st.ram16s.getD idx (Bit4.allX 64)
    setWires wires outW (lib.ram16RdFn mem (getWires wires radW))
  | .mult27Rd idx outW =>
    let d := st.dsps.getD idx (dspAllX 27 36)
    setWires wires outW (lib.mult27Fn d.regA d.regB)
  | .multAluRd idx outW =>
    let d := st.dsps.getD idx (dspAllX 27 18)
    setWires wires outW (lib.multAluFn d.regA d.regB)

def evalCombAllVerilog (lib : PrimSemantics) (net : Netlist) (st : CircuitState)
    (wires : Array Bit4) : Array Bit4 :=
  net.combCells.foldl (evalCombCellVerilog lib st) wires

def applyAsyncPassVerilog (lib : PrimSemantics) (net : Netlist) (st : CircuitState)
    (wires : Array Bit4) : CircuitState :=
  let newDffs := Array.ofFn (n := net.dffs.size) fun i =>
    let d := net.dffs[i]!
    let q := st.dffs.getD i.val .x
    match d.kind with
    | .dffce => lib.dffAsyncPh false q (wires.getD d.ctrl .x)
    | .dffpe => lib.dffAsyncPh true  q (wires.getD d.ctrl .x)
    | _ => q
  { st with dffs := newDffs }

def evalCombWithInputsVerilog (lib : PrimSemantics) (net : Netlist) (st : CircuitState)
    (inputs : Array (WireId × Bit4)) : CircuitState × Array Bit4 :=
  let w0 := evalCombAllVerilog lib net st (seedDffs net st (seedInputs (Bit4.allX net.numWires) inputs))
  let stAsync := applyAsyncPassVerilog lib net st w0
  let wSeed :=
    seedSdpx9bsAux net stAsync
      (seedSdpbsAux net stAsync
        (seedPromsAux net stAsync
          (seedDffs net stAsync
            (seedInputs (Bit4.allX net.numWires) inputs))
          0 net.proms.size)
        0 net.sdpbs.size)
      0 net.sdpx9bs.size
  let w := evalCombAllVerilog lib net stAsync wSeed
  (stAsync, w)

def stepSeqEdgeVerilog (lib : PrimSemantics) (net : Netlist) (roms : Array (Array Nat))
    (st : CircuitState) (preWires : Array Bit4) (edgeNeg : Bool := false) : CircuitState :=
  let nextDffs := Array.ofFn (n := net.dffs.size) fun i =>
    let dff := net.dffs[i]!
    let q := st.dffs.getD i.val .x
    let d := preWires.getD dff.d .x
    let ce := preWires.getD dff.ce .x
    let ctrl := preWires.getD dff.ctrl .x
    if dff.negEdge == edgeNeg then
      match dff.kind with
      | .dffre => lib.dffSyncFn false q d ce ctrl
      | .dffse => lib.dffSyncFn true  q d ce ctrl
      | .dffce => lib.dffAsyncRs false q d ce ctrl
      | .dffpe => lib.dffAsyncRs true  q d ce ctrl
    else
      match dff.kind with
      | .dffce => lib.dffAsyncPh false q ctrl
      | .dffpe => lib.dffAsyncPh true  q ctrl
      | _ => q
  if edgeNeg then
    { st with dffs := nextDffs }
  else
    let nextRam16s := Array.ofFn (n := net.ram16s.size) fun i =>
      let r := net.ram16s[i]!
      let mem := st.ram16s.getD i.val (Bit4.allX 64)
      lib.ram16WrFn mem (preWires.getD r.wre .x) (getWires preWires r.wad) (getWires preWires r.di)
    let nextProms := Array.ofFn (n := net.proms.size) fun i =>
      let p := net.proms[i]!
      let bp := st.promBps.getD i.val (Bit4.allX p.bitWidth)
      let rows := roms.getD p.romIdx #[]
      lib.promNextFn rows p.bitWidth bp (preWires.getD p.ce .x) (preWires.getD p.rst .x) (getWires preWires p.ad)
    let nextSdpbs := Array.ofFn (n := net.sdpbs.size) fun i =>
      let s := net.sdpbs[i]!
      let cur := st.sdpbs.getD i.val (sdpbAllX s.bitWidth)
      lib.sdpbNextFn s.bitWidth cur (preWires.getD s.cea .x) (preWires.getD s.ceb .x) (preWires.getD s.rst .x)
        (getWires preWires s.ada) (getWires preWires s.adb) (getWires preWires s.di)
    let nextSdpx9bs := Array.ofFn (n := net.sdpx9bs.size) fun i =>
      let s := net.sdpx9bs[i]!
      let cur := st.sdpx9bs.getD i.val sdpx9bAllX
      lib.sdpx9bNextFn cur (preWires.getD s.cea .x) (preWires.getD s.ceb .x) (preWires.getD s.rst .x)
        (getWires preWires s.ada) (getWires preWires s.adb) (getWires preWires s.di)
    let nextDsps := Array.ofFn (n := net.dsps.size) fun i =>
      let d := net.dsps[i]!
      let cur := st.dsps.getD i.val (dspAllX d.wa d.wb)
      lib.dspNextFn d.wa d.wb cur (preWires.getD d.ce .x) (preWires.getD d.rst .x)
        (getWires preWires d.a) (getWires preWires d.b)
    { dffs := nextDffs, ram16s := nextRam16s, promBps := nextProms,
      sdpbs := nextSdpbs, sdpx9bs := nextSdpx9bs, dsps := nextDsps }

/-- One observed rising clock edge evaluated under primitive library `lib`. -/
def evalObservedRiseVerilog (lib : PrimSemantics) (net : Netlist) (roms : Array (Array Nat))
    (st : CircuitState) (inputs : Array (WireId × Bit4)) :
    CircuitState × Array Bit4 × Array Bit4 :=
  let (stPre, preWires) := evalCombWithInputsVerilog lib net st inputs
  let stNext := stepSeqEdgeVerilog lib net roms stPre preWires false
  let (stPost, postWires) := evalCombWithInputsVerilog lib net stNext inputs
  (stPost, preWires, postWires)

/-! ## 4. Soundness Predicate & Pure-Kernel Simulation Theorem -/

/-- Exact per-primitive 4-state soundness obligation for ANY primitive semantics `lib`
    specialized to the fitted configurations of `stories260k.vg`:
    conservative monotone `Primitives.*` is pointwise `≤ lib.*` in the 4-state information
    order `Bit4.le`, board pads preserve binary signals, and every sequential primitive
    preserves state array widths. -/
structure PrimLibSound (lib : PrimSemantics) : Prop where
  vcc_le      : Bit4.one ≤ lib.vccVal
  gnd_le      : Bit4.zero ≤ lib.gndVal
  ibuf_bin    : ∀ b : Bool, lib.ibufFn (Bit4.ofBool b) = Bit4.ofBool b
  obuf_bin    : ∀ b : Bool, lib.obufFn (Bit4.ofBool b) = Bit4.ofBool b
  inv_le      : ∀ a, Bit4.not a ≤ lib.invFn a
  lut2_le     : ∀ init a b, Bit4.lut2 init a b ≤ lib.lut2Fn init a b
  lut3_le     : ∀ init a b c, Bit4.lut3 init a b c ≤ lib.lut3Fn init a b c
  lut4_le     : ∀ init a b c d, Bit4.lut4 init a b c d ≤ lib.lut4Fn init a b c d
  mux2_le     : ∀ a b s, Bit4.ite4 s b a ≤ lib.mux2Fn a b s
  alu_le      : ∀ mode, mode < 4 → ∀ a b d ci,
                  (evalAlu mode a b d ci).1 ≤ (lib.aluFn mode a b d ci).1 ∧
                  (evalAlu mode a b d ci).2 ≤ (lib.aluFn mode a b d ci).2
  mult12_le   : ∀ a b, a.size = 12 → b.size = 12 →
                  Bit4.arrayLe (signedMul4 12 12 24 a b) (lib.mult12Fn a b)
  mult27_le   : ∀ a b, a.size = 27 → b.size = 36 →
                  Bit4.arrayLe (signedMul4 27 36 63 a b) (lib.mult27Fn a b)
  multAlu_le  : ∀ a b, a.size = 27 → b.size = 18 →
                  Bit4.arrayLe (signedMul4 27 18 48 a b) (lib.multAluFn a b)
  dffSync_le  : ∀ rv q d ce rst, dffSyncNext rv q d ce rst ≤ lib.dffSyncFn rv q d ce rst
  dffAsyncPh_le : ∀ av q ctrl, dffAsyncPhase av q ctrl ≤ lib.dffAsyncPh av q ctrl
  dffAsyncRs_le : ∀ av q d ce ctrl, dffAsyncRise av q d ce ctrl ≤ lib.dffAsyncRs av q d ce ctrl
  ram16Rd_le  : ∀ mem rad, mem.size = 64 → rad.size = 4 →
                  Bit4.arrayLe (ram16Read mem rad) (lib.ram16RdFn mem rad)
  ram16Wr_sz  : ∀ mem, mem.size = 64 → ∀ wre wad di, wad.size = 4 → di.size = 4 →
                  (lib.ram16WrFn mem wre wad di).size = 64
  ram16Wr_le  : ∀ mem, mem.size = 64 → ∀ wre wad di, wad.size = 4 → di.size = 4 →
                  Bit4.arrayLe (ram16Write mem wre wad di) (lib.ram16WrFn mem wre wad di)
  prom_sz     : ∀ rows bw bp, bp.size = bw → (bw = 1 ∨ bw = 4 ∨ bw = 16) →
                  ∀ ce rst ad, ad.size = 14 → (lib.promNextFn rows bw bp ce rst ad).size = bw
  prom_le     : ∀ rows bw bp, bp.size = bw → (bw = 1 ∨ bw = 4 ∨ bw = 16) →
                  ∀ ce rst ad, ad.size = 14 →
                  Bit4.arrayLe (promNext rows bw bp ce rst ad) (lib.promNextFn rows bw bp ce rst ad)
  sdpb_sz     : ∀ bw st, st.mem.size = 16384 → st.bpReg.size = bw →
                  (bw = 1 ∨ bw = 16 ∨ bw = 32) →
                  ∀ cea ceb rst ada adb di, ada.size = 14 → adb.size = 14 → di.size = bw →
                  (lib.sdpbNextFn bw st cea ceb rst ada adb di).mem.size = 16384 ∧
                  (lib.sdpbNextFn bw st cea ceb rst ada adb di).bpReg.size = bw
  sdpb_le     : ∀ bw st, st.mem.size = 16384 → st.bpReg.size = bw →
                  (bw = 1 ∨ bw = 16 ∨ bw = 32) →
                  ∀ cea ceb rst ada adb di, ada.size = 14 → adb.size = 14 → di.size = bw →
                  Bit4.arrayLe (sdpbNext bw st cea ceb rst ada adb di).mem
                               (lib.sdpbNextFn bw st cea ceb rst ada adb di).mem ∧
                  Bit4.arrayLe (sdpbNext bw st cea ceb rst ada adb di).bpReg
                               (lib.sdpbNextFn bw st cea ceb rst ada adb di).bpReg
  sdpx9b_sz   : ∀ st, st.mem.size = 18432 → st.bpReg.size = 9 →
                  ∀ cea ceb rst ada adb di, ada.size = 14 → adb.size = 14 → di.size = 9 →
                  (lib.sdpx9bNextFn st cea ceb rst ada adb di).mem.size = 18432 ∧
                  (lib.sdpx9bNextFn st cea ceb rst ada adb di).bpReg.size = 9
  sdpx9b_le   : ∀ st, st.mem.size = 18432 → st.bpReg.size = 9 →
                  ∀ cea ceb rst ada adb di, ada.size = 14 → adb.size = 14 → di.size = 9 →
                  Bit4.arrayLe (sdpx9bNext st cea ceb rst ada adb di).mem
                               (lib.sdpx9bNextFn st cea ceb rst ada adb di).mem ∧
                  Bit4.arrayLe (sdpx9bNext st cea ceb rst ada adb di).bpReg
                               (lib.sdpx9bNextFn st cea ceb rst ada adb di).bpReg
  dsp_sz      : ∀ wa wb st, st.regA.size = wa → st.regB.size = wb →
                  ((wa = 27 ∧ wb = 36) ∨ (wa = 27 ∧ wb = 18)) →
                  ∀ ce rst a b, a.size = wa → b.size = wb →
                  (lib.dspNextFn wa wb st ce rst a b).regA.size = wa ∧
                  (lib.dspNextFn wa wb st ce rst a b).regB.size = wb
  dsp_le      : ∀ wa wb st, st.regA.size = wa → st.regB.size = wb →
                  ((wa = 27 ∧ wb = 36) ∨ (wa = 27 ∧ wb = 18)) →
                  ∀ ce rst a b, a.size = wa → b.size = wb →
                  Bit4.arrayLe (dspNext wa wb st ce rst a b).regA (lib.dspNextFn wa wb st ce rst a b).regA ∧
                  Bit4.arrayLe (dspNext wa wb st ce rst a b).regB (lib.dspNextFn wa wb st ce rst a b).regB

/-- Pure-kernel witness: `gowinPrimSemantics` satisfies `PrimLibSound`. -/
theorem gowinPrimSemantics_sound : PrimLibSound gowinPrimSemantics where
  vcc_le := Bit4.le_refl _
  gnd_le := Bit4.le_refl _
  ibuf_bin b := by cases b <;> rfl
  obuf_bin b := by cases b <;> rfl
  inv_le _ := Bit4.le_refl _
  lut2_le _ _ _ := Bit4.le_refl _
  lut3_le _ _ _ _ := Bit4.le_refl _
  lut4_le _ _ _ _ _ := Bit4.le_refl _
  mux2_le _ _ _ := Bit4.le_refl _
  alu_le mode _ := evalAlu_le_gowin mode
  mult12_le _ _ _ _ := arrayLe_refl _
  mult27_le _ _ _ _ := arrayLe_refl _
  multAlu_le _ _ _ _ := arrayLe_refl _
  dffSync_le := dffSyncNext_le_gowin
  dffAsyncPh_le := dffRstOverride_le_gowin
  dffAsyncRs_le := dffSyncNext_le_gowin
  ram16Rd_le _ _ _ _ := arrayLe_refl _
  ram16Wr_sz mem hmem wre wad di _ _ := ram16Write_size_gowin mem hmem wre wad di
  ram16Wr_le mem hmem wre wad di _ _ := ram16Write_le_gowin mem hmem wre wad di
  prom_sz rows bw bp hbp _ ce rst ad _ := promNext_size_gowin rows bw bp hbp ce rst ad
  prom_le rows bw bp hbp _ ce rst ad _ := promNext_le_gowin rows bw bp hbp ce rst ad
  sdpb_sz bw st hm hb _ cea ceb rst ada adb di _ _ _ := sdpbNext_size_gowin bw st hm hb cea ceb rst ada adb di
  sdpb_le bw st hm hb _ cea ceb rst ada adb di _ _ _ := sdpbNext_le_gowin bw st hm hb cea ceb rst ada adb di
  sdpx9b_sz st hm hb cea ceb rst ada adb di _ _ _ := sdpx9bNext_size_gowin st hm hb cea ceb rst ada adb di
  sdpx9b_le st hm hb cea ceb rst ada adb di _ _ _ := sdpx9bNext_le_gowin st hm hb cea ceb rst ada adb di
  dsp_sz wa wb st ha hb _ ce rst a b hsa hsb := dspNext_size_gowin wa wb st ha hb ce rst a b hsa hsb
  dsp_le wa wb st ha hb _ ce rst a b hsa hsb := dspNext_le_gowin wa wb st ha hb ce rst a b hsa hsb

private theorem arrayLe_set!_v {a b : Array Bit4} (h : Bit4.arrayLe a b) (idx : Nat)
    {bx by_ : Bit4} (hxy : bx ≤ by_) :
    Bit4.arrayLe (a.set! idx bx) (b.set! idx by_) := by
  refine ⟨by simp [h.1], fun i h1 h2 => ?_⟩
  simp only [Array.size_set!] at h1 h2
  by_cases hlt : idx < a.size
  · have hltb : idx < b.size := h.1 ▸ hlt
    by_cases heq : i = idx
    · subst heq; simp only [Array.set!, Array.setIfInBounds, hlt, hltb, ↓reduceDIte, Array.getElem_set_self]; exact hxy
    · simp only [Array.set!, Array.setIfInBounds, hlt, hltb, ↓reduceDIte,
                 Array.getElem_set_ne hlt h1 (Ne.symm heq), Array.getElem_set_ne hltb h2 (Ne.symm heq)]
      exact h.2 i h1 h2
  · have hltb : ¬(idx < b.size) := h.1 ▸ hlt
    simp only [Array.set!, Array.setIfInBounds, hlt, hltb, ↓reduceDIte]
    exact h.2 i h1 h2

private theorem arrayLe_setIf_v {a b : Array Bit4} (h : Bit4.arrayLe a b) (idx : Nat)
    {bx by_ : Bit4} (hxy : bx ≤ by_) :
    Bit4.arrayLe (if idx < a.size then a.set! idx bx else a)
                 (if idx < b.size then b.set! idx by_ else b) := by
  rw [h.1]
  split
  · exact arrayLe_set!_v h idx hxy
  · exact h

private theorem setWiresAux_le_v {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    (ids : Array WireId) {v1 v2 : Array Bit4} (hv : Bit4.arrayLe v1 v2) (i rem : Nat) :
    Bit4.arrayLe (setWiresAux w1 ids v1 i rem) (setWiresAux w2 ids v2 i rem) := by
  induction rem generalizing w1 w2 i with
  | zero => exact hw
  | succ rem ih =>
    unfold setWiresAux
    dsimp only
    rw [hw.1]
    have hbit : v1.getD i .x ≤ v2.getD i .x := by
      by_cases hi : i < v1.size
      · have hi2 : i < v2.size := hv.1 ▸ hi
        simp only [Array.getD, hi, hi2, ↓reduceDIte]; exact hv.2 i hi hi2
      · have hi2 : ¬(i < v2.size) := hv.1 ▸ hi
        simp only [Array.getD, hi, hi2, ↓reduceDIte]; exact Bit4.x_le _
    by_cases hlt : ids.getD i w2.size < w2.size
    · simp only [hlt, ↓reduceIte]
      exact ih (arrayLe_set!_v hw (ids.getD i w2.size) hbit) (i + 1)
    · simp only [hlt, ↓reduceIte]
      exact ih hw (i + 1)

private theorem evalCombCell_le_verilog (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (net : Netlist) (hfit : NetlistFitted net)
    (st : CircuitState) (hsh : StateShape net st) (wires : Array Bit4)
    (i : Nat) (hi : i < net.combCells.size) :
    Bit4.arrayLe (evalCombCell st wires net.combCells[i])
                 (evalCombCellVerilog lib st wires net.combCells[i]) := by
  have hcf := hfit.combFitted i hi
  cases hcell : net.combCells[i] with
  | vcc o => exact arrayLe_setIf_v (arrayLe_refl wires) o hlib.vcc_le
  | gnd o => exact arrayLe_setIf_v (arrayLe_refl wires) o hlib.gnd_le
  | buf o i => rw [hcell] at hcf; exact False.elim hcf
  | inv o i => exact arrayLe_setIf_v (arrayLe_refl wires) o (hlib.inv_le _)
  | lut2 init o i0 i1 => exact arrayLe_setIf_v (arrayLe_refl wires) o (hlib.lut2_le init _ _)
  | lut3 init o i0 i1 i2 => exact arrayLe_setIf_v (arrayLe_refl wires) o (hlib.lut3_le init _ _ _)
  | lut4 init o i0 i1 i2 i3 => exact arrayLe_setIf_v (arrayLe_refl wires) o (hlib.lut4_le init _ _ _ _)
  | mux2 o i0 i1 s0 => exact arrayLe_setIf_v (arrayLe_refl wires) o (hlib.mux2_le _ _ _)
  | alu mode sumW coutW i0 i1 i3 cin =>
    rw [hcell] at hcf
    dsimp only [evalCombCell, evalCombCellVerilog]
    have h := hlib.alu_le mode hcf (wires.getD i0 .x) (wires.getD i1 .x) (wires.getD i3 .x) (wires.getD cin .x)
    exact arrayLe_setIf_v (arrayLe_setIf_v (arrayLe_refl wires) sumW h.1) coutW h.2
  | mult12 outW aW bW =>
    rw [hcell] at hcf
    dsimp only [evalCombCell, evalCombCellVerilog, setWires]
    have hm := hlib.mult12_le (getWires wires aW) (getWires wires bW)
      (by simp [getWires, hcf.1]) (by simp [getWires, hcf.2])
    rw [hm.1]; exact setWiresAux_le_v (arrayLe_refl wires) outW hm 0 _
  | ram16Rd idx outW radW =>
    rw [hcell] at hcf
    dsimp only [evalCombCell, evalCombCellVerilog, setWires]
    have hmsz : (st.ram16s.getD idx (Bit4.allX 64)).size = 64 := by
      by_cases hidx : idx < st.ram16s.size
      · simp only [Array.getD, hidx, ↓reduceDIte]; exact hsh.2.2.1 idx hidx
      · simp [Array.getD, hidx, Bit4.allX]
    have hr := hlib.ram16Rd_le (st.ram16s.getD idx (Bit4.allX 64)) (getWires wires radW)
      hmsz (by simp [getWires, hcf])
    rw [hr.1]; exact setWiresAux_le_v (arrayLe_refl wires) outW hr 0 _
  | mult27Rd idx outW =>
    rw [hcell] at hcf
    dsimp only [evalCombCell, evalCombCellVerilog, setWires]
    have hdsz : (st.dsps.getD idx (dspAllX 27 36)).regA.size = 27 ∧
                (st.dsps.getD idx (dspAllX 27 36)).regB.size = 36 := by
      by_cases hidx : idx < st.dsps.size
      · have hidxN : idx < net.dsps.size := hsh.2.2.2.2.2.2.2.2.2.1 ▸ hidx
        have hwa := hcf hidxN
        have hss := hsh.2.2.2.2.2.2.2.2.2.2 idx hidx hidxN
        simp only [Array.getD, hidx, ↓reduceDIte]
        exact ⟨hss.1.trans hwa.1, hss.2.trans hwa.2⟩
      · simp [Array.getD, hidx, dspAllX, Bit4.allX]
    have hm := hlib.mult27_le _ _ hdsz.1 hdsz.2
    rw [hm.1]; exact setWiresAux_le_v (arrayLe_refl wires) outW hm 0 _
  | multAluRd idx outW =>
    rw [hcell] at hcf
    dsimp only [evalCombCell, evalCombCellVerilog, setWires]
    have hdsz : (st.dsps.getD idx (dspAllX 27 18)).regA.size = 27 ∧
                (st.dsps.getD idx (dspAllX 27 18)).regB.size = 18 := by
      by_cases hidx : idx < st.dsps.size
      · have hidxN : idx < net.dsps.size := hsh.2.2.2.2.2.2.2.2.2.1 ▸ hidx
        have hwa := hcf hidxN
        have hss := hsh.2.2.2.2.2.2.2.2.2.2 idx hidx hidxN
        simp only [Array.getD, hidx, ↓reduceDIte]
        exact ⟨hss.1.trans hwa.1, hss.2.trans hwa.2⟩
      · simp [Array.getD, hidx, dspAllX, Bit4.allX]
    have hm := hlib.multAlu_le _ _ hdsz.1 hdsz.2
    rw [hm.1]; exact setWiresAux_le_v (arrayLe_refl wires) outW hm 0 _

private theorem foldl_comb_le_aux (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (net : Netlist) (hfit : NetlistFitted net)
    (st : CircuitState) (hsh : StateShape net st)
    (idx rem : Nat) (hbound : idx + rem = net.combCells.size)
    {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2) :
    Bit4.arrayLe
      ((net.combCells.toList.drop idx).foldl (evalCombCell st) w1)
      ((net.combCells.toList.drop idx).foldl (evalCombCellVerilog lib st) w2) := by
  induction rem generalizing idx w1 w2 with
  | zero =>
    have hge : net.combCells.toList.length ≤ idx := by simp; omega
    rw [List.drop_of_length_le hge]; exact hw
  | succ rem ih =>
    have hlt : idx < net.combCells.size := by omega
    have hlen : idx < net.combCells.toList.length := by simpa using hlt
    rw [List.drop_eq_getElem_cons hlen, List.foldl_cons, List.foldl_cons]
    have h1 := evalCombCell_mono (stateLe_refl st) hw net.combCells[idx]
    have h2 := evalCombCell_le_verilog lib hlib net hfit st hsh w2 idx hlt
    exact ih (idx + 1) (by omega) (arrayLe_trans h1 h2)

private theorem evalCombAll_le_verilog (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (net : Netlist) (hfit : NetlistFitted net)
    (st : CircuitState) (hsh : StateShape net st)
    {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2) :
    Bit4.arrayLe (evalCombAll net st w1) (evalCombAllVerilog lib net st w2) := by
  unfold evalCombAll evalCombAllVerilog
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  simpa using foldl_comb_le_aux lib hlib net hfit st hsh 0 net.combCells.size (by omega) hw

theorem applyAsyncPassVerilog_shape (lib : PrimSemantics) (net : Netlist) {st : CircuitState}
    (hsh : StateShape net st) (wires : Array Bit4) :
    StateShape net (applyAsyncPassVerilog lib net st wires) := by
  rcases hsh with ⟨hd, hr, hrs, hp, hps, hsb, hsbs, hx, hxs, hdsp, hdsps⟩
  refine ⟨by simp [applyAsyncPassVerilog], hr, hrs, hp, hps, hsb, hsbs, hx, hxs, hdsp, hdsps⟩

theorem applyAsyncPass_le_verilog (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (net : Netlist) {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2) :
    StateLe (applyAsyncPass net s1 w1) (applyAsyncPassVerilog lib net s2 w2) := by
  have h1 := applyAsyncPass_mono net hs hw
  have h2 : StateLe (applyAsyncPass net s2 w2) (applyAsyncPassVerilog lib net s2 w2) := by
    refine ⟨?_, rfl, fun _ _ _ => arrayLe_refl _,
            rfl, fun _ _ _ => arrayLe_refl _,
            rfl, fun _ _ _ => ⟨arrayLe_refl _, arrayLe_refl _⟩,
            rfl, fun _ _ _ => ⟨arrayLe_refl _, arrayLe_refl _⟩,
            rfl, fun _ _ _ => ⟨arrayLe_refl _, arrayLe_refl _⟩⟩
    refine ⟨by simp [applyAsyncPass, applyAsyncPassVerilog], fun i h1' h2' => ?_⟩
    simp only [applyAsyncPass, applyAsyncPassVerilog, Array.getElem_ofFn]
    cases (net.dffs[i]!).kind with
    | dffce => exact hlib.dffAsyncPh_le false _ _
    | dffpe => exact hlib.dffAsyncPh_le true _ _
    | _ => exact Bit4.le_refl _
  exact stateLe_trans h1 h2

theorem evalCombWithInputs_le_verilog (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (net : Netlist) (hfit : NetlistFitted net)
    {sL sV : CircuitState} (hs : StateLe sL sV) (hshV : StateShape net sV)
    (inputs : Array (WireId × Bit4)) :
    let rL := evalCombWithInputs net sL inputs
    let rV := evalCombWithInputsVerilog lib net sV inputs
    StateLe rL.1 rV.1 ∧ Bit4.arrayLe rL.2 rV.2 := by
  unfold evalCombWithInputs evalCombWithInputsVerilog
  dsimp only
  have hSeed0 : Bit4.arrayLe
      (seedDffs net sL (seedInputs (Bit4.allX net.numWires) inputs))
      (seedDffs net sV (seedInputs (Bit4.allX net.numWires) inputs)) :=
    seedDffsAux_mono net hs (arrayLe_refl _) 0 net.dffs.size
  have hw0 : Bit4.arrayLe
      (evalCombAll net sL (seedDffs net sL (seedInputs (Bit4.allX net.numWires) inputs)))
      (evalCombAllVerilog lib net sV (seedDffs net sV (seedInputs (Bit4.allX net.numWires) inputs))) :=
    arrayLe_trans (evalCombAll_mono net hs hSeed0)
      (evalCombAll_le_verilog lib hlib net hfit sV hshV (arrayLe_refl _))
  have hAs := applyAsyncPass_le_verilog lib hlib net hs hw0
  have hshAs := applyAsyncPassVerilog_shape lib net hshV
    (evalCombAllVerilog lib net sV (seedDffs net sV (seedInputs (Bit4.allX net.numWires) inputs)))
  have hSeed1 : Bit4.arrayLe
      (seedSdpx9bsAux net (applyAsyncPass net sL _)
        (seedSdpbsAux net (applyAsyncPass net sL _)
          (seedPromsAux net (applyAsyncPass net sL _)
            (seedDffs net (applyAsyncPass net sL _) (seedInputs (Bit4.allX net.numWires) inputs))
            0 net.proms.size) 0 net.sdpbs.size) 0 net.sdpx9bs.size)
      (seedSdpx9bsAux net (applyAsyncPassVerilog lib net sV _)
        (seedSdpbsAux net (applyAsyncPassVerilog lib net sV _)
          (seedPromsAux net (applyAsyncPassVerilog lib net sV _)
            (seedDffs net (applyAsyncPassVerilog lib net sV _) (seedInputs (Bit4.allX net.numWires) inputs))
            0 net.proms.size) 0 net.sdpbs.size) 0 net.sdpx9bs.size) :=
    seedSdpx9bsAux_mono net hAs
      (seedSdpbsAux_mono net hAs
        (seedPromsAux_mono net hAs
          (seedDffsAux_mono net hAs (arrayLe_refl _) 0 net.dffs.size)
          0 net.proms.size) 0 net.sdpbs.size) 0 net.sdpx9bs.size
  exact ⟨hAs, arrayLe_trans (evalCombAll_mono net hAs hSeed1)
    (evalCombAll_le_verilog lib hlib net hfit _ hshAs (arrayLe_refl _))⟩

theorem stepSeqEdgeVerilog_shape (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (net : Netlist) (hfit : NetlistFitted net) (roms : Array (Array Nat))
    {st : CircuitState} (hsh : StateShape net st) (preWires : Array Bit4) (edgeNeg : Bool) :
    StateShape net (stepSeqEdgeVerilog lib net roms st preWires edgeNeg) := by
  rcases hsh with ⟨hd, hr, hrs, hp, hps, hsb, hsbs, hx, hxs, hdsp, hdsps⟩
  unfold stepSeqEdgeVerilog
  by_cases hneg : edgeNeg = true
  · simp only [hneg, ↓reduceIte]
    exact ⟨by simp, hr, hrs, hp, hps, hsb, hsbs, hx, hxs, hdsp, hdsps⟩
  · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp, by simp, ?_, by simp, ?_, by simp, ?_, by simp, ?_, by simp, ?_⟩
    · intro i hi
      simp only [Array.getElem_ofFn]
      have hiN : i < net.ram16s.size := by simpa using hi
      have hiS : i < st.ram16s.size := by omega
      have hrf := hfit.ram16Fitted i hiN
      apply hlib.ram16Wr_sz
      · simp only [Array.getD, hiS, ↓reduceDIte]; exact hrs i hiS
      · simp [getWires, getElem!_pos net.ram16s i hiN, hrf.1]
      · simp [getWires, getElem!_pos net.ram16s i hiN, hrf.2]
    · intro i h1 h2
      simp only [Array.getElem_ofFn]
      have hiS : i < st.promBps.size := by omega
      have hpf := hfit.promFitted i h2
      have hbw : (st.promBps.getD i (Bit4.allX (net.proms[i]!).bitWidth)).size = (net.proms[i]!).bitWidth := by
        simp only [Array.getD, hiS, ↓reduceDIte, getElem!_pos net.proms i h2]; exact hps i hiS h2
      simpa [getElem!_pos net.proms i h2] using
        hlib.prom_sz _ _ _ hbw (by simpa [getElem!_pos net.proms i h2] using hpf.1) _ _ _
          (by simp [getWires, hpf.2])
    · intro i h1 h2
      simp only [Array.getElem_ofFn]
      have hiS : i < st.sdpbs.size := by omega
      have hsf := hfit.sdpbFitted i h2
      have hcur : (st.sdpbs.getD i (sdpbAllX (net.sdpbs[i]!).bitWidth)).mem.size = 16384 ∧
                  (st.sdpbs.getD i (sdpbAllX (net.sdpbs[i]!).bitWidth)).bpReg.size = (net.sdpbs[i]!).bitWidth := by
        simp only [Array.getD, hiS, ↓reduceDIte, getElem!_pos net.sdpbs i h2]; exact hsbs i hiS h2
      simpa [getElem!_pos net.sdpbs i h2] using
        hlib.sdpb_sz _ _ hcur.1 hcur.2 (by simpa [getElem!_pos net.sdpbs i h2] using hsf.1) _ _ _ _ _ _
          (by simp [getWires, hsf.2.1])
          (by simp [getWires, hsf.2.2.1])
          (by simp [getWires, getElem!_pos net.sdpbs i h2, hsf.2.2.2])
    · intro i h1
      simp only [Array.getElem_ofFn]
      have hiN : i < net.sdpx9bs.size := by simpa using h1
      have hiS : i < st.sdpx9bs.size := by omega
      have hxf := hfit.sdpx9bFitted i hiN
      have hcur : (st.sdpx9bs.getD i sdpx9bAllX).mem.size = 18432 ∧
                  (st.sdpx9bs.getD i sdpx9bAllX).bpReg.size = 9 := by
        simp only [Array.getD, hiS, ↓reduceDIte]; exact hxs i hiS
      exact hlib.sdpx9b_sz _ hcur.1 hcur.2 _ _ _ _ _ _
        (by simp [getWires, getElem!_pos net.sdpx9bs i hiN, hxf.1])
        (by simp [getWires, getElem!_pos net.sdpx9bs i hiN, hxf.2.1])
        (by simp [getWires, getElem!_pos net.sdpx9bs i hiN, hxf.2.2])
    · intro i h1 h2
      simp only [Array.getElem_ofFn]
      have hiS : i < st.dsps.size := by omega
      have hdf := hfit.dspFitted i h2
      have hcur : (st.dsps.getD i (dspAllX (net.dsps[i]!).wa (net.dsps[i]!).wb)).regA.size = (net.dsps[i]!).wa ∧
                  (st.dsps.getD i (dspAllX (net.dsps[i]!).wa (net.dsps[i]!).wb)).regB.size = (net.dsps[i]!).wb := by
        simp only [Array.getD, hiS, ↓reduceDIte, getElem!_pos net.dsps i h2]; exact hdsps i hiS h2
      simpa [getElem!_pos net.dsps i h2] using
        hlib.dsp_sz _ _ _ hcur.1 hcur.2 (by simpa [getElem!_pos net.dsps i h2] using hdf.1) _ _ _ _
          (by simp [getWires, getElem!_pos net.dsps i h2, hdf.2.1])
          (by simp [getWires, getElem!_pos net.dsps i h2, hdf.2.2])

theorem stepSeqEdge_le_verilog (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (net : Netlist) (hfit : NetlistFitted net) (roms : Array (Array Nat))
    {st : CircuitState} (hsh : StateShape net st) (preWires : Array Bit4) (edgeNeg : Bool) :
    StateLe (stepSeqEdge net roms st preWires edgeNeg)
            (stepSeqEdgeVerilog lib net roms st preWires edgeNeg) := by
  rcases hsh with ⟨hd, hr, hrs, hp, hps, hsb, hsbs, hx, hxs, hdsp, hdsps⟩
  unfold stepSeqEdge stepSeqEdgeVerilog
  have hDff : Bit4.arrayLe
      (Array.ofFn (n := net.dffs.size) fun i =>
        let dff := net.dffs[i]!
        let q := st.dffs.getD i.val .x
        let d := preWires.getD dff.d .x
        let ce := preWires.getD dff.ce .x
        let ctrl := preWires.getD dff.ctrl .x
        if dff.negEdge == edgeNeg then
          match dff.kind with
          | .dffre => dffSyncNext false q d ce ctrl
          | .dffse => dffSyncNext true q d ce ctrl
          | .dffce => dffAsyncRise false q d ce ctrl
          | .dffpe => dffAsyncRise true q d ce ctrl
        else
          match dff.kind with
          | .dffce => dffAsyncPhase false q ctrl
          | .dffpe => dffAsyncPhase true q ctrl
          | _ => q)
      (Array.ofFn (n := net.dffs.size) fun i =>
        let dff := net.dffs[i]!
        let q := st.dffs.getD i.val .x
        let d := preWires.getD dff.d .x
        let ce := preWires.getD dff.ce .x
        let ctrl := preWires.getD dff.ctrl .x
        if dff.negEdge == edgeNeg then
          match dff.kind with
          | .dffre => lib.dffSyncFn false q d ce ctrl
          | .dffse => lib.dffSyncFn true q d ce ctrl
          | .dffce => lib.dffAsyncRs false q d ce ctrl
          | .dffpe => lib.dffAsyncRs true q d ce ctrl
        else
          match dff.kind with
          | .dffce => lib.dffAsyncPh false q ctrl
          | .dffpe => lib.dffAsyncPh true q ctrl
          | _ => q) := by
    refine ⟨by simp, fun i h1 _ => ?_⟩
    simp only [Array.getElem_ofFn]
    split
    · cases (net.dffs[i]!).kind with
      | dffre => exact hlib.dffSync_le false _ _ _ _
      | dffse => exact hlib.dffSync_le true _ _ _ _
      | dffce => exact hlib.dffAsyncRs_le false _ _ _ _
      | dffpe => exact hlib.dffAsyncRs_le true _ _ _ _
    · cases (net.dffs[i]!).kind with
      | dffce => exact hlib.dffAsyncPh_le false _ _
      | dffpe => exact hlib.dffAsyncPh_le true _ _
      | _ => exact Bit4.le_refl _
  by_cases hneg : edgeNeg = true
  · subst hneg
    simp only [↓reduceIte]
    exact ⟨hDff, rfl, fun _ _ _ => arrayLe_refl _, rfl, fun _ _ _ => arrayLe_refl _,
           rfl, fun _ _ _ => ⟨arrayLe_refl _, arrayLe_refl _⟩,
           rfl, fun _ _ _ => ⟨arrayLe_refl _, arrayLe_refl _⟩,
           rfl, fun _ _ _ => ⟨arrayLe_refl _, arrayLe_refl _⟩⟩
  · have hfalse : edgeNeg = false := by cases edgeNeg <;> simp_all
    subst hfalse
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hDff, by simp, ?_, by simp, ?_, by simp, ?_, by simp, ?_, by simp, ?_⟩
    · intro i h1 _
      simp only [Array.getElem_ofFn]
      have hiN : i < net.ram16s.size := by simpa using h1
      have hiS : i < st.ram16s.size := by omega
      have hrf := hfit.ram16Fitted i hiN
      have hmemSz : (st.ram16s.getD i (Bit4.allX 64)).size = 64 := by
        simp only [Array.getD, hiS, ↓reduceDIte]; exact hrs i hiS
      exact hlib.ram16Wr_le _ hmemSz _ _ _
        (by simp [getWires, getElem!_pos net.ram16s i hiN, hrf.1])
        (by simp [getWires, getElem!_pos net.ram16s i hiN, hrf.2])
    · intro i h1 _
      simp only [Array.getElem_ofFn]
      have hiN : i < net.proms.size := by simpa using h1
      have hiS : i < st.promBps.size := by omega
      have hpf := hfit.promFitted i hiN
      have hbpSz : (st.promBps.getD i (Bit4.allX (net.proms[i]!).bitWidth)).size = (net.proms[i]!).bitWidth := by
        simp only [Array.getD, hiS, ↓reduceDIte, getElem!_pos net.proms i hiN]; exact hps i hiS hiN
      exact hlib.prom_le _ _ _ hbpSz (by simpa [getElem!_pos net.proms i hiN] using hpf.1) _ _ _
        (by simp [getWires, getElem!_pos net.proms i hiN, hpf.2])
    · intro i h1 _
      simp only [Array.getElem_ofFn]
      have hiN : i < net.sdpbs.size := by simpa using h1
      have hiS : i < st.sdpbs.size := by omega
      have hsf := hfit.sdpbFitted i hiN
      have hcurSz : (st.sdpbs.getD i (sdpbAllX (net.sdpbs[i]!).bitWidth)).mem.size = 16384 ∧
                    (st.sdpbs.getD i (sdpbAllX (net.sdpbs[i]!).bitWidth)).bpReg.size = (net.sdpbs[i]!).bitWidth := by
        simp only [Array.getD, hiS, ↓reduceDIte, getElem!_pos net.sdpbs i hiN]; exact hsbs i hiS hiN
      exact hlib.sdpb_le _ _ hcurSz.1 hcurSz.2 (by simpa [getElem!_pos net.sdpbs i hiN] using hsf.1) _ _ _ _ _ _
        (by simp [getWires, getElem!_pos net.sdpbs i hiN, hsf.2.1])
        (by simp [getWires, getElem!_pos net.sdpbs i hiN, hsf.2.2.1])
        (by simp [getWires, getElem!_pos net.sdpbs i hiN, hsf.2.2.2])
    · intro i h1 _
      simp only [Array.getElem_ofFn]
      have hiN : i < net.sdpx9bs.size := by simpa using h1
      have hiS : i < st.sdpx9bs.size := by omega
      have hxf := hfit.sdpx9bFitted i hiN
      have hcurSz : (st.sdpx9bs.getD i sdpx9bAllX).mem.size = 18432 ∧
                    (st.sdpx9bs.getD i sdpx9bAllX).bpReg.size = 9 := by
        simp only [Array.getD, hiS, ↓reduceDIte]; exact hxs i hiS
      exact hlib.sdpx9b_le _ hcurSz.1 hcurSz.2 _ _ _ _ _ _
        (by simp [getWires, getElem!_pos net.sdpx9bs i hiN, hxf.1])
        (by simp [getWires, getElem!_pos net.sdpx9bs i hiN, hxf.2.1])
        (by simp [getWires, getElem!_pos net.sdpx9bs i hiN, hxf.2.2])
    · intro i h1 _
      simp only [Array.getElem_ofFn]
      have hiN : i < net.dsps.size := by simpa using h1
      have hiS : i < st.dsps.size := by omega
      have hdf := hfit.dspFitted i hiN
      have hcurSz : (st.dsps.getD i (dspAllX (net.dsps[i]!).wa (net.dsps[i]!).wb)).regA.size = (net.dsps[i]!).wa ∧
                    (st.dsps.getD i (dspAllX (net.dsps[i]!).wa (net.dsps[i]!).wb)).regB.size = (net.dsps[i]!).wb := by
        simp only [Array.getD, hiS, ↓reduceDIte, getElem!_pos net.dsps i hiN]; exact hdsps i hiS hiN
      exact hlib.dsp_le _ _ _ hcurSz.1 hcurSz.2 (by simpa [getElem!_pos net.dsps i hiN] using hdf.1) _ _ _ _
        (by simp [getWires, getElem!_pos net.dsps i hiN, hdf.2.1])
        (by simp [getWires, getElem!_pos net.dsps i hiN, hdf.2.2])

theorem evalObservedRiseVerilog_shape (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (net : Netlist) (hfit : NetlistFitted net) (roms : Array (Array Nat))
    {st : CircuitState} (hsh : StateShape net st) (inputs : Array (WireId × Bit4)) :
    StateShape net (evalObservedRiseVerilog lib net roms st inputs).1 := by
  unfold evalObservedRiseVerilog evalCombWithInputsVerilog
  dsimp only
  apply applyAsyncPassVerilog_shape
  apply stepSeqEdgeVerilog_shape lib hlib net hfit roms
  exact applyAsyncPassVerilog_shape lib net hsh _

/-- **Pure-Kernel Parametric One-Way Simulation Theorem**:
    For ANY primitive semantics `lib` satisfying `PrimLibSound lib`, ANY fitted
    netlist `net`, ANY `roms`, ANY `inputs`, and ANY `sL ≤ sV` (`StateShape net sV`):
    the conservative 4-state rising edge `evalObservedRise` simulates
    `evalObservedRiseVerilog lib` on the next state AND on both pre-edge and post-edge
    wire snapshots! Uses ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem evalObservedRise_simulates_verilog (lib : PrimSemantics) (hlib : PrimLibSound lib)
    (net : Netlist) (hfit : NetlistFitted net) (roms : Array (Array Nat))
    {sL sV : CircuitState} (hs : StateLe sL sV) (hshV : StateShape net sV)
    (inputs : Array (WireId × Bit4)) :
    let rL := evalObservedRise net roms sL inputs
    let rV := evalObservedRiseVerilog lib net roms sV inputs
    StateLe rL.1 rV.1 ∧ Bit4.arrayLe rL.2.1 rV.2.1 ∧ Bit4.arrayLe rL.2.2 rV.2.2 := by
  unfold evalObservedRise evalObservedRiseVerilog
  dsimp only
  have hPre := evalCombWithInputs_le_verilog lib hlib net hfit hs hshV inputs
  have hshPreV : StateShape net (evalCombWithInputsVerilog lib net sV inputs).1 :=
    applyAsyncPassVerilog_shape lib net hshV _
  have hSeqMono := stepSeqEdge_mono net hfit.toDspWellFormed roms hPre.1 hshPreV hPre.2 false
  have hSeqDom := stepSeqEdge_le_verilog lib hlib net hfit roms hshPreV
    (evalCombWithInputsVerilog lib net sV inputs).2 false
  have hSeqSt := stateLe_trans hSeqMono hSeqDom
  have hshSeqV := stepSeqEdgeVerilog_shape lib hlib net hfit roms hshPreV
    (evalCombWithInputsVerilog lib net sV inputs).2 false
  have hPost := evalCombWithInputs_le_verilog lib hlib net hfit hSeqSt hshSeqV inputs
  exact ⟨hPost.1, hPre.2, hPost.2⟩

end Stories260k.VerilogSem
