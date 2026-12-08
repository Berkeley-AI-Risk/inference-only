/-
  Exact Lean 4 counterpart of `evidence/stories260k-fit14/sources/program.lisp`:
  the executable fixed-point stories260K transformer program (`tpPlan`, `tpDecode`,
  `tpTransaction`, `tpRunPlan`, `tpGreedy`).
-/

namespace Stories260k.Spec

inductive RomKind where
  | emb | an | wq | wk | wv | wo | fn | w1 | w2 | w3 | final | cos | sin | exp
  deriving DecidableEq, Repr, BEq, Inhabited

inductive Bank where
  | token | ss | den | a | b | c | e | best | winner
  | x | n | q | k | v | out | gate | up | att | max | sum | logit
  | score | prob | kc | vc | tape
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Logical scalar port address matching `program.lisp`. -/
inductive Addr where
  | rom    (kind : RomKind) (ell row col : Nat)
  | scalar (bank : Bank)
  | idx1   (bank : Bank) (i : Nat)
  | idx2   (bank : Bank) (i j : Nat)
  | idx3   (bank : Bank) (ell pos i : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

inductive Op where
  | copy | add | sub | mul | mac | msub | abs | div | sat | isqrt
  | max | signSelect | winner | embed | lut
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Symbolic index expression inside a block instruction. -/
inductive IdxExpr where
  | const (n : Nat)
  | varI | varJ | varK | varEll | varPos
  | twiceI | oddI | pairI | headI | qcoordIK | kvcoordIK
  deriving DecidableEq, Repr, BEq

inductive AddrExpr where
  | rom    (kind : RomKind) (ell row col : IdxExpr)
  | scalar (bank : Bank)
  | idx1   (bank : Bank) (i : IdxExpr)
  | idx2   (bank : Bank) (i j : IdxExpr)
  | idx3   (bank : Bank) (ell pos i : IdxExpr)
  deriving DecidableEq, Repr, BEq

inductive OperandExpr where
  | addr (a : AddrExpr)
  | imm  (v : Int)
  | idx  (e : IdxExpr)
  deriving DecidableEq, Repr, BEq

structure Instr where
  op   : Op
  dst  : AddrExpr
  args : List OperandExpr
  deriving DecidableEq, Repr, BEq

structure Block where
  dims  : List Nat
  body  : List Instr
  layer : Nat
  pos   : Nat
  deriving DecidableEq, Repr, BEq

/-! ## Compiled Model Schedule (exact match to `program.lisp`) -/

def tpRms (gain : RomKind) (input : Bank) (width layer pos : Nat) : List Block :=
  [ { dims := [], body := [{ op := .copy, dst := .scalar .ss, args := [.imm 0] }], layer, pos },
    { dims := [width],
      body := [{ op := .mac, dst := .scalar .ss, args := [.addr (.scalar .ss), .addr (.idx1 input .varI), .addr (.idx1 input .varI)] }],
      layer, pos },
    { dims := [], body := [
        { op := .mac, dst := .scalar .den, args := [.imm 10737, .addr (.scalar .ss), .imm 256] },
        { op := .isqrt, dst := .scalar .den, args := [.addr (.scalar .den)] }], layer, pos },
    { dims := [width], body := [
        { op := .mul, dst := .scalar .a, args := [.addr (.idx1 input .varI), .addr (.rom gain .varEll (.const 0) .varI)] },
        { op := .mul, dst := .scalar .a, args := [.addr (.scalar .a), .imm 512] },
        { op := .div, dst := .scalar .a, args := [.addr (.scalar .a), .addr (.scalar .den)] },
        { op := .sat, dst := .idx1 .n .varI, args := [.addr (.scalar .a)] }], layer, pos } ]

def tpProject (weights : RomKind) (src dst : Bank) (rows cols : Nat) (divisor : Int) (layer pos : Nat) : List Block :=
  [ { dims := [rows], body := [{ op := .copy, dst := .idx1 dst .varI, args := [.imm 0] }], layer, pos },
    { dims := [rows, cols],
      body := [{ op := .mac, dst := .idx1 dst .varI, args := [.addr (.idx1 dst .varI), .addr (.rom weights .varEll .varI .varJ), .addr (.idx1 src .varJ)] }],
      layer, pos },
    { dims := [rows], body := [
        { op := .div, dst := .scalar .a, args := [.addr (.idx1 dst .varI), .imm divisor] },
        { op := .sat, dst := .idx1 dst .varI, args := [.addr (.scalar .a)] }], layer, pos } ]

def tpRope (src : Bank) (n layer pos : Nat) : List Block :=
  [ { dims := [n], body := [
        { op := .mul,  dst := .scalar .a, args := [.addr (.idx1 src .twiceI), .addr (.rom .cos (.const 0) .varPos .pairI)] },
        { op := .msub, dst := .scalar .b, args := [.addr (.scalar .a), .addr (.idx1 src .oddI), .addr (.rom .sin (.const 0) .varPos .pairI)] },
        { op := .mul,  dst := .scalar .a, args := [.addr (.idx1 src .twiceI), .addr (.rom .sin (.const 0) .varPos .pairI)] },
        { op := .mac,  dst := .scalar .c, args := [.addr (.scalar .a), .addr (.idx1 src .oddI), .addr (.rom .cos (.const 0) .varPos .pairI)] },
        { op := .div,  dst := .scalar .b, args := [.addr (.scalar .b), .imm 16384] },
        { op := .div,  dst := .scalar .c, args := [.addr (.scalar .c), .imm 16384] },
        { op := .sat,  dst := .idx1 src .twiceI, args := [.addr (.scalar .b)] },
        { op := .sat,  dst := .idx1 src .oddI,   args := [.addr (.scalar .c)] } ], layer, pos } ]

def tpAttend (layer pos : Nat) : List Block :=
  let times := pos + 1
  [ { dims := [32], body := [
        { op := .copy, dst := .idx3 .kc .varEll .varPos .varI, args := [.addr (.idx1 .k .varI)] },
        { op := .copy, dst := .idx3 .vc .varEll .varPos .varI, args := [.addr (.idx1 .v .varI)] }], layer, pos },
    { dims := [8], body := [
        { op := .copy, dst := .idx1 .max .varI, args := [.imm (-1099511627776)] },
        { op := .copy, dst := .idx1 .sum .varI, args := [.imm 0] }], layer, pos },
    { dims := [8, times], body := [
        { op := .copy, dst := .idx2 .score .varI .varJ, args := [.imm 0] }], layer, pos },
    { dims := [8, times, 8], body := [
        { op := .mac, dst := .idx2 .score .varI .varJ,
          args := [.addr (.idx2 .score .varI .varJ), .addr (.idx1 .q .qcoordIK), .addr (.idx3 .kc .varEll .varJ .kvcoordIK)] }], layer, pos },
    { dims := [8, times], body := [
        { op := .mul, dst := .scalar .a, args := [.addr (.idx2 .score .varI .varJ), .imm 11585] },
        { op := .div, dst := .idx2 .score .varI .varJ, args := [.addr (.scalar .a), .imm 8388608] },
        { op := .max, dst := .idx1 .max .varI, args := [.addr (.idx1 .max .varI), .addr (.idx2 .score .varI .varJ)] }], layer, pos },
    { dims := [8, times], body := [
        { op := .sub, dst := .scalar .a, args := [.addr (.idx1 .max .varI), .addr (.idx2 .score .varI .varJ)] },
        { op := .lut, dst := .idx2 .prob .varI .varJ, args := [.addr (.scalar .a)] },
        { op := .add, dst := .idx1 .sum .varI, args := [.addr (.idx1 .sum .varI), .addr (.idx2 .prob .varI .varJ)] }], layer, pos },
    { dims := [64], body := [
        { op := .copy, dst := .idx1 .att .varI, args := [.imm 0] }], layer, pos },
    { dims := [8, times, 8], body := [
        { op := .mac, dst := .idx1 .att .qcoordIK,
          args := [.addr (.idx1 .att .qcoordIK), .addr (.idx2 .prob .varI .varJ), .addr (.idx3 .vc .varEll .varJ .kvcoordIK)] }], layer, pos },
    { dims := [64], body := [
        { op := .div, dst := .idx1 .att .varI, args := [.addr (.idx1 .att .varI), .addr (.idx1 .sum .headI)] }], layer, pos } ]

def tpLayer (layer pos : Nat) : List Block :=
  tpRms .an .x 64 layer pos ++
  tpProject .wq .n .q 64 64 256 layer pos ++
  tpProject .wk .n .k 32 64 256 layer pos ++
  tpProject .wv .n .v 32 64 512 layer pos ++
  tpRope .q 32 layer pos ++
  tpRope .k 16 layer pos ++
  tpAttend layer pos ++
  tpProject .wo .att .out 64 64 512 layer pos ++
  [ { dims := [64], body := [
        { op := .add, dst := .scalar .a, args := [.addr (.idx1 .x .varI), .addr (.idx1 .out .varI)] },
        { op := .sat, dst := .idx1 .x .varI, args := [.addr (.scalar .a)] }], layer, pos } ] ++
  tpRms .fn .x 64 layer pos ++
  tpProject .w1 .n .gate 172 64 512 layer pos ++
  tpProject .w3 .n .up 172 64 512 layer pos ++
  [ { dims := [172], body := [
        { op := .abs, dst := .scalar .a, args := [.addr (.idx1 .gate .varI)] },
        { op := .lut, dst := .scalar .e, args := [.addr (.scalar .a)] },
        { op := .signSelect, dst := .scalar .a, args := [.addr (.idx1 .gate .varI), .addr (.scalar .e), .imm 1073741824] },
        { op := .mul, dst := .scalar .b, args := [.addr (.idx1 .gate .varI), .addr (.idx1 .up .varI)] },
        { op := .mul, dst := .scalar .b, args := [.addr (.scalar .b), .addr (.scalar .a)] },
        { op := .add, dst := .scalar .a, args := [.imm 1073741824, .addr (.scalar .e)] },
        { op := .mul, dst := .scalar .a, args := [.addr (.scalar .a), .imm 256] },
        { op := .div, dst := .scalar .b, args := [.addr (.scalar .b), .addr (.scalar .a)] },
        { op := .sat, dst := .idx1 .gate .varI, args := [.addr (.scalar .b)] }], layer, pos } ] ++
  tpProject .w2 .gate .out 64 172 512 layer pos ++
  [ { dims := [64], body := [
        { op := .add, dst := .scalar .a, args := [.addr (.idx1 .x .varI), .addr (.idx1 .out .varI)] },
        { op := .sat, dst := .idx1 .x .varI, args := [.addr (.scalar .a)] }], layer, pos } ]

def tpLayers : Nat → Nat → List Block
  | 0, _ => []
  | r + 1, pos => tpLayer (5 - (r + 1)) pos ++ tpLayers r pos

def tpPosition (pos : Nat) : List Block :=
  [ { dims := [], body := [{ op := .copy, dst := .scalar .token, args := [.addr (.idx1 .tape .varPos)] }], layer := 0, pos },
    { dims := [64], body := [{ op := .embed, dst := .idx1 .x .varI, args := [.addr (.scalar .token), .idx .varI] }], layer := 0, pos } ] ++
  tpLayers 5 pos

def tpHead (pos : Nat) : List Block :=
  tpRms .final .x 64 0 pos ++
  [ { dims := [512], body := [{ op := .copy, dst := .idx1 .logit .varI, args := [.imm 0] }], layer := 0, pos },
    { dims := [512, 64],
      body := [{ op := .mac, dst := .idx1 .logit .varI, args := [.addr (.idx1 .logit .varI), .addr (.rom .emb (.const 0) .varI .varJ), .addr (.idx1 .n .varJ)] }],
      layer := 0, pos },
    { dims := [], body := [
        { op := .copy, dst := .scalar .best, args := [.addr (.idx1 .logit (.const 0))] },
        { op := .copy, dst := .scalar .winner, args := [.imm 0] }], layer := 0, pos },
    { dims := [512], body := [
        { op := .winner, dst := .scalar .winner,
          args := [.addr (.idx1 .logit .varI), .addr (.scalar .best), .idx .varI, .addr (.scalar .winner)] },
        { op := .max, dst := .scalar .best,
          args := [.addr (.scalar .best), .addr (.idx1 .logit .varI)] }], layer := 0, pos } ]

def tpPlan (pos : Nat) : Nat → List Block
  | 0 => tpHead (pos - 1)
  | r + 1 => tpPosition pos ++ tpPlan (pos + 1) r

/-! ## Loop Decoding, Memory Model, and Exact Arithmetic -/

structure LoopEnv where
  ell : Nat
  pos : Nat
  i   : Nat
  j   : Nat
  k   : Nat
  deriving DecidableEq, Repr, BEq

def tpEvalIdx (env : LoopEnv) : IdxExpr → Nat
  | .const n   => n
  | .varI      => env.i
  | .varJ      => env.j
  | .varK      => env.k
  | .varEll    => env.ell
  | .varPos    => env.pos
  | .twiceI    => 2 * env.i
  | .oddI      => 2 * env.i + 1
  | .pairI     => env.i % 4
  | .headI     => env.i / 8
  | .qcoordIK  => 8 * env.i + env.k
  | .kvcoordIK => 8 * (env.i / 2) + env.k

def tpEvalAddr (env : LoopEnv) : AddrExpr → Addr
  | .rom k e r c   => .rom k (tpEvalIdx env e) (tpEvalIdx env r) (tpEvalIdx env c)
  | .scalar bnk      => .scalar bnk
  | .idx1 bnk i      => .idx1 bnk (tpEvalIdx env i)
  | .idx2 bnk i j    => .idx2 bnk (tpEvalIdx env i) (tpEvalIdx env j)
  | .idx3 bnk e p i  => .idx3 bnk (tpEvalIdx env e) (tpEvalIdx env p) (tpEvalIdx env i)

def tpProduct : List Nat → Nat
  | [] => 1
  | d :: ds => d * tpProduct ds

def tpCount (blk : Block) : Nat :=
  tpProduct blk.dims * blk.body.length

def tpDecode (blk : Block) (n : Nat) : Instr × LoopEnv :=
  let width := max 1 blk.body.length
  let iter := n / width
  let instr := blk.body.getD (n % width) { op := .copy, dst := .scalar .a, args := [.imm 0] }
  let (i, j, k) :=
    match blk.dims with
    | [] => (0, 0, 0)
    | [_] => (iter, 0, 0)
    | [_, d1] =>
      let s := max 1 d1
      (iter / s, iter % s, 0)
    | [_, d1, d2] =>
      let s0 := max 1 (d1 * d2)
      let rem := iter % s0
      let s1 := max 1 d2
      (iter / s0, rem / s1, rem % s1)
    | _ => (0, 0, 0)
  (instr, { ell := blk.layer, pos := blk.pos, i, j, k })

/-- Logical ROM lookup interface `(kind, ell, row, col) → Int`. -/
abbrev RomFn := RomKind → Nat → Nat → Nat → Int

/-- Logical RAM state: total map `Addr → Int` (default 0 outside written addresses). -/
abbrev RamState := Addr → Int

def RamState.empty : RamState := fun _ => 0

def RamState.write (ram : RamState) (a : Addr) (v : Int) : RamState :=
  fun x => if x == a then v else ram x

def tpRead (a : Addr) (ram : RamState) (rom : RomFn) (tape : List Nat) : Int :=
  match a with
  | .rom k e r c => rom k e r c
  | .idx1 .tape p => Int.ofNat (tape.getD p 0)
  | _ => ram a

/-- Exact Common Lisp / ACL2 `(round a b)` (round-to-nearest, ties-to-even) for `b ≥ 1`. -/
def tpRound (a b : Int) : Int :=
  let d : Nat := (max 1 b).toNat
  let neg := a < 0
  let mag : Nat := a.natAbs
  let q : Nat := mag / d
  let r : Nat := mag % d
  let twiceR := 2 * r
  let qRounded :=
    if twiceR > d then q + 1
    else if twiceR < d then q
    else if q % 2 == 1 then q + 1
    else q
  if neg then -(Int.ofNat qRounded) else Int.ofNat qRounded

/-- Exact bit-length of a `Nat` (matches ACL2 `integer-length`). -/
def natBitLength (n : Nat) : Nat :=
  if n == 0 then 0 else Nat.log2 n + 1

/-- Exact integer square root matching `program.lisp`'s `tp-root-iter`. -/
def tpRootIter (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | bit + 1, acc =>
    let trial := acc + (1 <<< bit)
    tpRootIter n bit (if trial * trial ≤ n then trial else acc)

def tpIsqrt (a : Int) : Int :=
  let n := if a < 0 then 0 else a.toNat
  Int.ofNat (tpRootIter n (natBitLength n) 0)

def tpValue (op : Op) (args : List (Option Addr × Int)) : Int :=
  let a := (args.getD 0 (none, 0)).2
  let b := (args.getD 1 (none, 0)).2
  let c := (args.getD 2 (none, 0)).2
  let d := (args.getD 3 (none, 0)).2
  match op with
  | .copy       => a
  | .add        => a + b
  | .sub        => a - b
  | .mul        => a * b
  | .mac        => a + b * c
  | .msub       => a - b * c
  | .abs        => Int.ofNat a.natAbs
  | .div        => tpRound a b
  | .sat        => max (-32768) (min 32767 a)
  | .isqrt      => tpIsqrt a
  | .max        => max a b
  | .signSelect => if a < 0 then b else c
  | .winner     => if a > b then c else d
  | .embed | .lut => 0

structure Transaction where
  op   : Op
  args : List (Option Addr × Int)
  dst  : Addr
  val  : Int
  deriving DecidableEq, Repr, BEq

def tpEvalArgs (operands : List OperandExpr) (env : LoopEnv)
    (ram : RamState) (rom : RomFn) (tape : List Nat) : List (Option Addr × Int) :=
  operands.map fun op =>
    match op with
    | .addr ae =>
      let a := tpEvalAddr env ae
      (some a, tpRead a ram rom tape)
    | .imm v => (none, v)
    | .idx e => (none, Int.ofNat (tpEvalIdx env e))

def tpTransaction (decoded : Instr × LoopEnv) (ram : RamState) (rom : RomFn) (tape : List Nat) :
    Transaction :=
  let (ins, env) := decoded
  let dst := tpEvalAddr env ins.dst
  let args := tpEvalArgs ins.args env ram rom tape
  match ins.op with
  | .embed =>
    let tok := ((args.getD 0 (none, 0)).2).toNat
    let col := ((args.getD 1 (none, 0)).2).toNat
    let a := Addr.rom .emb 0 tok col
    let v := tpRead a ram rom tape
    { op := .embed, args := args ++ [(some a, v)], dst, val := v }
  | .lut =>
    let idx := (max 0 (min 4096 (args.getD 0 (none, 0)).2)).toNat
    let a := Addr.rom .exp 0 0 idx
    let v := tpRead a ram rom tape
    { op := .lut, args := args ++ [(some a, v)], dst, val := v }
  | op =>
    { op, args, dst, val := tpValue op args }

def tpRunBlockAux (block : Block) (rom : RomFn) (tape : List Nat) :
    Nat → RamState → RamState
  | 0, ram => ram
  | rem + 1, ram =>
    let tx := tpTransaction (tpDecode block (tpCount block - (rem + 1))) ram rom tape
    tpRunBlockAux block rom tape rem (ram.write tx.dst tx.val)

def tpRunPlan (plan : List Block) (ram : RamState) (rom : RomFn) (tape : List Nat) : RamState :=
  plan.foldl (fun r b => tpRunBlockAux b rom tape (tpCount b) r) ram

def tpGreedy (rom : RomFn) (tape : List Nat) : Nat :=
  (tpRead (.scalar .winner) (tpRunPlan (tpPlan 0 tape.length) RamState.empty rom tape) rom tape).toNat

/-! ## Sanity Checks on RNE Division & ISQRT -/

theorem tpRound_ties_to_even :
    tpRound 1 2 = 0 ∧ tpRound 3 2 = 2 ∧ tpRound 5 2 = 2 ∧ tpRound 7 2 = 4 ∧
    tpRound (-1) 2 = 0 ∧ tpRound (-3) 2 = -2 ∧ tpRound (-5) 2 = -2 ∧ tpRound (-7) 2 = -4 := by
  decide

theorem tpIsqrt_checks :
    tpIsqrt 0 = 0 ∧ tpIsqrt 1 = 1 ∧ tpIsqrt 15 = 3 ∧ tpIsqrt 16 = 4 ∧ tpIsqrt 10737 = 103 := by
  decide

end Stories260k.Spec
