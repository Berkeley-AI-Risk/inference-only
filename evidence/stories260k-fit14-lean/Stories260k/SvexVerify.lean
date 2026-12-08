/-
  Pure-Lean SVEX DAG Parser (`parseSvexMachineBytes`) and Certified 2-Pass Symbolic +
  Edge-0 Concrete Checker (`checkSvexMachine`) for ACL2's published
  `*s14-native-service-machine*` (`s14-native-machine.dag`).

  Verifies:
  1. Structural DAG acyclicity, key uniqueness, and mutual disjointness of external pins,
     static parameters (`m.params`), and sequential state (`m.seq`).
  2. Exact ROM binding of all 169 `pROM` `ram_MEM` parameters in `m.params` against
     `Stories260k.Generated.RomData.serviceRoms`.
  3. Edge-0 concrete verification on all 4 `(b1, rx0)` cases from `coldMin b1`:
     - Emits exact reset record `({ uartTx := some true, events := [.reset] }, .empty)`,
     - Establishes `SvexStateRel m (leanSt1 b1 rx0) high0` (all 1,787 DFFs, all 8
       clock/reset delayed vars, all static constant `seq` keys, and `AsyncResetConsistent`).
  4. 2-pass symbolic verification on all 4 `(prevN6, currRst)` transitions:
     - Half-clock 1 (`core_clk = 0`): verifies all 3,379 `svexPreContacts` against their
       exact `serviceNetlist` wire/const bindings and verifies all 169 pROM / 87 SDPB /
       1 SDPX9B combinational read addresses.
     - Half-clock 2 (`core_clk = 1`): verifies all 1,808 `svexPostContacts`, all 1,787 DFFs,
       all 22 RAM16s (88 planes), all 169 pROM `bp_reg_sync`, all 87 SDPBs (`ram_MEM` +
       `bp_reg_sync` + byte enables), 1 SDPX9B (`tape_ram`), all 3 DSPs (`ina_reg_sync` +
       `inb_reg_sync` + exact `MULT27X36`/`MULTALU27X18` + `XDET`), all 8 clock/reset vars,
       all static constant `seq` keys, and `AsyncResetConsistent` preservation.

  Every step is written with pure functional recursions so `Stories260k/Proof/SvexVerifySound.lean`
  proves full soundness directly in the pure Lean kernel (zero `native_decide`, zero `sorry`).
-/

import Std.Data.HashMap
import Stories260k.Bit4
import Stories260k.Primitives
import Stories260k.Netlist
import Stories260k.Observer
import Stories260k.SvexSem
import Stories260k.Generated.ServiceNetlist
import Stories260k.Generated.RomData
import Stories260k.Generated.ObserverContacts
import Stories260k.Generated.SvexContacts
import Stories260k.Proof.AssertedReset
import Stories260k.Proof.ConeEngine

namespace Stories260k.SvexVerify

open Stories260k
open Stories260k.Primitives
open Stories260k.Netlist
open Stories260k.Observer
open Stories260k.SvexSem
open Stories260k.Generated.Service
open Stories260k.Generated.RomData
open Stories260k.Generated.ObserverContacts
open Stories260k.Generated.SvexContacts
open Stories260k.Proof.AssertedReset
open Stories260k.Proof.ConeEngine

/-! ## 1. Fast Streaming Byte Parser for `s14-native-machine.dag` -/

/-- Fast chunked base-10^9 parser for arbitrarily large signed decimal integers
    (handles 16,384-bit ~4,933-digit pROM `ram_MEM` literals in linear-ish time). -/
private def parseDecIntSlice (bs : ByteArray) (lo hi : Nat) : Except String Int := do
  if lo >= hi then throw "Empty integer slice"
  let neg := bs.get! lo == 45
  let start := if neg then lo + 1 else lo
  if start >= hi then throw "Bare minus sign"
  let mut acc : Nat := 0
  let mut i := start
  while i < hi do
    let chunkEnd := min (i + 9) hi
    let mut chunk : Nat := 0
    let mut scale : Nat := 1
    while i < chunkEnd do
      let b := bs.get! i
      if b < 48 || b > 57 then throw s!"Invalid digit byte {b}"
      chunk := chunk * 10 + (b.toNat - 48)
      scale := scale * 10
      i := i + 1
    acc := acc * scale + chunk
  return if neg then -(Int.ofNat acc) else Int.ofNat acc

private def sliceToString (bs : ByteArray) (lo hi : Nat) : String :=
  String.fromUTF8! (bs.extract lo hi)

private def parseSvexOpStr : String → Except String SvexOp
  | "UNFLOAT"  => pure .unfloat
  | "BITNOT"   => pure .bitnot
  | "BITAND"   => pure .bitand
  | "BITOR"    => pure .bitor
  | "BITXOR"   => pure .bitxor
  | "UOR"      => pure .uor
  | "=="       => pure .eq4
  | "SIGNX"    => pure .signx
  | "CONCAT"   => pure .concat
  | "RSH"      => pure .rsh
  | "+"        => pure .plus
  | "*"        => pure .times
  | "XDET"     => pure .xdet
  | "?"        => pure .qmark
  | "?*"       => pure .qstar
  | "BITSEL"   => pure .bitsel
  | "PARTSEL"  => pure .partsel
  | "PARTINST" => pure .partinst
  | other      => throw s!"Unknown SVEX operator '{other}'"

/-- Split a `ByteArray` into line `(start, end)` byte-index ranges (stripping `\r` and `\n`). -/
private def splitLineRanges (bs : ByteArray) : Array (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  let n := bs.size
  let mut i := 0
  while i < n do
    let lo := i
    while i < n && bs.get! i != 10 do
      i := i + 1
    let hi := if i > lo && bs.get! (i - 1) == 13 then i - 1 else i
    if hi > lo then
      out := out.push (lo, hi)
    if i < n then i := i + 1
  return out

private def findByte (bs : ByteArray) (lo hi : Nat) (target : UInt8) : Option Nat := Id.run do
  let mut i := lo
  while i < hi do
    if bs.get! i == target then return some i
    i := i + 1
  return none

private def rfindByte (bs : ByteArray) (lo hi : Nat) (target : UInt8) : Option Nat := Id.run do
  let mut i := hi
  while i > lo do
    i := i - 1
    if bs.get! i == target then return some i
  return none

private def parseNatSlice (bs : ByteArray) (lo hi : Nat) : Except String Nat := do
  let z ← parseDecIntSlice bs lo hi
  if z < 0 then throw s!"Expected non-negative Nat, got {z}"
  return z.toNat

private def parseHeader (bs : ByteArray) (r : Nat × Nat) (expected : String) : Except String Nat := do
  let (lo, hi) := r
  let some sp := findByte bs lo hi 32 | throw s!"Malformed header, expected '{expected} <N>'"
  let tag := sliceToString bs lo sp
  if tag != expected then throw s!"Expected section '{expected}', got '{tag}'"
  parseNatSlice bs (sp + 1) hi

private def parseNodeLine (bs : ByteArray) (r : Nat × Nat) : Except String SvexNode := do
  let (lo, hi) := r
  if hi - lo < 5 || bs.get! lo != 40 || bs.get! (hi - 1) != 41 then
    throw "Malformed DAG node line"
  let innerLo := lo + 1
  let innerHi := hi - 1
  let some sp1 := findByte bs innerLo innerHi 32 | throw "Missing space in DAG node"
  let tag := sliceToString bs innerLo sp1
  if tag == ":Q" then
    let some sp2 := findByte bs (sp1 + 1) innerHi 32 | throw "Malformed :Q node"
    let u ← parseDecIntSlice bs (sp1 + 1) sp2
    let l ← parseDecIntSlice bs (sp2 + 1) innerHi
    return .quote ⟨u, l⟩
  else if tag == ":V" then
    return .var (sliceToString bs (sp1 + 1) innerHi)
  else if tag == ":C" then
    let some sp2 := findByte bs (sp1 + 1) innerHi 32 | throw "Malformed :C node (missing op)"
    let op ← parseSvexOpStr (sliceToString bs (sp1 + 1) sp2)
    let mut args : Array Nat := #[]
    let mut pos := sp2 + 1
    while pos < innerHi do
      match findByte bs pos innerHi 32 with
      | some sp =>
        args := args.push (← parseNatSlice bs pos sp)
        pos := sp + 1
      | none =>
        args := args.push (← parseNatSlice bs pos innerHi)
        pos := innerHi
    return .call op args
  else
    throw s!"Unknown DAG node tag '{tag}'"

private def parseDottedPairLine (bs : ByteArray) (r : Nat × Nat) (stripQuotes : Bool) :
    Except String (String × Nat) := do
  let (lo, hi) := r
  if hi - lo < 6 || bs.get! lo != 40 || bs.get! (hi - 1) != 41 then
    throw "Malformed dotted pair line"
  let innerLo := lo + 1
  let innerHi := hi - 1
  let some sp := rfindByte bs innerLo innerHi 32 | throw "Missing space before nid"
  if sp < innerLo + 2 || bs.get! (sp - 1) != 46 || bs.get! (sp - 2) != 32 then
    throw "Expected ' . ' in dotted pair"
  let nid ← parseNatSlice bs (sp + 1) innerHi
  let keyLo := innerLo
  let keyHi := sp - 2
  let key ←
    if stripQuotes then
      if keyHi - keyLo < 2 || bs.get! keyLo != 34 || bs.get! (keyHi - 1) != 34 then
        throw "Expected quoted contact key"
      pure (sliceToString bs (keyLo + 1) (keyHi - 1))
    else
      pure (sliceToString bs keyLo keyHi)
  return (key, nid)

private def parseParamLine (bs : ByteArray) (r : Nat × Nat) : Except String (String × FourVec) := do
  let (lo, hi) := r
  if hi - lo < 6 || bs.get! lo != 40 || bs.get! (hi - 1) != 41 then
    throw "Malformed param line"
  let innerLo := lo + 1
  let innerHi := hi - 1
  let some sp2 := rfindByte bs innerLo innerHi 32 | throw "Missing lower int in param"
  let some sp1 := rfindByte bs innerLo sp2 32 | throw "Missing upper int in param"
  let key := sliceToString bs innerLo sp1
  let u ← parseDecIntSlice bs (sp1 + 1) sp2
  let l ← parseDecIntSlice bs (sp2 + 1) innerHi
  return (key, ⟨u, l⟩)

/-- Parse an exported ACL2 `*s14-native-service-machine*` `.dag` file directly from raw bytes. -/
def parseSvexMachineBytes (bs : ByteArray) : Except String SvexMachine := do
  let lines := splitLineRanges bs
  let mut idx : Nat := 0
  if idx >= lines.size then throw "Empty SVEX DAG file"
  let nNodes ← parseHeader bs lines[idx]! "NODES"; idx := idx + 1
  if idx + nNodes > lines.size then throw "Truncated NODES section"
  let mut nodes : Array SvexNode := Array.mkEmpty nNodes
  for _ in [:nNodes] do
    nodes := nodes.push (← parseNodeLine bs lines[idx]!)
    idx := idx + 1

  if idx >= lines.size then throw "Missing SEQ header"
  let nSeq ← parseHeader bs lines[idx]! "SEQ"; idx := idx + 1
  if idx + nSeq > lines.size then throw "Truncated SEQ section"
  let mut seq : Array (String × Nat) := Array.mkEmpty nSeq
  for _ in [:nSeq] do
    seq := seq.push (← parseDottedPairLine bs lines[idx]! false)
    idx := idx + 1

  if idx >= lines.size then throw "Missing PRE header"
  let nPre ← parseHeader bs lines[idx]! "PRE"; idx := idx + 1
  if idx + nPre > lines.size then throw "Truncated PRE section"
  let mut pre : Array (String × Nat) := Array.mkEmpty nPre
  for _ in [:nPre] do
    pre := pre.push (← parseDottedPairLine bs lines[idx]! true)
    idx := idx + 1

  if idx >= lines.size then throw "Missing POST header"
  let nPost ← parseHeader bs lines[idx]! "POST"; idx := idx + 1
  if idx + nPost > lines.size then throw "Truncated POST section"
  let mut post : Array (String × Nat) := Array.mkEmpty nPost
  for _ in [:nPost] do
    post := post.push (← parseDottedPairLine bs lines[idx]! true)
    idx := idx + 1

  if idx >= lines.size then throw "Missing PARAMS header"
  let nParams ← parseHeader bs lines[idx]! "PARAMS"; idx := idx + 1
  if idx + nParams > lines.size then throw "Truncated PARAMS section"
  let mut params : Array (String × FourVec) := Array.mkEmpty nParams
  for _ in [:nParams] do
    params := params.push (← parseParamLine bs lines[idx]!)
    idx := idx + 1

  if idx != lines.size then throw s!"Trailing lines after PARAMS ({lines.size - idx} extra)"
  return { nodes, seq, pre, post, params }

/-! ## 1b. Pure-Functional Loop Helpers (for Direct Structural Induction in `SvexVerifySound`) -/

def checkArrayAux {α : Type} (arr : Array α) (f : α → Except String Unit) (i : Nat) :
    Except String Unit :=
  if h : i < arr.size then
    match f arr[i] with
    | .ok ()   => checkArrayAux arr f (i + 1)
    | .error e => .error e
  else .ok ()
termination_by arr.size - i

def checkArray {α : Type} (arr : Array α) (f : α → Except String Unit) : Except String Unit :=
  checkArrayAux arr f 0

def checkList {α : Type} : List α → (α → Except String Unit) → Except String Unit
  | [], _      => .ok ()
  | x :: xs, f =>
    match f x with
    | .ok ()   => checkList xs f
    | .error e => .error e

def checkRangeAux (n : Nat) (f : Nat → Except String Unit) (i : Nat) : Except String Unit :=
  if i < n then
    match f i with
    | .ok ()   => checkRangeAux n f (i + 1)
    | .error e => .error e
  else .ok ()
termination_by n - i

def checkRange (n : Nat) (f : Nat → Except String Unit) : Except String Unit :=
  checkRangeAux n f 0

def foldRangeAux {α : Type} (n : Nat) (f : α → Nat → α) (i : Nat) (acc : α) : α :=
  if i < n then foldRangeAux n f (i + 1) (f acc i)
  else acc
termination_by n - i

def foldRange {α : Type} (n : Nat) (init : α) (f : α → Nat → α) : α :=
  foldRangeAux n f 0 init

def foldRangeEAux {α : Type} (n : Nat) (f : α → Nat → Except String α) (i : Nat) (acc : α) :
    Except String α :=
  if i < n then
    match f acc i with
    | .ok acc' => foldRangeEAux n f (i + 1) acc'
    | .error e => .error e
  else .ok acc
termination_by n - i

def foldRangeE {α : Type} (n : Nat) (init : α) (f : α → Nat → Except String α) :
    Except String α :=
  foldRangeEAux n f 0 init

/-! ## 2. Hierarchical `svar` Helpers & Static Structure / ROM Verification -/

def splitSlash (s : String) : List String := s.splitOn "/"

def quoteLispAtom (s : String) : String :=
  "\"" ++ s.replace "\\" "\\\\" ++ "\""

/-- Convert a `serviceNetlist` hierarchical path (`chip/service/...`) to ACL2 printed `svar` form. -/
def hierToSvar (path : String) (delay : Nat := 1) : String :=
  let rel := if path.startsWith "chip/service/" then (path.drop 13).toString else path
  let parts := splitSlash rel
  match parts with
  | [a] => s!"(:VAR {quoteLispAtom a} . {delay})"
  | _   =>
    let init := parts.dropLast
    let last := parts.getLastD ""
    let initStr := " ".intercalate (init.map quoteLispAtom)
    s!"(:VAR ({initStr} . {quoteLispAtom last}) . {delay})"

def svexCoreClkDelayKey : String := "(:VAR \"core_clk\" . 1)"
def svexN66DelayKey     : String := "(:VAR \"n6_6\" . 1)"
def svexBOperandKey     : String := "(:VAR (\"core\" . \"b_operand\") . 1)"

/-- Build a `HashMap` from an association array (checking no duplicate keys). -/
def buildUniqueMapAux {α : Type} (arr : Array (String × α)) (i : Nat)
    (acc : Std.HashMap String α) : Except String (Std.HashMap String α) :=
  if h : i < arr.size then
    let (k, v) := arr[i]
    if acc.contains k then .error s!"Duplicate key '{k}'"
    else buildUniqueMapAux arr (i + 1) (acc.insert k v)
  else .ok acc
termination_by arr.size - i

def buildUniqueMap {α : Type} (arr : Array (String × α)) : Except String (Std.HashMap String α) :=
  buildUniqueMapAux arr 0 (Std.HashMap.emptyWithCapacity arr.size)

/-- Check DAG acyclicity: every call argument index `a` at node `i` satisfies `a < i`. -/
def checkDagAcyclicAux (nodes : Array SvexNode) (i : Nat) : Bool :=
  if h : i < nodes.size then
    let ok : Bool := match nodes[i] with
      | .quote _ | .var _ => true
      | .call _ args => args.all (fun a => decide (a < i))
    if ok == true then checkDagAcyclicAux nodes (i + 1) else false
  else true
termination_by nodes.size - i

def checkDagAcyclic (nodes : Array SvexNode) : Bool :=
  checkDagAcyclicAux nodes 0

/-- Pack 64 × 256-bit `pROM` `INIT_RAM` rows into a single 16,384-bit non-negative `Nat`. -/
def romRowsToNatAux (rows : Array Nat) (i : Nat) (acc : Nat) : Nat :=
  if h : i < rows.size then
    let row := rows[i] &&& ((1 <<< 256) - 1)
    romRowsToNatAux rows (i + 1) (acc ||| (row <<< (i * 256)))
  else acc
termination_by rows.size - i

def romRowsToNat (rows : Array Nat) : Nat :=
  romRowsToNatAux rows 0 0

/-- Check all 169 `pROM` `ram_MEM` entries in `m.params` match `roms` bit-for-bit. -/
def checkPromParamsAuxNet (roms : Array (Array Nat)) (proms : Array PromCell)
    (paramMap : Std.HashMap String FourVec) (i : Nat) :
    Except String Unit :=
  if h : i < proms.size then
    let pr := proms[i]
    let k := hierToSvar (pr.name ++ "/ram_MEM") 0
    let expected := FourVec.ofNat (romRowsToNat (roms.getD pr.romIdx #[]))
    match paramMap.get? k with
    | some v =>
      if v == expected then checkPromParamsAuxNet roms proms paramMap (i + 1)
      else .error s!"pROM {i} ({pr.name}) ram_MEM param mismatch"
    | none => .error s!"Missing pROM ram_MEM param '{k}'"
  else .ok ()
termination_by proms.size - i

abbrev checkPromParamsAux (proms : Array PromCell) (paramMap : Std.HashMap String FourVec) (i : Nat) :
    Except String Unit :=
  checkPromParamsAuxNet serviceRoms proms paramMap i

def checkNetlistConeWf (net : Netlist) : Bool :=
  let nw := net.numWires
  checkCombSSA nw net.combCells &&
  checkSeedsDisjoint net #[0, 1, 2] &&
  checkAsyncCtrlSingleInv net 1 278 33 &&
  decide (2 < nw) &&
  decide (nw ≤ 17000)

/-- Static well-formedness of `(net, roms)` tables & wire bounds checked at runtime in <1ms
    so `SvexVerifySound` never needs to unfold `serviceNetlist`/`serviceRoms` or call `native_decide` in the Lean kernel. -/
def checkNetlistSvexWfNet (net : Netlist) (roms : Array (Array Nat)) : Bool :=
  let nw := net.numWires
  ((svexDffBindings.size == net.dffs.size) &&
  (net.dffs.all fun d => d.q < nw && d.d < nw && d.ce < nw && d.ctrl < nw) &&
  (net.ram16s.all fun r => r.wad.size == 4 && r.di.size == 4 && r.wre < nw && r.wad.all (· < nw) && r.di.all (· < nw)) &&
  (net.proms.all fun p =>
    (p.bitWidth == 1 || p.bitWidth == 4 || p.bitWidth == 16) &&
    p.ad.size == 14 && p.dout.size == p.bitWidth &&
    p.romIdx < roms.size && (roms.getD p.romIdx #[]).size == 64 &&
    p.ce < nw && p.rst < nw && p.ad.all (· < nw) && p.dout.all (· < nw)) &&
  (net.sdpbs.all fun s =>
    (s.bitWidth == 1 || s.bitWidth == 16 || s.bitWidth == 32) &&
    s.ada.size == 14 && s.adb.size == 14 && s.di.size == s.bitWidth && s.dout.size == s.bitWidth &&
    s.cea < nw && s.ceb < nw && s.rst < nw && s.ada.all (· < nw) && s.adb.all (· < nw) && s.di.all (· < nw) && s.dout.all (· < nw)) &&
  (net.sdpx9bs.size == 1) &&
  (net.sdpx9bs.all fun s =>
    s.ada.size == 14 && s.adb.size == 14 && s.di.size == 9 && s.dout.size == 9 &&
    s.cea < nw && s.ceb < nw && s.rst < nw && s.ada.all (· < nw) && s.adb.all (· < nw) && s.di.all (· < nw) && s.dout.all (· < nw)) &&
  (net.dsps.size == 3) &&
  (net.dsps.all fun d =>
    d.a.size == d.wa && d.b.size == d.wb && d.wa > 0 && d.wb > 0 && d.wa ≤ 40 && d.wb ≤ 40 &&
    d.ce < nw && d.rst < nw && d.a.all (· < nw) && d.b.all (· < nw))) &&
  checkNetlistConeWf net

abbrev checkNetlistSvexWf (net : Netlist) : Bool := checkNetlistSvexWfNet net serviceRoms
abbrev checkServiceSvexWf : Bool := checkNetlistSvexWfNet serviceNetlist serviceRoms

def isPostIssuePinName (name : String) : Bool :=
  name.endsWith "/Q" || name.endsWith "-Q"

def resolveSvexProbeBit (cmap : Std.HashMap String ProbeBit) : SvexProbeBit → Option ProbeBit
  | .const v      => some (.const v)
  | .contact name => cmap.get? name
  | .and a b      => do
    let pa ← resolveSvexProbeBit cmap a
    let pb ← resolveSvexProbeBit cmap b
    some (.and pa pb)

def checkProbeBitsMatch (cmap : Std.HashMap String ProbeBit)
    (sbits : Array SvexProbeBit) (lbits : Array ProbeBit) : Bool :=
  sbits.size == lbits.size &&
  (List.range sbits.size).all fun k =>
    resolveSvexProbeBit cmap (sbits.getD k (.const false)) == some (lbits.getD k (.const false))

def checkAssocTablesMatch (svexTbl : Array (String × Array SvexProbeBit))
    (leanTbl : Array (String × Array ProbeBit))
    (selectOk : String → Array SvexProbeBit → Array ProbeBit → Bool) : Bool :=
  svexTbl.size == leanTbl.size &&
  (List.range leanTbl.size).all fun i =>
    let sp := svexTbl.getD i ("", #[])
    let lp := leanTbl.getD i ("", #[])
    sp.1 == lp.1 && selectOk sp.1 sp.2 lp.2

/-- Runtime verification (< 1 ms) that every contact in `svexObserverLanes`, `svexControlContacts`,
    `svexPhysicalIssuePins`, and `svexMultiplyPolarityContacts` resolves via `svexPreContacts` /
    `svexPostContacts` to the exact `ProbeBit` in `ObserverContacts`, avoiding 7,705-line unfolding in the Lean kernel.
    Parameterized over `(rPre, rPost)` so `SvexObserverTransfer` can case-split on opaque `Except` results
    without ever reducing `buildUniqueMap` inside the Lean kernel. -/
def checkSvexObserverCorrespondenceWith
    (rPre rPost : Except String (Std.HashMap String ProbeBit)) : Bool :=
  match rPre, rPost with
  | .ok preCMap, .ok postCMap =>
    svexObserverLanes.size == observerLanes.size &&
    ((List.range observerLanes.size).all fun idx =>
      let sl := svexObserverLanes.getD idx default
      let ll := observerLanes.getD idx default
      sl.bank == ll.bank &&
      sl.offset == ll.offset &&
      sl.signed == ll.signed &&
      resolveSvexProbeBit preCMap sl.re == some ll.re &&
      resolveSvexProbeBit preCMap sl.we == some ll.we &&
      checkProbeBitsMatch preCMap sl.ra ll.ra &&
      checkProbeBitsMatch preCMap sl.wa ll.wa &&
      checkProbeBitsMatch preCMap sl.wd ll.wd &&
      checkProbeBitsMatch preCMap sl.rd ll.rd &&
      checkProbeBitsMatch postCMap sl.rd ll.rd) &&
    (findSvexContact svexControlContacts ":uart" == some #[.contact "uart_tx"]) &&
    (postCMap.get? "uart_tx" == some (.wire wire_uart_tx_d)) &&
    checkAssocTablesMatch svexControlContacts controlContacts (fun cname sbits lbits =>
      if cname == ":uart" then
        checkProbeBitsMatch postCMap sbits lbits
      else if cname == ":busy" || cname == ":divider" || cname == ":root" then
        checkProbeBitsMatch preCMap sbits lbits && checkProbeBitsMatch postCMap sbits lbits
      else
        checkProbeBitsMatch preCMap sbits lbits) &&
    checkAssocTablesMatch svexPhysicalIssuePins physicalIssuePins (fun pname sbits lbits =>
      let cm := if isPostIssuePinName pname then postCMap else preCMap
      checkProbeBitsMatch cm sbits lbits) &&
    checkAssocTablesMatch svexMultiplyPolarityContacts multiplyPolarityContacts (fun _ sbits lbits =>
      checkProbeBitsMatch preCMap sbits lbits)
  | _, _ => false

abbrev checkSvexObserverCorrespondence : Bool :=
  checkSvexObserverCorrespondenceWith (buildUniqueMap svexPreContacts) (buildUniqueMap svexPostContacts)

/-- Check `seq` / `params` / external keys are pairwise disjoint, all node indices are in bounds,
    and every tracked hardware state `svar` (`svexDffBindings`, clocks, BRAMs, RAM16s, DSPs)
    is a key in `seqMap`. -/
def checkDisjointKeysNet (net : Netlist) (roms : Array (Array Nat)) (seqMap : Std.HashMap String Nat)
    (paramMap : Std.HashMap String FourVec) (m : SvexMachine) : Except String Unit := do
  if !checkNetlistSvexWfNet net roms then
    throw "serviceNetlist structural well-formedness check failed"
  if !checkSvexObserverCorrespondence then
    throw "SVEX observer contact correspondence check failed"
  if seqMap.contains svexCoreClkKey || seqMap.contains svexRstKey || seqMap.contains svexRxKey then
    throw "External input pin collides with seq key"
  if paramMap.contains svexCoreClkKey || paramMap.contains svexRstKey || paramMap.contains svexRxKey then
    throw "External input pin collides with param key"
  checkArray m.seq fun (k, nid) => do
    if nid >= m.nodes.size then throw s!"seq key '{k}' has out-of-bounds nid {nid}"
    if paramMap.contains k then throw s!"seq key '{k}' collides with param key"
  checkArray m.pre fun (k, nid) => do
    if nid >= m.nodes.size then throw s!"pre contact '{k}' has out-of-bounds nid {nid}"
  checkArray m.post fun (k, nid) => do
    if nid >= m.nodes.size then throw s!"post contact '{k}' has out-of-bounds nid {nid}"
  checkArray svexDffBindings fun (sv, _) => do
    if !seqMap.contains sv then throw s!"Missing DFF seq key '{sv}'"
  if !seqMap.contains svexCoreClkDelayKey then throw "Missing core_clk@1 in seq"
  if !seqMap.contains svexN66DelayKey then throw "Missing n6_6@1 in seq"
  checkArray net.proms fun pr => do
    if !seqMap.contains (hierToSvar (pr.name ++ "/bp_reg_sync") 1) then
      throw s!"Missing pROM bp_reg_sync seq key '{pr.name}'"
  checkArray net.sdpbs fun s => do
    if !seqMap.contains (hierToSvar (s.name ++ "/bp_reg_sync") 1) ||
       !seqMap.contains (hierToSvar (s.name ++ "/ram_MEM") 1) then
      throw s!"Missing SDPB seq keys '{s.name}'"
  checkArray net.sdpx9bs fun s => do
    if !seqMap.contains (hierToSvar (s.name ++ "/bp_reg_sync") 1) ||
       !seqMap.contains (hierToSvar (s.name ++ "/ram_MEM") 1) then
      throw s!"Missing SDPX9B seq keys '{s.name}'"
  checkArray net.ram16s fun r =>
    checkRange 4 fun pl => do
      if !seqMap.contains (hierToSvar (r.name ++ s!"/mem{pl}") 1) then
        throw s!"Missing RAM16 seq key '{r.name}/mem{pl}'"
  checkArray net.dsps fun d => do
    if !seqMap.contains (hierToSvar (d.name ++ "/ina_reg_sync") 1) ||
       !seqMap.contains (hierToSvar (d.name ++ "/inb_reg_sync") 1) ||
       !seqMap.contains (hierToSvar (d.name ++ "/A_CLK") 1) ||
       !seqMap.contains (hierToSvar (d.name ++ "/B_CLK") 1) then
      throw s!"Missing DSP seq keys '{d.name}'"

abbrev checkDisjointKeys (seqMap : Std.HashMap String Nat) (paramMap : Std.HashMap String FourVec)
    (m : SvexMachine) : Except String Unit :=
  checkDisjointKeysNet serviceNetlist serviceRoms seqMap paramMap m

/-- Extract static constant `seq` keys whose equations are `.quote (0,0)`, `.quote (1,1)`,
    or `CONCAT w param 0` (independent of all dynamic state and inputs). -/
def collectConstSeqKeysAux (m : SvexMachine) (paramMap : Std.HashMap String FourVec)
    (i : Nat) (acc : Array (String × FourVec)) : Array (String × FourVec) :=
  if h : i < m.seq.size then
    let (k, nid) := m.seq[i]
    let acc' :=
      match m.nodes[nid]? with
      | some (.quote v) =>
        if v == FourVec.zero || v == FourVec.one then acc.push (k, v) else acc
      | some (.call .concat args) =>
        if args.size == 3 then
          match m.nodes[args[0]!]?, m.nodes[args[1]!]?, m.nodes[args[2]!]? with
          | some (.quote wv), some (.var pk), some (.quote zv) =>
            if wv.is2Vec && wv.upper >= 0 && zv == FourVec.zero then
              match paramMap.get? pk with
              | some pv =>
                acc.push (k, FourVec.concat wv pv FourVec.zero)
              | none => acc
            else acc
          | _, _, _ => acc
        else acc
      | _ => acc
    collectConstSeqKeysAux m paramMap (i + 1) acc'
  else acc
termination_by m.seq.size - i

def collectConstSeqKeys (m : SvexMachine) (paramMap : Std.HashMap String FourVec) :
    Array (String × FourVec) :=
  collectConstSeqKeysAux m paramMap 0 #[]

/-! ## 3. Fast HashMap-Backed Concrete Evaluator for Edge-0 Verification -/

def evalDagFastAux (nodes : Array SvexNode) (env : Std.HashMap String FourVec)
    (i : Nat) (acc : Array FourVec) : Array FourVec :=
  if h : i < nodes.size then
    let v := match nodes[i] with
      | .quote q => q
      | .var name => env.getD name FourVec.x
      | .call op args =>
        let arg (j : Nat) : FourVec :=
          match args[j]? with
          | some nid => acc.getD nid FourVec.x
          | none     => FourVec.x
        evalSvexOp op (arg 0) (arg 1) (arg 2) (arg 3)
    evalDagFastAux nodes env (i + 1) (acc.push v)
  else acc
termination_by nodes.size - i

def evalDagFast (nodes : Array SvexNode) (env : Std.HashMap String FourVec) : Array FourVec :=
  evalDagFastAux nodes env 0 (Array.mkEmpty nodes.size)

def buildHalfClockMapAux (entries : Array (String × FourVec)) (i : Nat)
    (acc : Std.HashMap String FourVec) : Std.HashMap String FourVec :=
  if h : i < entries.size then
    let (k, v) := entries[i]
    buildHalfClockMapAux entries (i + 1) (acc.insert k v)
  else acc
termination_by entries.size - i

def buildSeqMapFromValsAux (seq : Array (String × Nat)) (vals : Array FourVec) (i : Nat)
    (acc : Std.HashMap String FourVec) : Std.HashMap String FourVec :=
  if h : i < seq.size then
    let (k, nid) := seq[i]
    buildSeqMapFromValsAux seq vals (i + 1) (acc.insert k (vals.getD nid FourVec.x))
  else acc
termination_by seq.size - i

def halfClockFast (m : SvexMachine) (prior : Std.HashMap String FourVec)
    (clk rst rx : Bool) : Array FourVec × Std.HashMap String FourVec :=
  let e1 := buildHalfClockMapAux m.params 0 prior
  let e2 := e1.insert svexRxKey (FourVec.ofBool rx)
              |>.insert svexRstKey (FourVec.ofBool rst)
              |>.insert svexCoreClkKey (FourVec.ofBool clk)
  let vals := evalDagFast m.nodes e2
  let nextSeq := buildSeqMapFromValsAux m.seq vals 0 (Std.HashMap.emptyWithCapacity m.seq.size)
  (vals, nextSeq)

/-- Minimal 4-state Lean cold state with only `dff 279` (`core.b_operand[1]`) set to `b1`. -/
def coldLeanStateNet (net : Netlist) (b1 : Bool) : CircuitState :=
  let base := allXState net
  { base with dffs := base.dffs.set! 279 (Bit4.ofBool b1) }

abbrev coldLeanState (b1 : Bool) : CircuitState :=
  coldLeanStateNet serviceNetlist b1

/-- Minimal `FourVec` value with ONLY bit 1 set to `b1` (all other bits `.x`). -/
def bOperandMin (b1 : Bool) : FourVec :=
  if b1 then ⟨-1, 2⟩ else ⟨-3, 0⟩

/-- Minimal `SvexEnv` with all keys `FourVec.x` except `b_operand` bit 1 = `b1`. -/
def coldMinEnv (b1 : Bool) : SvexEnv :=
  fun k => if k == svexBOperandKey then bOperandMin b1 else FourVec.x

def coldMinMap (b1 : Bool) : Std.HashMap String FourVec :=
  (Std.HashMap.emptyWithCapacity 4).insert svexBOperandKey (bOperandMin b1)

/-- Evaluate a `SvexProbeBit` directly on a `HashMap` contact table + DAG `vals`. -/
def evalProbeBitFast (cmap : Std.HashMap String Nat) (vals : Array FourVec) : SvexProbeBit → Bit4
  | .const v      => Bit4.ofBool v
  | .contact name =>
    match cmap.get? name with
    | some nid => (vals.getD nid FourVec.x).bit 0
    | none     => .x
  | .and a b      => Bit4.and (evalProbeBitFast cmap vals a) (evalProbeBitFast cmap vals b)

def evalProbeWordFast (cmap : Std.HashMap String Nat) (vals : Array FourVec)
    (bits : Array SvexProbeBit) : Option Nat :=
  Bit4.bitsToOptionNat (bits.map (evalProbeBitFast cmap vals))

def ctrlFast (cmap : Std.HashMap String Nat) (vals : Array FourVec) (name : String) : Option Nat :=
  match findSvexContact svexControlContacts name with
  | some bits => evalProbeWordFast cmap vals bits
  | none      => none

def issuePinFast (cmap : Std.HashMap String Nat) (vals : Array FourVec) (name : String) : Option Nat :=
  match findSvexContact svexPhysicalIssuePins name with
  | some bits => evalProbeWordFast cmap vals bits
  | none      => none

def checkAllXArray (arr : Array Bit4) : Bool :=
  arr.all (· == .x)

/-- Concrete Edge-0 verification parameterized over `(net, leanSt)` so the Lean kernel
    never evaluates or unfolds `serviceNetlist` / `coldLeanState` inside `checkEdge0Case_sound`. -/
def checkEdge0CaseAt (net : Netlist) (leanSt : CircuitState) (m : SvexMachine)
    (preMap postMap : Std.HashMap String Nat)
    (constSeqKeys : Array (String × FourVec))
    (b1 rx0 : Bool) : Except String Unit := do
  let (preVals, lowMap) := halfClockFast m (coldMinMap b1) false false rx0
  let (postVals, highMap) := halfClockFast m lowMap true false rx0

  -- 1. Check reset-record contacts on preVals / postVals
  if ctrlFast preMap preVals ":rst" != some 0 then throw "Edge0: pre :rst != 0"
  if ctrlFast preMap preVals ":permit" != some 1 then throw "Edge0: pre :permit != 1"
  if ctrlFast preMap preVals ":done" != some 0 then throw "Edge0: pre :done != 0"
  if ctrlFast postMap postVals ":uart" != some 1 then throw "Edge0: post :uart != 1"
  if ctrlFast preMap preVals ":fast" != some 0 then throw "Edge0: pre :fast != 0"
  if ctrlFast preMap preVals ":general" != some 0 then throw "Edge0: pre :general != 0"
  if ctrlFast preMap preVals ":trained" != some 0 then throw "Edge0: pre :trained != 0"
  if ctrlFast postMap postVals ":divider" != some 0 then throw "Edge0: post :divider != 0"
  if ctrlFast postMap postVals ":root" != some 0 then throw "Edge0: post :root != 0"
  checkArray svexObserverLanes fun lane => do
    if evalProbeBitFast preMap preVals lane.re != .zero then
      throw s!"Edge0: lane {lane.bank} re != 0"
    if evalProbeBitFast preMap preVals lane.we != .zero then
      throw s!"Edge0: lane {lane.bank} we != 0"
  checkList physicalStrobeFields fun (sname, isPost) => do
    let cm := if isPost then postMap else preMap
    let vs := if isPost then postVals else preVals
    match issuePinFast cm vs sname, issuePinFast cm vs ("formal/" ++ sname) with
    | some w, some f => if w != f then throw s!"Edge0: strobe alias mismatch {sname}"
    | _, _ => throw s!"Edge0: strobe unobserved {sname}"

  -- 2. Check all 8 clock/reset delayed vars in highMap
  if highMap.getD svexCoreClkDelayKey FourVec.x != FourVec.one then
    throw "Edge0: high core_clk@1 != 1"
  if highMap.getD svexN66DelayKey FourVec.x != FourVec.one then
    throw "Edge0: high n6_6@1 != 1"
  checkArray net.dsps fun d => do
    if highMap.getD (hierToSvar (d.name ++ "/A_CLK") 1) FourVec.x != FourVec.one then
      throw s!"Edge0: high {d.name}/A_CLK != 1"
    if highMap.getD (hierToSvar (d.name ++ "/B_CLK") 1) FourVec.x != FourVec.one then
      throw s!"Edge0: high {d.name}/B_CLK != 1"

  -- 3. Check all static constSeqKeys in highMap
  checkArray constSeqKeys fun (ck, cv) => do
    if !(cv.leBool (highMap.getD ck FourVec.x)) then
      throw s!"Edge0: high const seq key '{ck}' mismatch"

  -- 4. Check all 1,787 DFFs: leanSt.dffs[i] ≤ highMap[sv].bit b AND AsyncResetConsistent
  if svexDffBindings.size != net.dffs.size then
    throw "svexDffBindings size mismatch"
  checkRange net.dffs.size fun i => do
    let (sv, bit) := svexDffBindings.getD i ("", 0)
    let got := (highMap.getD sv FourVec.x).bit bit
    let leanBit := leanSt.dffs.getD i .x
    if !(leanBit == .x || leanBit == got) then
      throw s!"Edge0: DFF {i} ({(net.dffs.getD i default).name}) lean={reprStr leanBit} vs svex={reprStr got}"
    match (net.dffs.getD i default).kind with
    | .dffce =>
      if leanBit != .zero || got != .zero then throw s!"Edge0: DFFCE {i} not cleared"
    | .dffpe =>
      if leanBit != .one || got != .one then throw s!"Edge0: DFFPE {i} not preset"
    | _ => pure ()

  -- 5. Verify all RAM16 / pROM bp / SDPB / SDPX9B / DSP in leanSt are all-X (trivially ≤ highMap!)
  checkArray leanSt.ram16s fun r =>
    if !checkAllXArray r then throw "Edge0: unexpected non-X RAM16 in rL.1" else pure ()
  checkArray leanSt.promBps fun p =>
    if !checkAllXArray p then throw "Edge0: unexpected non-X pROM bp in rL.1" else pure ()
  checkArray leanSt.sdpbs fun s =>
    if !checkAllXArray s.mem || !checkAllXArray s.bpReg then
      throw "Edge0: unexpected non-X SDPB in rL.1"
    else pure ()
  checkArray leanSt.sdpx9bs fun s =>
    if !checkAllXArray s.mem || !checkAllXArray s.bpReg then
      throw "Edge0: unexpected non-X SDPX9B in rL.1"
    else pure ()
  checkArray leanSt.dsps fun d =>
    if !checkAllXArray d.regA || !checkAllXArray d.regB then
      throw "Edge0: unexpected non-X DSP in rL.1"
    else pure ()

def checkEdge0CaseNet (net : Netlist) (roms : Array (Array Nat)) (m : SvexMachine)
    (preMap postMap : Std.HashMap String Nat)
    (constSeqKeys : Array (String × FourVec))
    (b1 rx0 : Bool) : Except String Unit :=
  let rL := evalObservedRise net roms (coldLeanStateNet net b1) (serviceInputs false rx0)
  checkEdge0CaseAt net rL.1 m preMap postMap constSeqKeys b1 rx0

abbrev checkEdge0Case (m : SvexMachine)
    (preMap postMap : Std.HashMap String Nat)
    (constSeqKeys : Array (String × FourVec))
    (b1 rx0 : Bool) : Except String Unit :=
  checkEdge0CaseNet serviceNetlist serviceRoms m preMap postMap constSeqKeys b1 rx0

/-! ## 4. Compact Virtual-Wire Truth-Table Engine (`VarsKey`, `BitExpr`, `SymBit`, `SymVal`) -/

def POST_OFF  : Nat := 20000
def DSP_A_OFF : Nat := 17000
def DSP_B_OFF : Nat := 17200

@[inline] def dspAVar (didx k : Nat) : Nat := DSP_A_OFF + didx * 40 + k
@[inline] def dspBVar (didx k : Nat) : Nat := DSP_B_OFF + didx * 40 + k

@[inline] def b4Idx : Bit4 → Nat
  | .zero => 0 | .one => 1 | .x => 2 | .z => 3

instance : Hashable Bit4 where
  hash b := hash (b4Idx b)

@[inline] def b4OfIdx : Nat → Bit4
  | 0 => .zero | 1 => .one | 2 => .x | _ => .z

@[inline] def b4LeBool (a b : Bit4) : Bool := a == .x || a == b

/-- Sorted key of up to 4 virtual wire IDs (zero heap allocation, fast `HashMap` key). -/
structure VarsKey where
  len : Nat
  v0  : Nat
  v1  : Nat
  v2  : Nat
  v3  : Nat
  deriving DecidableEq, Hashable, Repr, Inhabited

def VarsKey.empty : VarsKey := ⟨0, 0, 0, 0, 0⟩

def VarsKey.get (vk : VarsKey) (j : Nat) : Nat :=
  match j with
  | 0 => vk.v0 | 1 => vk.v1 | 2 => vk.v2 | _ => vk.v3

def VarsKey.ofSortedList : List Nat → Option VarsKey
  | []             => some ⟨0, 0, 0, 0, 0⟩
  | [a]            => some ⟨1, a, 0, 0, 0⟩
  | [a, b]         => some ⟨2, a, b, 0, 0⟩
  | [a, b, c]      => some ⟨3, a, b, c, 0⟩
  | [a, b, c, d]   => some ⟨4, a, b, c, d⟩
  | _              => none

def VarsKey.toList (vk : VarsKey) : List Nat :=
  match vk.len with
  | 0 => []
  | 1 => [vk.v0]
  | 2 => [vk.v0, vk.v1]
  | 3 => [vk.v0, vk.v1, vk.v2]
  | _ => [vk.v0, vk.v1, vk.v2, vk.v3]

def VarsKey.shift (vk : VarsKey) (off : Nat) : VarsKey :=
  match vk.len with
  | 0 => ⟨0, 0, 0, 0, 0⟩
  | 1 => ⟨1, vk.v0 + off, 0, 0, 0⟩
  | 2 => ⟨2, vk.v0 + off, vk.v1 + off, 0, 0⟩
  | 3 => ⟨3, vk.v0 + off, vk.v1 + off, vk.v2 + off, 0⟩
  | _ => ⟨4, vk.v0 + off, vk.v1 + off, vk.v2 + off, vk.v3 + off⟩

/-- Merge two sorted deduplicated `List Nat`s, returning `none` if size exceeds 4. -/
def mergeSortedLe4 (xs ys : List Nat) : Option (List Nat) :=
  let rec go : List Nat → List Nat → Nat → Option (List Nat)
    | [], [], _ => some []
    | a :: as, [], rem =>
      if rem == 0 then none else (go as [] (rem - 1)).map (a :: ·)
    | [], b :: bs, rem =>
      if rem == 0 then none else (go [] bs (rem - 1)).map (b :: ·)
    | a :: as, b :: bs, rem =>
      if rem == 0 then none
      else if a == b then (go as bs (rem - 1)).map (a :: ·)
      else if a < b then (go as (b :: bs) (rem - 1)).map (a :: ·)
      else (go (a :: as) bs (rem - 1)).map (b :: ·)
  go xs ys 4

def pow4 : Nat → Nat
  | 0 => 1 | 1 => 4 | 2 => 16 | 3 => 64 | _ => 256

/-- Evaluate a truth table `tt` (size `4^vk.len`) at virtual-wire assignment `W`. -/
@[inline] def evalTT (tt : Array Bit4) (vk : VarsKey) (W : Nat → Bit4) : Bit4 :=
  let idx := match vk.len with
    | 0 => 0
    | 1 => b4Idx (W vk.v0)
    | 2 => b4Idx (W vk.v0) * 4 + b4Idx (W vk.v1)
    | 3 => (b4Idx (W vk.v0) * 4 + b4Idx (W vk.v1)) * 4 + b4Idx (W vk.v2)
    | _ => ((b4Idx (W vk.v0) * 4 + b4Idx (W vk.v1)) * 4 + b4Idx (W vk.v2)) * 4 + b4Idx (W vk.v3)
  tt.getD idx .x

/-- Extract the 4-bit valuation of variable `j` from flat truth-table index `idx` (width `k`). -/
@[inline] def ttArgVal (k idx j : Nat) : Bit4 :=
  b4OfIdx ((idx / pow4 (k - 1 - j)) % 4)

/-- Check if variable `j` is irrelevant in a truth table `tt` of arity `k`. -/
def ttVarUsed (tt : Array Bit4) (k j : Nat) : Bool :=
  let stride := pow4 (k - 1 - j)
  let n := pow4 k
  let rec go (idx : Nat) : Bool :=
    if idx < n then
      if (idx / stride) % 4 == 0 then
        let base := tt.getD idx .x
        if tt.getD (idx + stride) .x != base ||
           tt.getD (idx + 2 * stride) .x != base ||
           tt.getD (idx + 3 * stride) .x != base then true
        else go (idx + 1)
      else go (idx + 1)
    else false
  termination_by n - idx
  go 0

/-- Project a truth table `tt` of arity `k` onto the kept variable positions `keepPos` (sorted). -/
def projectTT (tt : Array Bit4) (k : Nat) (keepPos : List Nat) : Array Bit4 :=
  let ck := keepPos.length
  let n := pow4 ck
  Array.ofFn (n := n) fun i =>
    -- Build old flat index by placing kept variable `p`'s value at `keepPos[p]`, others = 0 (.zero)
    let rec buildIdx (pos : Nat) (ps : List Nat) (acc : Nat) : Nat :=
      match ps with
      | [] => acc
      | oldJ :: rest =>
        let digit := (i.val / pow4 (ck - 1 - pos)) % 4
        buildIdx (pos + 1) rest (acc + digit * pow4 (k - 1 - oldJ))
    tt.getD (buildIdx 0 keepPos 0) .x

/-- Reduce `(vars, tt)` by eliminating unused variables; returns `(reducedVarsKey, reducedTT)`. -/
def reduceVarsTT (vk : VarsKey) (tt : Array Bit4) : VarsKey × Array Bit4 :=
  let k := vk.len
  let keepPos := (List.range k).filter (fun j => ttVarUsed tt k j)
  if keepPos.length == k then (vk, tt)
  else
    let newVars := keepPos.map (vk.get ·)
    let newVk := (VarsKey.ofSortedList newVars).getD VarsKey.empty
    (newVk, projectTT tt k keepPos)

/-- Check pointwise `tt1 ≤ tt2` on arrays of equal length. -/
def ttLeBool (tt1 tt2 : Array Bit4) : Bool :=
  if tt1.size != tt2.size then false
  else
    let rec go (i : Nat) : Bool :=
      if h : i < tt1.size then
        if b4LeBool tt1[i] (tt2.getD i .x) then go (i + 1) else false
      else true
    termination_by tt1.size - i
    go 0

def ttId4 : Array Bit4 := #[.zero, .one, .x, .z]

/-- Small raw 4-state symbolic bit expression (`≤ 4` virtual-wire variables). -/
inductive BitExpr where
  | const (b : Bit4)
  | wire  (w : Nat)
  | not   (a : BitExpr)
  | unf   (a : BitExpr)
  | and   (a b : BitExpr)
  | or    (a b : BitExpr)
  | xor   (a b : BitExpr)
  | mux   (c t e : BitExpr)
  | muxS  (c t e : BitExpr)
  deriving DecidableEq, Repr, Inhabited

def evalBitExpr (W : Nat → Bit4) : BitExpr → Bit4
  | .const b    => b
  | .wire w     => W w
  | .not a      => (evalBitExpr W a).not
  | .unf a      => FourVec.b4Unfloat (evalBitExpr W a)
  | .and a b    => Bit4.and (evalBitExpr W a) (evalBitExpr W b)
  | .or a b     => Bit4.or (evalBitExpr W a) (evalBitExpr W b)
  | .xor a b    => Bit4.xor (evalBitExpr W a) (evalBitExpr W b)
  | .mux c t e  => FourVec.b4Mux (evalBitExpr W c) (evalBitExpr W t) (evalBitExpr W e)
  | .muxS c t e => FourVec.b4MuxStar (evalBitExpr W c) (evalBitExpr W t) (evalBitExpr W e)

def bitExprVars : BitExpr → Option (List Nat)
  | .const _ => some []
  | .wire w  => some [w]
  | .not a | .unf a => bitExprVars a
  | .and a b | .or a b | .xor a b =>
    match bitExprVars a, bitExprVars b with
    | some va, some vb => mergeSortedLe4 va vb
    | _, _ => none
  | .mux c t e | .muxS c t e =>
    match bitExprVars c, bitExprVars t, bitExprVars e with
    | some vc, some vt, some ve =>
      match mergeSortedLe4 vc vt with
      | some vct => mergeSortedLe4 vct ve
      | none => none
    | _, _, _ => none

/-- Evaluate `BitExpr` on a truth-table assignment `(vk, idx)`. -/
def evalBitExprAt (vk : VarsKey) (idx : Nat) : BitExpr → Bit4
  | .const b => b
  | .wire w =>
    if vk.len >= 1 && vk.v0 == w then ttArgVal vk.len idx 0
    else if vk.len >= 2 && vk.v1 == w then ttArgVal vk.len idx 1
    else if vk.len >= 3 && vk.v2 == w then ttArgVal vk.len idx 2
    else if vk.len >= 4 && vk.v3 == w then ttArgVal vk.len idx 3
    else .x
  | .not a      => (evalBitExprAt vk idx a).not
  | .unf a      => FourVec.b4Unfloat (evalBitExprAt vk idx a)
  | .and a b    => Bit4.and (evalBitExprAt vk idx a) (evalBitExprAt vk idx b)
  | .or a b     => Bit4.or (evalBitExprAt vk idx a) (evalBitExprAt vk idx b)
  | .xor a b    => Bit4.xor (evalBitExprAt vk idx a) (evalBitExprAt vk idx b)
  | .mux c t e  => FourVec.b4Mux (evalBitExprAt vk idx c) (evalBitExprAt vk idx t) (evalBitExprAt vk idx e)
  | .muxS c t e => FourVec.b4MuxStar (evalBitExprAt vk idx c) (evalBitExprAt vk idx t) (evalBitExprAt vk idx e)

def bitExprTT (vk : VarsKey) (e : BitExpr) : Array Bit4 :=
  Array.ofFn (n := pow4 vk.len) fun i => evalBitExprAt vk i.val e

/-- Symbolic 4-state bit with dual representation `(constVal, exprs)`:
    invariant `SymBitOk W sb actual`:
    - `sb.constVal = some c → c ≤ actual`
    - `∀ e ∈ sb.exprs, evalBitExpr W e ≤ actual`. -/
structure SymBit where
  constVal : Option Bit4
  exprs    : List BitExpr
  deriving DecidableEq, Repr, Inhabited

def SymBit.ofConst (b : Bit4) : SymBit := ⟨some b, []⟩
def SymBit.ofWire (w : Nat) : SymBit := ⟨none, [.wire w]⟩
def SymBit.ofX : SymBit := ⟨some .x, []⟩

/-- Resolved wire: either constant `Bit4` or canonical wire ID `Nat`. -/
inductive ResWire where
  | const (b : Bit4)
  | wire  (w : Nat)
  deriving DecidableEq, Repr, Inhabited

def SymBit.ofRes (r : ResWire) (off : Nat := 0) : SymBit :=
  match r with
  | .const b => SymBit.ofConst b
  | .wire w  => SymBit.ofWire (w + off)

def SymBit.matchesRes (sb : SymBit) (r : ResWire) (off : Nat := 0) : Bool :=
  match r with
  | .const b => sb.constVal == some b
  | .wire w  => sb.exprs.contains (.wire (w + off))

def SymBit.hasWire (sb : SymBit) (w : Nat) : Bool :=
  sb.exprs.contains (.wire w)

/-! ## 5. Building the Verified Pre/Post Combinational & Sequential Gate Tables -/

structure SpaceTable where
  constMap : Array (Option Bit4)
  canonMap : Array Nat
  ttToWire : Std.HashMap (VarsKey × Array Bit4) Nat
  byVars   : Std.HashMap VarsKey (Array (Nat × Array Bit4))

def SpaceTable.resolve (tbl : SpaceTable) (w : Nat) : ResWire :=
  let cw := tbl.canonMap.getD w w
  match tbl.constMap.getD cw none with
  | some c => .const c
  | none   => .wire cw

/-- Register one gate output `outW` defined by `fn` over raw input wires `rawIns`. -/
def registerGateOut (tbl : SpaceTable) (outW : Nat) (rawIns : List Nat)
    (fn : List Bit4 → Bit4) : SpaceTable :=
  if outW >= tbl.constMap.size then tbl else
  let resolved := rawIns.map tbl.resolve
  let liveRaw := resolved.filterMap fun r => match r with | .wire w => some w | .const _ => none
  -- Sort and deduplicate live wires (max 4 inputs)
  let rec insertSorted (x : Nat) : List Nat → List Nat
    | [] => [x]
    | y :: ys => if x == y then y :: ys else if x < y then x :: y :: ys else y :: insertSorted x ys
  let liveVars := liveRaw.foldl (fun acc w => insertSorted w acc) []
  if !(liveVars.all (· < tbl.constMap.size)) then tbl else
  match VarsKey.ofSortedList liveVars with
  | none => tbl
  | some vk =>
    let k := vk.len
    let evalAt (idx : Nat) : Bit4 :=
      let vals := resolved.map fun r =>
        match r with
        | .const b => b
        | .wire w =>
          if k >= 1 && vk.v0 == w then ttArgVal k idx 0
          else if k >= 2 && vk.v1 == w then ttArgVal k idx 1
          else if k >= 3 && vk.v2 == w then ttArgVal k idx 2
          else if k >= 4 && vk.v3 == w then ttArgVal k idx 3
          else .x
      fn vals
    let fullTT := Array.ofFn (n := pow4 k) fun i => evalAt i.val
    let (rvk, rtt) := reduceVarsTT vk fullTT
    if rvk.len == 0 then
      { tbl with constMap := tbl.constMap.set! outW (some (rtt.getD 0 .x)) }
    else if rvk.len == 1 && rtt == ttId4 then
      { tbl with canonMap := tbl.canonMap.set! outW rvk.v0 }
    else
      match tbl.ttToWire.get? (rvk, rtt) with
      | some existing => { tbl with canonMap := tbl.canonMap.set! outW existing }
      | none =>
        let existingList := tbl.byVars.getD rvk #[]
        { tbl with
          ttToWire := tbl.ttToWire.insert (rvk, rtt) outW
          byVars   := tbl.byVars.insert rvk (existingList.push (outW, rtt)) }

def evalAluSum (mode : Nat) : List Bit4 → Bit4
  | [i0, i1, i3, cin] => (evalAlu mode i0 i1 i3 cin).1
  | _ => .x

def evalAluCout (mode : Nat) : List Bit4 → Bit4
  | [i0, i1, i3, cin] => (evalAlu mode i0 i1 i3 cin).2
  | _ => .x

def registerSimpleCombCell (tbl : SpaceTable) (c : CombCell) : SpaceTable :=
  match c with
  | .vcc out => { tbl with constMap := tbl.constMap.set! out (some .one) }
  | .gnd out => { tbl with constMap := tbl.constMap.set! out (some .zero) }
  | .inv out inp => registerGateOut tbl out [inp] fun xs => (xs.getD 0 .x).not
  | .buf out inp =>
    match tbl.resolve inp with
    | .const c => { tbl with constMap := tbl.constMap.set! out (some c) }
    | .wire cw => if cw < tbl.canonMap.size then { tbl with canonMap := tbl.canonMap.set! out cw } else tbl
  | _ => tbl

def registerMainCombCell (tbl : SpaceTable) (c : CombCell) : SpaceTable :=
  match c with
  | .lut2 init out i0 i1 =>
    registerGateOut tbl out [i0, i1] fun xs => Bit4.lut2 init (xs.getD 0 .x) (xs.getD 1 .x)
  | .lut3 init out i0 i1 i2 =>
    registerGateOut tbl out [i0, i1, i2] fun xs => Bit4.lut3 init (xs.getD 0 .x) (xs.getD 1 .x) (xs.getD 2 .x)
  | .lut4 init out i0 i1 i2 i3 =>
    registerGateOut tbl out [i0, i1, i2, i3] fun xs => Bit4.lut4 init (xs.getD 0 .x) (xs.getD 1 .x) (xs.getD 2 .x) (xs.getD 3 .x)
  | .mux2 out i0 i1 s0 =>
    registerGateOut tbl out [i0, i1, s0] fun xs => Bit4.mux2 (xs.getD 0 .x) (xs.getD 1 .x) (xs.getD 2 .x)
  | .alu mode sm co i0 i1 i3 cin =>
    let t1 := registerGateOut tbl sm [i0, i1, i3, cin] (evalAluSum mode)
    registerGateOut t1 co [i0, i1, i3, cin] (evalAluCout mode)
  | _ => tbl

def applyAsyncForcedDffsNet (net : Netlist) (tbl : SpaceTable) : SpaceTable :=
  net.dffs.foldl (init := tbl) fun acc d =>
    match d.kind with
    | .dffce => { acc with constMap := acc.constMap.set! d.q (some .zero) }
    | .dffpe => { acc with constMap := acc.constMap.set! d.q (some .one) }
    | _      => acc

abbrev applyAsyncForcedDffs (tbl : SpaceTable) : SpaceTable :=
  applyAsyncForcedDffsNet serviceNetlist tbl

def buildSpaceTableNet (net : Netlist) (rstWire : WireId) (currRst asyncForced : Bool) : SpaceTable :=
  let n := net.numWires
  let initTbl : SpaceTable := {
    constMap := (Array.replicate n none).set! rstWire (some (Bit4.ofBool currRst))
    canonMap := Array.ofFn (n := n) fun i => i.val
    ttToWire := Std.HashMap.emptyWithCapacity 8192
    byVars   := Std.HashMap.emptyWithCapacity 8192
  }
  let t1 := net.combCells.foldl registerSimpleCombCell initTbl
  let t2 := if asyncForced then applyAsyncForcedDffsNet net t1 else t1
  net.combCells.foldl registerMainCombCell t2

abbrev buildSpaceTable (currRst asyncForced : Bool) : SpaceTable :=
  buildSpaceTableNet serviceNetlist 1 currRst asyncForced

/-- Combined pre + post + sequential transition tables for one `(prevN6, currRst)` case. -/
structure StepTables where
  preTbl         : SpaceTable
  postTbl        : SpaceTable
  allByVars      : Std.HashMap VarsKey (Array (Nat × Array Bit4))
  preToPost      : Std.HashMap Nat (Array Nat)
  dffNextConst   : Std.HashMap Nat Bit4
  ram16RdPre     : Array (Nat × Nat × Array ResWire × ResWire)
  ram16RdPost    : Array (Nat × Nat × Array ResWire × ResWire)
  mult12PreOk    : Bool
  mult12PreA     : Array ResWire
  mult12PreDout  : Array ResWire
  mult12PostOk   : Bool
  mult12PostA    : Array ResWire
  mult12PostDout : Array ResWire
  mult27Pre      : Std.HashMap Nat (Array ResWire)
  mult27Post     : Std.HashMap Nat (Array ResWire)
  multAluPre     : Std.HashMap Nat (Array ResWire)
  multAluPost    : Std.HashMap Nat (Array ResWire)

def dffStepBit (kind : DffKind) (q d ce ctrl : Bit4) : Bit4 :=
  match kind with
  | .dffre => dffSyncNext false q d ce ctrl
  | .dffse => dffSyncNext true  q d ce ctrl
  | .dffce => dffAsyncRise false q d ce ctrl
  | .dffpe => dffAsyncRise true  q d ce ctrl

def dspBitNextFn (q d ce : Bit4) : Bit4 :=
  match ce with
  | .zero => q
  | .one  => d
  | _     => .x

/-- Helper: register one sequential transition `postW ≤ fn(resolvedIns)` into `(allByVars, preToPost, dffNextConst)`. -/
def registerSeqTransition
    (allByVars : Std.HashMap VarsKey (Array (Nat × Array Bit4)))
    (preToPost : Std.HashMap Nat (Array Nat))
    (dffNextConst : Std.HashMap Nat Bit4)
    (dffIdxOpt : Option Nat)
    (postOutW : Option Nat)
    (resolved : List ResWire)
    (fn : List Bit4 → Bit4) :
    Std.HashMap VarsKey (Array (Nat × Array Bit4)) ×
    Std.HashMap Nat (Array Nat) ×
    Std.HashMap Nat Bit4 :=
  let liveRaw := resolved.filterMap fun r => match r with | .wire w => some w | .const _ => none
  let rec insertSorted (x : Nat) : List Nat → List Nat
    | [] => [x]
    | y :: ys => if x == y then y :: ys else if x < y then x :: y :: ys else y :: insertSorted x ys
  let liveVars := liveRaw.foldl (fun acc w => insertSorted w acc) []
  match VarsKey.ofSortedList liveVars with
  | none => (allByVars, preToPost, dffNextConst)
  | some vk =>
    let k := vk.len
    let evalAt (idx : Nat) : Bit4 :=
      let vals := resolved.map fun r =>
        match r with
        | .const b => b
        | .wire w =>
          if k >= 1 && vk.v0 == w then ttArgVal k idx 0
          else if k >= 2 && vk.v1 == w then ttArgVal k idx 1
          else if k >= 3 && vk.v2 == w then ttArgVal k idx 2
          else if k >= 4 && vk.v3 == w then ttArgVal k idx 3
          else .x
      fn vals
    let fullTT := Array.ofFn (n := pow4 k) fun i => evalAt i.val
    let (rvk, rtt) := reduceVarsTT vk fullTT
    if rvk.len == 0 then
      let c := rtt.getD 0 .x
      let dc' := match dffIdxOpt with | some idx => dffNextConst.insert idx c | none => dffNextConst
      (allByVars, preToPost, dc')
    else if rvk.len == 1 && ttLeBool rtt ttId4 then
      let p2p' := match postOutW with
        | some pw => preToPost.insert rvk.v0 ((preToPost.getD rvk.v0 #[]).push pw)
        | none    => preToPost
      (allByVars, p2p', dffNextConst)
    else
      let abv' := match postOutW with
        | some pw => allByVars.insert rvk ((allByVars.getD rvk #[]).push (pw, rtt))
        | none    => allByVars
      (abv', preToPost, dffNextConst)

def checkMult12Pins (tbl : SpaceTable) (a b dout : Array WireId) : Bool :=
  a.size == 12 && b.size == 12 && dout.size == 24 &&
  tbl.resolve (a.getD 11 0) == .const .zero &&
  (List.range 12).all fun k =>
    tbl.resolve (b.getD k 0) == .const (Bit4.ofBool ((172 : Nat).testBit k))

def addHoldWiresNet (net : Netlist) (preTbl postTbl : SpaceTable) (dout : Array WireId)
    (preToPost : Std.HashMap Nat (Array Nat)) : Std.HashMap Nat (Array Nat) :=
  dout.foldl (init := preToPost) fun acc w =>
    if w < net.numWires then
      match preTbl.resolve w, postTbl.resolve w with
      | .wire rw, .wire rp => acc.insert rw ((acc.getD rw #[]).push (POST_OFF + rp))
      | _, _ => acc
    else acc

abbrev addHoldWires (preTbl postTbl : SpaceTable) (dout : Array WireId)
    (preToPost : Std.HashMap Nat (Array Nat)) : Std.HashMap Nat (Array Nat) :=
  addHoldWiresNet serviceNetlist preTbl postTbl dout preToPost

def stepTablesCombStep (net : Netlist) (preTbl postTbl : SpaceTable)
    (acc : StepTables) (c : CombCell) : StepTables :=
  match c with
  | .ram16Rd ridx dout rad =>
    if ridx < net.ram16s.size && dout.size == 4 && rad.size == 4 &&
       dout.all (· < net.numWires) && rad.all (· < net.numWires) then
      let radPre := rad.map preTbl.resolve
      let radPost := rad.map postTbl.resolve
      let pre' := foldRange 4 acc.ram16RdPre fun arr pl =>
        arr.push (ridx, pl, radPre, preTbl.resolve (dout.getD pl 0))
      let post' := foldRange 4 acc.ram16RdPost fun arr pl =>
        arr.push (ridx, pl, radPost, postTbl.resolve (dout.getD pl 0))
      { acc with ram16RdPre := pre', ram16RdPost := post' }
    else acc
  | .mult12 dout a b =>
    let inBounds := dout.all (· < net.numWires) && a.all (· < net.numWires) && b.all (· < net.numWires)
    let preOk := inBounds && checkMult12Pins preTbl a b dout
    let postOk := inBounds && checkMult12Pins postTbl a b dout
    let acc1 := if preOk then
      { acc with mult12PreOk := true, mult12PreA := a.map preTbl.resolve, mult12PreDout := dout.map preTbl.resolve }
      else acc
    if postOk then
      { acc1 with mult12PostOk := true, mult12PostA := a.map postTbl.resolve, mult12PostDout := dout.map postTbl.resolve }
    else acc1
  | .mult27Rd didx dout =>
    if didx < net.dsps.size && dout.size == 63 && dout.all (· < net.numWires) &&
       (net.dsps.getD didx default).wa == 27 && (net.dsps.getD didx default).wb == 36 then
      { acc with
        mult27Pre := acc.mult27Pre.insert didx (dout.map preTbl.resolve)
        mult27Post := acc.mult27Post.insert didx (dout.map postTbl.resolve) }
    else acc
  | .multAluRd didx dout =>
    if didx < net.dsps.size && dout.size == 48 && dout.all (· < net.numWires) &&
       (net.dsps.getD didx default).wa == 27 && (net.dsps.getD didx default).wb == 18 then
      { acc with
        multAluPre := acc.multAluPre.insert didx (dout.map preTbl.resolve)
        multAluPost := acc.multAluPost.insert didx (dout.map postTbl.resolve) }
    else acc
  | _ => acc

def buildStepTablesFromNet (net : Netlist) (preTbl postTbl : SpaceTable) : StepTables :=
  let allByVars0 := postTbl.byVars.toList.foldl (init := preTbl.byVars) fun acc (vk, lst) =>
    let pvk := vk.shift POST_OFF
    let plst := lst.map fun (w, tt) => (POST_OFF + w, tt)
    acc.insert pvk ((acc.getD pvk #[]) ++ plst)
  let init3 := (allByVars0, Std.HashMap.emptyWithCapacity 2048, Std.HashMap.emptyWithCapacity 1024)

  -- 1. All DFF transitions
  let (abv1, p2p1, dc1) := foldRange net.dffs.size init3 fun (abv, p2p, dc) idx =>
    let d := net.dffs.getD idx default
    let resIns := [preTbl.resolve d.q, preTbl.resolve d.d, preTbl.resolve d.ce, preTbl.resolve d.ctrl]
    let postOut := match postTbl.resolve d.q with | .wire w => some (POST_OFF + w) | .const _ => none
    registerSeqTransition abv p2p dc (some idx) postOut resIns
      fun xs => dffStepBit d.kind (xs.getD 0 .x) (xs.getD 1 .x) (xs.getD 2 .x) (xs.getD 3 .x)

  -- 2. BRAM hold-on-CE=0 transitions
  let p2p2 := net.proms.foldl (init := p2p1) fun acc pr =>
    if preTbl.resolve pr.ce == .const .zero && preTbl.resolve pr.rst == .const .zero then
      addHoldWiresNet net preTbl postTbl pr.dout acc
    else acc
  let p2p3 := net.sdpbs.foldl (init := p2p2) fun acc sp =>
    if preTbl.resolve sp.ceb == .const .zero && preTbl.resolve sp.rst == .const .zero then
      addHoldWiresNet net preTbl postTbl sp.dout acc
    else acc
  let p2p4 := net.sdpx9bs.foldl (init := p2p3) fun acc sp =>
    if preTbl.resolve sp.ceb == .const .zero && preTbl.resolve sp.rst == .const .zero then
      addHoldWiresNet net preTbl postTbl sp.dout acc
    else acc

  -- 3. All DSP regA/regB bit-by-bit transitions (when rst == .zero)
  let (allByVars, preToPost, dffNextConst) :=
    foldRange net.dsps.size (abv1, p2p4, dc1) fun st3 didx =>
      let dd := net.dsps.getD didx default
      if preTbl.resolve dd.rst == .const .zero then
        let rce := preTbl.resolve dd.ce
        let stA := foldRange dd.a.size st3 fun (abv, p2p, dc) k =>
          let qid := dspAVar didx k
          registerSeqTransition abv p2p dc none (some (POST_OFF + qid))
            [.wire qid, preTbl.resolve (dd.a.getD k 0), rce]
            fun xs => dspBitNextFn (xs.getD 0 .x) (xs.getD 1 .x) (xs.getD 2 .x)
        foldRange dd.b.size stA fun (abv, p2p, dc) k =>
          let qid := dspBVar didx k
          registerSeqTransition abv p2p dc none (some (POST_OFF + qid))
            [.wire qid, preTbl.resolve (dd.b.getD k 0), rce]
            fun xs => dspBitNextFn (xs.getD 0 .x) (xs.getD 1 .x) (xs.getD 2 .x)
      else st3

  -- 4. Index RAM16 read ports & MULT12 / MULT27 / MULTALU outputs in pre and post spaces
  let initTbl : StepTables := {
    preTbl, postTbl, allByVars, preToPost, dffNextConst,
    ram16RdPre := #[], ram16RdPost := #[],
    mult12PreOk := false, mult12PreA := #[], mult12PreDout := #[],
    mult12PostOk := false, mult12PostA := #[], mult12PostDout := #[],
    mult27Pre := Std.HashMap.emptyWithCapacity 8,
    mult27Post := Std.HashMap.emptyWithCapacity 8,
    multAluPre := Std.HashMap.emptyWithCapacity 8,
    multAluPost := Std.HashMap.emptyWithCapacity 8
  }
  net.combCells.foldl (stepTablesCombStep net preTbl postTbl) initTbl

abbrev buildStepTablesFrom (preTbl postTbl : SpaceTable) : StepTables :=
  buildStepTablesFromNet serviceNetlist preTbl postTbl

def buildStepTablesNet (net : Netlist) (prevN6 currRst : Bool) : StepTables :=
  buildStepTablesFromNet net
    (buildSpaceTableNet net 1 currRst (!currRst || prevN6))
    (buildSpaceTableNet net 1 currRst (!currRst))

abbrev buildStepTables (prevN6 currRst : Bool) : StepTables :=
  buildStepTablesNet serviceNetlist prevN6 currRst

/-! ## 6. Symbolic Bit Simplifier (`simplifyExprSet`, `mkSymBitOp`) & Symbolic DAG Evaluator -/

def addWireWithPost (st : StepTables) (allowPost : Bool) (w : Nat)
    (outWires : List BitExpr) (seenWires : Std.HashSet Nat) : List BitExpr × Std.HashSet Nat :=
  let (ow1, sw1) :=
    if !seenWires.contains w then (.wire w :: outWires, seenWires.insert w)
    else (outWires, seenWires)
  if allowPost && w < POST_OFF then
    (st.preToPost.getD w #[]).foldl (init := (ow1, sw1)) fun (ow, sw) pw =>
      if !sw.contains pw then (.wire pw :: ow, sw.insert pw) else (ow, sw)
  else (ow1, sw1)

def simplifyExprSetAux (st : StepTables) (allowPost : Bool)
    (cmap : Std.HashMap VarsKey (Array (Nat × Array Bit4)))
    (outWires outExprs : List BitExpr)
    (seenWires : Std.HashSet Nat) (seenTTs : Std.HashSet (VarsKey × Array Bit4)) :
    List BitExpr → SymBit
  | [] =>
    let kept := outWires.reverse ++ (outExprs.reverse.take 4)
    if kept.isEmpty then SymBit.ofX else ⟨none, kept⟩
  | e :: rest =>
    match e with
    | .const b =>
      if b != .x then SymBit.ofConst b
      else simplifyExprSetAux st allowPost cmap outWires outExprs seenWires seenTTs rest
    | .wire w =>
      let (ow', sw') := addWireWithPost st allowPost w outWires seenWires
      simplifyExprSetAux st allowPost cmap ow' outExprs sw' seenTTs rest
    | _ =>
      match bitExprVars e with
      | none => simplifyExprSetAux st allowPost cmap outWires outExprs seenWires seenTTs rest
      | some vs =>
        match VarsKey.ofSortedList vs with
        | none => simplifyExprSetAux st allowPost cmap outWires outExprs seenWires seenTTs rest
        | some vk =>
          let fullTT := bitExprTT vk e
          let (rvk, rtt) := reduceVarsTT vk fullTT
          if rvk.len == 0 then
            let c := rtt.getD 0 .x
            if c != .x then SymBit.ofConst c
            else simplifyExprSetAux st allowPost cmap outWires outExprs seenWires seenTTs rest
          else if rvk.len == 1 && rtt == ttId4 then
            let (ow', sw') := addWireWithPost st allowPost rvk.v0 outWires seenWires
            simplifyExprSetAux st allowPost cmap ow' outExprs sw' seenTTs rest
          else
            let (ow', sw') :=
              (cmap.getD rvk #[]).foldl (init := (outWires, seenWires)) fun (ow, sw) (outW, cellTT) =>
                if ttLeBool cellTT rtt && !sw.contains outW then
                  (.wire outW :: ow, sw.insert outW)
                else (ow, sw)
            let (oe', stt') :=
              if rvk.len <= 3 then
                let key := (rvk, rtt)
                if !seenTTs.contains key then (e :: outExprs, seenTTs.insert key)
                else (outExprs, seenTTs)
              else (outExprs, seenTTs)
            simplifyExprSetAux st allowPost cmap ow' oe' sw' stt' rest

def simplifyExprSet (st : StepTables) (allowPost : Bool) (cands : List BitExpr) : SymBit :=
  let cmap := if allowPost then st.allByVars else st.preTbl.byVars
  simplifyExprSetAux st allowPost cmap [] [] {} {} cands

inductive BitOpKind where
  | not | unf | and | or | xor | mux | muxS
  deriving DecidableEq

def mkSymBitOp (st : StepTables) (allowPost : Bool) (op : BitOpKind)
    (a b c : SymBit) : SymBit :=
  match op with
  | .not =>
    match a.constVal with
    | some v => SymBit.ofConst v.not
    | none   => simplifyExprSet st allowPost (a.exprs.map BitExpr.not)
  | .unf =>
    match a.constVal with
    | some v => SymBit.ofConst (FourVec.b4Unfloat v)
    | none   => simplifyExprSet st allowPost (a.exprs.map BitExpr.unf)
  | .and | .or | .xor =>
    match a.constVal, b.constVal with
    | some va, some vb =>
      SymBit.ofConst (match op with | .and => Bit4.and va vb | .or => Bit4.or va vb | _ => Bit4.xor va vb)
    | _, _ =>
      if op == .and && (a.constVal == some .zero || b.constVal == some .zero) then SymBit.ofConst .zero
      else if op == .or && (a.constVal == some .one || b.constVal == some .one) then SymBit.ofConst .one
      else
        let l0 : List BitExpr := match a.constVal with | some v => [BitExpr.const v] | none => a.exprs
        let l1 : List BitExpr := match b.constVal with | some v => [BitExpr.const v] | none => b.exprs
        let cands : List BitExpr := l0.flatMap fun e0 => l1.filterMap fun e1 =>
          match bitExprVars e0, bitExprVars e1 with
          | some v0, some v1 =>
            match mergeSortedLe4 v0 v1 with
            | some _ => some (match op with | .and => BitExpr.and e0 e1 | .or => BitExpr.or e0 e1 | _ => BitExpr.xor e0 e1)
            | none => none
          | _, _ => none
        simplifyExprSet st allowPost cands
  | .mux | .muxS =>
    if a.constVal == some .zero then
      simplifyExprSet st allowPost (match c.constVal with | some v => [BitExpr.const v] | none => c.exprs)
    else if a.constVal == some .one then
      simplifyExprSet st allowPost (match b.constVal with | some v => [BitExpr.const v] | none => b.exprs)
    else if b == c then
      if op == .mux then
        match b.constVal with
        | some v => SymBit.ofConst (FourVec.b4Unfloat v)
        | none   => simplifyExprSet st allowPost (b.exprs.map BitExpr.unf)
      else b
    else
      let lt : List BitExpr := match a.constVal with | some v => [BitExpr.const v] | none => a.exprs
      let la : List BitExpr := match b.constVal with | some v => [BitExpr.const v] | none => b.exprs
      let lb : List BitExpr := match c.constVal with | some v => [BitExpr.const v] | none => c.exprs
      let cands : List BitExpr := lt.flatMap fun et => la.flatMap fun ea => lb.filterMap fun eb =>
        match bitExprVars et, bitExprVars ea, bitExprVars eb with
        | some vt, some va, some vb =>
          match mergeSortedLe4 vt va with
          | some vta =>
            match mergeSortedLe4 vta vb with
            | some _ => some (if op == .mux then BitExpr.mux et ea eb else BitExpr.muxS et ea eb)
            | none => none
          | none => none
        | _, _, _ => none
      simplifyExprSet st allowPost cands

/-- Symbolic address expression for BRAM (`pROM`/`SDPB` aligned, or `SDPX9B` ×9). -/
inductive SymAddr where
  | sh (abits : Array SymBit) (off : Nat)
  | m9 (abits : Array SymBit) (off : Nat)
  deriving DecidableEq, Inhabited

/-- Symbolic memory source tag. -/
inductive SymMemSrc where
  | promRom (pidx : Nat)
  | sdpbMem (sidx : Nat)
  | sdpx9bMem
  deriving DecidableEq, Inhabited

/-- Abstract symbolic `FourVec` value propagated through the 2-pass SVEX DAG evaluation. -/
inductive SymVal where
  | x
  | q          (v : FourVec)
  | bits       (lo : Array SymBit) (hi : Bit4)
  | signxBits  (lo : Array SymBit) (signSb : SymBit)
  | promRom    (pidx : Nat)
  | ram16      (ridx pl : Nat) (isPost : Bool)
  | sdpbMem    (sidx : Nat) (isPost : Bool)
  | sdpx9bMem  (isPost : Bool)
  | addr       (a : SymAddr)
  | memRd      (src : SymMemSrc) (addr : SymAddr)
  | memRdVec   (rds : Array (SymMemSrc × SymAddr))
  | promRdOk   (pidx : Nat)
  | sdpbRdOk   (sidx : Nat)
  | sdpx9bRdOk
  | ram16Wr    (ridx pl : Nat) (wad : Array SymBit) (di : SymBit)
  | sdpbWr     (sidx : Nat) (writes : Array (SymAddr × SymBit))
  | sdpx9bWr   (writes : Array (SymAddr × SymBit))
  | multAluRaw45  (didx : Nat) (isPost : Bool)
  | multAluSignBit (didx : Nat) (isPost : Bool)
  | multAluSignX  (didx : Nat) (isPost : Bool)
  | multAluExt3   (didx : Nat) (isPost : Bool)
  | multAluOut    (didx : Nat) (isPost : Bool) (hi : Bit4)
  | multAluXdet   (didx : Nat) (isPost : Bool)
  deriving DecidableEq, Inhabited

def symGetBit (st : StepTables) (sv : SymVal) (k : Nat) : SymBit :=
  match sv with
  | .q v => SymBit.ofConst (v.bit k)
  | .bits lo hi => if h : k < lo.size then lo[k] else SymBit.ofConst hi
  | .signxBits lo signSb => if h : k < lo.size then lo[k] else signSb
  | .multAluOut didx isPost hi =>
    if k < 48 then
      let douts := if isPost then st.multAluPost.getD didx #[] else st.multAluPre.getD didx #[]
      let off := if isPost then POST_OFF else 0
      SymBit.ofRes (douts.getD k (.const .x)) off
    else SymBit.ofConst hi
  | _ => SymBit.ofX

def intSignLen : Int → Nat
  | .ofNat 0   => 0
  | .ofNat n   => n.log2 + 1
  | .negSucc 0 => 0
  | .negSucc n => n.log2 + 1

def fourVecBitLen (v : FourVec) : Nat :=
  max (intSignLen v.upper) (intSignLen v.lower)

def fourVecSignBit (v : FourVec) : Bit4 :=
  match decide (v.upper < 0), decide (v.lower < 0) with
  | false, false => .zero
  | true,  true  => .one
  | true,  false => .x
  | false, true  => .z

def bitExprNoZ : BitExpr → Bool
  | .const b => b != .z
  | .wire _  => true
  | .not a | .unf a => bitExprNoZ a
  | .and a b | .or a b | .xor a b => bitExprNoZ a && bitExprNoZ b
  | .mux c t e | .muxS c t e => bitExprNoZ c && bitExprNoZ t && bitExprNoZ e

def symBitNoZ (sb : SymBit) : Bool :=
  (match sb.constVal with | some .z => false | _ => true) &&
  sb.exprs.all bitExprNoZ

def symLen : SymVal → Nat
  | .q v => max 1 (fourVecBitLen v)
  | .bits lo _ | .signxBits lo _ => lo.size
  | .multAluOut _ _ _ => 48
  | _ => 1

def symHi : SymVal → Bit4
  | .q v => fourVecSignBit v
  | .bits _ hi => hi
  | .signxBits _ s => s.constVal.getD .x
  | .multAluOut _ _ hi => hi
  | _ => .x

def symIsBitlike : SymVal → Bool
  | .q _ | .bits _ _ | .signxBits _ _ | .multAluOut _ _ _ => true
  | _ => false

def is2VecSymQ : SymVal → Option Int
  | .q v => if v.is2Vec then some v.upper else none
  | _    => none

def isConstSymQ (sv : SymVal) (u l : Int) : Bool :=
  match sv with
  | .q v => v.upper == u && v.lower == l
  | _    => false

def highBitsZeroFrom (arr : Array SymBit) (start : Nat) : Bool :=
  (List.range (arr.size - start)).all fun j =>
    (arr.getD (start + j) SymBit.ofX).constVal == some .zero

def checkDspSextForNet (net : Netlist) (sv : SymVal) (didx : Nat) (isB isPost : Bool) : Bool :=
  if didx < net.dsps.size then
    let dd := net.dsps.getD didx default
    let w := if isB then dd.wb else dd.wa
    let targetW := dd.wa + dd.wb
    let off := if isPost then POST_OFF else 0
    let vfn (k : Nat) := (if isB then dspBVar didx k else dspAVar didx k) + off
    let signW := vfn (w - 1)
    match sv with
    | .signxBits bits signSb =>
      w > 0 && bits.size >= w &&
      (List.range w).all (fun k => (bits.getD k SymBit.ofX).hasWire (vfn k)) &&
      (List.range (bits.size - w)).all (fun j => (bits.getD (w + j) SymBit.ofX).hasWire signW) &&
      signSb.hasWire signW
    | .bits bits .zero =>
      w > 0 && bits.size >= targetW &&
      (List.range w).all (fun k => (bits.getD k SymBit.ofX).hasWire (vfn k)) &&
      (List.range (bits.size - w)).all (fun j => (bits.getD (w + j) SymBit.ofX).hasWire signW)
    | _ => false
  else false

abbrev checkDspSextFor (sv : SymVal) (didx : Nat) (isB isPost : Bool) : Bool :=
  checkDspSextForNet serviceNetlist sv didx isB isPost

def checkDspSextNet (net : Netlist) (sv : SymVal) (isB : Bool) : Option (Nat × Bool) :=
  [0, 1, 2].findSome? fun didx =>
    if checkDspSextForNet net sv didx isB false then some (didx, false)
    else if checkDspSextForNet net sv didx isB true then some (didx, true)
    else none

abbrev checkDspSext (sv : SymVal) (isB : Bool) : Option (Nat × Bool) :=
  checkDspSextNet serviceNetlist sv isB

/-- Precompute exact needed bit width per DAG node so `CONCAT 1` chains evaluate in O(1) bits! -/
def computeNeededWidths (m : SvexMachine) : Array Nat := Id.run do
  let infW : Nat := 100000
  let n := m.nodes.size
  let mut nw := Array.replicate n 0
  for (_, nid) in m.seq do
    if nid < n then nw := nw.set! nid infW
  for (_, nid) in m.pre do
    if nid < n then nw := nw.set! nid (max nw[nid]! 1)
  for (_, nid) in m.post do
    if nid < n then nw := nw.set! nid (max nw[nid]! 1)
  let mut idx := n
  while idx > 0 do
    idx := idx - 1
    let w := nw[idx]!
    if w == 0 then continue
    match m.nodes[idx]! with
    | .call op args =>
      match op with
      | .concat =>
        if args.size == 3 then
          let a0 := args[0]!; let a1 := args[1]!; let a2 := args[2]!
          match m.nodes[a0]? with
          | some (.quote wv) =>
            if wv.is2Vec && wv.upper >= 0 then
              let cw := wv.upper.toNat
              nw := nw.set! a0 infW
              nw := nw.set! a1 (max nw[a1]! (min w cw))
              if w > cw then nw := nw.set! a2 (max nw[a2]! (w - cw))
            else
              for a in args do nw := nw.set! a infW
          | _ => for a in args do nw := nw.set! a infW
        else for a in args do nw := nw.set! a infW
      | .rsh =>
        if args.size == 2 then
          let a0 := args[0]!; let a1 := args[1]!
          match m.nodes[a0]? with
          | some (.quote sv) =>
            if sv.is2Vec && sv.upper >= 0 then
              nw := nw.set! a0 infW
              nw := nw.set! a1 (max nw[a1]! (min infW (w + sv.upper.toNat)))
            else for a in args do nw := nw.set! a infW
          | _ => for a in args do nw := nw.set! a infW
        else for a in args do nw := nw.set! a infW
      | .partsel =>
        if args.size == 3 then
          let a0 := args[0]!; let a1 := args[1]!; let a2 := args[2]!
          match m.nodes[a0]?, m.nodes[a1]? with
          | some (.quote lv), some (.quote pw) =>
            if lv.is2Vec && lv.upper >= 0 && pw.is2Vec && pw.upper >= 0 then
              nw := nw.set! a0 infW
              nw := nw.set! a1 infW
              nw := nw.set! a2 (max nw[a2]! (min infW (lv.upper.toNat + min w pw.upper.toNat)))
            else for a in args do nw := nw.set! a infW
          | _, _ => for a in args do nw := nw.set! a infW
        else for a in args do nw := nw.set! a infW
      | .bitnot | .bitand | .bitor | .bitxor | .unfloat =>
        for a in args do nw := nw.set! a (max nw[a]! w)
      | .qmark | .qstar =>
        if args.size == 3 then
          nw := nw.set! args[0]! infW
          nw := nw.set! args[1]! (max nw[args[1]!]! w)
          nw := nw.set! args[2]! (max nw[args[2]!]! w)
        else for a in args do nw := nw.set! a infW
      | _ =>
        for a in args do nw := nw.set! a infW
    | _ => pure ()
  return nw

def symBitwiseOp (st : StepTables) (allowPost : Bool) (op : SvexOp)
    (a0 a1 a2 : SymVal) (capW : Nat) : SymVal :=
  match op with
  | .qmark | .qstar =>
    match a0 with
    | .bits tbits .zero =>
      if tbits.size == 1 then
        let tb := tbits.getD 0 SymBit.ofX
        let rawW := max (symLen a1) (symLen a2)
        let w2 := min capW rawW
        let bok := if op == .qmark then BitOpKind.mux else BitOpKind.muxS
        let lo := Array.ofFn (n := w2) fun k =>
          mkSymBitOp st allowPost bok tb (symGetBit st a1 k.val) (symGetBit st a2 k.val)
        let ha := symHi a1; let hb := symHi a2
        let hi :=
          if w2 < rawW then .x
          else if op == .qmark then FourVec.b4Mux .x ha hb else FourVec.b4MuxStar .x ha hb
        .bits lo hi
      else .x
    | _ => .x
  | .bitnot =>
    let rawW := symLen a0
    let w := min capW rawW
    let lo := Array.ofFn (n := w) fun k =>
      mkSymBitOp st allowPost .not (symGetBit st a0 k.val) SymBit.ofX SymBit.ofX
    let hi := if w < rawW then .x else (symHi a0).not
    .bits lo hi
  | .unfloat =>
    let rawW := symLen a0
    let w := min capW rawW
    let lo := Array.ofFn (n := w) fun k =>
      mkSymBitOp st allowPost .unf (symGetBit st a0 k.val) SymBit.ofX SymBit.ofX
    let hi := if w < rawW then .x else FourVec.b4Unfloat (symHi a0)
    .bits lo hi
  | .bitand | .bitor | .bitxor =>
    let rawW := max (symLen a0) (symLen a1)
    let w := min capW rawW
    let bok := match op with | .bitand => BitOpKind.and | .bitor => BitOpKind.or | _ => BitOpKind.xor
    let lo := Array.ofFn (n := w) fun k =>
      mkSymBitOp st allowPost bok (symGetBit st a0 k.val) (symGetBit st a1 k.val) SymBit.ofX
    let hi :=
      if w < rawW then .x
      else match op with
        | .bitand => Bit4.and (symHi a0) (symHi a1)
        | .bitor  => Bit4.or  (symHi a0) (symHi a1)
        | _       => Bit4.xor (symHi a0) (symHi a1)
    .bits lo hi
  | _ => .x

/-- Symbolic SVEX `concat` helper (`w = wv.toNat`). -/
def evalSymConcat (st : StepTables) (w : Nat) (a1 a2 : SymVal) : SymVal :=
  if w == 0 then a2
  else match a1, a2 with
  | .multAluSignX d1 p1, .multAluSignBit d2 p2 =>
    if w == 2 && d1 == d2 && p1 == p2 then .multAluExt3 d1 p1 else .x
  | .multAluXdet d1 p1, .q zv =>
    if zv == FourVec.zero && w >= 48 then .multAluXdet d1 p1 else .x
  | .multAluRaw45 d1 p1, .multAluExt3 d2 p2 =>
    if w == 45 && d1 == d2 && p1 == p2 then .multAluOut d1 p1 .zero else .x
  | .multAluOut d1 p1 hi, .q zv =>
    if zv == FourVec.zero && (w == 48 || (w > 48 && hi == .zero)) then
      .multAluOut d1 p1 .zero
    else if zv == FourVec.zero && w > 48 && hi == .x then
      .multAluOut d1 p1 .x
    else
      let lo := Array.ofFn (n := w) fun k => symGetBit st a1 k.val
      if zv == FourVec.zero then .bits lo .zero
      else if zv == FourVec.allTrue then .bits lo .one
      else if zv == FourVec.x then .bits lo .x
      else .x
  | .memRd src addr, .q zv =>
    if w == 1 && zv == FourVec.zero then .memRdVec #[(src, addr)] else .x
  | .memRd src1 addr1, .memRd src2 addr2 =>
    if w == 1 then .memRdVec #[(src1, addr1), (src2, addr2)] else .x
  | .memRd src addr, .memRdVec rds =>
    if w == 1 then .memRdVec (#[(src, addr)] ++ rds) else .x
  | .memRdVec rds, .q zv =>
    if rds.size == w && zv == FourVec.zero then .memRdVec rds else .x
  | .ram16 ridx pl isPost, .q zv =>
    if w == 16 && (zv == FourVec.zero || zv == FourVec.x) then .ram16 ridx pl isPost else .x
  | .ram16Wr ridx pl wad di, .q zv =>
    if w == 16 && zv == FourVec.zero then .ram16Wr ridx pl wad di else .x
  | .promRom pidx, .q zv =>
    if w == 16384 && (zv == FourVec.zero || zv == FourVec.x) then .promRom pidx else .x
  | .sdpbMem sidx isPost, .q zv =>
    if w == 16384 && (zv == FourVec.zero || zv == FourVec.x) then .sdpbMem sidx isPost else .x
  | .sdpbWr sidx wrs, .q zv =>
    if w == 16384 && zv == FourVec.zero then .sdpbWr sidx wrs else .x
  | .sdpx9bMem isPost, .q zv =>
    if w == 18432 && (zv == FourVec.zero || zv == FourVec.x) then .sdpx9bMem isPost else .x
  | .sdpx9bWr wrs, .q zv =>
    if w == 18432 && zv == FourVec.zero then .sdpx9bWr wrs else .x
  | .addr ad, .q zv =>
    let minW := match ad with | .sh _ _ => 14 | .m9 _ _ => 15
    if zv == FourVec.zero && w >= minW then .addr ad else .x
  | _, _ =>
    if symIsBitlike a1 && symIsBitlike a2 then
      let loA := Array.ofFn (n := w) fun k => symGetBit st a1 k.val
      match a2 with
      | .q zv =>
        if zv == FourVec.zero then .bits loA .zero
        else if zv == FourVec.allTrue then .bits loA .one
        else if zv == FourVec.x then .bits loA .x
        else .x
      | .bits loB hiB => .bits (loA ++ loB) hiB
      | .signxBits loB sB => .signxBits (loA ++ loB) sB
      | .multAluOut _ _ hiB =>
        let loB := Array.ofFn (n := 48) fun k => symGetBit st a2 k.val
        .bits (loA ++ loB) hiB
      | _ => .x
    else .x

/-- Symbolic SVEX `times` helper. -/
def evalSymTimes (net : Netlist) (st : StepTables) (allowPost : Bool) (a0 a1 : SymVal) : SymVal :=
  match checkDspSextNet net a0 false, checkDspSextNet net a1 true with
  | some (da, pa), some (db, pb) =>
    if da == db && pa == pb then
      let off := if pa then POST_OFF else 0
      let m27 := if pa then st.mult27Post else st.mult27Pre
      let malu := if pa then st.multAluPost else st.multAluPre
      match m27.get? da with
      | some douts => .bits (douts.map fun w => SymBit.ofRes w off) .x
      | none =>
        if malu.contains da then .multAluRaw45 da pa else .x
    else .x
  | _, _ =>
    match a0, is2VecSymQ a1 with
    | .bits lo .zero, some 172 =>
      if lo.size == 12 then
        if st.mult12PreOk &&
           (List.range 12).all (fun k => (lo.getD k SymBit.ofX).matchesRes (st.mult12PreA.getD k (.const .x)) 0) then
          .bits (st.mult12PreDout.map fun w => SymBit.ofRes w 0) .x
        else if allowPost && st.mult12PostOk &&
           (List.range 12).all (fun k => (lo.getD k SymBit.ofX).matchesRes (st.mult12PostA.getD k (.const .x)) POST_OFF) then
          .bits (st.mult12PostDout.map fun w => SymBit.ofRes w POST_OFF) .x
        else .x
      else .x
    | .bits lo .zero, some 9 => .addr (.m9 lo 0)
    | _, _ => .x

/-- Symbolic SVEX `unfloat` helper used by `(bitor 0 x)` / `(bitor x 0)`. -/
def evalSymUnfloat (st : StepTables) (allowPost : Bool) (capW : Nat) (sv : SymVal) : SymVal :=
  match sv with
  | .q v => .q (FourVec.unfloat v)
  | .bits lo hi =>
    if hi != .z && lo.all symBitNoZ then sv
    else symBitwiseOp st allowPost .unfloat sv .x .x capW
  | .signxBits lo s =>
    if symBitNoZ s && lo.all symBitNoZ then sv else .x
  | .multAluOut d p hi => .multAluOut d p (FourVec.b4Unfloat hi)
  | .ram16Wr _ _ _ di => if symBitNoZ di then sv else .x
  | .sdpbWr _ wrs => if wrs.all (fun (_, vb) => symBitNoZ vb) then sv else .x
  | .sdpx9bWr wrs => if wrs.all (fun (_, vb) => symBitNoZ vb) then sv else .x
  | .multAluXdet _ _ => .x
  | _ => sv

/-- Symbolic post-edge upgrade on a known-2-state `qmark` / `qstar` branch. -/
def evalSymChosenPost (net : Netlist) (st : StepTables) (allowPost : Bool)
    (tv : Int) (chosen : SymVal) : SymVal :=
  if allowPost then
    match chosen with
    | .bits lo hi =>
      .bits (lo.map fun b =>
        simplifyExprSet st true (match b.constVal with | some v => [.const v] | none => b.exprs)) hi
    | .ram16 ridx pl false =>
      if tv == 0 && ridx < net.ram16s.size &&
         st.preTbl.resolve (net.ram16s.getD ridx default).wre == .const .zero then
        .ram16 ridx pl true
      else chosen
    | .sdpbMem sidx false =>
      if tv == 0 && sidx < net.sdpbs.size &&
         st.preTbl.resolve (net.sdpbs.getD sidx default).cea == .const .zero then
        .sdpbMem sidx true
      else chosen
    | .sdpx9bMem false =>
      if tv == 0 && 0 < net.sdpx9bs.size &&
         st.preTbl.resolve (net.sdpx9bs.getD 0 default).cea == .const .zero then
        .sdpx9bMem true
      else chosen
    | _ => chosen
  else chosen

/-- Evaluate one symbolic SVEX call node (parameterized over `net : Netlist`). -/
def evalSymCallNet (net : Netlist) (st : StepTables) (allowPost : Bool) (op : SvexOp)
    (a0 a1 a2 a3 : SymVal) (capW : Nat) : SymVal :=
  -- 1. Constant 2-state folding (exact `evalSvexOp`)
  let allConst2 := match op with
    | .unfloat | .bitnot | .uor | .xdet => (is2VecSymQ a0).isSome
    | .bitand | .bitor | .bitxor | .eq4 | .signx | .rsh | .plus | .times | .bitsel =>
      (is2VecSymQ a0).isSome && (is2VecSymQ a1).isSome
    | .concat | .qmark | .qstar | .partsel =>
      (is2VecSymQ a0).isSome && (is2VecSymQ a1).isSome && (is2VecSymQ a2).isSome
    | .partinst =>
      (is2VecSymQ a0).isSome && (is2VecSymQ a1).isSome && (is2VecSymQ a2).isSome && (is2VecSymQ a3).isSome
  if allConst2 then
    match a0, a1, a2, a3 with
    | .q v0, .q v1, .q v2, .q v3 => .q (evalSvexOp op v0 v1 v2 v3)
    | .q v0, .q v1, .q v2, _     => .q (evalSvexOp op v0 v1 v2 FourVec.x)
    | .q v0, .q v1, _, _         => .q (evalSvexOp op v0 v1 FourVec.x FourVec.x)
    | .q v0, _, _, _             => .q (evalSvexOp op v0 FourVec.x FourVec.x FourVec.x)
    | _, _, _, _                 => .x
  else match op with
  | .signx =>
    match is2VecSymQ a0 with
    | some wv =>
      if wv > 0 then
        let w := wv.toNat
        match a1 with
        | .bits _ _ =>
          let sb := symGetBit st a1 (w - 1)
          let lo := Array.ofFn (n := w) fun k => symGetBit st a1 k.val
          match sb.constVal with
          | some c => .bits lo c
          | none   => .signxBits lo sb
        | .multAluSignBit didx isPost =>
          if w == 1 then .multAluSignX didx isPost else .x
        | _ => .x
      else .x
    | none => .x

  | .concat =>
    match is2VecSymQ a0 with
    | some wv => if wv >= 0 then evalSymConcat st wv.toNat a1 a2 else .x
    | none => .x

  | .rsh =>
    match is2VecSymQ a0 with
    | some shv =>
      if shv >= 0 then
        let sh := shv.toNat
        match a1 with
        | .bits lo hi => .bits (lo.extract sh lo.size) hi
        | .q v => .q (FourVec.rsh (FourVec.ofNat sh) v)
        | .multAluOut _ _ hi =>
          let n := if 48 > sh then 48 - sh else 0
          .bits (Array.ofFn (n := n) fun k => symGetBit st a1 (sh + k.val)) hi
        | _ => .x
      else .x
    | none => .x

  | .plus =>
    match a0, is2VecSymQ a1 with
    | .bits lo .zero, some off =>
      if off >= 0 then .addr (.sh lo off.toNat) else .x
    | .addr (.sh lo o0), some off =>
      if off >= 0 then .addr (.sh lo (o0 + off.toNat)) else .x
    | .addr (.m9 lo o0), some off =>
      if off >= 0 then .addr (.m9 lo (o0 + off.toNat)) else .x
    | _, _ => .x

  | .partsel =>
    match is2VecSymQ a1 with
    | some wv =>
      if wv >= 0 then
        let w := wv.toNat
        match is2VecSymQ a0 with
        | some lv =>
          if lv >= 0 then
            let l := lv.toNat
            match a2 with
            | .multAluXdet didx isPost =>
              if l == 0 && w == 48 then .multAluOut didx isPost .zero else .x
            | .multAluRaw45 didx isPost =>
              if l == 44 && w == 1 then .multAluSignBit didx isPost else .x
            | .bits _ _ | .multAluOut _ _ _ =>
              .bits (Array.ofFn (n := w) fun k => symGetBit st a2 (l + k.val)) .zero
            | .q v => .q (FourVec.partsel (FourVec.ofNat l) (FourVec.ofNat w) v)
            | _ => .x
          else .x
        | none =>
          if w == 1 then
            match a2, a0 with
            | .ram16 ridx pl isPost, .bits lo .zero =>
              if highBitsZeroFrom lo 4 then
                let off := if isPost then POST_OFF else 0
                let rmap := if isPost then st.ram16RdPost else st.ram16RdPre
                let found := rmap.find? fun (ri, pi, radT, _) =>
                  ri == ridx && pi == pl &&
                  (List.range 4).all fun k => (symGetBit st a0 k).matchesRes (radT.getD k (.const .x)) off
                match found with
                | some (_, _, _, ow) => .bits #[SymBit.ofRes ow off] .x
                | none => .x
              else .x
            | .promRom pidx, .bits lo .zero => .memRd (.promRom pidx) (.sh lo 0)
            | .promRom pidx, .addr ad => .memRd (.promRom pidx) ad
            | .sdpbMem sidx false, .bits lo .zero => .memRd (.sdpbMem sidx) (.sh lo 0)
            | .sdpbMem sidx false, .addr ad => .memRd (.sdpbMem sidx) ad
            | .sdpx9bMem false, .bits lo .zero => .memRd .sdpx9bMem (.sh lo 0)
            | .sdpx9bMem false, .addr ad => .memRd .sdpx9bMem ad
            | _, _ => .x
          else .x
      else .x
    | none => .x

  | .partinst =>
    match is2VecSymQ a1 with
    | some 1 =>
      let vb := symGetBit st a3 0
      match a2, a0 with
      | .ram16 ridx pl false, .bits lo .zero => .ram16Wr ridx pl lo vb
      | .sdpbMem sidx false, .bits lo .zero => .sdpbWr sidx #[(.sh lo 0, vb)]
      | .sdpbMem sidx false, .addr ad => .sdpbWr sidx #[(ad, vb)]
      | .sdpbWr sidx wrs, .bits lo .zero => .sdpbWr sidx (wrs.push (.sh lo 0, vb))
      | .sdpbWr sidx wrs, .addr ad => .sdpbWr sidx (wrs.push (ad, vb))
      | .sdpx9bMem false, .addr ad => .sdpx9bWr #[(ad, vb)]
      | .sdpx9bWr wrs, .addr ad => .sdpx9bWr (wrs.push (ad, vb))
      | _, _ => .x
    | _ => .x

  | .times => evalSymTimes net st allowPost a0 a1

  | .xdet =>
    match a0 with
    | .multAluOut didx isPost hi =>
      if hi == .zero then .multAluXdet didx isPost
      else if hi == .one then .multAluOut didx isPost .x
      else .x
    | .multAluXdet didx isPost => .multAluXdet didx isPost
    | _ => .x

  | .bitand =>
    if isConstSymQ a0 0 0 || isConstSymQ a1 0 0 then .q FourVec.zero
    else if symIsBitlike a0 && symIsBitlike a1 then symBitwiseOp st allowPost .bitand a0 a1 a2 capW
    else .x

  | .bitor =>
    if isConstSymQ a0 0 0 then evalSymUnfloat st allowPost capW a1
    else if isConstSymQ a1 0 0 then evalSymUnfloat st allowPost capW a0
    else if symIsBitlike a0 && symIsBitlike a1 then symBitwiseOp st allowPost .bitor a0 a1 a2 capW
    else .x

  | .eq4 =>
    match a0, is2VecSymQ a1 with
    | .bits lo .zero, some 1 =>
      if lo.size == 1 then
        let b0 := mkSymBitOp st allowPost .unf (lo.getD 0 SymBit.ofX) SymBit.ofX SymBit.ofX
        .bits #[b0] (b0.constVal.getD .x)
      else .x
    | _, _ => .x

  | .qmark | .qstar =>
    match is2VecSymQ a0 with
    | some tv => evalSymChosenPost net st allowPost tv (if tv != 0 then a1 else a2)
    | none =>
      if op == .qstar && a1 == a2 then a1
      else if op == .qmark && a1 == a2 then
        match a1 with
        | .q v => .q (FourVec.unfloat v)
        | _ => if symIsBitlike a1 then symBitwiseOp st allowPost .unfloat a1 .x .x capW else .x
      else if op == .qstar then
        match a0 with
        | .bits tbits .zero =>
          if tbits.size == 1 then
            let cond := tbits.getD 0 SymBit.ofX
            match a1, a2 with
            | .ram16Wr ridx pl wad diB, .ram16 r2 p2 false =>
              if ridx == r2 && pl == p2 && ridx < net.ram16s.size &&
                 highBitsZeroFrom wad 4 then
                let r := net.ram16s.getD ridx default
                if cond.matchesRes (st.preTbl.resolve r.wre) 0 &&
                   (List.range 4).all (fun k => (if h : k < wad.size then wad[k] else SymBit.ofConst .zero).matchesRes (st.preTbl.resolve (r.wad.getD k 0)) 0) &&
                   diB.matchesRes (st.preTbl.resolve (r.di.getD pl 0)) 0 then
                  .ram16 ridx pl true
                else .x
              else .x
            | .sdpbWr sidx wrs, .sdpbMem s2 false =>
              if sidx == s2 && sidx < net.sdpbs.size then
                let s := net.sdpbs.getD sidx default
                let bw := s.bitWidth
                if bw == 1 || bw == 16 || bw == 32 then
                  let sh := if bw == 1 then 0 else if bw == 16 then 4 else 5
                  let beCnt := if bw == 1 then 0 else if bw == 16 then 2 else 4
                  let beOk := (List.range beCnt).all fun k => st.preTbl.resolve (s.ada.getD k 0) == .const .one
                  if cond.matchesRes (st.preTbl.resolve s.cea) 0 && beOk then
                    let (okW, seenMask) := wrs.foldl (init := (true, (0 : Nat))) fun (ok, mask) (addr, vb) =>
                      if !ok then (false, mask)
                      else match addr with
                      | .sh abits off =>
                        let lo0 := (List.range sh).all fun k => (abits.getD k SymBit.ofX).constVal == some .zero
                        let hiOk := (List.range (14 - sh)).all fun j =>
                          let k := sh + j
                          (abits.getD k SymBit.ofX).matchesRes (st.preTbl.resolve (s.ada.getD k 0)) 0
                        if abits.size >= 14 && highBitsZeroFrom abits 14 && lo0 && hiOk && off < bw &&
                           vb.matchesRes (st.preTbl.resolve (s.di.getD off 0)) 0 then
                          (true, mask ||| (1 <<< off))
                        else (false, mask)
                      | _ => (false, mask)
                    if okW && seenMask == (1 <<< bw) - 1 then .sdpbMem sidx true else .x
                  else .x
                else .x
              else .x
            | .sdpx9bWr wrs, .sdpx9bMem false =>
              if 0 < net.sdpx9bs.size then
                let s := net.sdpx9bs.getD 0 default
                if cond.matchesRes (st.preTbl.resolve s.cea) 0 then
                  let (okW, seenMask) := wrs.foldl (init := (true, (0 : Nat))) fun (ok, mask) (addr, vb) =>
                    if !ok then (false, mask)
                    else match addr with
                    | .m9 abits off =>
                      let hiOk := (List.range 11).all fun k =>
                        (abits.getD k SymBit.ofX).matchesRes (st.preTbl.resolve (s.ada.getD (k + 3) 0)) 0
                      if abits.size >= 11 && highBitsZeroFrom abits 11 && hiOk && off < 9 &&
                         vb.matchesRes (st.preTbl.resolve (s.di.getD off 0)) 0 then
                        (true, mask ||| (1 <<< off))
                      else (false, mask)
                    | _ => (false, mask)
                  if okW && seenMask == (1 <<< 9) - 1 then .sdpx9bMem true else .x
                else .x
              else .x
            | .promRdOk pidx, _ =>
              if pidx < net.proms.size then
                let pr := net.proms.getD pidx default
                if st.preTbl.resolve pr.rst == .const .zero &&
                   cond.matchesRes (st.preTbl.resolve pr.ce) 0 &&
                   (List.range pr.bitWidth).all (fun k => (symGetBit st a2 k).matchesRes (st.preTbl.resolve (pr.dout.getD k 0)) 0) then
                  .bits (pr.dout.map fun w => SymBit.ofRes (st.postTbl.resolve w) POST_OFF) .x
                else .x
              else .x
            | .sdpbRdOk sidx, _ =>
              if sidx < net.sdpbs.size then
                let s := net.sdpbs.getD sidx default
                if st.preTbl.resolve s.rst == .const .zero &&
                   cond.matchesRes (st.preTbl.resolve s.ceb) 0 &&
                   (List.range s.bitWidth).all (fun k => (symGetBit st a2 k).matchesRes (st.preTbl.resolve (s.dout.getD k 0)) 0) then
                  .bits (s.dout.map fun w => SymBit.ofRes (st.postTbl.resolve w) POST_OFF) .x
                else .x
              else .x
            | .sdpx9bRdOk, _ =>
              if 0 < net.sdpx9bs.size then
                let s := net.sdpx9bs.getD 0 default
                if st.preTbl.resolve s.rst == .const .zero &&
                   cond.matchesRes (st.preTbl.resolve s.ceb) 0 &&
                   (List.range 9).all (fun k => (symGetBit st a2 k).matchesRes (st.preTbl.resolve (s.dout.getD k 0)) 0) then
                  .bits (s.dout.map fun w => SymBit.ofRes (st.postTbl.resolve w) POST_OFF) .x
                else .x
              else .x
            | _, _ =>
              if symIsBitlike a1 && symIsBitlike a2 then
                symBitwiseOp st allowPost .qstar a0 a1 a2 capW
              else .x
          else .x
        | _ => .x
      else if symIsBitlike a0 && symIsBitlike a1 && symIsBitlike a2 then
        symBitwiseOp st allowPost .qmark a0 a1 a2 capW
      else .x

  | .bitnot | .bitxor | .unfloat =>
    if symIsBitlike a0 && (op != .bitxor || symIsBitlike a1) then
      symBitwiseOp st allowPost op a0 a1 a2 capW
    else .x

  | _ => .x

abbrev evalSymCall (st : StepTables) (allowPost : Bool) (op : SvexOp)
    (a0 a1 a2 a3 : SymVal) (capW : Nat) : SymVal :=
  evalSymCallNet serviceNetlist st allowPost op a0 a1 a2 a3 capW

def evalDagSymAuxNet (net : Netlist) (st : StepTables) (nodes : Array SvexNode) (neededW : Array Nat)
    (env : Std.HashMap String SymVal) (allowPost : Bool) (i : Nat) (acc : Array SymVal) :
    Array SymVal :=
  if h : i < nodes.size then
    let v :=
      if neededW.getD i 0 == 0 then .x
      else match nodes[i] with
        | .quote q => .q q
        | .var name => env.getD name .x
        | .call op args =>
          let arg (j : Nat) : SymVal :=
            match args[j]? with | some nid => acc.getD nid .x | none => .x
          evalSymCallNet net st allowPost op (arg 0) (arg 1) (arg 2) (arg 3) (neededW.getD i 100000)
    evalDagSymAuxNet net st nodes neededW env allowPost (i + 1) (acc.push v)
  else acc
termination_by nodes.size - i

def evalDagSymNet (net : Netlist) (st : StepTables) (nodes : Array SvexNode) (neededW : Array Nat)
    (env : Std.HashMap String SymVal) (allowPost : Bool) : Array SymVal :=
  evalDagSymAuxNet net st nodes neededW env allowPost 0 (Array.mkEmpty nodes.size)

abbrev evalDagSymAux (st : StepTables) (nodes : Array SvexNode) (neededW : Array Nat)
    (env : Std.HashMap String SymVal) (allowPost : Bool) (i : Nat) (acc : Array SymVal) :
    Array SymVal :=
  evalDagSymAuxNet serviceNetlist st nodes neededW env allowPost i acc

abbrev evalDagSym (st : StepTables) (nodes : Array SvexNode) (neededW : Array Nat)
    (env : Std.HashMap String SymVal) (allowPost : Bool) : Array SymVal :=
  evalDagSymNet serviceNetlist st nodes neededW env allowPost

/-! ## 7. Full 2-Pass Symbolic Step Verification (`checkStepCase`) & Top-Level `checkSvexMachine` -/

/-- Build the initial `SymVal` environment for Pass 1 (`core_clk = 0`) containing ONLY true
    hardware state, `m.params`, static `constSeqKeys`, and the 8 clock/reset delayed vars
    (leaving all 1,611 delayed combinational wires completely unconstrained as `.x`). -/
def buildPass1EnvNet (net : Netlist) (m : SvexMachine) (st : StepTables)
    (constSeqKeys : Array (String × FourVec))
    (prevN6 currRst : Bool) : Std.HashMap String SymVal :=
  let e0 : Std.HashMap String SymVal := Std.HashMap.emptyWithCapacity 4096
  let e1 := m.params.foldl (init := e0) fun acc (k, v) => acc.insert k (.q v)
  let e2 := constSeqKeys.foldl (init := e1) fun acc (k, v) => acc.insert k (.q v)
  let e3 := foldRange net.proms.size e2 fun acc idx =>
    let pr := net.proms.getD idx default
    acc.insert (hierToSvar (pr.name ++ "/ram_MEM") 0) (.promRom idx)
  let e4 := e3
    |>.insert svexCoreClkKey (.q FourVec.zero)
    |>.insert svexRstKey (.q (FourVec.ofBool currRst))
    |>.insert svexRxKey (.bits #[SymBit.ofRes (st.preTbl.resolve 2) 0] .zero)
    |>.insert svexCoreClkDelayKey (.q FourVec.one)
    |>.insert svexN66DelayKey (.q (FourVec.ofBool prevN6))

  -- Group all 1,787 DFFs by their `svar` string (upper bits left `.x`!)
  let dffGroups : Std.HashMap String (Array (Nat × Nat)) :=
    foldRange net.dffs.size (Std.HashMap.emptyWithCapacity 128) fun acc idx =>
      match svexDffBindings[idx]? with
      | some (sv, bit) => acc.insert sv ((acc.getD sv #[]).push (bit, idx))
      | none => acc
  let e5 := dffGroups.toList.foldl (init := e4) fun acc (sv, lst) =>
    let mx := lst.foldl (fun a (b, _) => max a (b + 1)) 0
    let bits := lst.foldl (init := Array.replicate mx SymBit.ofX) fun arr (b, didx) =>
      let d := net.dffs.getD didx default
      let sb :=
        if (d.kind == .dffce || d.kind == .dffpe) && !prevN6 && !currRst then SymBit.ofX
        else SymBit.ofRes (st.preTbl.resolve d.q) 0
      arr.set! b sb
    acc.insert sv (.bits bits .x)

  let e6 := foldRange net.proms.size e5 fun acc idx =>
    let pr := net.proms.getD idx default
    acc.insert (hierToSvar (pr.name ++ "/bp_reg_sync") 1)
      (.bits (pr.dout.map fun w => SymBit.ofRes (st.preTbl.resolve w) 0) .x)
  let e7 := foldRange net.sdpbs.size e6 fun acc idx =>
    let s := net.sdpbs.getD idx default
    acc
      |>.insert (hierToSvar (s.name ++ "/bp_reg_sync") 1)
          (.bits (s.dout.map fun w => SymBit.ofRes (st.preTbl.resolve w) 0) .x)
      |>.insert (hierToSvar (s.name ++ "/ram_MEM") 1) (.sdpbMem idx false)
  let e8 := foldRange net.sdpx9bs.size e7 fun acc idx =>
    let s := net.sdpx9bs.getD idx default
    acc
      |>.insert (hierToSvar (s.name ++ "/bp_reg_sync") 1)
          (.bits (s.dout.map fun w => SymBit.ofRes (st.preTbl.resolve w) 0) .x)
      |>.insert (hierToSvar (s.name ++ "/ram_MEM") 1) (.sdpx9bMem false)
  let e9 := foldRange net.ram16s.size e8 fun acc idx =>
    let r := net.ram16s.getD idx default
    foldRange 4 acc fun acc2 pl =>
      acc2.insert (hierToSvar (r.name ++ s!"/mem{pl}") 1) (.ram16 idx pl false)
  foldRange net.dsps.size e9 fun acc idx =>
    let d := net.dsps.getD idx default
    acc
      |>.insert (hierToSvar (d.name ++ "/ina_reg_sync") 1)
          (.bits (Array.ofFn (n := d.wa) fun k => SymBit.ofWire (dspAVar idx k.val)) .x)
      |>.insert (hierToSvar (d.name ++ "/inb_reg_sync") 1)
          (.bits (Array.ofFn (n := d.wb) fun k => SymBit.ofWire (dspBVar idx k.val)) .x)
      |>.insert (hierToSvar (d.name ++ "/A_CLK") 1) (.q FourVec.one)
      |>.insert (hierToSvar (d.name ++ "/B_CLK") 1) (.q FourVec.one)

abbrev buildPass1Env (m : SvexMachine) (st : StepTables) (constSeqKeys : Array (String × FourVec))
    (prevN6 currRst : Bool) : Std.HashMap String SymVal :=
  buildPass1EnvNet serviceNetlist m st constSeqKeys prevN6 currRst

/-- Check a single `(prevN6, currRst)` transition case parameterized over `(net, st)` so
    `SvexVerifySound` never unfolds `serviceNetlist` or `buildStepTables` in the Lean kernel! -/
def checkStepCaseWith (net : Netlist) (st : StepTables) (m : SvexMachine)
    (seqMap preMap postMap : Std.HashMap String Nat)
    (constSeqKeys : Array (String × FourVec))
    (neededW : Array Nat)
    (prevN6 currRst : Bool) : Except String Unit := do
  let env1 := buildPass1EnvNet net m st constSeqKeys prevN6 currRst
  let sv1 := evalDagSymNet net st m.nodes neededW env1 false

  -- 1. Verify ALL 3,379 PRE contacts match their exact Lean `ProbeBit`!
  checkArray svexPreContacts fun (cname, pb) => do
    let some nid := preMap.get? cname | throw s!"Missing PRE contact '{cname}'"
    let got := symGetBit st (sv1.getD nid .x) 0
    let expRes ← match pb with
      | .const b => pure (ResWire.const (Bit4.ofBool b))
      | .wire w  =>
        if w < net.numWires then pure (st.preTbl.resolve w)
        else throw s!"PRE contact '{cname}' wire {w} out of bounds"
      | .and _ _ => throw s!"Unexpected .and in PRE contact '{cname}'"
    if !got.matchesRes expRes 0 then
      throw s!"Step({prevN6},{currRst}): PRE contact '{cname}' mismatch"

  -- 2. Build Pass 2 (`core_clk = 1`) environment & verify all 169 pROM / 87 SDPB / 1 SDPX9B reads
  let env2_0 : Std.HashMap String SymVal :=
    m.seq.foldl (init := Std.HashMap.emptyWithCapacity (m.seq.size + m.params.size + 16)) fun acc (k, nid) =>
      acc.insert k (sv1.getD nid .x)
  let env2_1 := m.params.foldl (init := env2_0) fun acc (k, v) => acc.insert k (.q v)
  let env2_2 := foldRange net.proms.size env2_1 fun acc idx =>
    let pr := net.proms.getD idx default
    acc.insert (hierToSvar (pr.name ++ "/ram_MEM") 0) (.promRom idx)
  let rxPre := match st.preTbl.resolve 2 with | .wire w => w | .const _ => 2
  let rxPost := match st.postTbl.resolve 2 with | .wire w => w | .const _ => 2
  let env2_3 := env2_2
    |>.insert svexCoreClkKey (.q FourVec.one)
    |>.insert svexRstKey (.q (FourVec.ofBool currRst))
    |>.insert svexRxKey (.bits #[⟨none, [.wire rxPre, .wire (POST_OFF + rxPost)]⟩] .zero)

  -- Verify pROM mem_t reads
  let env2_4 ← foldRangeE net.proms.size env2_3 fun acc idx => do
    let pr := net.proms.getD idx default
    let bw := pr.bitWidth
    if bw != 1 && bw != 4 && bw != 16 then throw s!"pROM {idx} unexpected bitWidth {bw}"
    let sh := if bw == 1 then 0 else if bw == 4 then 2 else 4
    let kMt := hierToSvar (pr.name ++ "/mem_t") 1
    match acc.getD kMt .x with
    | .memRdVec rds =>
      if rds.size != bw then throw s!"pROM {idx} mem_t width mismatch"
      checkRange bw fun bitK => do
        match rds[bitK]? with
        | some (.promRom p2, .sh abits off) =>
          let lo0 := (List.range sh).all fun j => (abits.getD j SymBit.ofX).constVal == some .zero
          let hiOk := (List.range (14 - sh)).all fun j =>
            let k := sh + j
            (abits.getD k SymBit.ofX).matchesRes (st.preTbl.resolve (pr.ad.getD k 0)) 0
          if p2 != idx || off != bitK || abits.size < 14 || !highBitsZeroFrom abits 14 || !lo0 || !hiOk then
            throw s!"pROM {idx} mem_t bit {bitK} read mismatch"
        | _ => throw s!"pROM {idx} mem_t unexpected read node"
      return acc.insert kMt (.promRdOk idx)
    | _ => throw s!"pROM {idx} mem_t not MEM_RD_VEC"

  -- Verify SDPB mem_b reads
  let env2_5 ← foldRangeE net.sdpbs.size env2_4 fun acc idx => do
    let s := net.sdpbs.getD idx default
    let bw := s.bitWidth
    if bw != 1 && bw != 16 && bw != 32 then throw s!"SDPB {idx} unexpected bitWidth {bw}"
    let sh := if bw == 1 then 0 else if bw == 16 then 4 else 5
    let kMb := hierToSvar (s.name ++ "/mem_b") 1
    match acc.getD kMb .x with
    | .memRdVec rds =>
      if rds.size != bw then throw s!"SDPB {idx} mem_b width mismatch"
      checkRange bw fun bitK => do
        match rds[bitK]? with
        | some (.sdpbMem s2, .sh abits off) =>
          let lo0 := (List.range sh).all fun j => (abits.getD j SymBit.ofX).constVal == some .zero
          let hiOk := (List.range (14 - sh)).all fun j =>
            let k := sh + j
            (abits.getD k SymBit.ofX).matchesRes (st.preTbl.resolve (s.adb.getD k 0)) 0
          if s2 != idx || off != bitK || abits.size < 14 || !highBitsZeroFrom abits 14 || !lo0 || !hiOk then
            throw s!"SDPB {idx} mem_b bit {bitK} read mismatch"
        | _ => throw s!"SDPB {idx} mem_b unexpected read node"
      return acc.insert kMb (.sdpbRdOk idx)
    | _ => throw s!"SDPB {idx} mem_b not MEM_RD_VEC"

  -- Verify SDPX9B (tape_ram) mem_b read
  if net.sdpx9bs.size != 1 then throw "Expected exactly 1 SDPX9B"
  let s0 := net.sdpx9bs.getD 0 default
  let kMb0 := hierToSvar (s0.name ++ "/mem_b") 1
  let env2 ← match env2_5.getD kMb0 .x with
  | .memRdVec rds => do
    if rds.size != 9 then throw "SDPX9B mem_b width mismatch"
    checkRange 9 fun bitK => do
      match rds[bitK]? with
      | some (.sdpx9bMem, .m9 abits off) =>
        let hiOk := (List.range 11).all fun j =>
          (abits.getD j SymBit.ofX).matchesRes (st.preTbl.resolve (s0.adb.getD (j + 3) 0)) 0
        if off != bitK || abits.size < 11 || !highBitsZeroFrom abits 11 || !hiOk then
          throw s!"SDPX9B mem_b bit {bitK} read mismatch"
      | _ => throw "SDPX9B mem_b unexpected read node"
    pure (env2_5.insert kMb0 .sdpx9bRdOk)
  | _ => throw "SDPX9B mem_b not MEM_RD_VEC"

  -- 3. Evaluate Pass 2 (`core_clk = 1`)
  let sv2 := evalDagSymNet net st m.nodes neededW env2 true

  -- 4. Verify ALL 8 clock/reset delayed vars preserved in sv2
  let getSeq2 (k : String) : SymVal :=
    match seqMap.get? k with | some nid => sv2.getD nid .x | none => .x
  if getSeq2 svexCoreClkDelayKey != .q FourVec.one then
    throw s!"Step({prevN6},{currRst}): post core_clk@1 != 1"
  if getSeq2 svexN66DelayKey != .q (FourVec.ofBool (!currRst)) then
    throw s!"Step({prevN6},{currRst}): post n6_6@1 != !currRst"
  checkArray net.dsps fun d => do
    if getSeq2 (hierToSvar (d.name ++ "/A_CLK") 1) != .q FourVec.one then
      throw s!"Step({prevN6},{currRst}): post {d.name}/A_CLK != 1"
    if getSeq2 (hierToSvar (d.name ++ "/B_CLK") 1) != .q FourVec.one then
      throw s!"Step({prevN6},{currRst}): post {d.name}/B_CLK != 1"

  -- 5. Verify ALL static constSeqKeys preserved in sv2
  checkArray constSeqKeys fun (ck, cv) => do
    match getSeq2 ck with
    | .q v => if !cv.leBool v then throw s!"Step({prevN6},{currRst}): post const '{ck}' mismatch"
    | _    => throw s!"Step({prevN6},{currRst}): post const '{ck}' non-constant"

  -- 6. Verify ALL 1,787 DFFs + AsyncResetConsistent preservation
  checkRange net.dffs.size fun idx => do
    let d := net.dffs.getD idx default
    let (sv, bit) := svexDffBindings.getD idx ("", 0)
    let got := symGetBit st (getSeq2 sv) bit
    let ok := match st.dffNextConst.get? idx with
      | some c => got.constVal == some c
      | none   => got.matchesRes (st.postTbl.resolve d.q) POST_OFF
    if !ok then throw s!"Step({prevN6},{currRst}): DFF {idx} ({d.name}) next-state mismatch"
    if !currRst then
      match d.kind with
      | .dffce => if got.constVal != some .zero then throw s!"Step({prevN6},{currRst}): DFFCE {idx} not cleared"
      | .dffpe => if got.constVal != some .one  then throw s!"Step({prevN6},{currRst}): DFFPE {idx} not preset"
      | _      => pure ()

  -- 7. Verify ALL 22 RAM16s, 169 pROMs, 87 SDPBs, 1 SDPX9B, 3 DSPs
  checkRange net.ram16s.size fun idx => do
    let r := net.ram16s.getD idx default
    checkRange 4 fun pl => do
      if getSeq2 (hierToSvar (r.name ++ s!"/mem{pl}") 1) != .ram16 idx pl true then
        throw s!"Step({prevN6},{currRst}): RAM16 {idx} plane {pl} mismatch"
  checkRange net.proms.size fun idx => do
    let pr := net.proms.getD idx default
    let val := getSeq2 (hierToSvar (pr.name ++ "/bp_reg_sync") 1)
    checkRange pr.bitWidth fun k => do
      if !(symGetBit st val k).matchesRes (st.postTbl.resolve (pr.dout.getD k 0)) POST_OFF then
        throw s!"Step({prevN6},{currRst}): pROM {idx} bp_reg_sync[{k}] mismatch"
  checkRange net.sdpbs.size fun idx => do
    let s := net.sdpbs.getD idx default
    if getSeq2 (hierToSvar (s.name ++ "/ram_MEM") 1) != .sdpbMem idx true then
      throw s!"Step({prevN6},{currRst}): SDPB {idx} ram_MEM mismatch"
    let val := getSeq2 (hierToSvar (s.name ++ "/bp_reg_sync") 1)
    checkRange s.bitWidth fun k => do
      if !(symGetBit st val k).matchesRes (st.postTbl.resolve (s.dout.getD k 0)) POST_OFF then
        throw s!"Step({prevN6},{currRst}): SDPB {idx} bp_reg_sync[{k}] mismatch"
  if getSeq2 (hierToSvar (s0.name ++ "/ram_MEM") 1) != .sdpx9bMem true then
    throw s!"Step({prevN6},{currRst}): SDPX9B ram_MEM mismatch"
  let bp0 := getSeq2 (hierToSvar (s0.name ++ "/bp_reg_sync") 1)
  checkRange 9 fun k => do
    if !(symGetBit st bp0 k).matchesRes (st.postTbl.resolve (s0.dout.getD k 0)) POST_OFF then
      throw s!"Step({prevN6},{currRst}): SDPX9B bp_reg_sync[{k}] mismatch"
  checkRange net.dsps.size fun idx => do
    let d := net.dsps.getD idx default
    let va := getSeq2 (hierToSvar (d.name ++ "/ina_reg_sync") 1)
    let vb := getSeq2 (hierToSvar (d.name ++ "/inb_reg_sync") 1)
    checkRange d.wa fun k => do
      if !(symGetBit st va k).hasWire (POST_OFF + dspAVar idx k) then
        throw s!"Step({prevN6},{currRst}): DSP {idx} ina_reg_sync[{k}] mismatch"
    checkRange d.wb fun k => do
      if !(symGetBit st vb k).hasWire (POST_OFF + dspBVar idx k) then
        throw s!"Step({prevN6},{currRst}): DSP {idx} inb_reg_sync[{k}] mismatch"

  -- 8. Verify ALL 1,808 POST contacts match their exact Lean `ProbeBit`!
  let dffQConst : Std.HashMap Nat Bit4 :=
    st.dffNextConst.toList.foldl (init := Std.HashMap.emptyWithCapacity st.dffNextConst.size) fun acc (didx, cval) =>
      match st.postTbl.resolve (net.dffs.getD didx default).q with
      | .wire w => acc.insert w cval
      | .const _ => acc
  checkArray svexPostContacts fun (cname, pb) => do
    let some nid := postMap.get? cname | throw s!"Missing POST contact '{cname}'"
    let got := symGetBit st (sv2.getD nid .x) 0
    let expRes ← match pb with
      | .const b => pure (ResWire.const (Bit4.ofBool b))
      | .wire w  =>
        if w < net.numWires then pure (st.postTbl.resolve w)
        else throw s!"POST contact '{cname}' wire {w} out of bounds"
      | .and _ _ => throw s!"Unexpected .and in POST contact '{cname}'"
    let ok := got.matchesRes expRes POST_OFF ||
      match expRes with
      | .wire w => dffQConst.get? w == got.constVal && got.constVal.isSome
      | .const _ => false
    if !ok then
      throw s!"Step({prevN6},{currRst}): POST contact '{cname}' mismatch"

/-- Check a single `(prevN6, currRst)` transition case across both half-clocks! -/
def checkStepCaseNet (net : Netlist) (m : SvexMachine)
    (seqMap preMap postMap : Std.HashMap String Nat)
    (constSeqKeys : Array (String × FourVec))
    (neededW : Array Nat)
    (prevN6 currRst : Bool) : Except String Unit :=
  let st := buildStepTablesNet net prevN6 currRst
  checkStepCaseWith net st m seqMap preMap postMap constSeqKeys neededW prevN6 currRst

abbrev checkStepCase (m : SvexMachine)
    (seqMap preMap postMap : Std.HashMap String Nat)
    (constSeqKeys : Array (String × FourVec))
    (neededW : Array Nat)
    (prevN6 currRst : Bool) : Except String Unit :=
  checkStepCaseNet serviceNetlist m seqMap preMap postMap constSeqKeys neededW prevN6 currRst

/-- **Generic Certified SVEX Machine Checker (`checkSvexMachineNet`)** parameterized over `(net, roms)`. -/
def checkSvexMachineNet (net : Netlist) (roms : Array (Array Nat)) (m : SvexMachine) : Except String Unit := do
  if !checkDagAcyclic m.nodes then throw "SVEX DAG is not topologically acyclic"
  let seqMap ← buildUniqueMap m.seq
  let preMap ← buildUniqueMap m.pre
  let postMap ← buildUniqueMap m.post
  let paramMap ← buildUniqueMap m.params
  checkDisjointKeysNet net roms seqMap paramMap m
  if !seqMap.contains svexBOperandKey then throw "Missing core.b_operand in seq"
  checkPromParamsAuxNet roms net.proms paramMap 0
  let constSeqKeys := collectConstSeqKeys m paramMap
  -- Edge 0: all 4 `(b1, rx0)` cold-start cases
  checkEdge0CaseNet net roms m preMap postMap constSeqKeys false false
  checkEdge0CaseNet net roms m preMap postMap constSeqKeys false true
  checkEdge0CaseNet net roms m preMap postMap constSeqKeys true false
  checkEdge0CaseNet net roms m preMap postMap constSeqKeys true true
  -- All 4 `(prevN6, currRst)` step transition cases
  let neededW := computeNeededWidths m
  checkStepCaseNet net m seqMap preMap postMap constSeqKeys neededW false false
  checkStepCaseNet net m seqMap preMap postMap constSeqKeys neededW false true
  checkStepCaseNet net m seqMap preMap postMap constSeqKeys neededW true false
  checkStepCaseNet net m seqMap preMap postMap constSeqKeys neededW true true

/-- **Top-Level Certified SVEX Machine Checker (`checkSvexMachine`)**:
    Accepts `m : SvexMachine` iff EVERY structural, ROM-parameter, Edge-0 4-case cold-start,
    and 4-case `(prevN6, currRst)` 2-pass symbolic simulation obligation holds! -/
abbrev checkSvexMachine (m : SvexMachine) : Except String Unit :=
  checkSvexMachineNet serviceNetlist serviceRoms m

end Stories260k.SvexVerify
