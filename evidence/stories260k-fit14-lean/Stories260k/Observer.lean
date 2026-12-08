/-
  Lean 4 counterpart of:
    - `evidence/stories260k-fit14/sources/observer-lanes.lisp`
    - `evidence/stories260k-fit14/sources/ordered-observer.lisp`
    - `evidence/stories260k-fit14/sources/payload-observer.lisp`
    - `evidence/stories260k-fit14/sources/issue-polarity.lisp`

  Evaluates ALL 47 monitored hardware observer lanes, all 19 control fields,
  all 78 physical issue-payload pin groups, and all 4 multiply-polarity contacts
  directly on the pre/post wire snapshots of the flattened 16,102-wire
  `stories260k_service` netlist.
-/

import Stories260k.Bit4
import Stories260k.Netlist
import Stories260k.Spec.Program
import Stories260k.Spec.Service
import Stories260k.Spec.ServiceV2
import Stories260k.Generated.ObserverContacts
import Stories260k.Generated.ServiceNetlist
import Stories260k.Proof.Monotonicity

namespace Stories260k.Observer

open Stories260k
open Stories260k.Netlist
open Stories260k.Spec
open Stories260k.Generated.ObserverContacts
open Stories260k.Generated.Service
open Stories260k.Proof.Monotonicity

/-! ## Low-Level 4-State Probe Evaluation -/

/-- Evaluate a `ProbeBit` expression against a wire snapshot (4-state monotone). -/
def evalProbeBit (wires : Array Bit4) : ProbeBit → Bit4
  | .const v => Bit4.ofBool v
  | .wire wid => wires.getD wid .x
  | .and a b => Bit4.and (evalProbeBit wires a) (evalProbeBit wires b)

theorem evalProbeBit_mono {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2) (p : ProbeBit) :
    evalProbeBit w1 p ≤ evalProbeBit w2 p := by
  induction p with
  | const v => exact Bit4.le_refl _
  | wire wid => exact arrayLe_getD hw wid
  | and a b iha ihb => exact Bit4.and_mono iha ihb

/-- Evaluate a little-endian word of `ProbeBit`s to `Option Nat` (`none` if any bit is X/Z). -/
def evalProbeWord (wires : Array Bit4) (bits : Array ProbeBit) : Option Nat :=
  Bit4.bitsToOptionNat (bits.map (evalProbeBit wires))

/-- Two's-complement sign extension of an unsigned `width`-bit natural to `Int` (`logext`). -/
def logextInt (width : Nat) (val : Nat) : Int :=
  if width == 0 then 0
  else
    let mask := (1 <<< width) - 1
    let v := val &&& mask
    let sign := 1 <<< (width - 1)
    if v &&& sign != 0 then Int.ofNat v - Int.ofNat (1 <<< width)
    else Int.ofNat v

/-- Low `width` bits of an `Int` as unsigned `Nat` (`loghead`). -/
def logheadNat (width : Nat) (v : Int) : Nat :=
  let m : Int := Int.ofNat (1 <<< width)
  ((v % m + m) % m).toNat

/-- Right arithmetic shift by `k` bits (`logtail` = floor division by `2^k`). -/
def logtailInt (k : Nat) (v : Int) : Int :=
  Int.ediv v (Int.ofNat (1 <<< k))

/-- Lookup a named contact array in an association array. -/
def findContact (tbl : Array (String × Array ProbeBit)) (name : String) : Option (Array ProbeBit) :=
  (tbl.find? fun p => p.1 == name).map Prod.snd

def controlSample (name : String) (snap : Array Bit4) : Option Nat :=
  match findContact controlContacts name with
  | some bits => evalProbeWord snap bits
  | none => none

def issuedConnectedWord (name : String) (snap : Array Bit4) : Option Nat :=
  match findContact physicalIssuePins name with
  | some bits => evalProbeWord snap bits
  | none => none

def issuedPinWord (name : String) (snap : Array Bit4) : Option Nat :=
  issuedConnectedWord ("formal/" ++ name) snap

def combineContact (name : String) (snap : Array Bit4) : Option Nat :=
  match findContact multiplyPolarityContacts name with
  | some bits => evalProbeWord snap bits
  | none => none

/-! ## Legacy Reset-Aware Checks (Preserved for `AssertedReset.lean`) -/

/-- Check that ALL 47 monitored observer lanes have both `re = 0` and `we = 0` on `pre`. -/
def all47LanesSilent (pre : Array Bit4) : Bool :=
  observerLanes.all fun lane =>
    evalProbeBit pre lane.re == .zero && evalProbeBit pre lane.we == .zero

/-- Extract the observed serial TX bit from `post` (`none` if X/Z — rejects unknown TX). -/
def observedUartTx (post : Array Bit4) : Option Bool :=
  (post.getD wire_uart_tx_d .x).toOptionBool

/-- Check whether `service_rst_n` is asserted (`0`) on `pre`. -/
def observedResetAsserted (pre : Array Bit4) : Bool :=
  pre.getD wire_service_rst_n .x == .zero

/-- Simple reset-aware observer (kept for backward compatibility with `AssertedReset.lean`). -/
def observeResetAwareEdge (pre post : Array Bit4) : EdgeRecord :=
  let tx := observedUartTx post
  if observedResetAsserted pre && all47LanesSilent pre then
    { uartTx := tx, events := [.reset] }
  else
    let active := observerLanes.foldl (init := ([] : List Event)) fun acc lane =>
      let re := evalProbeBit pre lane.re
      let we := evalProbeBit pre lane.we
      let acc1 := if re == .zero then acc else acc ++ [.invalid "lane-read"]
      if we == .zero then acc1 else acc1 ++ [.invalid "lane-write"]
    { uartTx := tx, events := active }

/-! ## Full 47-Lane Address Decoding (`observer-lanes.lisp`) -/

/-- Trained weight table geometry matching `*s14-table-geometry*` and `RomBinding.weightFlatAddr`. -/
def trainedTableGeometry : List (RomKind × Nat × Nat × Nat) :=
  [ (.emb,   1, 512, 64),
    (.an,    5,   1, 64),
    (.wq,    5,  64, 64),
    (.wk,    5,  32, 64),
    (.wv,    5,  32, 64),
    (.wo,    5,  64, 64),
    (.fn,    5,   1, 64),
    (.w1,    5, 172, 64),
    (.w2,    5,  64, 172),
    (.w3,    5, 172, 64),
    (.final, 1,   1, 64) ]

def probeTrainedAddressAux (flat : Nat) : List (RomKind × Nat × Nat × Nat) → Option Addr
  | [] => none
  | (kind, layers, rows, cols) :: rest =>
    let size := layers * rows * cols
    if flat < size then
      let stride := rows * cols
      some (.rom kind (flat / stride) ((flat / cols) % rows) (flat % cols))
    else
      probeTrainedAddressAux (flat - size) rest

def bankOfName : String → Option Bank
  | ":token"  => some .token  | ":ss"     => some .ss     | ":den"    => some .den
  | ":a"      => some .a      | ":b"      => some .b      | ":c"      => some .c
  | ":e"      => some .e      | ":best"   => some .best   | ":winner" => some .winner
  | ":x"      => some .x      | ":n"      => some .n      | ":q"      => some .q
  | ":k"      => some .k      | ":v"      => some .v      | ":out"    => some .out
  | ":gate"   => some .gate   | ":up"     => some .up     | ":att"    => some .att
  | ":max"    => some .max    | ":sum"    => some .sum    | ":logit"  => some .logit
  | ":score"  => some .score  | ":prob"   => some .prob
  | ":kc"     => some .kc     | ":vc"     => some .vc     | ":tape"   => some .tape
  | _         => none

def probeAddress (bankName : String) (num : Option Nat) : Option Addr :=
  match num with
  | none => none
  | some n =>
    match bankName with
    | ":token" | ":ss" | ":den" | ":a" | ":b" | ":c" | ":e" | ":best" | ":winner" =>
      (bankOfName bankName).map Addr.scalar
    | ":score" => some (.idx2 .score (n / 128) (n % 128))
    | ":prob"  => some (.idx2 .prob  (n / 128) (n % 128))
    | ":kc"    => some (.idx3 .kc (n / 4096) ((n / 32) % 128) (n % 32))
    | ":vc"    => some (.idx3 .vc (n / 4096) ((n / 32) % 128) (n % 32))
    | ":weights" => probeTrainedAddressAux n trainedTableGeometry
    | ":rotary" =>
      some (.rom (if n < 512 then .cos else .sin) 0 ((n / 4) % 128) (n % 4))
    | ":exp"   => some (.rom .exp 0 0 n)
    | other    => (bankOfName other).map fun bnk => .idx1 bnk n

def laneAddress (lane : LaneContact) (writep : Bool) (pre : Array Bit4) : Option Addr :=
  let raw := evalProbeWord pre (if writep then lane.wa else lane.ra)
  probeAddress lane.bank (raw.map (· + lane.offset))

def laneWord (lane : LaneContact) (writep : Bool) (snap : Array Bit4) : Option Int :=
  let bits := if writep then lane.wd else lane.rd
  match evalProbeWord snap bits with
  | none => none
  | some w => some (if lane.signed then logextInt bits.size w else Int.ofNat w)

/-- One active physical lane row observed on a clock edge. -/
structure ActiveRow where
  bank    : String
  laneIdx : Nat
  addr    : Option Addr
  val     : Option Int
  unobsEn : Bool := false
  deriving DecidableEq, Repr, BEq

def activePhysicalRowsAux (writep : Bool) (pre post : Array Bit4) :
    Nat → List LaneContact → List ActiveRow
  | _, [] => []
  | idx, lane :: rest =>
    let tail := activePhysicalRowsAux writep pre post (idx + 1) rest
    match evalProbeBit pre (if writep then lane.we else lane.re) with
    | .zero => tail
    | .one =>
      { bank := lane.bank
        laneIdx := idx
        addr := laneAddress lane writep pre
        val := laneWord lane writep (if writep then pre else post) } :: tail
    | _ =>
      { bank := lane.bank, laneIdx := idx, addr := none, val := none, unobsEn := true } :: tail

def activePhysicalRows (writep : Bool) (pre post : Array Bit4) : List ActiveRow :=
  activePhysicalRowsAux writep pre post 0 observerLanes.toList

/-! ## Hardware-Derived Issue Decoder & Destination Recovery (Zero Spec-Template Dependence)

  Closes Audit Gap 2: every issued instruction's opcode, ordered operand roles,
  and physical destination lane are derived directly by probing the fitted
  16,102-wire `serviceNetlist` combinational gates (`evalCombAll serviceNetlist`) —
  with zero reference to `tpPlan`, `tpLayer`, `tpHead`, or any spec instruction table.
-/

inductive ObserverRole where
  | bank (name : String)
  | imm  (val : Int)
  | idxI
  deriving DecidableEq, Repr, BEq

def observerRoleBank : ObserverRole → String
  | .bank s => s
  | _       => ":immediate"

/-- All 29 distinct physical bank names monitored in `observerLanes`. -/
def uniqueObserverBanks : Array String :=
  #[":token", ":ss", ":den", ":a", ":b", ":c", ":e", ":best", ":winner",
    ":x", ":n", ":q", ":k", ":v", ":out", ":score", ":prob", ":max", ":sum",
    ":att", ":gate", ":up", ":logit", ":kc", ":vc", ":weights", ":rotary", ":exp", ":tape"]

def setDffBitsArr (dffs : Array Bit4) (idxs : Array Nat) (val : Nat) : Array Bit4 :=
  let rec go (k : Nat) (acc : Array Bit4) : Array Bit4 :=
    if h : k < idxs.size then
      go (k + 1) (acc.set! idxs[k] (Bit4.ofBool (val.testBit k)))
    else acc
  go 0 dffs

/-- Construct a `serviceNetlist` probe state from `configuredState serviceNetlist`
    (so `rx/service` are idle and `permit = 1`) with the 54 core controller DFFs set to
    `(busy := 1, fault := 0, pc, age, pos, lastQ := pos, ell, i, j, k)`. -/
def probeCtrlState (pc age ell i j k pos : Nat) : CircuitState :=
  let base := configuredState serviceNetlist
  let d0 := base.dffs.set! 1228 .one |>.set! 1229 .zero
  let d1 := setDffBitsArr d0 #[1237, 1236, 1235, 1234, 1233, 1232, 1231, 1230] pc
  let d2 := setDffBitsArr d1 #[1287, 1243, 1242, 1241, 1240, 1239, 1238] age
  let d3 := setDffBitsArr d2 #[1250, 1249, 1248, 1247, 1246, 1245, 1244] pos
  let d4 := setDffBitsArr d3 #[1257, 1256, 1255, 1254, 1253, 1252, 1251] pos
  let d5 := setDffBitsArr d4 #[1260, 1259, 1258] ell
  let d6 := setDffBitsArr d5 #[1269, 1268, 1267, 1266, 1265, 1264, 1263, 1262, 1261] i
  let d7 := setDffBitsArr d6 #[1277, 1276, 1275, 1274, 1273, 1272, 1271, 1270] j
  let d8 := setDffBitsArr d7 #[1280, 1279, 1278] k
  { base with dffs := d8 }

def probeInputs : Array (WireId × Bit4) :=
  #[(0, .zero), (wire_service_rst_n, .one), (wire_uart_rx_d, .one)]

/-- Seed a `ProbeBit` word (`lane.rd`, whose wires are all sequential outputs) into a wire array. -/
private def setProbeWord (wires : Array Bit4) (bits : Array ProbeBit) (val : Int) : Array Bit4 :=
  let u := logheadNat bits.size val
  let rec go (k : Nat) (acc : Array Bit4) : Array Bit4 :=
    if h : k < bits.size then
      let acc' := match bits[k] with
        | .wire wid => acc.set! wid (Bit4.ofBool (u.testBit k))
        | _ => acc
      go (k + 1) acc'
    else acc
  go 0 wires

def seedStateWires (net : Netlist) (st : CircuitState) (inputs : Array (WireId × Bit4)) : Array Bit4 :=
  seedSdpx9bsAux net st
    (seedSdpbsAux net st
      (seedPromsAux net st
        (seedDffs net st
          (seedInputs (Bit4.allX net.numWires) inputs))
        0 net.proms.size)
      0 net.sdpbs.size)
    0 net.sdpx9bs.size

/-- Evaluate `serviceNetlist`'s combinational cone at `(pc, age, ell, i, j, k, pos)` with
    optional bank read-port values seeded directly onto the `observerLanes[..].rd` sequential outputs. -/
def evalCombProbe (pc age ell i j k pos : Nat)
    (bankVals : List (String × Int) := []) (defaultBank : Int := 0) : Array Bit4 :=
  let st := probeCtrlState pc age ell i j k pos
  let w0 := seedStateWires serviceNetlist st probeInputs
  let w1 := if bankVals.isEmpty && defaultBank == 0 then w0
    else observerLanes.foldl (init := w0) fun w lane =>
      let v := match bankVals.find? (fun p => p.1 == lane.bank) with
        | some (_, x) => x
        | none => defaultBank
      setProbeWord w lane.rd v
  evalCombAll serviceNetlist st w1

/-- Probe `serviceNetlist`'s 27 core write-enable gates (`observerLanes[0..26].we`) directly
    at `(pc, finalAge, ell, i, j, k, pos)` and return the 27-bit active-lane mask. -/
def hwFittedDestinationMask (pc finalAge ell i j k pos : Nat) : Nat :=
  let st := probeCtrlState pc finalAge ell i j k pos
  let w := evalCombAll serviceNetlist st (seedStateWires serviceNetlist st probeInputs)
  let rec go (idx : Nat) (acc : Nat) : Nat :=
    if idx < 27 then
      let bit := match observerLanes[idx]? with
        | some lane => if evalProbeBit w lane.we == .one then (1 <<< idx) else 0
        | none => 0
      go (idx + 1) (acc ||| bit)
    else acc
  go 0 0

def selectedDestLanes (mask : Nat) : List Nat :=
  let rec go (idx : Nat) : List Nat :=
    if idx < 27 then
      if mask.testBit idx then idx :: go (idx + 1) else go (idx + 1)
    else []
  go 0

/-- Decode a signed pin value across two tag probes `(vA, vB)` into an `ObserverRole`:
    - `vA == vB` → constant immediate `.imm vA`,
    - `vA == 37 ∧ vB == 53` → loop index `.idxI`,
    - `vA = 101 + idx ∧ vB = 201 + idx` → physical bank `.bank uniqueObserverBanks[idx]`. -/
private def decodeTaggedRole (vA vB : Int) : Option ObserverRole :=
  if vA == vB then some (.imm vA)
  else if vA == 37 && vB == 53 then some .idxI
  else if 101 ≤ vA && vA < 101 + Int.ofNat uniqueObserverBanks.size && vB - vA == 100 then
    let idx := (vA - 101).toNat
    uniqueObserverBanks[idx]?.map ObserverRole.bank
  else none

private def bankTags (base : Int) : List (String × Int) :=
  let rec go (idx : Nat) : List (String × Int) :=
    if h : idx < uniqueObserverBanks.size then
      (uniqueObserverBanks[idx], base + Int.ofNat idx) :: go (idx + 1)
    else []
  go 0

private def signedPin (name : String) (width : Nat) (w : Array Bit4) : Option Int :=
  (issuedPinWord name w).map (logextInt width)

private def overrideBank (tags : List (String × Int)) (r : ObserverRole) (v : Int) : List (String × Int) :=
  match r with
  | .bank b => (b, v) :: tags.filter (fun p => p.1 != b)
  | _ => tags

private def evalFastProbeTriple (pc : Nat) (r0 r1 : ObserverRole) (aVal bVal : Int) : Option (Int × Int × Int) :=
  let bvs := overrideBank (overrideBank [] r1 bVal) r0 aVal
  let w := evalCombProbe pc 2 0 0 0 0 0 bvs 0
  match signedPin "native-arg0" 64 w, signedPin "native-arg1" 64 w, signedPin "simple-D" 64 w with
  | some a, some b, some y => some (a, b, y)
  | _, _, _ => none

/-- Pure hardware decoder for one PC: probes `serviceNetlist`'s issue strobes, `age = 1` ROM
    read-enables, multiply polarity/reset pins, operand mux pins (`native-arg0`, `native-arg1`,
    `mult_89052_0_s/B`, `w10/.../B`), and `simple-D` ALU output to recover `(Op, List ObserverRole)`
    with zero reference to any specification instruction table. -/
def hwDecodeRow (pc : Nat) : Option (Op × List ObserverRole) := do
  let wA := evalCombProbe pc 2 0 37 0 0 0 (bankTags 101) 0
  let wB := evalCombProbe pc 2 0 53 0 0 0 (bankTags 201) 0
  let r0 ← decodeTaggedRole (← signedPin "native-arg0" 64 wA) (← signedPin "native-arg0" 64 wB)
  let r1Opt := do
    let vA ← signedPin "native-arg1" 64 wA
    let vB ← signedPin "native-arg1" 64 wB
    decodeTaggedRole vA vB
  if controlSample ":trained" wA == some 1 then
    let r1 ← r1Opt
    let r2 ← decodeTaggedRole
      (← signedPin "w10/u_direct_signed/w10_product_0_s/B" 18 wA)
      (← signedPin "w10/u_direct_signed/w10_product_0_s/B" 18 wB)
    return (.mac, [r0, r1, r2])
  else if controlSample ":general" wA == some 1 then
    let r1 ← r1Opt
    if issuedPinWord "acc-reset" wA == some 1 then
      return (.mul, [r0, r1])
    else
      let r2 ← decodeTaggedRole
        (← signedPin "mult_89052_0_s/B" 36 wA)
        (← signedPin "mult_89052_0_s/B" 36 wB)
      if combineContact "carry-net" wA == some 1 then
        return (.msub, [r0, r1, r2])
      else
        return (.mac, [r0, r1, r2])
  else if controlSample ":fast" wA == some 1 then
    let w1 := evalCombProbe pc 1 0 0 0 0 0
    if observerLanes.any (fun l => l.bank == ":weights" && evalProbeBit w1 l.re == .one) then
      let r1 ← r1Opt
      return (.embed, [r0, r1, .bank ":weights"])
    else if observerLanes.any (fun l => l.bank == ":exp" && evalProbeBit w1 l.re == .one) then
      return (.lut, [r0, .bank ":exp"])
    else
      let r1 := r1Opt.getD (.imm 0)
      let p0 ← evalFastProbeTriple pc r0 r1 10 3
      let p1 ← evalFastProbeTriple pc r0 r1 (-5) 13
      let p2 ← evalFastProbeTriple pc r0 r1 50000 7
      let p3 ← evalFastProbeTriple pc r0 r1 10 29
      let pts := [p0, p1, p2, p3]
      if pts.all (fun (a, _, y) => y == a) then
        return (.copy, [r0])
      else if pts.all (fun (a, _, y) => y == Int.ofNat a.natAbs) then
        return (.abs, [r0])
      else if pts.all (fun (a, _, y) => y == max (-32768) (min 32767 a)) then
        return (.sat, [r0])
      else if pts.all (fun (a, b, y) => y == a + b) then
        return (.add, [r0, r1])
      else if pts.all (fun (a, b, y) => y == a - b) then
        return (.sub, [r0, r1])
      else if pts.all (fun (a, b, y) => y == max a b) then
        return (.max, [r0, r1])
      else if p1.2.2 == p1.2.1 then
        let sA := evalCombProbe pc 2 0 37 0 0 0 (overrideBank (bankTags 101) r0 5) 0
        let sB := evalCombProbe pc 2 0 53 0 0 0 (overrideBank (bankTags 201) r0 5) 0
        let r2 ← decodeTaggedRole (← signedPin "simple-D" 64 sA) (← signedPin "simple-D" 64 sB)
        return (.signSelect, [r0, r1, r2])
      else
        let hA := evalCombProbe pc 2 0 37 0 0 0 (overrideBank (overrideBank (bankTags 101) r1 10) r0 20) 0
        let hB := evalCombProbe pc 2 0 53 0 0 0 (overrideBank (overrideBank (bankTags 201) r1 10) r0 20) 0
        let r2 ← decodeTaggedRole (← signedPin "simple-D" 64 hA) (← signedPin "simple-D" 64 hB)
        let lA := evalCombProbe pc 2 0 37 0 0 0 (overrideBank (overrideBank (bankTags 101) r1 20) r0 10) 0
        let lB := evalCombProbe pc 2 0 53 0 0 0 (overrideBank (overrideBank (bankTags 201) r1 20) r0 10) 0
        let r3 ← decodeTaggedRole (← signedPin "simple-D" 64 lA) (← signedPin "simple-D" 64 lB)
        return (.winner, [r0, r1, r2, r3])
  else
    let st := probeCtrlState pc 2 0 0 0 0 0
    let (_, wPre, wPost) := evalObservedRise serviceNetlist #[] st probeInputs
    if controlSample ":divider" wPre == some 0 && controlSample ":divider" wPost == some 1 then
      let r1 ← r1Opt
      return (.div, [r0, r1])
    else if controlSample ":root" wPre == some 0 && controlSample ":root" wPost == some 1 then
      return (.isqrt, [r0])
    else none

/-- Hardware-decoded `(Op, List ObserverRole)` table for all 104 PCs, computed purely by
    probing `serviceNetlist` (`hwDecodeRow`). -/
def hwDecodedTable : Array (Option (Op × List ObserverRole)) :=
  Array.ofFn (n := 104) fun k => hwDecodeRow k.val

def hwDecodePc (pc : Nat) : Option (Op × List ObserverRole) :=
  (hwDecodedTable[pc]?).join

/-- Remove first matching element from a list (counterpart of ACL2 `remove1-equal`). -/
def removeFirst [BEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if x == y then ys else y :: removeFirst x ys

/-- Order active physical read rows according to the decoded PC's operand roles (`s14-order-physical-reads`). -/
def orderPhysicalReads : List ObserverRole → List ActiveRow → List ActiveRow
  | [], active => active
  | r :: rs, active =>
    let b := observerRoleBank r
    match active.find? (fun row => row.bank == b) with
    | some row => row :: orderPhysicalReads rs (removeFirst row active)
    | none     => orderPhysicalReads rs active

/-- Ghost state carried across edges by the board observer (exact counterpart of `ghost = (owner fetched)`). -/
structure FetchedEntry where
  bank    : String
  laneIdx : Nat
  addr    : Option Addr
  deriving DecidableEq, Repr, BEq

structure ObserverGhost where
  owner   : Option Nat
  fetched : List FetchedEntry
  deriving DecidableEq, Repr, BEq

def ObserverGhost.empty : ObserverGhost := { owner := none, fetched := [] }

inductive IssueClass where
  | fast | general | trained | divider | root
  | unobserved (name : String)
  deriving DecidableEq, Repr, BEq

def sampledStrobe (cls : IssueClass) (name : String) (pre : Array Bit4) : List IssueClass :=
  match controlSample name pre with
  | some 1 => [cls]
  | some 0 => []
  | _      => [.unobserved name]

def slowLaunchStrobe (cls : IssueClass) (name : String) (pre post : Array Bit4) : List IssueClass :=
  match controlSample name pre, controlSample name post with
  | _, some 0 => []
  | some 1, _ => []
  | some 0, some 1 => [cls]
  | _, _ => [.unobserved name]

def observedIssueClasses (pre post : Array Bit4) : List IssueClass :=
  sampledStrobe .fast ":fast" pre ++
  sampledStrobe .general ":general" pre ++
  sampledStrobe .trained ":trained" pre ++
  slowLaunchStrobe .divider ":divider" pre post ++
  slowLaunchStrobe .root ":root" pre post

def checkTerminalAliases (fields : List (String × Bool)) (pre post : Array Bit4) : Bool :=
  fields.all fun (name, isPost) =>
    let snap := if isPost then post else pre
    match issuedConnectedWord name snap, issuedPinWord name snap with
    | some w, some f => w == f
    | _, _ => false

def physicalStrobeFields : List (String × Bool) :=
  [ ("simple-issue-enable", false),
    ("mult_89052_0_s/issue-enable", false),
    ("mult_89053_0_s/issue-enable", false),
    ("w10/u_direct_signed/w10_product_0_s/issue-enable", false) ]

def fastTerminalFields : List (String × Bool) :=
  [ ("simple-D", false), ("simple-Q", true) ]

def multTerminalFields : List (String × Bool) :=
  [ ("acc-enable", false), ("acc-reset", false), ("acc-D", false), ("acc-Q", true) ]

def generalTerminalFields : List (String × Bool) :=
  [ ("mult_89052_0_s/A", false), ("mult_89052_0_s/B", false),
    ("mult_89053_0_s/A", false), ("mult_89053_0_s/B", false) ]

def trainedTerminalFields : List (String × Bool) :=
  [ ("w10/u_direct_signed/w10_product_0_s/A", false),
    ("w10/u_direct_signed/w10_product_0_s/B", false) ]

def slowPinFieldGood (base : String) (width expected : Nat) (pre post : Array Bit4) : Bool :=
  let aliases := checkTerminalAliases
    [ (base ++ "/D", false), (base ++ "/Q", true), (base ++ "/CE", false), (base ++ "/CLEAR", false) ] pre post
  let dOk := issuedPinWord (base ++ "/D") pre == some expected
  let qOk := issuedPinWord (base ++ "/Q") post == some expected
  let ceOk := issuedPinWord (base ++ "/CE") pre == some ((1 <<< width) - 1)
  let clrOk := issuedPinWord (base ++ "/CLEAR") pre == some 0
  aliases && dOk && qOk && ceOk && clrOk

def combineSelectionGood (op : Op) (pre : Array Bit4) : Bool :=
  let isSub := op == .msub
  let s : Nat := if isSub then 0 else 1
  let c : Nat := if isSub then 1 else 0
  let allOnes64 : Nat := (1 <<< 64) - 1
  combineContact "select" pre == some (if s == 1 then allOnes64 else 0) &&
  combineContact "carry" pre == some c &&
  combineContact "select-net" pre == some s &&
  combineContact "carry-net" pre == some c

def opArity : Op → Nat
  | .copy | .abs | .sat | .lut | .isqrt => 1
  | .embed | .add | .sub | .mul | .div | .max => 2
  | .mac | .msub | .signSelect => 3
  | .winner => 4

def fastExpectedWord (op : Op) (a b c d : Int) : Nat :=
  match op with
  | .embed => logheadNat 64 c
  | .lut   => logheadNat 64 b
  | _      => logheadNat 64 (tpValue op [(none, a), (none, b), (none, c), (none, d)])

/-- Authenticate physical issue payload pins against the fetched arguments (exact counterpart of
    `s14-native-issue-differences` + `s14-native-issued-arguments` in `payload-observer.lisp`). -/
def authenticateIssuePayload (cls : IssueClass) (op : Op)
    (args : List (Option Addr × Int)) (pre post : Array Bit4) : Bool :=
  let a := (args.getD 0 (none, 0)).2
  let b := (args.getD 1 (none, 0)).2
  let c := (args.getD 2 (none, 0)).2
  let d := (args.getD 3 (none, 0)).2
  let arg0Pin := issuedPinWord "native-arg0" pre
  let arg1Pin := issuedPinWord "native-arg1" pre
  let abOk :=
    arg0Pin == some (logheadNat 64 a) &&
    (opArity op < 2 || arg1Pin == some (logheadNat 64 b)) &&
    checkTerminalAliases [("native-arg0", false), ("native-arg1", false)] pre post &&
    arg0Pin == issuedPinWord "sub-native-arg0" pre &&
    arg1Pin == issuedPinWord "sub-native-arg1" pre
  if !abOk then false
  else match cls with
  | .fast =>
    let expected := fastExpectedWord op a b c d
    let simpleOk :=
      checkTerminalAliases fastTerminalFields pre post &&
      issuedPinWord "simple-D" pre == some expected &&
      issuedPinWord "simple-Q" post == some expected
    let extraOk := match op with
      | .embed =>
        match issuedPinWord "simple-D" pre with
        | some w => logextInt 64 w == c
        | none => false
      | .lut =>
        issuedPinWord "simple-D" pre == some b.toNat
      | _ => true
    simpleOk && extraOk
  | .general =>
    let isMul := op == .mul
    let start : Nat := if isMul then 0 else logheadNat 64 a
    let genA := if isMul then a else b
    let genB := if isMul then b else c
    combineSelectionGood op pre &&
    checkTerminalAliases (multTerminalFields ++ generalTerminalFields) pre post &&
    issuedPinWord "acc-enable" pre == some 1 &&
    issuedPinWord "acc-reset" pre == some (if isMul then 1 else 0) &&
    (isMul || issuedPinWord "acc-D" pre == some start) &&
    issuedPinWord "acc-Q" post == some start &&
    issuedPinWord "mult_89052_0_s/A" pre == some (logheadNat 26 genA) &&
    issuedPinWord "mult_89053_0_s/A" pre == some (logheadNat 27 (logextInt 21 (logheadNat 21 (logtailInt 26 genA)))) &&
    issuedPinWord "mult_89052_0_s/B" pre == some (logheadNat 36 (logextInt 33 (logheadNat 33 genB))) &&
    issuedPinWord "mult_89053_0_s/B" pre == some (logheadNat 36 (logextInt 33 (logheadNat 33 genB))) &&
    (if isMul then
      logextInt 47 (logheadNat 26 genA + (1 <<< 26) * logheadNat 21 (logtailInt 26 genA)) == genA &&
      logextInt 33 (logheadNat 33 genB) == genB
     else
      logextInt 64 start == a &&
      logextInt 47 (logheadNat 26 genA + (1 <<< 26) * logheadNat 21 (logtailInt 26 genA)) == genA &&
      logextInt 33 (logheadNat 33 genB) == genB)
  | .trained =>
    let start := logheadNat 64 a
    op == .mac &&
    combineSelectionGood op pre &&
    checkTerminalAliases (multTerminalFields ++ trainedTerminalFields) pre post &&
    issuedPinWord "acc-enable" pre == some 1 &&
    issuedPinWord "acc-reset" pre == some 0 &&
    issuedPinWord "acc-D" pre == some start &&
    issuedPinWord "acc-Q" post == some start &&
    issuedPinWord "w10/u_direct_signed/w10_product_0_s/A" pre == some (logheadNat 27 (logextInt 10 (logheadNat 10 b))) &&
    issuedPinWord "w10/u_direct_signed/w10_product_0_s/B" pre == some (logheadNat 18 (logextInt 16 (logheadNat 16 c))) &&
    logextInt 64 start == a &&
    logextInt 27 (logheadNat 27 (logextInt 10 (logheadNat 10 b))) == b &&
    logextInt 18 (logheadNat 18 (logextInt 16 (logheadNat 16 c))) == c
  | .root =>
    slowPinFieldGood "root/radicand_shift_q" 46 (logheadNat 45 a) pre post &&
    Int.ofNat (logheadNat 45 a) == a
  | .divider =>
    let absA := a.natAbs
    let negBit : Nat := if a < 0 then 1 else 0
    let dbzBit : Nat := if logheadNat 64 b == 0 then 1 else 0
    slowPinFieldGood "divider/dividend_shift_q" 64 (logheadNat 64 (Int.ofNat absA)) pre post &&
    slowPinFieldGood "divider/divisor_q" 64 (logheadNat 64 b) pre post &&
    slowPinFieldGood "divider/negative_q" 1 negBit pre post &&
    slowPinFieldGood "divider/divide_by_zero_q" 1 dbzBit pre post &&
    (if negBit == 1 then -Int.ofNat (logheadNat 64 (Int.ofNat absA)) else Int.ofNat (logheadNat 64 (Int.ofNat absA))) == a &&
    Int.ofNat (logheadNat 64 b) == b
  | .unobserved _ => false

def classRecognizesOp (cls : IssueClass) (op : Op) : Bool :=
  match cls with
  | .fast    => [.copy, .embed, .lut, .add, .sub, .abs, .sat, .max, .signSelect, .winner].contains op
  | .general => [.mul, .mac, .msub].contains op
  | .trained => op == .mac
  | .divider => op == .div
  | .root    => op == .isqrt
  | .unobserved _ => false

def hwRecoverDestOfMask (mask : Nat) (pre : Array Bit4) : Option Addr :=
  match selectedDestLanes mask with
  | [laneIdx] =>
    match observerLanes[laneIdx]? with
    | some lane => laneAddress lane true pre
    | none => none
  | _ => none

/-- Recover the physical write destination address directly from `serviceNetlist`'s 27 core
    write-enable gates at `finalAge` and the selected lane's `wa` pins on `pre`
    (hardware-derived counterpart of `s14-recover-physical-destination` in `observer-lanes.lisp`). -/
def hwRecoverPhysicalDestination (pc ell i j k pos : Nat) (op : Op) (pre : Array Bit4) : Option Addr :=
  let finalAge := if op == .div || op == .isqrt then 127 else 7
  hwRecoverDestOfMask (hwFittedDestinationMask pc finalAge ell i j k pos) pre

def observedIssueArgs (roles : List ObserverRole) (fetched : List FetchedEntry)
    (iVal : Option Nat) (pre : Array Bit4) : Option (List (Option Addr × Int)) :=
  roles.mapM fun role =>
    match role with
    | .imm v => some (none, v)
    | .idxI  => iVal.map fun i => (none, Int.ofNat i)
    | .bank b =>
      match fetched.find? (fun f => f.bank == b) with
      | none => none
      | some f =>
        match f.addr, observerLanes[f.laneIdx]? with
        | some addr, some lane =>
          (laneWord lane false pre).map fun v => (some addr, v)
        | _, _ => none

def laneRowsToEvents (isWrite : Bool) (owner : Option Nat) (rows : List ActiveRow) : List Event :=
  rows.map fun r =>
    if r.unobsEn then .invalid "unobserved-enable"
    else match owner, r.addr, r.val with
      | some o, some a, some v => if isWrite then .write o a v else .read o a v
      | _, _, _ => .invalid (if isWrite then "unobserved-write" else "unobserved-read")

def issueClassesToEvents (classes : List IssueClass) (owner : Option Nat)
    (pcOpt ellOpt iOpt jOpt kOpt posOpt : Option Nat) (fetched : List FetchedEntry) (pre post : Array Bit4) : List Event :=
  if classes.isEmpty then []
  else
    let decOpt := pcOpt.bind hwDecodePc
    let dstOpt := do
      let pc ← pcOpt
      let ell ← ellOpt
      let i ← iOpt
      let j ← jOpt
      let k ← kOpt
      let pos ← posOpt
      let (op, _) ← decOpt
      hwRecoverPhysicalDestination pc ell i j k pos op pre
    classes.flatMap fun cls =>
      match owner, decOpt, dstOpt with
      | some o, some (op, roles), some dst =>
        if !classRecognizesOp cls op then [.invalid "unexpected-engine"]
        else match observedIssueArgs roles fetched iOpt pre with
        | none => [.invalid "missing-physical-fetch"]
        | some args =>
          if authenticateIssuePayload cls op args pre post then
            [.issue o op args dst]
          else
            [.invalid "physical-issue-payload-mismatch"]
      | _, _, _ => [.invalid "unobserved-issue"]

/-- **Full 47-Lane + Hardware-Derived Issue-Payload Board Observer** (exact Lean 4 counterpart of ACL2
    `s14-observe-verified-board-edge` in `ordered-observer.lisp` + `payload-observer.lisp`). -/
def observeBoardEdge (pre post : Array Bit4) (edge : Nat) (ghost : ObserverGhost) :
    EdgeRecord × ObserverGhost :=
  let rst := controlSample ":rst" pre
  let permit := controlSample ":permit" pre
  let done := controlSample ":done" pre
  let reply := controlSample ":respond" pre
  let busyPre := controlSample ":busy" pre
  let busyPost := controlSample ":busy" post
  let start := busyPre == some 0 && busyPost == some 1
  let pcOpt := controlSample ":pc" pre
  let ageOpt := controlSample ":age" pre
  let ellOpt := controlSample ":ell" pre
  let iOpt := controlSample ":i" pre
  let jOpt := controlSample ":j" pre
  let kOpt := controlSample ":k" pre
  let posOpt := controlSample ":pos" pre
  let roles := match pcOpt.bind hwDecodePc with
    | some (_, rs) => rs
    | none => []
  let reads := orderPhysicalReads roles (activePhysicalRows false pre post)
  let writes := activePhysicalRows true pre post
  let coreWrites := writes.filter (fun r => r.bank != ":tape")
  let tapeWrites := writes.filter (fun r => r.bank == ":tape")
  let classes := observedIssueClasses pre post
  let release := rst == some 0 || permit == some 0 || done == some 1
  let readHist := reads.map fun r => { bank := r.bank, laneIdx := r.laneIdx, addr := r.addr : FetchedEntry }
  let fetched := (if ageOpt == some 0 then [] else ghost.fetched) ++ readHist
  let nextGhost : ObserverGhost :=
    if release then ObserverGhost.empty
    else if start then { owner := some edge, fetched := [] }
    else { owner := ghost.owner, fetched := fetched }
  let rstEvs : List Event :=
    match rst with
    | some 0 => [.reset]
    | some 1 => []
    | _      => [.invalid "unobserved-reset"]
  let clrEvs : List Event :=
    match permit with
    | some 0 => [.invalidate edge]
    | some 1 => []
    | _      => [.invalid "unobserved-clear"]
  let readEvs := laneRowsToEvents false ghost.owner reads
  let issueEvs := issueClassesToEvents classes ghost.owner pcOpt ellOpt iOpt jOpt kOpt posOpt ghost.fetched pre post
  let writeEvs := laneRowsToEvents true ghost.owner coreWrites
  let winEvs : List Event :=
    if done == some 1 && (!tapeWrites.isEmpty || reply == some 1) then
      match ghost.owner, controlSample ":winner" pre with
      | some o, some w => [.read o (.scalar .winner) (Int.ofNat w)]
      | _, _ => [.invalid "unobserved-winner"]
    else []
  let tapeOwner := if done == some 1 then ghost.owner else some edge
  let tapeEvs := laneRowsToEvents true tapeOwner tapeWrites
  let strobeEvs : List Event :=
    if checkTerminalAliases physicalStrobeFields pre post then []
    else [.invalid "physical-issue-enable-mismatch"]
  let tx := observedUartTx post
  ({ uartTx := tx, events := rstEvs ++ clrEvs ++ readEvs ++ issueEvs ++ writeEvs ++ winEvs ++ tapeEvs ++ strobeEvs },
   nextGhost)

/-! ## Pure-Kernel Observer Theorems (Exact Counterparts of `ordered-observer.lisp` & `payload-observer.lisp`) -/

/-- Deduplicated first-reads filter (`s14-first-reads` in `ordered-observer.lisp`). -/
def firstReads : List Event → List Event → List Event
  | [], _ => []
  | e :: rest, seen =>
    if seen.contains e then firstReads rest seen
    else e :: firstReads rest (e :: seen)

theorem firstReads_not_mem_seen (expected seen : List Event) {e : Event} (h : seen.contains e = true) :
    (firstReads expected seen).contains e = false := by
  induction expected generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    unfold firstReads
    by_cases hx : seen.contains x = true
    · simp only [hx, ↓reduceIte]; exact ih seen h
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, List.contains_cons, Bool.or_eq_false_iff]
      constructor
      · cases hbeq : (e == x)
        · rfl
        · have heq : e = x := beq_iff_eq.mp hbeq
          subst heq; exact absurd h hx
      · exact ih (x :: seen) (by rw [List.contains_cons, h, Bool.or_true])

theorem firstReads_matchReads_with_history (expected seen : List Event) :
    tpV2MatchReads expected (firstReads expected seen) seen = true := by
  induction expected generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    unfold firstReads
    by_cases hx : seen.contains x = true
    · simp only [hx, ↓reduceIte]
      cases hfr : firstReads xs seen with
      | nil =>
        simp only [tpV2MatchReads, hx, Bool.true_and]
        have hrec := ih seen; rw [hfr] at hrec; exact hrec
      | cons o os =>
        simp only [tpV2MatchReads]
        have hnot := firstReads_not_mem_seen xs seen hx
        rw [hfr] at hnot
        simp only [List.contains_cons, Bool.or_eq_false_iff] at hnot
        have hne : (x == o) = false := hnot.1
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hx, Bool.true_and]
        have hrec := ih seen; rw [hfr] at hrec; exact hrec
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, tpV2MatchReads, beq_self_eq_true, ↓reduceIte]
      exact ih (x :: seen)

/-- **Exact Lean 4 counterpart of `s14-single-physical-fetch-per-identical-operand-satisfies-m1-v2`**:
    Deduplicating identical operand reads on a fetch cycle ALWAYS satisfies `tpV2EffectsOk`! -/
theorem firstReads_satisfies_tpV2EffectsOk (expected : List Event)
    (hbatch : tpV2ReadBatch expected = true) :
    tpV2EffectsOk expected (firstReads expected []) = true := by
  simp only [tpV2EffectsOk, hbatch, ↓reduceIte]
  exact firstReads_matchReads_with_history expected []

/-- **Exact Lean 4 counterpart of `s14-observer-qualified-reset-record`** (`ordered-observer.lisp` lines 163–173):
    Whenever `:rst = 0`, `:permit = 1`, `:done = 0`, `:uart = 1`, all 47 lanes are silent,
    no issue strobes fire, and the 4 strobe terminal aliases agree, `observeBoardEdge` emits
    `({ uartTx := some true, events := [.reset] }, ObserverGhost.empty)` from ANY ghost state! -/
theorem observeBoardEdge_reset_record (pre post : Array Bit4) (edge : Nat) (ghost : ObserverGhost)
    (hRst : controlSample ":rst" pre = some 0)
    (hPermit : controlSample ":permit" pre = some 1)
    (hDone : controlSample ":done" pre = some 0)
    (hTx : observedUartTx post = some true)
    (hNoReads : activePhysicalRows false pre post = [])
    (hNoWrites : activePhysicalRows true pre post = [])
    (hNoIssues : observedIssueClasses pre post = [])
    (hStrobes : checkTerminalAliases physicalStrobeFields pre post = true) :
    observeBoardEdge pre post edge ghost =
      ({ uartTx := some true, events := [.reset] }, ObserverGhost.empty) := by
  have hOrderNil : ∀ roles, orderPhysicalReads roles [] = [] := by
    intro roles; induction roles with | nil => rfl | cons _ _ ih => exact ih
  unfold observeBoardEdge
  simp only [hRst, hPermit, hDone, hTx, hNoReads, hNoWrites, hNoIssues, hStrobes, hOrderNil,
             ↓reduceIte, List.filter_nil, List.isEmpty_nil,
             List.map_nil, laneRowsToEvents, issueClassesToEvents, List.append_nil]
  rfl

/-- Fail-closed soundness: if `expected` contains no `.invalid` sentinel (true of every `tpCycle`
    output), then ANY `.invalid` event in `observed` is rejected by `tpV2EffectsOk`. -/
theorem tpV2MatchReads_rejects_invalid (expected observed seen : List Event)
    (hexp : ∀ e ∈ expected, ∀ tag, e ≠ .invalid tag)
    (hseen : ∀ e ∈ seen, ∀ tag, e ≠ .invalid tag)
    {tag : String} (hinv : .invalid tag ∈ observed) :
    tpV2MatchReads expected observed seen = false := by
  induction expected generalizing observed seen with
  | nil =>
    cases observed with
    | nil => cases hinv
    | cons _ _ => rfl
  | cons e es ih =>
    cases observed with
    | nil => cases hinv
    | cons o os =>
      unfold tpV2MatchReads
      by_cases heo : (e == o) = true
      · have heq : e = o := beq_iff_eq.mp heo
        subst heq
        simp only [heo, ↓reduceIte]
        rcases List.mem_cons.mp hinv with h1 | h2
        · exact absurd h1.symm (hexp e (by simp) tag)
        · exact ih os (e :: seen) (fun x hx => hexp x (by simp [hx]))
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact hexp x (by simp); exact hseen x h') h2
      · simp only [heo, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_false_iff]
        right
        exact ih (o :: os) seen (fun x hx => hexp x (by simp [hx])) hseen hinv

theorem tpV2EffectsOk_rejects_invalid (expected observed : List Event)
    (hexp : ∀ e ∈ expected, ∀ tag, e ≠ .invalid tag)
    {tag : String} (hinv : .invalid tag ∈ observed) :
    tpV2EffectsOk expected observed = false := by
  unfold tpV2EffectsOk
  split
  · exact tpV2MatchReads_rejects_invalid expected observed [] hexp (fun _ h => by cases h) hinv
  · cases hbeq : (expected == observed)
    · rfl
    · have heq : expected = observed := beq_iff_eq.mp hbeq
      subst heq
      exact absurd rfl (hexp (.invalid tag) hinv tag)

end Stories260k.Observer
