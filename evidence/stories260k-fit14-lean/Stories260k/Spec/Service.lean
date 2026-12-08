/-
  Exact Lean 4 counterpart of `evidence/stories260k-fit14/sources/service.lisp`:
  UART RX/TX framing, CRC-8, APPEND/STEP/CLEAR command parser, and cycle-by-cycle
  reference service `tpCycle`.
-/

import Stories260k.Spec.Program

namespace Stories260k.Spec

def tpContext : Nat := 128
def tpBitClocks : Nat := 234

def tpCrcBits : Nat → Nat → Nat
  | 0, v => v
  | n + 1, v =>
    let shifted := (v <<< 1) &&& 255
    let next := if v.testBit 7 then shifted ^^^ 7 else shifted
    tpCrcBits n next

def tpCrc (bytes : List Nat) (acc : Nat) : Nat :=
  bytes.foldl (fun a b => tpCrcBits 8 (a ^^^ b)) acc

def tpFrame (magic code tok : Nat) : List Nat :=
  let head := [magic, code, tok % 256, tok / 256]
  head ++ [tpCrc head 0]

inductive RxMode where
  | idle | start | data | stop
  deriving DecidableEq, Repr, BEq

structure RxState where
  rxMeta : Bool
  sync   : Bool
  mode   : RxMode
  left   : Nat
  bit    : Nat
  data   : Nat
  byte   : Option Nat
  deriving DecidableEq, Repr, BEq

def tpRxReset : RxState :=
  { rxMeta := true, sync := true, mode := .idle, left := 0, bit := 0, data := 0, byte := none }

def tpRx (pin : Bool) (rx : RxState) : RxState :=
  let sample := rx.sync
  let (mode', left', bit', data', byte') :=
    match rx.mode with
    | .idle =>
      if sample then (.idle, 0, 0, 0, none)
      else (.start, tpBitClocks / 2 - 1, 0, 0, none)
    | _ =>
      if rx.left > 0 then (rx.mode, rx.left - 1, rx.bit, rx.data, none)
      else match rx.mode with
      | .start =>
        if sample then (.idle, 0, 0, 0, none)
        else (.data, tpBitClocks - 1, 0, 0, none)
      | .data =>
        let nextData := rx.data + (if sample then (1 <<< rx.bit) else 0)
        if rx.bit == 7 then (.stop, tpBitClocks - 1, rx.bit + 1, nextData, none)
        else (.data, tpBitClocks - 1, rx.bit + 1, nextData, none)
      | .stop =>
        (.idle, 0, 0, 0, if sample then some rx.data else none)
      | .idle => (.idle, 0, 0, 0, none)
  { rxMeta := pin, sync := rx.rxMeta, mode := mode', left := left', bit := bit', data := data', byte := byte' }

def tpPacket (byte : Option Nat) (partial_ : List Nat) : Option (List Nat) × List Nat :=
  match byte with
  | none => (none, partial_)
  | some b =>
    if partial_.isEmpty && b != 0xA5 then (none, [])
    else if partial_.length == 4 then (some (partial_ ++ [b]), [])
    else (none, partial_ ++ [b])

inductive CmdKind where
  | append | step | clear | malformed
  deriving DecidableEq, Repr, BEq

def tpKind (frame : Option (List Nat)) : Option CmdKind :=
  match frame with
  | none => none
  | some fs =>
    let b1 := fs.getD 1 0
    let b3 := fs.getD 3 0
    let b4 := fs.getD 4 0
    if tpCrc (fs.take 4) 0 != b4 || b3 > 15 || b1 > 2 then
      some .malformed
    else match b1 with
    | 0 => some .append
    | 1 => some .step
    | _ => some .clear

def tpToken (frame : Option (List Nat)) : Nat :=
  match frame with
  | none => 0
  | some fs => fs.getD 2 0 + 256 * fs.getD 3 0

structure TxState where
  bytes : List Nat
  clock : Nat
  deriving DecidableEq, Repr, BEq

def tpTxPin (tx : Option TxState) : Bool :=
  match tx with
  | none => true
  | some t =>
    match t.bytes with
    | [] => true
    | b :: _ =>
      let bit := t.clock / tpBitClocks
      if bit == 0 then false
      else if bit ≤ 8 then b.testBit (bit - 1)
      else true

def tpTxAdvance (tx : Option TxState) : Option TxState :=
  match tx with
  | none => none
  | some t =>
    match t.bytes with
    | [] => none
    | _ :: rest =>
      if t.clock < 10 * tpBitClocks then some { t with clock := t.clock + 1 }
      else match rest with
      | [] => none
      | _  => some { bytes := rest, clock := 0 }

/-- Monitored service event on one rising edge (exact match to `service.lisp`).
    `invalid` is a fail-closed sentinel emitted only by the hardware observer on X/Z
    or payload/strobe mismatches; `tpCycle` never emits `invalid`, so any `invalid`
    event is guaranteed to fail `tpV2EffectsOk`. -/
inductive Event where
  | reset
  | invalidate (edge : Nat)
  | read  (owner : Nat) (addr : Addr) (val : Int)
  | issue (owner : Nat) (op : Op) (args : List (Option Addr × Int)) (dst : Addr)
  | write (owner : Nat) (dst : Addr) (val : Int)
  | invalid (tag : String)
  deriving DecidableEq, Repr

structure ServiceState where
  rx      : RxState
  tx      : Option TxState
  partial_ : List Nat
  tape    : List Nat
  cached  : Nat
  ram     : RamState
  plan    : List Block
  index   : Nat
  age     : Nat
  owner   : Nat
  txn     : Option Transaction

def tpReset : ServiceState :=
  { rx := tpRxReset
    tx := none
    partial_ := []
    tape := []
    cached := 0
    ram := RamState.empty
    plan := []
    index := 0
    age := 0
    owner := 0
    txn := none }

def tpReply (kind tok : Nat) (s : ServiceState) : ServiceState :=
  { s with partial_ := [], tx := some { bytes := tpFrame 0x5A kind tok, clock := 0 } }

def tpSlot (op : Op) : Nat :=
  match op with
  | .isqrt | .div => 128
  | _ => 8

def tpReads (args : List (Option Addr × Int)) (owner : Nat) : List Event :=
  args.filterMap fun (oa, val) =>
    match oa with
    | none => none
    | some a => some (.read owner a val)

def tpEngine (rom : RomFn) (s : ServiceState) :
    ServiceState × List Event × Option (List Nat × Nat) :=
  match s.plan with
  | [] => (s, [], none)
  | block :: restPlan =>
    let tx :=
      if s.age == 0 then tpTransaction (tpDecode block s.index) s.ram rom s.tape
      else s.txn.getD { op := .copy, args := [], dst := .scalar .a, val := 0 }
    let indexed := tx.op == .embed || tx.op == .lut
    let lastp := s.age == tpSlot tx.op - 1
    let endBlock := s.index + 1 == tpCount block
    let done := lastp && endBlock && restPlan.isEmpty
    let events :=
      if s.age == 0 then
        tpReads (if indexed then tx.args.dropLast else tx.args) s.owner
      else if s.age == 1 && indexed then
        tpReads (match tx.args.getLast? with | some x => [x] | none => []) s.owner
      else if s.age == 2 then
        [.issue s.owner tx.op tx.args tx.dst]
      else if lastp then
        [.write s.owner tx.dst tx.val]
      else
        []
    let s1 := if s.age == 0 then { s with txn := some tx } else s
    if !lastp then
      ({ s1 with age := s.age + 1 }, events, none)
    else
      let ram' := s.ram.write tx.dst tx.val
      let s2 := { s1 with
        ram := ram'
        index := if endBlock then 0 else s.index + 1
        plan := if endBlock then restPlan else s.plan
        age := 0 }
      if !done then
        (s2, events, none)
      else
        let ans := (tpRead (.scalar .winner) ram' rom s.tape).toNat
        let s3 := tpReply 0x81 ans { s2 with cached := s.tape.length, tape := s.tape ++ [ans] }
        let extra := [.read s.owner (.scalar .winner) (Int.ofNat ans),
                      .write s.owner (.idx1 .tape s.tape.length) (Int.ofNat ans)]
        (s3, events ++ extra, some (s.tape, ans))

def tpDispatch (rom : RomFn) (packet : Option (List Nat)) (edge : Nat) (s : ServiceState) :
    ServiceState × List Event × Option (List Nat × Nat) :=
  let op := tpKind packet
  let tok := tpToken packet
  let busy := !s.plan.isEmpty
  match op with
  | some .clear =>
    if tok == 0 then
      (tpReply 0x82 0 { tpReset with rx := s.rx }, [.invalidate edge], none)
    else if busy then
      tpEngine rom s
    else
      (tpReply 0xC2 0 s, [], none)
  | _ =>
    if busy then
      tpEngine rom s
    else match op with
    | none => (s, [], none)
    | some .malformed => (tpReply 0xCF 0 s, [], none)
    | some .append =>
      if tok < 512 && s.tape.length < tpContext then
        (tpReply 0x80 0 { s with tape := s.tape ++ [tok] },
         [.write edge (.idx1 .tape s.tape.length) (Int.ofNat tok)], none)
      else
        (tpReply 0xC0 0 s, [], none)
    | some .step =>
      if tok == 0 && !s.tape.isEmpty && s.tape.length ≤ tpContext then
        let start := s.cached
        ({ s with plan := tpPlan start (s.tape.length - start), index := 0, age := 0, owner := edge }, [], none)
      else
        (tpReply 0xC1 0 s, [], none)
    | some .clear => (tpReply 0xC2 0 s, [], none)

/-- One rising-edge cycle of the reference service (`pins = (reset_n, uart_rx)`). -/
def tpCycle (pins : Bool × Bool) (edge : Nat) (rom : RomFn) (s : ServiceState) :
    ServiceState × List Event × Option (List Nat × Nat) :=
  if !pins.1 then
    (tpReset, [.reset], none)
  else
    let byte := s.rx.byte
    let s1 := { s with rx := tpRx pins.2 s.rx }
    if s1.tx.isSome then
      ({ s1 with tx := tpTxAdvance s1.tx }, [], none)
    else
      let (packet, partial_') := tpPacket byte s1.partial_
      tpDispatch rom packet edge { s1 with partial_ := partial_' }

end Stories260k.Spec
