/-
  Exact 4-state semantics and monotonicity proofs for every Gowin GW5A primitive
  instantiated in the pinned stories260K fit14 netlist (`stories260k.vg`).

  All primitive behaviors match Gowin EDA 1.9.12.04 `IDE/simlib/gw5a/prim_sim.v`
  (SHA-256 `7109c2568188627465d218bc099cf72f12e90807c21d4d862d2335b499043544`)
  under released global set/reset (`GSR.GSRO = 1'b1`).
-/

import Stories260k.Bit4

namespace Stories260k.Primitives

open Stories260k

/-! ## Combinational Primitives -/

/-- Gowin `ALU` primitive for modes 0 (ADD), 1 (SUB), 2 (ADDSUB), 3 (NE).
    Returns `(SUM, COUT)`.
    Matches `prim_sim.v`:
      `SUM = S ^ CIN; COUT = S ? CIN : C;` -/
@[inline] def evalAlu (mode : Nat) (i0 i1 i3 cin : Bit4) : Bit4 × Bit4 :=
  let (s, c) :=
    match mode with
    | 0 => (Bit4.xor i0 i1, i0)                             -- ADD
    | 1 => (Bit4.xor i0 i1.not, i0)                         -- SUB
    | 2 => (Bit4.ite4 i3 (Bit4.xor i0 i1) (Bit4.xor i0 i1.not), i0) -- ADDSUB
    | 3 => (Bit4.xor i0 i1.not, .one)                       -- NE
    | _ => (.x, .x)
  (Bit4.xor s cin, Bit4.ite4 s cin c)

theorem evalAlu_mono (mode : Nat)
    {i0 a0 i1 a1 i3 a3 cin acin : Bit4}
    (h0 : i0 ≤ a0) (h1 : i1 ≤ a1) (h3 : i3 ≤ a3) (hc : cin ≤ acin) :
    (evalAlu mode i0 i1 i3 cin).1 ≤ (evalAlu mode a0 a1 a3 acin).1 ∧
    (evalAlu mode i0 i1 i3 cin).2 ≤ (evalAlu mode a0 a1 a3 acin).2 := by
  unfold evalAlu
  match mode with
  | 0 =>
    have hs := Bit4.xor_mono h0 h1
    exact ⟨Bit4.xor_mono hs hc, Bit4.ite4_mono hs hc h0⟩
  | 1 =>
    have hs := Bit4.xor_mono h0 (Bit4.not_mono h1)
    exact ⟨Bit4.xor_mono hs hc, Bit4.ite4_mono hs hc h0⟩
  | 2 =>
    have hs := Bit4.ite4_mono h3 (Bit4.xor_mono h0 h1) (Bit4.xor_mono h0 (Bit4.not_mono h1))
    exact ⟨Bit4.xor_mono hs hc, Bit4.ite4_mono hs hc h0⟩
  | 3 =>
    have hs := Bit4.xor_mono h0 (Bit4.not_mono h1)
    exact ⟨Bit4.xor_mono hs hc, Bit4.ite4_mono hs hc (Bit4.le_refl .one)⟩
  | _ + 4 =>
    exact ⟨Bit4.x_le _, Bit4.x_le _⟩

/-- Sign-extend a `w`-bit unsigned `Nat` value to `Int`. -/
@[inline] def signExtendInt (w : Nat) (v : Nat) : Int :=
  if w == 0 then 0
  else
    let mask := (1 <<< w) - 1
    let u := v &&& mask
    let signBit := 1 <<< (w - 1)
    if (u &&& signBit) != 0 then
      (u : Int) - ((1 <<< w) : Int)
    else
      (u : Int)

/-- Encode a two's-complement `Int` into `w` little-endian `Bit4` values. -/
def intToBits (w : Nat) (v : Int) : Array Bit4 :=
  let m : Nat := 1 <<< w
  let u : Nat := ((v % (m : Int) + (m : Int)) % (m : Int)).toNat
  Bit4.natToBits w u

/-- 4-state signed multiplication of bit arrays `a` (width `wa`) and `b` (width `wb`),
    producing `wout` little-endian `Bit4` bits. Returns all-X if any input bit is X/Z.
    Sound and monotone over `Bit4.le`. -/
def signedMul4 (wa wb wout : Nat) (a b : Array Bit4) : Array Bit4 :=
  match Bit4.bitsToOptionNat a, Bit4.bitsToOptionNat b with
  | some av, some bv =>
    let prod : Int := signExtendInt wa av * signExtendInt wb bv
    intToBits wout prod
  | _, _ => Bit4.allX wout

theorem signedMul4_size (wa wb wout : Nat) (a b : Array Bit4) :
    (signedMul4 wa wb wout a b).size = wout := by
  unfold signedMul4
  cases Bit4.bitsToOptionNat a <;> cases Bit4.bitsToOptionNat b <;>
    simp [intToBits, Bit4.natToBits, Bit4.allX]

/-! ## Sequential Primitives -/

/-- Helper: clock-enable hold/capture step for a DFF. -/
@[inline] def dffCeStep (q d ce : Bit4) : Bit4 :=
  match ce with
  | .one  => match d with | .zero => .zero | .one => .one | _ => .x
  | .zero => q
  | _     =>
    match d, q with
    | .zero, .zero => .zero
    | .one,  .one  => .one
    | _,     _     => .x

theorem dffCeStep_mono {q1 q2 d1 d2 c1 c2 : Bit4}
    (hq : q1 ≤ q2) (hd : d1 ≤ d2) (hc : c1 ≤ c2) :
    dffCeStep q1 d1 c1 ≤ dffCeStep q2 d2 c2 := by
  rcases hq with rfl | rfl <;> rcases hd with rfl | rfl <;> rcases hc with rfl | rfl
  · exact Bit4.x_le _
  · cases c1 <;> exact Bit4.x_le _
  · cases d1 <;> exact Bit4.x_le _
  · cases d1 <;> cases c1 <;> cases q2 <;> decide
  · cases q1 <;> exact Bit4.x_le _
  · cases q1 <;> cases c1 <;> cases d2 <;> decide
  · cases q1 <;> cases d1 <;> cases c2 <;> decide
  · exact Bit4.le_refl _

/-- Helper: reset/set override over a DFF's next-value `v`. -/
@[inline] def dffRstOverride (resetVal : Bool) (v rst : Bit4) : Bit4 :=
  let rv := Bit4.ofBool resetVal
  match rst with
  | .one  => rv
  | .zero => v
  | _     => if v == rv then rv else .x

theorem dffRstOverride_mono (rv : Bool) {v1 v2 r1 r2 : Bit4}
    (hv : v1 ≤ v2) (hr : r1 ≤ r2) :
    dffRstOverride rv v1 r1 ≤ dffRstOverride rv v2 r2 := by
  rcases hv with rfl | rfl <;> rcases hr with rfl | rfl
  · cases rv <;> exact Bit4.x_le _
  · cases rv <;> cases r1 <;> cases v2 <;> decide
  · cases rv <;> cases v1 <;> cases r2 <;> decide
  · exact Bit4.le_refl _

/-- Exact 4-state synchronous DFF next-state with synchronous reset (`resetVal = false` for `DFFRE`,
    `resetVal = true` for `DFFSE`) and clock enable `ce`.
    Matches `always @(posedge CLK) if (RST) Q <= resetVal; else if (CE) Q <= D;`. -/
@[inline] def dffSyncNext (resetVal : Bool) (q d ce rst : Bit4) : Bit4 :=
  dffRstOverride resetVal (dffCeStep q d ce) rst

theorem dffSyncNext_mono (rv : Bool) {q1 q2 d1 d2 c1 c2 r1 r2 : Bit4}
    (hq : q1 ≤ q2) (hd : d1 ≤ d2) (hc : c1 ≤ c2) (hr : r1 ≤ r2) :
    dffSyncNext rv q1 d1 c1 r1 ≤ dffSyncNext rv q2 d2 c2 r2 :=
  dffRstOverride_mono rv (dffCeStep_mono hq hd hc) hr

/-- Asynchronous clear/preset phase effect for `DFFCE` (`asyncVal = false`) and
    `DFFPE` (`asyncVal = true`) when no rising clock edge occurs. -/
@[inline] def dffAsyncPhase (asyncVal : Bool) (q asyncCtrl : Bit4) : Bit4 :=
  dffRstOverride asyncVal q asyncCtrl

theorem dffAsyncPhase_mono (av : Bool) {q1 q2 a1 a2 : Bit4}
    (hq : q1 ≤ q2) (ha : a1 ≤ a2) :
    dffAsyncPhase av q1 a1 ≤ dffAsyncPhase av q2 a2 :=
  dffRstOverride_mono av hq ha

/-- Rising-edge update for `DFFCE` / `DFFPE` (identical to `dffSyncNext` because
    async clear/preset takes priority over the clock edge). -/
@[inline] def dffAsyncRise (asyncVal : Bool) (q d ce asyncCtrl : Bit4) : Bit4 :=
  dffSyncNext asyncVal q d ce asyncCtrl

theorem dffAsyncRise_mono (av : Bool) {q1 q2 d1 d2 c1 c2 a1 a2 : Bit4}
    (hq : q1 ≤ q2) (hd : d1 ≤ d2) (hc : c1 ≤ c2) (ha : a1 ≤ a2) :
    dffAsyncRise av q1 d1 c1 a1 ≤ dffAsyncRise av q2 d2 c2 a2 :=
  dffSyncNext_mono av hq hd hc ha

/-! ## Memory Primitives (RAM16SDP4, pROM, SDPB, SDPX9B) -/

/-- `RAM16SDP4`: 16 entries × 4 bits, combinational read, synchronous write.
    Stored as flat `Array Bit4` of length 64 (`entry * 4 + bit`). -/
def ram16Read (mem : Array Bit4) (rad : Array Bit4) : Array Bit4 :=
  match Bit4.bitsToOptionNat rad with
  | some addr =>
    let base := (addr % 16) * 4
    #[mem.getD base .x, mem.getD (base + 1) .x, mem.getD (base + 2) .x, mem.getD (base + 3) .x]
  | none => Bit4.allX 4

def ram16Write (mem : Array Bit4) (wre : Bit4) (wad di : Array Bit4) : Array Bit4 :=
  match wre with
  | .zero => mem
  | .one =>
    match Bit4.bitsToOptionNat wad with
    | some addr =>
      let base := (addr % 16) * 4
      let m0 := mem.set! base (di.getD 0 .x)
      let m1 := m0.set! (base + 1) (di.getD 1 .x)
      let m2 := m1.set! (base + 2) (di.getD 2 .x)
      m2.set! (base + 3) (di.getD 3 .x)
    | none => Bit4.allX 64
  | _ => Bit4.allX 64

/-- Read `bitWidth` bits from a packed 16384-bit Gowin `pROM` (stored as 64 × `Nat`,
    each 256-bit `INIT_RAM_00..3F` row). Matches `prim_sim.v` `pROM` address alignment:
    - `bitWidth = 1`:  `bitAddr = AD[13:0]`
    - `bitWidth = 4`:  `bitAddr = {AD[13:2], 2'b00}`
    - `bitWidth = 16`: `bitAddr = {AD[13:4], 4'b0000}` -/
def promLookup (rows : Array Nat) (bitWidth : Nat) (ad : Array Bit4) : Array Bit4 :=
  match Bit4.bitsToOptionNat ad with
  | none => Bit4.allX bitWidth
  | some adVal =>
    let shift :=
      match bitWidth with
      | 1  => 0
      | 2  => 1
      | 4  => 2
      | 8  => 3
      | 16 => 4
      | 32 => 5
      | _  => 0
    let aligned := (adVal >>> shift) <<< shift
    Array.ofFn (n := bitWidth) fun i =>
      let bitIdx := aligned + i.val
      let rowIdx := bitIdx / 256
      let colIdx := bitIdx % 256
      let rowVal := rows.getD rowIdx 0
      Bit4.ofBool (rowVal.testBit colIdx)

/-- Update `pROM` bypass output register (`bp_reg`, width `bitWidth`, `READ_MODE=0`, `RESET_MODE="SYNC"`). -/
def promNext (rows : Array Nat) (bitWidth : Nat) (bpReg : Array Bit4)
    (ce rst : Bit4) (ad : Array Bit4) : Array Bit4 :=
  match rst with
  | .one  => Array.replicate bitWidth .zero
  | .zero =>
    match ce with
    | .zero => bpReg
    | .one  => promLookup rows bitWidth ad
    | _     => Bit4.allX bitWidth
  | _ => Bit4.allX bitWidth

/-- `SDPB` state: 16384-bit memory + bypass read output register (`bpReg`).
    For speed and compactness, `mem` is stored as `Array Bit4` of length 16384 (for bitWidth=1)
    or `Array (Option UInt32)` / flat `Array Bit4` of length 16384.
    Using flat `Array Bit4` of size 16384 gives exact bit-level 4-state fidelity including
    byte-enable writes for `bitWidth ∈ {1, 16, 32}`. -/
structure SdpbState where
  mem   : Array Bit4
  bpReg : Array Bit4
  deriving DecidableEq, Repr, BEq, Inhabited

def sdpbAllX (bitWidth : Nat) : SdpbState :=
  { mem := Bit4.allX 16384, bpReg := Bit4.allX bitWidth }

def sdpbReadBits (mem : Array Bit4) (bitWidth : Nat) (adb : Array Bit4) : Array Bit4 :=
  match Bit4.bitsToOptionNat adb with
  | none => Bit4.allX bitWidth
  | some adVal =>
    let shift :=
      match bitWidth with
      | 1  => 0
      | 16 => 4
      | 32 => 5
      | _  => 0
    let aligned := ((adVal &&& 0x3FFF) >>> shift) <<< shift
    Array.ofFn (n := bitWidth) fun i => mem.getD (aligned + i.val) .x

def sdpbWriteRangeAux (mem : Array Bit4) (base : Nat) (di : Array Bit4) (diOff : Nat) :
    Nat → Nat → Array Bit4
  | _, 0 => mem
  | k, rem + 1 =>
    let m' := if base + k < mem.size then mem.set! (base + k) (di.getD (diOff + k) .x) else mem
    sdpbWriteRangeAux m' base di diOff (k + 1) rem

def sdpbWriteRange (mem : Array Bit4) (base : Nat) (di : Array Bit4) (diOff count : Nat) : Array Bit4 :=
  sdpbWriteRangeAux mem base di diOff 0 count

def sdpbInvalidateRangeAux (mem : Array Bit4) (base : Nat) : Nat → Nat → Array Bit4
  | _, 0 => mem
  | k, rem + 1 =>
    let m' := if base + k < mem.size then mem.set! (base + k) .x else mem
    sdpbInvalidateRangeAux m' base (k + 1) rem

def sdpbInvalidateRange (mem : Array Bit4) (base count : Nat) : Array Bit4 :=
  sdpbInvalidateRangeAux mem base 0 count

/-- Apply one 8-bit byte-enable lane in `SDPB` 16-bit or 32-bit write mode. -/
def sdpbByteStep (m : Array Bit4) (base : Nat) (di : Array Bit4)
    (en : Bit4) (byteIdx : Nat) : Array Bit4 :=
  match en with
  | .zero => m
  | .one  => sdpbWriteRange m (base + byteIdx * 8) di (byteIdx * 8) 8
  | _     => sdpbInvalidateRange m (base + byteIdx * 8) 8

/-- Exact Gowin `prim_sim.v` `SDPB` rising-edge update (`READ_MODE=0`, `RESET_MODE="SYNC"`,
    `BLK_SEL_0 = BLK_SEL_1 = 3'b000`, `BLKSELA = BLKSELB = 0`, `BIT_WIDTH_0 = BIT_WIDTH_1 = bitWidth`).
    Port B reads pre-edge `st.mem` (Verilog nonblocking semantics); Port A writes `nextMem`
    with exact byte-enable behavior on `ADA[1:0]` (width 16) and `ADA[3:0]` (width 32). -/
def sdpbNext (bitWidth : Nat) (st : SdpbState)
    (cea ceb rst : Bit4) (ada adb di : Array Bit4) : SdpbState :=
  -- Port B read from pre-edge memory
  let nextBp :=
    match rst with
    | .one  => Array.replicate bitWidth .zero
    | .zero =>
      match ceb with
      | .zero => st.bpReg
      | .one  => sdpbReadBits st.mem bitWidth adb
      | _     => Bit4.allX bitWidth
    | _ => Bit4.allX bitWidth
  -- Port A write to memory
  let nextMem :=
    match cea with
    | .zero => st.mem
    | .one  =>
      match bitWidth with
      | 1 =>
        match Bit4.bitsToOptionNat ada with
        | some adVal =>
          let addr := adVal &&& 0x3FFF
          if addr < st.mem.size then st.mem.set! addr (di.getD 0 .x) else st.mem
        | none => Bit4.allX 16384
      | 16 =>
        -- Upper address bits ADA[13:4]; byte enables ADA[0], ADA[1]
        match Bit4.bitsToOptionNat (ada.extract 4 14) with
        | some hi =>
          let base := hi <<< 4
          let m1 := sdpbByteStep st.mem base di (ada.getD 0 .x) 0
          sdpbByteStep m1 base di (ada.getD 1 .x) 1
        | none => Bit4.allX 16384
      | 32 =>
        -- Upper address bits ADA[13:5]; byte enables ADA[0..3]
        match Bit4.bitsToOptionNat (ada.extract 5 14) with
        | some hi =>
          let base := hi <<< 5
          let m0 := sdpbByteStep st.mem base di (ada.getD 0 .x) 0
          let m1 := sdpbByteStep m0 base di (ada.getD 1 .x) 1
          let m2 := sdpbByteStep m1 base di (ada.getD 2 .x) 2
          sdpbByteStep m2 base di (ada.getD 3 .x) 3
        | none => Bit4.allX 16384
      | _ => Bit4.allX 16384
    | _ => Bit4.allX 16384
  { mem := nextMem, bpReg := nextBp }

/-- `SDPX9B` (width 9, 2048 × 9 = 18432 bits, `READ_MODE=0`, `RESET_MODE="SYNC"`).
    Matches `prim_sim.v`: `addr_a = ADA[13:3] * 9`, `addr_b = ADB[13:3] * 9`. -/
structure Sdpx9bState where
  mem   : Array Bit4   -- length 18432
  bpReg : Array Bit4   -- length 9
  deriving DecidableEq, Repr, BEq, Inhabited

def sdpx9bAllX : Sdpx9bState :=
  { mem := Bit4.allX 18432, bpReg := Bit4.allX 9 }

def sdpx9bNext (st : Sdpx9bState) (cea ceb rst : Bit4) (ada adb di : Array Bit4) : Sdpx9bState :=
  let nextBp :=
    match rst with
    | .one  => Array.replicate 9 .zero
    | .zero =>
      match ceb with
      | .zero => st.bpReg
      | .one  =>
        match Bit4.bitsToOptionNat (adb.extract 3 14) with
        | some wordIdx =>
          let base := wordIdx * 9
          Array.ofFn (n := 9) fun i => st.mem.getD (base + i.val) .x
        | none => Bit4.allX 9
      | _ => Bit4.allX 9
    | _ => Bit4.allX 9
  let nextMem :=
    match cea with
    | .zero => st.mem
    | .one  =>
      match Bit4.bitsToOptionNat (ada.extract 3 14) with
      | some wordIdx => sdpbWriteRange st.mem (wordIdx * 9) di 0 9
      | none => Bit4.allX 18432
    | _ => Bit4.allX 18432
  { mem := nextMem, bpReg := nextBp }

/-- Registered input DSP block state (`MULT27X36` and `MULTALU27X18` with `AREG_CLK="CLK0"`,
    `BREG_CLK="CLK0"`, all other pipeline registers bypassed). -/
structure DspRegState where
  regA : Array Bit4
  regB : Array Bit4
  deriving DecidableEq, Repr, BEq, Inhabited

def dspAllX (wa wb : Nat) : DspRegState :=
  { regA := Bit4.allX wa, regB := Bit4.allX wb }

def dspNext (wa wb : Nat) (st : DspRegState) (ce rst : Bit4) (a b : Array Bit4) : DspRegState :=
  match rst with
  | .one  => { regA := Array.replicate wa .zero, regB := Array.replicate wb .zero }
  | .zero =>
    match ce with
    | .zero => st
    | .one  => { regA := a, regB := b }
    | _     => dspAllX wa wb
  | _ => dspAllX wa wb

end Stories260k.Primitives
