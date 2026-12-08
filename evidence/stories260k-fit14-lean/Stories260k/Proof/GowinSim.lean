/-
  Exact Gowin `prim_sim.v` 4-State Semantics & Pure-Lean One-Way Simulation Theorem.

  Closes Gap 1 (primitive 4-state fidelity):
  In Gowin's `prim_sim.v` under IEEE Verilog semantics, `if (cond)` executes the `then`
  branch ONLY when `cond === 1'b1` and takes the `else` (hold) branch on `0`, `X`, or `Z`,
  and an X-indexed array write `mem[WAD] <= DI` is a no-op (holds `mem`).
  In particular, for `RAM16SDP4` with `WRE = X`, Gowin's `prim_sim.v` holds `mem`
  (reading back `0000` on zero-initialized RAM), whereas `Primitives.ram16Write`
  conservatively smears `Bit4.allX 64`.

  Because conservative `X`-smearing is strictly below holding in the `Bit4.le` information
  order (`Bit4.x ≤ b`), EVERY primitive satisfies `prim_lean ≤ prim_gowin` unconditionally.
  Composed with `Monotonicity.evalObservedRise_mono`, this yields the pure-Lean one-way
  simulation theorem (`evalObservedRise_simulates_gowin`, using ONLY standard Lean axioms):
    `StateLe sL sG → StateShape net sG →`
    `  StateLe rL.1 rG.1 ∧ Bit4.arrayLe rL.2.1 rG.2.1 ∧ Bit4.arrayLe rL.2.2 rG.2.2`
  which transfers ALL post-reset safety and `tpV2Matches` trace refinement theorems
  from `evalObservedRise` directly to exact Gowin `prim_sim.v` semantics
  (`evalObservedRiseGowin`)!
-/

import Stories260k.Bit4
import Stories260k.Primitives
import Stories260k.Netlist
import Stories260k.Proof.Monotonicity

namespace Stories260k.Proof.GowinSim

open Stories260k
open Stories260k.Primitives
open Stories260k.Netlist
open Stories260k.Proof.Monotonicity

/-! ## 1. Exact Gowin `prim_sim.v` Sequential Primitives (IEEE Verilog `if (cond)` Semantics) -/

@[inline] def dffRstOverrideGowin (rstVal : Bool) (q rst : Bit4) : Bit4 :=
  match rst with
  | .one => Bit4.ofBool rstVal
  | _    => q

@[inline] def dffCeStepGowin (q d ce : Bit4) : Bit4 :=
  match ce with
  | .one => d
  | _    => q

@[inline] def dffSyncNextGowin (rstVal : Bool) (q d ce rst : Bit4) : Bit4 :=
  dffRstOverrideGowin rstVal (dffCeStepGowin q d ce) rst

@[inline] def dffAsyncPhaseGowin (asyncVal : Bool) (q asyncCtrl : Bit4) : Bit4 :=
  dffRstOverrideGowin asyncVal q asyncCtrl

@[inline] def dffAsyncRiseGowin (asyncVal : Bool) (q d ce asyncCtrl : Bit4) : Bit4 :=
  dffSyncNextGowin asyncVal q d ce asyncCtrl

/-- Exact Gowin `prim_sim.v` `RAM16SDP4` write: `if (WRE)` writes ONLY on `WRE = .one`
    and binary `WAD`; holds `mem` on `WRE ∈ {.zero, .x, .z}` or X/Z `WAD`. -/
def ram16WriteGowin (mem : Array Bit4) (wre : Bit4) (wad di : Array Bit4) : Array Bit4 :=
  match wre with
  | .one =>
    match Bit4.bitsToOptionNat wad with
    | some addr =>
      let base := (addr % 16) * 4
      let m0 := mem.set! base (di.getD 0 .x)
      let m1 := m0.set! (base + 1) (di.getD 1 .x)
      let m2 := m1.set! (base + 2) (di.getD 2 .x)
      m2.set! (base + 3) (di.getD 3 .x)
    | none => mem
  | _ => mem

/-- Gowin `prim_sim.v` address-alignment shift for `pROM` / `SDPB` data widths. -/
@[inline] def bramAlignShift (bitWidth : Nat) : Nat :=
  match bitWidth with
  | 1  => 0
  | 2  => 1
  | 4  => 2
  | 8  => 3
  | 16 => 4
  | 32 => 5
  | _  => 0

/-- Exact Gowin `prim_sim.v` `pROM` combinational address lookup:
    aligns the address FIRST (`{AD[13:shift], shift'b0}`), ignoring unused low `AD[shift-1:0]`
    bits even when those low bits are `X`/`Z` (matching `prim_sim.v` lines 121-145). -/
def promLookupGowin (rows : Array Nat) (bitWidth : Nat) (ad : Array Bit4) : Array Bit4 :=
  let shift := bramAlignShift bitWidth
  match Bit4.bitsToOptionNat (ad.extract shift ad.size) with
  | none => Bit4.allX bitWidth
  | some hi =>
    let aligned := hi <<< shift
    Array.ofFn (n := bitWidth) fun i =>
      let bitIdx := aligned + i.val
      let rowIdx := bitIdx / 256
      let colIdx := bitIdx % 256
      let rowVal := rows.getD rowIdx 0
      Bit4.ofBool (rowVal.testBit colIdx)

/-- Exact Gowin `prim_sim.v` `pROM` bypass register update (`RESET_MODE="SYNC"`). -/
def promNextGowin (rows : Array Nat) (bitWidth : Nat) (bpReg : Array Bit4)
    (ce rst : Bit4) (ad : Array Bit4) : Array Bit4 :=
  match rst with
  | .one => Array.replicate bitWidth .zero
  | _ =>
    match ce with
    | .one => promLookupGowin rows bitWidth ad
    | _    => bpReg

/-- Exact Gowin `prim_sim.v` `SDPB` combinational read lookup (`{ADB[13:shift], shift'b0}`):
    ignores unused low `ADB[shift-1:0]` bits even when those low bits are `X`/`Z`. -/
def sdpbReadBitsGowin (mem : Array Bit4) (bitWidth : Nat) (adb : Array Bit4) : Array Bit4 :=
  let shift := match bitWidth with | 1 => 0 | 16 => 4 | 32 => 5 | _ => 0
  match Bit4.bitsToOptionNat (adb.extract shift 14) with
  | none => Bit4.allX bitWidth
  | some hi =>
    let aligned := hi <<< shift
    Array.ofFn (n := bitWidth) fun i => mem.getD (aligned + i.val) .x

/-- Exact Gowin `prim_sim.v` `SDPB` byte-enable lane: `if (ADA[k] == 1'b1)`. -/
def sdpbByteStepGowin (m : Array Bit4) (base : Nat) (di : Array Bit4)
    (en : Bit4) (byteIdx : Nat) : Array Bit4 :=
  match en with
  | .one => sdpbWriteRange m (base + byteIdx * 8) di (byteIdx * 8) 8
  | _    => m

/-- Exact Gowin `prim_sim.v` `SDPB` rising-edge update (`READ_MODE=0`, `RESET_MODE="SYNC"`). -/
def sdpbNextGowin (bitWidth : Nat) (st : SdpbState)
    (cea ceb rst : Bit4) (ada adb di : Array Bit4) : SdpbState :=
  let nextBp :=
    match rst with
    | .one => Array.replicate bitWidth .zero
    | _ =>
      match ceb with
      | .one => sdpbReadBitsGowin st.mem bitWidth adb
      | _    => st.bpReg
  let nextMem :=
    match cea with
    | .one =>
      match bitWidth with
      | 1 =>
        match Bit4.bitsToOptionNat ada with
        | some adVal =>
          let addr := adVal &&& 0x3FFF
          if addr < st.mem.size then st.mem.set! addr (di.getD 0 .x) else st.mem
        | none => st.mem
      | 16 =>
        match Bit4.bitsToOptionNat (ada.extract 4 14) with
        | some hi =>
          let base := hi <<< 4
          let m1 := sdpbByteStepGowin st.mem base di (ada.getD 0 .x) 0
          sdpbByteStepGowin m1 base di (ada.getD 1 .x) 1
        | none => st.mem
      | 32 =>
        match Bit4.bitsToOptionNat (ada.extract 5 14) with
        | some hi =>
          let base := hi <<< 5
          let m0 := sdpbByteStepGowin st.mem base di (ada.getD 0 .x) 0
          let m1 := sdpbByteStepGowin m0 base di (ada.getD 1 .x) 1
          let m2 := sdpbByteStepGowin m1 base di (ada.getD 2 .x) 2
          sdpbByteStepGowin m2 base di (ada.getD 3 .x) 3
        | none => st.mem
      | _ => st.mem
    | _ => st.mem
  { mem := nextMem, bpReg := nextBp }

/-- Exact Gowin `prim_sim.v` `SDPX9B` rising-edge update. -/
def sdpx9bNextGowin (st : Sdpx9bState) (cea ceb rst : Bit4) (ada adb di : Array Bit4) : Sdpx9bState :=
  let nextBp :=
    match rst with
    | .one => Array.replicate 9 .zero
    | _ =>
      match ceb with
      | .one =>
        match Bit4.bitsToOptionNat (adb.extract 3 14) with
        | some wordIdx =>
          let base := wordIdx * 9
          Array.ofFn (n := 9) fun i => st.mem.getD (base + i.val) .x
        | none => Bit4.allX 9
      | _ => st.bpReg
  let nextMem :=
    match cea with
    | .one =>
      match Bit4.bitsToOptionNat (ada.extract 3 14) with
      | some wordIdx => sdpbWriteRange st.mem (wordIdx * 9) di 0 9
      | none => st.mem
    | _ => st.mem
  { mem := nextMem, bpReg := nextBp }

/-- Exact Gowin `prim_sim.v` DSP input register update (`if (RESET == 1'b1) ... else if (CE == 1'b1)`). -/
def dspNextGowin (wa wb : Nat) (st : DspRegState) (ce rst : Bit4) (a b : Array Bit4) : DspRegState :=
  match rst with
  | .one => { regA := Array.replicate wa .zero, regB := Array.replicate wb .zero }
  | _ =>
    match ce with
    | .one => { regA := a, regB := b }
    | _    => st

/-- Direct witness for the `RAM16SDP4` `WRE = X` case against Gowin `prim_sim.v` / Icarus:
    with zero-initialized RAM, `RAD = WAD = 0`, `DI = 1111`, and `WRE = X`,
    `ram16WriteGowin` holds `0000` (matching `prim_sim.v`), while `ram16Write` returns `XXXX`. -/
theorem ram16_wre_x_gowin_holds :
    let zeroMem := Array.replicate 64 Bit4.zero
    let addr0 := #[Bit4.zero, Bit4.zero, Bit4.zero, Bit4.zero]
    let di1111 := #[Bit4.one, Bit4.one, Bit4.one, Bit4.one]
    ram16Read (ram16WriteGowin zeroMem .x addr0 di1111) addr0 = #[.zero, .zero, .zero, .zero] ∧
    ram16Read (ram16Write zeroMem .x addr0 di1111) addr0 = #[.x, .x, .x, .x] := by
  native_decide

/-! ## 2. Exact Gowin `prim_sim.v` Netlist Evaluator -/

def applyAsyncPassGowin (net : Netlist) (st : CircuitState) (wires : Array Bit4) : CircuitState :=
  let newDffs := Array.ofFn (n := net.dffs.size) fun i =>
    let d := net.dffs[i]!
    let q := st.dffs.getD i.val .x
    match d.kind with
    | .dffce => dffAsyncPhaseGowin false q (wires.getD d.ctrl .x)
    | .dffpe => dffAsyncPhaseGowin true  q (wires.getD d.ctrl .x)
    | _ => q
  { st with dffs := newDffs }

def evalCombWithInputsGowin (net : Netlist) (st : CircuitState)
    (inputs : Array (WireId × Bit4)) : CircuitState × Array Bit4 :=
  let w0 := evalCombAll net st (seedDffs net st (seedInputs (Bit4.allX net.numWires) inputs))
  let stAsync := applyAsyncPassGowin net st w0
  let wSeed :=
    seedSdpx9bsAux net stAsync
      (seedSdpbsAux net stAsync
        (seedPromsAux net stAsync
          (seedDffs net stAsync
            (seedInputs (Bit4.allX net.numWires) inputs))
          0 net.proms.size)
        0 net.sdpbs.size)
      0 net.sdpx9bs.size
  let w := evalCombAll net stAsync wSeed
  (stAsync, w)

def stepSeqEdgeGowin (net : Netlist) (roms : Array (Array Nat))
    (st : CircuitState) (preWires : Array Bit4) (edgeNeg : Bool := false) : CircuitState :=
  let nextDffs := Array.ofFn (n := net.dffs.size) fun i =>
    let dff := net.dffs[i]!
    let q := st.dffs.getD i.val .x
    let d := preWires.getD dff.d .x
    let ce := preWires.getD dff.ce .x
    let ctrl := preWires.getD dff.ctrl .x
    if dff.negEdge == edgeNeg then
      match dff.kind with
      | .dffre => dffSyncNextGowin false q d ce ctrl
      | .dffse => dffSyncNextGowin true  q d ce ctrl
      | .dffce => dffAsyncRiseGowin false q d ce ctrl
      | .dffpe => dffAsyncRiseGowin true  q d ce ctrl
    else
      match dff.kind with
      | .dffce => dffAsyncPhaseGowin false q ctrl
      | .dffpe => dffAsyncPhaseGowin true  q ctrl
      | _ => q
  if edgeNeg then
    { st with dffs := nextDffs }
  else
    let nextRam16s := Array.ofFn (n := net.ram16s.size) fun i =>
      let r := net.ram16s[i]!
      let mem := st.ram16s.getD i.val (Bit4.allX 64)
      ram16WriteGowin mem (preWires.getD r.wre .x) (getWires preWires r.wad) (getWires preWires r.di)
    let nextProms := Array.ofFn (n := net.proms.size) fun i =>
      let p := net.proms[i]!
      let bp := st.promBps.getD i.val (Bit4.allX p.bitWidth)
      let rows := roms.getD p.romIdx #[]
      promNextGowin rows p.bitWidth bp (preWires.getD p.ce .x) (preWires.getD p.rst .x) (getWires preWires p.ad)
    let nextSdpbs := Array.ofFn (n := net.sdpbs.size) fun i =>
      let s := net.sdpbs[i]!
      let cur := st.sdpbs.getD i.val (sdpbAllX s.bitWidth)
      sdpbNextGowin s.bitWidth cur (preWires.getD s.cea .x) (preWires.getD s.ceb .x) (preWires.getD s.rst .x)
        (getWires preWires s.ada) (getWires preWires s.adb) (getWires preWires s.di)
    let nextSdpx9bs := Array.ofFn (n := net.sdpx9bs.size) fun i =>
      let s := net.sdpx9bs[i]!
      let cur := st.sdpx9bs.getD i.val sdpx9bAllX
      sdpx9bNextGowin cur (preWires.getD s.cea .x) (preWires.getD s.ceb .x) (preWires.getD s.rst .x)
        (getWires preWires s.ada) (getWires preWires s.adb) (getWires preWires s.di)
    let nextDsps := Array.ofFn (n := net.dsps.size) fun i =>
      let d := net.dsps[i]!
      let cur := st.dsps.getD i.val (dspAllX d.wa d.wb)
      dspNextGowin d.wa d.wb cur (preWires.getD d.ce .x) (preWires.getD d.rst .x)
        (getWires preWires d.a) (getWires preWires d.b)
    { dffs := nextDffs, ram16s := nextRam16s, promBps := nextProms,
      sdpbs := nextSdpbs, sdpx9bs := nextSdpx9bs, dsps := nextDsps }

/-- One observed rising clock edge under exact Gowin `prim_sim.v` 4-state semantics. -/
def evalObservedRiseGowin (net : Netlist) (roms : Array (Array Nat))
    (st : CircuitState) (inputs : Array (WireId × Bit4)) :
    CircuitState × Array Bit4 × Array Bit4 :=
  let (stPre, preWires) := evalCombWithInputsGowin net st inputs
  let stNext := stepSeqEdgeGowin net roms stPre preWires false
  let (stPost, postWires) := evalCombWithInputsGowin net stNext inputs
  (stPost, preWires, postWires)

/-! ## 3. Reflexivity, Transitivity, & Shape Preservation -/

theorem arrayLe_refl (a : Array Bit4) : Bit4.arrayLe a a :=
  ⟨rfl, fun _ _ _ => Bit4.le_refl _⟩

theorem arrayLe_trans {a b c : Array Bit4} (h1 : Bit4.arrayLe a b) (h2 : Bit4.arrayLe b c) :
    Bit4.arrayLe a c :=
  ⟨h1.1.trans h2.1, fun i ha hc =>
    Bit4.le_trans (h1.2 i ha (by rw [← h1.1]; exact ha)) (h2.2 i (by rw [← h1.1]; exact ha) hc)⟩

theorem stateLe_refl (st : CircuitState) : StateLe st st :=
  ⟨arrayLe_refl _, rfl, fun _ _ _ => arrayLe_refl _,
   rfl, fun _ _ _ => arrayLe_refl _,
   rfl, fun _ _ _ => ⟨arrayLe_refl _, arrayLe_refl _⟩,
   rfl, fun _ _ _ => ⟨arrayLe_refl _, arrayLe_refl _⟩,
   rfl, fun _ _ _ => ⟨arrayLe_refl _, arrayLe_refl _⟩⟩

theorem stateLe_trans {s1 s2 s3 : CircuitState} (h1 : StateLe s1 s2) (h2 : StateLe s2 s3) :
    StateLe s1 s3 := by
  rcases h1 with ⟨hd1, hr1, hrs1, hp1, hps1, hsb1, hsbs1, hx1, hxs1, hdsp1, hdsps1⟩
  rcases h2 with ⟨hd2, hr2, hrs2, hp2, hps2, hsb2, hsbs2, hx2, hxs2, hdsp2, hdsps2⟩
  refine ⟨arrayLe_trans hd1 hd2, hr1.trans hr2,
    fun i h1' h3' => arrayLe_trans (hrs1 i h1' (by omega)) (hrs2 i (by omega) h3'),
    hp1.trans hp2,
    fun i h1' h3' => arrayLe_trans (hps1 i h1' (by omega)) (hps2 i (by omega) h3'),
    hsb1.trans hsb2,
    fun i h1' h3' => ⟨arrayLe_trans (hsbs1 i h1' (by omega)).1 (hsbs2 i (by omega) h3').1,
                      arrayLe_trans (hsbs1 i h1' (by omega)).2 (hsbs2 i (by omega) h3').2⟩,
    hx1.trans hx2,
    fun i h1' h3' => ⟨arrayLe_trans (hxs1 i h1' (by omega)).1 (hxs2 i (by omega) h3').1,
                      arrayLe_trans (hxs1 i h1' (by omega)).2 (hxs2 i (by omega) h3').2⟩,
    hdsp1.trans hdsp2,
    fun i h1' h3' => ⟨arrayLe_trans (hdsps1 i h1' (by omega)).1 (hdsps2 i (by omega) h3').1,
                      arrayLe_trans (hdsps1 i h1' (by omega)).2 (hdsps2 i (by omega) h3').2⟩⟩

theorem allX_le_of_size {a : Array Bit4} {n : Nat} (hsz : a.size = n) :
    Bit4.arrayLe (Bit4.allX n) a := by
  refine ⟨by simp [Bit4.allX, hsz], fun i hi _ => ?_⟩
  simp only [Bit4.allX, Array.getElem_replicate]
  exact Bit4.x_le _

/-! ## 4. Pointwise Dominance: Conservative 4-State `prim_lean ≤ prim_gowin` -/

theorem dffRstOverride_le_gowin (rv : Bool) (q rst : Bit4) :
    dffRstOverride rv q rst ≤ dffRstOverrideGowin rv q rst := by
  cases rv <;> cases q <;> cases rst <;> decide

theorem dffCeStep_le_gowin (q d ce : Bit4) :
    dffCeStep q d ce ≤ dffCeStepGowin q d ce := by
  cases q <;> cases d <;> cases ce <;> decide

theorem dffSyncNext_le_gowin (rv : Bool) (q d ce rst : Bit4) :
    dffSyncNext rv q d ce rst ≤ dffSyncNextGowin rv q d ce rst := by
  cases rv <;> cases q <;> cases d <;> cases ce <;> cases rst <;> decide

theorem ram16Write_size_gowin (mem : Array Bit4) (hsz : mem.size = 64)
    (wre : Bit4) (wad di : Array Bit4) :
    (ram16WriteGowin mem wre wad di).size = 64 := by
  unfold ram16WriteGowin
  cases wre with
  | one =>
    cases Bit4.bitsToOptionNat wad with
    | none => exact hsz
    | some _ => simp [hsz]
  | _ => exact hsz

theorem ram16Write_le_gowin (mem : Array Bit4) (hsz : mem.size = 64)
    (wre : Bit4) (wad di : Array Bit4) :
    Bit4.arrayLe (ram16Write mem wre wad di) (ram16WriteGowin mem wre wad di) := by
  unfold ram16Write ram16WriteGowin
  cases wre with
  | zero => exact arrayLe_refl _
  | one =>
    cases Bit4.bitsToOptionNat wad with
    | some _ => exact arrayLe_refl _
    | none => exact allX_le_of_size hsz
  | x => exact allX_le_of_size hsz
  | z => exact allX_le_of_size hsz

private theorem bitsToOptionNatAux_spec (bits : Array Bit4) (i acc : Nat)
    (hi : i ≤ bits.size)
    (hacc : ∀ k, k ≥ i → acc.testBit k = false) :
    ∀ v, Bit4.bitsToOptionNatAux bits i acc = some v →
      (∀ j (hj : j < bits.size), i ≤ j →
        (bits[j] = .zero ∧ v.testBit j = false) ∨ (bits[j] = .one ∧ v.testBit j = true)) ∧
      (∀ j, j < i → v.testBit j = acc.testBit j) ∧
      (∀ j, bits.size ≤ j → v.testBit j = false) := by
  intro v hv
  unfold Bit4.bitsToOptionNatAux at hv
  split at hv
  · rename_i hlt
    match hbi : bits[i] with
    | .zero =>
      rw [hbi] at hv
      have hrec := bitsToOptionNatAux_spec bits (i + 1) acc (by omega) (fun k hk => hacc k (by omega)) v hv
      refine ⟨fun j hj hij => ?_, fun j hji => ?_, hrec.2.2⟩
      · by_cases heq : j = i
        · subst j; left; exact ⟨hbi, (hrec.2.1 i (by omega)).trans (hacc i (Nat.le_refl i))⟩
        · exact hrec.1 j hj (by omega)
      · exact hrec.2.1 j (by omega)
    | .one =>
      rw [hbi] at hv
      have hacc' : ∀ k, k ≥ i + 1 → (acc ||| (1 <<< i)).testBit k = false := by
        intro k hk
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
        have h1 := hacc k (by omega)
        have h2 : (1 : Nat).testBit (k - i) = false := by
          cases hki : k - i with
          | zero => omega
          | succ m => simp [Nat.testBit_succ]
        simp [h1, h2]
      have hrec := bitsToOptionNatAux_spec bits (i + 1) (acc ||| (1 <<< i)) (by omega) hacc' v hv
      refine ⟨fun j hj hij => ?_, fun j hji => ?_, hrec.2.2⟩
      · by_cases heq : j = i
        · subst j; right
          refine ⟨hbi, (hrec.2.1 i (by omega)).trans ?_⟩
          simp [Nat.testBit_or, Nat.testBit_shiftLeft]
        · exact hrec.1 j hj (by omega)
      · rw [hrec.2.1 j (by omega)]
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
        have hlt2 : ¬(i ≤ j) := by omega
        simp [hlt2]
    | .x => rw [hbi] at hv; cases hv
    | .z => rw [hbi] at hv; cases hv
  · rename_i hge
    injection hv with hv'
    subst hv'
    refine ⟨fun j hj hij => by omega, fun _ _ => rfl, fun j hj => hacc j (by omega)⟩
termination_by bits.size - i

private theorem bitsToOptionNatAux_of_spec (bits : Array Bit4) (i acc v : Nat)
    (h1 : ∀ j (hj : j < bits.size), i ≤ j →
      (bits[j] = .zero ∧ v.testBit j = false) ∨ (bits[j] = .one ∧ v.testBit j = true))
    (h2 : ∀ j, j < i → acc.testBit j = v.testBit j)
    (h3 : ∀ j, i ≤ j → acc.testBit j = false)
    (h4 : ∀ j, bits.size ≤ j → v.testBit j = false) :
    Bit4.bitsToOptionNatAux bits i acc = some v := by
  unfold Bit4.bitsToOptionNatAux
  split
  · rename_i hlt
    rcases h1 i hlt (Nat.le_refl i) with ⟨hb, hv⟩ | ⟨hb, hv⟩
    · rw [hb]
      apply bitsToOptionNatAux_of_spec bits (i + 1) acc v
        (fun j hj hij => h1 j hj (by omega))
        (fun j hji => by
          by_cases heq : j = i
          · subst j; exact (h3 i (Nat.le_refl i)).trans hv.symm
          · exact h2 j (by omega))
        (fun j hij => h3 j (by omega))
        h4
    · rw [hb]
      apply bitsToOptionNatAux_of_spec bits (i + 1) (acc ||| (1 <<< i)) v
        (fun j hj hij => h1 j hj (by omega))
        (fun j hji => by
          simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
          by_cases heq : j = i
          · subst j; simp [hv]
          · have hlt2 : ¬(i ≤ j) := by omega
            simp [hlt2, h2 j (by omega)])
        (fun j hij => by
          simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
          have htb1 : (1 : Nat).testBit (j - i) = false := by
            cases hji : j - i with
            | zero => omega
            | succ _ => simp [Nat.testBit_succ]
          simp [h3 j (by omega), htb1])
        h4
  · rename_i hge
    congr 1
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hlt : j < i
    · exact h2 j hlt
    · exact (h3 j (by omega)).trans (h4 j (by omega)).symm
termination_by bits.size - i

private theorem bitsToOptionNat_extract_of_some {bits : Array Bit4} {v : Nat}
    (hv : Bit4.bitsToOptionNat bits = some v) (shift stop : Nat) :
    Bit4.bitsToOptionNat (bits.extract shift stop) =
      some ((v % (2 ^ stop)) >>> shift) := by
  have hsp := bitsToOptionNatAux_spec bits 0 0 (Nat.zero_le _) (fun _ _ => by simp) v hv
  apply bitsToOptionNatAux_of_spec (bits.extract shift stop) 0 0 ((v % (2 ^ stop)) >>> shift)
  · intro j hj _
    rw [Array.size_extract] at hj
    have hjOrig : shift + j < bits.size := by omega
    have hjStop : shift + j < stop := by omega
    rw [Array.getElem_extract]
    have htb : (((v % (2 ^ stop)) >>> shift).testBit j) = v.testBit (shift + j) := by
      rw [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
      simp [hjStop]
    rw [htb]
    exact hsp.1 (shift + j) hjOrig (Nat.zero_le _)
  · intro j hj; omega
  · intro j _; simp
  · intro j hj
    rw [Array.size_extract] at hj
    rw [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
    by_cases hsj : shift + j < stop
    · simp only [hsj, decide_true, Bool.true_and]
      exact hsp.2.2 (shift + j) (by omega)
    · simp [hsj]

theorem promLookupGowin_size (rows : Array Nat) (bw : Nat) (ad : Array Bit4) :
    (promLookupGowin rows bw ad).size = bw := by
  unfold promLookupGowin
  dsimp only
  cases Bit4.bitsToOptionNat (ad.extract (bramAlignShift bw) ad.size) <;> simp [Bit4.allX]

theorem promLookup_le_gowin (rows : Array Nat) (bw : Nat) (ad : Array Bit4) :
    Bit4.arrayLe (promLookup rows bw ad) (promLookupGowin rows bw ad) := by
  unfold promLookup promLookupGowin
  dsimp only
  cases had : Bit4.bitsToOptionNat ad with
  | none => exact allX_le_of_size (by
      cases Bit4.bitsToOptionNat (ad.extract (bramAlignShift bw) ad.size) <;> simp [Bit4.allX])
  | some adVal =>
    have hsp := bitsToOptionNatAux_spec ad 0 0 (Nat.zero_le _) (fun _ _ => by simp) adVal had
    have hlt : adVal % (2 ^ ad.size) = adVal := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_mod_two_pow]
      by_cases hj : j < ad.size
      · simp [hj]
      · simp [hj, hsp.2.2 j (by omega)]
    have hext := bitsToOptionNat_extract_of_some had (bramAlignShift bw) ad.size
    rw [hlt] at hext
    rw [hext]
    unfold bramAlignShift
    exact arrayLe_refl _

theorem promNext_size_gowin (rows : Array Nat) (bw : Nat) (bp : Array Bit4) (hsz : bp.size = bw)
    (ce rst : Bit4) (ad : Array Bit4) :
    (promNextGowin rows bw bp ce rst ad).size = bw := by
  unfold promNextGowin
  cases rst with
  | one => simp
  | _ =>
    cases ce with
    | one => exact promLookupGowin_size rows bw ad
    | _ => exact hsz

theorem promNext_le_gowin (rows : Array Nat) (bw : Nat) (bp : Array Bit4) (hsz : bp.size = bw)
    (ce rst : Bit4) (ad : Array Bit4) :
    Bit4.arrayLe (promNext rows bw bp ce rst ad) (promNextGowin rows bw bp ce rst ad) := by
  unfold promNext promNextGowin
  cases rst with
  | one => exact arrayLe_refl _
  | zero =>
    cases ce with
    | zero => exact arrayLe_refl _
    | one => exact promLookup_le_gowin rows bw ad
    | x => exact allX_le_of_size hsz
    | z => exact allX_le_of_size hsz
  | x => exact allX_le_of_size (by
      cases ce with
      | one => exact promLookupGowin_size rows bw ad
      | _ => exact hsz)
  | z => exact allX_le_of_size (by
      cases ce with
      | one => exact promLookupGowin_size rows bw ad
      | _ => exact hsz)

theorem sdpbReadBitsGowin_size (mem : Array Bit4) (bw : Nat) (adb : Array Bit4) :
    (sdpbReadBitsGowin mem bw adb).size = bw := by
  unfold sdpbReadBitsGowin
  dsimp only
  cases Bit4.bitsToOptionNat (adb.extract (match bw with | 1 => 0 | 16 => 4 | 32 => 5 | _ => 0) 14) <;>
    simp [Bit4.allX]

theorem sdpbReadBits_le_gowin (mem : Array Bit4) (bw : Nat) (adb : Array Bit4) :
    Bit4.arrayLe (sdpbReadBits mem bw adb) (sdpbReadBitsGowin mem bw adb) := by
  unfold sdpbReadBits sdpbReadBitsGowin
  dsimp only
  cases had : Bit4.bitsToOptionNat adb with
  | none => exact allX_le_of_size (by
      cases Bit4.bitsToOptionNat (adb.extract (match bw with | 1 => 0 | 16 => 4 | 32 => 5 | _ => 0) 14) <;>
        simp [Bit4.allX])
  | some adVal =>
    have hmask : adVal % (2 ^ 14) = adVal &&& 0x3FFF := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_mod_two_pow, Nat.testBit_and]
      by_cases hj : j < 14
      · have h14 : (0x3FFF : Nat).testBit j = true := by
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
                 j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        simp [hj, h14]
      · have h14 : (0x3FFF : Nat).testBit j = false :=
          Nat.testBit_lt_two_pow (by have : (0x3FFF : Nat) < 2 ^ 14 := by decide
                                     exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hj, h14]
    have hext := bitsToOptionNat_extract_of_some had (match bw with | 1 => 0 | 16 => 4 | 32 => 5 | _ => 0) 14
    rw [hmask] at hext
    rw [hext]
    exact arrayLe_refl _

private theorem sdpbInvalidateRangeAux_le (m1 m2 : Array Bit4) (h : Bit4.arrayLe m1 m2)
    (base k rem : Nat) :
    Bit4.arrayLe (sdpbInvalidateRangeAux m1 base k rem) m2 := by
  induction rem generalizing m1 k with
  | zero => exact h
  | succ rem ih =>
    unfold sdpbInvalidateRangeAux
    split
    · apply ih
      have hset : Bit4.arrayLe (m1.set! (base + k) .x) (m2.set! (base + k) (m2.getD (base + k) .x)) :=
        arrayLe_set! h (base + k) (Bit4.x_le _)
      refine ⟨hset.1.trans (by simp), fun j h1 h2 => ?_⟩
      have hj := hset.2 j h1 (by simp [h2])
      by_cases hbk : base + k < m2.size
      · by_cases hjeq : j = base + k
        · subst hjeq
          simpa [Array.set!, Array.setIfInBounds, hbk, Array.getD] using hj
        · simpa [Array.set!, Array.setIfInBounds, hbk, Array.getElem_set_ne hbk h2 (Ne.symm hjeq)] using hj
      · simpa [Array.set!, Array.setIfInBounds, hbk] using hj
    · exact ih m1 h (k + 1)

private theorem sdpbWriteRangeAux_size (m : Array Bit4) (base : Nat) (di : Array Bit4) (diOff k rem : Nat) :
    (sdpbWriteRangeAux m base di diOff k rem).size = m.size := by
  induction rem generalizing m k with
  | zero => rfl
  | succ rem ih =>
    unfold sdpbWriteRangeAux
    split <;> simp [ih]

private theorem sdpbWriteRangeAux_mono {m1 m2 : Array Bit4} (h : Bit4.arrayLe m1 m2)
    (base : Nat) (di : Array Bit4) (diOff k rem : Nat) :
    Bit4.arrayLe (sdpbWriteRangeAux m1 base di diOff k rem) (sdpbWriteRangeAux m2 base di diOff k rem) := by
  induction rem generalizing m1 m2 k with
  | zero => exact h
  | succ rem ih =>
    unfold sdpbWriteRangeAux
    rw [h.1]
    split
    · exact ih (arrayLe_set! h (base + k) (Bit4.le_refl _)) (k + 1)
    · exact ih h (k + 1)

private theorem sdpbByteStep_size_gowin (m : Array Bit4) (base : Nat) (di : Array Bit4) (en : Bit4) (bi : Nat) :
    (sdpbByteStepGowin m base di en bi).size = m.size := by
  unfold sdpbByteStepGowin
  cases en <;> simp [sdpbWriteRange, sdpbWriteRangeAux_size]

private theorem sdpbByteStep_le_gowin {m1 m2 : Array Bit4} (h : Bit4.arrayLe m1 m2)
    (base : Nat) (di : Array Bit4) (en : Bit4) (bi : Nat) :
    Bit4.arrayLe (sdpbByteStep m1 base di en bi) (sdpbByteStepGowin m2 base di en bi) := by
  unfold sdpbByteStep sdpbByteStepGowin
  cases en with
  | zero => exact h
  | one => exact sdpbWriteRangeAux_mono h (base + bi * 8) di (bi * 8) 0 8
  | x => exact sdpbInvalidateRangeAux_le m1 m2 h (base + bi * 8) 0 8
  | z => exact sdpbInvalidateRangeAux_le m1 m2 h (base + bi * 8) 0 8

theorem sdpbNext_size_gowin (bw : Nat) (st : SdpbState)
    (hm : st.mem.size = 16384) (hb : st.bpReg.size = bw)
    (cea ceb rst : Bit4) (ada adb di : Array Bit4) :
    (sdpbNextGowin bw st cea ceb rst ada adb di).mem.size = 16384 ∧
    (sdpbNextGowin bw st cea ceb rst ada adb di).bpReg.size = bw := by
  unfold sdpbNextGowin
  dsimp only
  constructor
  · cases cea with
    | one =>
      by_cases h1 : bw = 1
      · subst h1; dsimp only
        cases Bit4.bitsToOptionNat ada with
        | none => exact hm
        | some adVal =>
          by_cases hlt : adVal &&& 16383 < 16384
          · simp only [hlt, ↓reduceIte, Array.size_set!, hm]
          · simp only [hlt, ↓reduceIte, hm]
      · by_cases h16 : bw = 16
        · subst h16; dsimp only
          cases Bit4.bitsToOptionNat (ada.extract 4 14) with
          | none => exact hm
          | some _ => simp [sdpbByteStep_size_gowin, hm]
        · by_cases h32 : bw = 32
          · subst h32; dsimp only
            cases Bit4.bitsToOptionNat (ada.extract 5 14) with
            | none => exact hm
            | some _ => simp [sdpbByteStep_size_gowin, hm]
          · dsimp only
            split <;> first | contradiction | exact hm
    | _ => exact hm
  · cases rst with
    | one => simp
    | _ =>
      cases ceb with
      | one => exact sdpbReadBitsGowin_size st.mem bw adb
      | _ => exact hb

theorem sdpbNext_le_gowin (bw : Nat) (st : SdpbState)
    (hm : st.mem.size = 16384) (hb : st.bpReg.size = bw)
    (cea ceb rst : Bit4) (ada adb di : Array Bit4) :
    Bit4.arrayLe (sdpbNext bw st cea ceb rst ada adb di).mem
                 (sdpbNextGowin bw st cea ceb rst ada adb di).mem ∧
    Bit4.arrayLe (sdpbNext bw st cea ceb rst ada adb di).bpReg
                 (sdpbNextGowin bw st cea ceb rst ada adb di).bpReg := by
  have hsz := sdpbNext_size_gowin bw st hm hb cea ceb rst ada adb di
  unfold sdpbNext sdpbNextGowin
  dsimp only at hsz ⊢
  constructor
  · cases cea with
    | zero => exact arrayLe_refl _
    | one =>
      dsimp only
      by_cases h1 : bw = 1
      · subst h1
        cases Bit4.bitsToOptionNat ada with
        | some _ => exact arrayLe_refl _
        | none => exact allX_le_of_size hm
      · by_cases h16 : bw = 16
        · subst h16
          cases Bit4.bitsToOptionNat (ada.extract 4 14) with
          | some hi =>
            exact sdpbByteStep_le_gowin
              (sdpbByteStep_le_gowin (arrayLe_refl st.mem) (hi <<< 4) di (ada.getD 0 .x) 0)
              (hi <<< 4) di (ada.getD 1 .x) 1
          | none => exact allX_le_of_size hm
        · by_cases h32 : bw = 32
          · subst h32
            cases Bit4.bitsToOptionNat (ada.extract 5 14) with
            | some hi =>
              exact sdpbByteStep_le_gowin
                (sdpbByteStep_le_gowin
                  (sdpbByteStep_le_gowin
                    (sdpbByteStep_le_gowin (arrayLe_refl st.mem) (hi <<< 5) di (ada.getD 0 .x) 0)
                    (hi <<< 5) di (ada.getD 1 .x) 1)
                  (hi <<< 5) di (ada.getD 2 .x) 2)
                (hi <<< 5) di (ada.getD 3 .x) 3
            | none => exact allX_le_of_size hm
          · split <;> first | contradiction | exact allX_le_of_size hsz.1
    | x => exact allX_le_of_size hm
    | z => exact allX_le_of_size hm
  · cases rst with
    | one => exact arrayLe_refl _
    | zero =>
      cases ceb with
      | zero => exact arrayLe_refl _
      | one => exact sdpbReadBits_le_gowin st.mem bw adb
      | x => exact allX_le_of_size hb
      | z => exact allX_le_of_size hb
    | x => exact allX_le_of_size hsz.2
    | z => exact allX_le_of_size hsz.2

theorem sdpx9bNext_size_gowin (st : Sdpx9bState)
    (hm : st.mem.size = 18432) (hb : st.bpReg.size = 9)
    (cea ceb rst : Bit4) (ada adb di : Array Bit4) :
    (sdpx9bNextGowin st cea ceb rst ada adb di).mem.size = 18432 ∧
    (sdpx9bNextGowin st cea ceb rst ada adb di).bpReg.size = 9 := by
  unfold sdpx9bNextGowin
  dsimp only
  constructor
  · cases cea with
    | one =>
      cases Bit4.bitsToOptionNat (ada.extract 3 14) with
      | none => exact hm
      | some _ => simp [sdpbWriteRange, sdpbWriteRangeAux_size, hm]
    | _ => exact hm
  · cases rst with
    | one => simp
    | _ =>
      cases ceb with
      | one => cases Bit4.bitsToOptionNat (adb.extract 3 14) <;> simp [Bit4.allX]
      | _ => exact hb

theorem sdpx9bNext_le_gowin (st : Sdpx9bState)
    (hm : st.mem.size = 18432) (hb : st.bpReg.size = 9)
    (cea ceb rst : Bit4) (ada adb di : Array Bit4) :
    Bit4.arrayLe (sdpx9bNext st cea ceb rst ada adb di).mem
                 (sdpx9bNextGowin st cea ceb rst ada adb di).mem ∧
    Bit4.arrayLe (sdpx9bNext st cea ceb rst ada adb di).bpReg
                 (sdpx9bNextGowin st cea ceb rst ada adb di).bpReg := by
  have hsz := sdpx9bNext_size_gowin st hm hb cea ceb rst ada adb di
  unfold sdpx9bNext sdpx9bNextGowin
  dsimp only at hsz ⊢
  constructor
  · cases cea with
    | zero => exact arrayLe_refl _
    | one =>
      cases Bit4.bitsToOptionNat (ada.extract 3 14) with
      | some _ => exact arrayLe_refl _
      | none => exact allX_le_of_size hm
    | x => exact allX_le_of_size hm
    | z => exact allX_le_of_size hm
  · cases rst with
    | one => exact arrayLe_refl _
    | zero =>
      cases ceb with
      | zero => exact arrayLe_refl _
      | one => exact arrayLe_refl _
      | x => exact allX_le_of_size hb
      | z => exact allX_le_of_size hb
    | x => exact allX_le_of_size hsz.2
    | z => exact allX_le_of_size hsz.2

theorem dspNext_size_gowin (wa wb : Nat) (st : DspRegState)
    (ha : st.regA.size = wa) (hb : st.regB.size = wb)
    (ce rst : Bit4) (a b : Array Bit4) (hasz : a.size = wa) (hbsz : b.size = wb) :
    (dspNextGowin wa wb st ce rst a b).regA.size = wa ∧
    (dspNextGowin wa wb st ce rst a b).regB.size = wb := by
  unfold dspNextGowin
  cases rst with
  | one => simp
  | _ =>
    cases ce with
    | one => exact ⟨hasz, hbsz⟩
    | _ => exact ⟨ha, hb⟩

theorem dspNext_le_gowin (wa wb : Nat) (st : DspRegState)
    (ha : st.regA.size = wa) (hb : st.regB.size = wb)
    (ce rst : Bit4) (a b : Array Bit4) (hasz : a.size = wa) (hbsz : b.size = wb) :
    Bit4.arrayLe (dspNext wa wb st ce rst a b).regA (dspNextGowin wa wb st ce rst a b).regA ∧
    Bit4.arrayLe (dspNext wa wb st ce rst a b).regB (dspNextGowin wa wb st ce rst a b).regB := by
  have hsz := dspNext_size_gowin wa wb st ha hb ce rst a b hasz hbsz
  unfold dspNext dspNextGowin
  cases rst with
  | one => exact ⟨arrayLe_refl _, arrayLe_refl _⟩
  | zero =>
    cases ce with
    | zero => exact ⟨arrayLe_refl _, arrayLe_refl _⟩
    | one => exact ⟨arrayLe_refl _, arrayLe_refl _⟩
    | x => exact ⟨allX_le_of_size ha, allX_le_of_size hb⟩
    | z => exact ⟨allX_le_of_size ha, allX_le_of_size hb⟩
  | x => exact ⟨allX_le_of_size hsz.1, allX_le_of_size hsz.2⟩
  | z => exact ⟨allX_le_of_size hsz.1, allX_le_of_size hsz.2⟩

/-! ## 5. Full Netlist One-Way Simulation (`evalObservedRise_simulates_gowin`) -/

theorem applyAsyncPassGowin_shape (net : Netlist) {st : CircuitState}
    (hsh : StateShape net st) (wires : Array Bit4) :
    StateShape net (applyAsyncPassGowin net st wires) := by
  rcases hsh with ⟨_, hr, hrs, hp, hps, hsb, hsbs, hx, hxs, hdsp, hdsps⟩
  exact ⟨by simp [applyAsyncPassGowin], hr, hrs, hp, hps, hsb, hsbs, hx, hxs, hdsp, hdsps⟩

theorem applyAsyncPass_le_gowin (net : Netlist) (st : CircuitState) (wires : Array Bit4) :
    StateLe (applyAsyncPass net st wires) (applyAsyncPassGowin net st wires) := by
  refine ⟨arrayLe_ofFn fun i => ?_, rfl, fun _ _ _ => arrayLe_refl _,
          rfl, fun _ _ _ => arrayLe_refl _,
          rfl, fun _ _ _ => ⟨arrayLe_refl _, arrayLe_refl _⟩,
          rfl, fun _ _ _ => ⟨arrayLe_refl _, arrayLe_refl _⟩,
          rfl, fun _ _ _ => ⟨arrayLe_refl _, arrayLe_refl _⟩⟩
  dsimp only
  cases (net.dffs[i]!).kind with
  | dffce => exact dffRstOverride_le_gowin false _ _
  | dffpe => exact dffRstOverride_le_gowin true _ _
  | dffre | dffse => exact Bit4.le_refl _

theorem evalCombWithInputs_le_gowin (net : Netlist) (st : CircuitState)
    (inputs : Array (WireId × Bit4)) :
    let rL := evalCombWithInputs net st inputs
    let rG := evalCombWithInputsGowin net st inputs
    StateLe rL.1 rG.1 ∧ Bit4.arrayLe rL.2 rG.2 := by
  unfold evalCombWithInputs evalCombWithInputsGowin
  dsimp only
  have ha := applyAsyncPass_le_gowin net st (evalCombAll net st (seedDffs net st (seedInputs (Bit4.allX net.numWires) inputs)))
  refine ⟨ha, ?_⟩
  apply evalCombAll_mono net ha
  apply seedSdpx9bsAux_mono net ha
  apply seedSdpbsAux_mono net ha
  apply seedPromsAux_mono net ha
  apply seedDffsAux_mono net ha
  exact seedInputs_mono (Bit4.arrayLe_refl _) inputs

theorem stepSeqEdgeGowin_shape (net : Netlist) (hwf : NetlistDspWellFormed net)
    (roms : Array (Array Nat)) {st : CircuitState} (hsh : StateShape net st)
    (wires : Array Bit4) (negEdge : Bool) :
    StateShape net (stepSeqEdgeGowin net roms st wires negEdge) := by
  rcases hsh with ⟨hd, hr, hrs, hp, hps, hsb, hsbs, hx, hxs, hdsp, hdsps⟩
  unfold stepSeqEdgeGowin
  cases negEdge with
  | true =>
    simp only [↓reduceIte]
    exact ⟨by simp, hr, hrs, hp, hps, hsb, hsbs, hx, hxs, hdsp, hdsps⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp, by simp, ?_, by simp, ?_, by simp, ?_, by simp, ?_, by simp, ?_⟩
    · intro i hi
      simp only [Array.getElem_ofFn]
      have hiN : i < net.ram16s.size := by simpa using hi
      have hmemSz : (st.ram16s.getD i (Bit4.allX 64)).size = 64 := by
        have hiS : i < st.ram16s.size := by omega
        simp only [Array.getD, hiS, ↓reduceDIte]; exact hrs i hiS
      exact ram16Write_size_gowin _ hmemSz _ _ _
    · intro i hi1 hi2
      simp only [Array.getElem_ofFn]
      have hpe : net.proms[(⟨i, hi2⟩ : Fin net.proms.size)]! = net.proms[i] := getElem!_pos net.proms i hi2
      rw [hpe]
      have hbpSz : (st.promBps.getD i (Bit4.allX (net.proms[i]'hi2).bitWidth)).size = (net.proms[i]'hi2).bitWidth := by
        have hiS : i < st.promBps.size := by omega
        simp only [Array.getD, hiS, ↓reduceDIte]; exact hps i hiS hi2
      exact promNext_size_gowin _ _ _ hbpSz _ _ _
    · intro i hi1 hi2
      simp only [Array.getElem_ofFn]
      have hse : net.sdpbs[(⟨i, hi2⟩ : Fin net.sdpbs.size)]! = net.sdpbs[i] := getElem!_pos net.sdpbs i hi2
      rw [hse]
      have hcurSz : (st.sdpbs.getD i (sdpbAllX (net.sdpbs[i]'hi2).bitWidth)).mem.size = 16384 ∧
                    (st.sdpbs.getD i (sdpbAllX (net.sdpbs[i]'hi2).bitWidth)).bpReg.size = (net.sdpbs[i]'hi2).bitWidth := by
        have hiS : i < st.sdpbs.size := by omega
        simp only [Array.getD, hiS, ↓reduceDIte]; exact hsbs i hiS hi2
      exact sdpbNext_size_gowin _ _ hcurSz.1 hcurSz.2 _ _ _ _ _ _
    · intro i hi
      simp only [Array.getElem_ofFn]
      have hiN : i < net.sdpx9bs.size := by simpa using hi
      have hcurSz : (st.sdpx9bs.getD i sdpx9bAllX).mem.size = 18432 ∧
                    (st.sdpx9bs.getD i sdpx9bAllX).bpReg.size = 9 := by
        have hiS : i < st.sdpx9bs.size := by omega
        simp only [Array.getD, hiS, ↓reduceDIte]; exact hxs i hiS
      exact sdpx9bNext_size_gowin _ hcurSz.1 hcurSz.2 _ _ _ _ _ _
    · intro i hi1 hi2
      simp only [Array.getElem_ofFn]
      have hde : net.dsps[(⟨i, hi2⟩ : Fin net.dsps.size)]! = net.dsps[i] := getElem!_pos net.dsps i hi2
      rw [hde]
      have hcurSz : (st.dsps.getD i (dspAllX (net.dsps[i]'hi2).wa (net.dsps[i]'hi2).wb)).regA.size = (net.dsps[i]'hi2).wa ∧
                    (st.dsps.getD i (dspAllX (net.dsps[i]'hi2).wa (net.dsps[i]'hi2).wb)).regB.size = (net.dsps[i]'hi2).wb := by
        have hiS : i < st.dsps.size := by omega
        simp only [Array.getD, hiS, ↓reduceDIte]; exact hdsps i hiS hi2
      have hwfI := hwf i hi2
      exact dspNext_size_gowin _ _ _ hcurSz.1 hcurSz.2 _ _ _ _
        (by simp [getWires, hwfI.1]) (by simp [getWires, hwfI.2])

theorem stepSeqEdge_le_gowin (net : Netlist) (hwf : NetlistDspWellFormed net)
    (roms : Array (Array Nat)) {st : CircuitState} (hsh : StateShape net st)
    (wires : Array Bit4) (negEdge : Bool) :
    StateLe (stepSeqEdge net roms st wires negEdge) (stepSeqEdgeGowin net roms st wires negEdge) := by
  rcases hsh with ⟨hd, hr, hrs, hp, hps, hsb, hsbs, hx, hxs, hdsp, hdsps⟩
  unfold stepSeqEdge stepSeqEdgeGowin
  have hDffStep : ∀ (i : Fin net.dffs.size),
      (if (net.dffs[i]!).negEdge == negEdge then
        match (net.dffs[i]!).kind with
        | .dffre => dffSyncNext false (st.dffs.getD i.val .x) (wires.getD (net.dffs[i]!).d .x)
                      (wires.getD (net.dffs[i]!).ce .x) (wires.getD (net.dffs[i]!).ctrl .x)
        | .dffse => dffSyncNext true (st.dffs.getD i.val .x) (wires.getD (net.dffs[i]!).d .x)
                      (wires.getD (net.dffs[i]!).ce .x) (wires.getD (net.dffs[i]!).ctrl .x)
        | .dffce => dffAsyncRise false (st.dffs.getD i.val .x) (wires.getD (net.dffs[i]!).d .x)
                      (wires.getD (net.dffs[i]!).ce .x) (wires.getD (net.dffs[i]!).ctrl .x)
        | .dffpe => dffAsyncRise true (st.dffs.getD i.val .x) (wires.getD (net.dffs[i]!).d .x)
                      (wires.getD (net.dffs[i]!).ce .x) (wires.getD (net.dffs[i]!).ctrl .x)
      else
        match (net.dffs[i]!).kind with
        | .dffce => dffAsyncPhase false (st.dffs.getD i.val .x) (wires.getD (net.dffs[i]!).ctrl .x)
        | .dffpe => dffAsyncPhase true (st.dffs.getD i.val .x) (wires.getD (net.dffs[i]!).ctrl .x)
        | _ => st.dffs.getD i.val .x) ≤
      (if (net.dffs[i]!).negEdge == negEdge then
        match (net.dffs[i]!).kind with
        | .dffre => dffSyncNextGowin false (st.dffs.getD i.val .x) (wires.getD (net.dffs[i]!).d .x)
                      (wires.getD (net.dffs[i]!).ce .x) (wires.getD (net.dffs[i]!).ctrl .x)
        | .dffse => dffSyncNextGowin true (st.dffs.getD i.val .x) (wires.getD (net.dffs[i]!).d .x)
                      (wires.getD (net.dffs[i]!).ce .x) (wires.getD (net.dffs[i]!).ctrl .x)
        | .dffce => dffAsyncRiseGowin false (st.dffs.getD i.val .x) (wires.getD (net.dffs[i]!).d .x)
                      (wires.getD (net.dffs[i]!).ce .x) (wires.getD (net.dffs[i]!).ctrl .x)
        | .dffpe => dffAsyncRiseGowin true (st.dffs.getD i.val .x) (wires.getD (net.dffs[i]!).d .x)
                      (wires.getD (net.dffs[i]!).ce .x) (wires.getD (net.dffs[i]!).ctrl .x)
      else
        match (net.dffs[i]!).kind with
        | .dffce => dffAsyncPhaseGowin false (st.dffs.getD i.val .x) (wires.getD (net.dffs[i]!).ctrl .x)
        | .dffpe => dffAsyncPhaseGowin true (st.dffs.getD i.val .x) (wires.getD (net.dffs[i]!).ctrl .x)
        | _ => st.dffs.getD i.val .x) := by
    intro i
    split
    · cases (net.dffs[i]!).kind with
      | dffre | dffce => exact dffSyncNext_le_gowin false _ _ _ _
      | dffse | dffpe => exact dffSyncNext_le_gowin true _ _ _ _
    · cases (net.dffs[i]!).kind with
      | dffce => exact dffRstOverride_le_gowin false _ _
      | dffpe => exact dffRstOverride_le_gowin true _ _
      | dffre | dffse => exact Bit4.le_refl _
  cases negEdge with
  | true =>
    simp only [↓reduceIte]
    exact ⟨arrayLe_ofFn fun i => hDffStep i, rfl, fun _ _ _ => arrayLe_refl _, rfl, fun _ _ _ => arrayLe_refl _,
           rfl, fun _ _ _ => ⟨arrayLe_refl _, arrayLe_refl _⟩,
           rfl, fun _ _ _ => ⟨arrayLe_refl _, arrayLe_refl _⟩,
           rfl, fun _ _ _ => ⟨arrayLe_refl _, arrayLe_refl _⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨arrayLe_ofFn fun i => hDffStep i, by simp, ?_, by simp, ?_, by simp, ?_, by simp, ?_, by simp, ?_⟩
    · intro i h1 _
      simp only [Array.getElem_ofFn]
      have hiN : i < net.ram16s.size := by simpa using h1
      have hiS : i < st.ram16s.size := by omega
      have hmemSz : (st.ram16s.getD i (Bit4.allX 64)).size = 64 := by
        simp only [Array.getD, hiS, ↓reduceDIte]; exact hrs i hiS
      exact ram16Write_le_gowin _ hmemSz _ _ _
    · intro i h1 _
      simp only [Array.getElem_ofFn]
      have hiN : i < net.proms.size := by simpa using h1
      have hiS : i < st.promBps.size := by omega
      have hbpSz : (st.promBps.getD i (Bit4.allX (net.proms[i]!).bitWidth)).size = (net.proms[i]!).bitWidth := by
        simp only [Array.getD, hiS, ↓reduceDIte, getElem!_pos net.proms i hiN]; exact hps i hiS hiN
      exact promNext_le_gowin _ _ _ hbpSz _ _ _
    · intro i h1 _
      simp only [Array.getElem_ofFn]
      have hiN : i < net.sdpbs.size := by simpa using h1
      have hiS : i < st.sdpbs.size := by omega
      have hcurSz : (st.sdpbs.getD i (sdpbAllX (net.sdpbs[i]!).bitWidth)).mem.size = 16384 ∧
                    (st.sdpbs.getD i (sdpbAllX (net.sdpbs[i]!).bitWidth)).bpReg.size = (net.sdpbs[i]!).bitWidth := by
        simp only [Array.getD, hiS, ↓reduceDIte, getElem!_pos net.sdpbs i hiN]; exact hsbs i hiS hiN
      exact sdpbNext_le_gowin _ _ hcurSz.1 hcurSz.2 _ _ _ _ _ _
    · intro i h1 _
      simp only [Array.getElem_ofFn]
      have hiN : i < net.sdpx9bs.size := by simpa using h1
      have hiS : i < st.sdpx9bs.size := by omega
      have hcurSz : (st.sdpx9bs.getD i sdpx9bAllX).mem.size = 18432 ∧
                    (st.sdpx9bs.getD i sdpx9bAllX).bpReg.size = 9 := by
        simp only [Array.getD, hiS, ↓reduceDIte]; exact hxs i hiS
      exact sdpx9bNext_le_gowin _ hcurSz.1 hcurSz.2 _ _ _ _ _ _
    · intro i h1 _
      simp only [Array.getElem_ofFn]
      have hiN : i < net.dsps.size := by simpa using h1
      have hiS : i < st.dsps.size := by omega
      have hcurSz : (st.dsps.getD i (dspAllX (net.dsps[i]!).wa (net.dsps[i]!).wb)).regA.size = (net.dsps[i]!).wa ∧
                    (st.dsps.getD i (dspAllX (net.dsps[i]!).wa (net.dsps[i]!).wb)).regB.size = (net.dsps[i]!).wb := by
        simp only [Array.getD, hiS, ↓reduceDIte, getElem!_pos net.dsps i hiN]; exact hdsps i hiS hiN
      have hwfI := hwf i hiN
      exact dspNext_le_gowin _ _ _ hcurSz.1 hcurSz.2 _ _ _ _
        (by simp [getWires, getElem!_pos net.dsps i hiN, hwfI.1])
        (by simp [getWires, getElem!_pos net.dsps i hiN, hwfI.2])

theorem evalObservedRiseGowin_shape (net : Netlist) (hwf : NetlistDspWellFormed net)
    (roms : Array (Array Nat)) {st : CircuitState} (hsh : StateShape net st)
    (inputs : Array (WireId × Bit4)) :
    StateShape net (evalObservedRiseGowin net roms st inputs).1 := by
  unfold evalObservedRiseGowin evalCombWithInputsGowin
  dsimp only
  apply applyAsyncPassGowin_shape
  apply stepSeqEdgeGowin_shape net hwf roms
  · apply applyAsyncPassGowin_shape; exact hsh

/-- **Pure-Lean One-Way Simulation Theorem (`evalObservedRise` simulates `evalObservedRiseGowin`)**:
    For EVERY `net` with well-formed DSP widths, EVERY `roms`, EVERY `inputs`, and ANY
    `sL ≤ sG` (`StateShape net sG`):
    the conservative 4-state rising edge `evalObservedRise net roms sL inputs` is
    pointwise `≤` the exact Gowin `prim_sim.v` rising edge `evalObservedRiseGowin net roms sG inputs`
    on the next state AND on both pre-edge and post-edge wire snapshots!
    Uses ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem evalObservedRise_simulates_gowin (net : Netlist) (hwf : NetlistDspWellFormed net)
    (roms : Array (Array Nat)) {sL sG : CircuitState}
    (hs : StateLe sL sG) (hshG : StateShape net sG)
    (inputs : Array (WireId × Bit4)) :
    let rL := evalObservedRise net roms sL inputs
    let rG := evalObservedRiseGowin net roms sG inputs
    StateLe rL.1 rG.1 ∧ Bit4.arrayLe rL.2.1 rG.2.1 ∧ Bit4.arrayLe rL.2.2 rG.2.2 := by
  unfold evalObservedRise evalObservedRiseGowin
  dsimp only
  -- Phase 1: pre-edge combinational + async pass
  have hPreMono := evalCombWithInputs_mono net hs inputs
  have hPreDom := evalCombWithInputs_le_gowin net sG inputs
  have hPreSt : StateLe (evalCombWithInputs net sL inputs).1 (evalCombWithInputsGowin net sG inputs).1 :=
    stateLe_trans hPreMono.1 hPreDom.1
  have hPreW : Bit4.arrayLe (evalCombWithInputs net sL inputs).2 (evalCombWithInputsGowin net sG inputs).2 :=
    arrayLe_trans hPreMono.2 hPreDom.2
  have hshPreG : StateShape net (evalCombWithInputsGowin net sG inputs).1 :=
    applyAsyncPassGowin_shape net hshG _
  -- Phase 2: sequential rising clock edge
  have hSeqMono := stepSeqEdge_mono net hwf roms hPreSt hshPreG hPreW false
  have hSeqDom := stepSeqEdge_le_gowin net hwf roms hshPreG (evalCombWithInputsGowin net sG inputs).2 false
  have hSeqSt : StateLe
      (stepSeqEdge net roms (evalCombWithInputs net sL inputs).1 (evalCombWithInputs net sL inputs).2 false)
      (stepSeqEdgeGowin net roms (evalCombWithInputsGowin net sG inputs).1 (evalCombWithInputsGowin net sG inputs).2 false) :=
    stateLe_trans hSeqMono hSeqDom
  -- Phase 3: post-edge combinational + async pass
  have hPostMono := evalCombWithInputs_mono net hSeqSt inputs
  have hPostDom := evalCombWithInputs_le_gowin net
    (stepSeqEdgeGowin net roms (evalCombWithInputsGowin net sG inputs).1 (evalCombWithInputsGowin net sG inputs).2 false)
    inputs
  exact ⟨stateLe_trans hPostMono.1 hPostDom.1, hPreW, arrayLe_trans hPostMono.2 hPostDom.2⟩

end Stories260k.Proof.GowinSim
