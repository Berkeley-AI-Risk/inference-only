/-
  End-to-end transfer of full 47-lane + hardware-derived issue-payload refinement
  (`CoreServiceRel` and `tpV2Matches`) from the conservative 4-state netlist evaluator
  (`evalObservedRise`) to the exact Gowin `prim_sim.v` 4-state semantics
  (`evalObservedRiseGowin` in `GowinSim.lean`).
-/

import Stories260k.Proof.GowinSim
import Stories260k.Proof.CoreRefinement
import Stories260k.Proof.RomBinding

namespace Stories260k.Proof.GowinTransfer

open Stories260k Stories260k.Primitives Stories260k.Netlist Stories260k.Spec
open Stories260k.Observer
open Stories260k.Generated.Service Stories260k.Generated.ObserverContacts Stories260k.Generated.RomData
open Stories260k.Proof.Monotonicity Stories260k.Proof.ConeEngine Stories260k.Proof.ArithCommon
open Stories260k.Proof.AssertedReset Stories260k.Proof.ServiceCones Stories260k.Proof.ServiceWrapper
open Stories260k.Proof.ServiceRefinement Stories260k.Proof.ExpUnit
open Stories260k.Proof.ArithCones Stories260k.Proof.RootUnit Stories260k.Proof.DivUnit Stories260k.Proof.MulUnit
open Stories260k.Proof.CoreControl Stories260k.Proof.CoreControlCones Stories260k.Proof.CorePlan
open Stories260k.Proof.CoreDatapathMux Stories260k.Proof.CoreDatapathMem
open Stories260k.Proof.CoreObserverCommon Stories260k.Proof.CoreObserver
open Stories260k.Proof.CoreRefinement Stories260k.Proof.RomBinding Stories260k.Proof.GowinSim

/-! ## 1. Exact Gowin `prim_sim.v` Full-Board Trace Runner -/

/-- Run the full 16,102-wire `serviceNetlist` under exact Gowin `prim_sim.v` 4-state
    semantics (`evalObservedRiseGowin`), observing each rising edge with the full
    47-lane + hardware-derived issue-payload observer `observeBoardEdge`. -/
def runBoardHistoryGowinAux (st : CircuitState) (edge : Nat) (ghost : ObserverGhost) :
    List (Bool × Bool) → List EdgeRecord
  | [] => []
  | (rst, rx) :: rest =>
    let r := evalObservedRiseGowin serviceNetlist serviceRoms st (AssertedReset.serviceInputs rst rx)
    let obs := observeBoardEdge r.2.1 r.2.2 edge ghost
    obs.1 :: runBoardHistoryGowinAux r.1 (edge + 1) obs.2 rest

/-- Full 47-lane + hardware-derived issue-payload trace under exact Gowin `prim_sim.v` semantics. -/
def runBoardHistoryGowin (st : CircuitState) (pins : List (Bool × Bool)) : List EdgeRecord :=
  runBoardHistoryGowinAux st 0 ObserverGhost.empty pins

/-! ## 2. Basic `Bit4.le` / `StateLe` Transfer Helpers -/

private theorem eq_of_ofBool_le {b : Bool} {v : Bit4} (h : Bit4.ofBool b ≤ v) :
    v = Bit4.ofBool b := by
  cases b with
  | false => exact Bit4.eq_of_zero_le h
  | true  => exact Bit4.eq_of_one_le h

private theorem dff_getD_eq_of_le {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    (idx : Nat) (b : Bool) (h : s1.dffs.getD idx .x = Bit4.ofBool b) :
    s2.dffs.getD idx .x = Bit4.ofBool b :=
  eq_of_ofBool_le (h ▸ arrayLe_getD hs.1 idx)

private theorem dffBitsEq_mono {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    {n : Nat} {dffs : Array Nat} {v : BitVec n} (h : dffBitsEq s1 dffs v) :
    dffBitsEq s2 dffs v :=
  fun k hk => dff_getD_eq_of_le hs (dffs.getD k 0) (v.getLsbD k) (h k hk)

private theorem dffBitsDual_mono {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    {n : Nat} {dffs : Array Nat} {v : BitVec n} {known : Bool} (h : dffBitsDual s1 dffs v known) :
    dffBitsDual s2 dffs v known :=
  fun k hk => Bit4.le_trans (h k hk) (arrayLe_getD hs.1 (dffs.getD k 0))

private theorem ram16_getD_le {s1 s2 : CircuitState} (hs : StateLe s1 s2) (i : Nat) :
    Bit4.arrayLe (s1.ram16s.getD i (Bit4.allX 64)) (s2.ram16s.getD i (Bit4.allX 64)) := by
  rcases hs with ⟨_, hr, hrs, _⟩
  by_cases hi : i < s1.ram16s.size
  · have hi2 : i < s2.ram16s.size := by omega
    simp only [Array.getD, hi, hi2, ↓reduceDIte]
    exact hrs i hi hi2
  · have hi2 : ¬ i < s2.ram16s.size := by omega
    simp only [Array.getD, hi, hi2, ↓reduceDIte]
    exact arrayLe_refl _

private theorem promBp_getD_le {s1 s2 : CircuitState} (hs : StateLe s1 s2) (i bw : Nat) :
    Bit4.arrayLe (s1.promBps.getD i (Bit4.allX bw)) (s2.promBps.getD i (Bit4.allX bw)) := by
  rcases hs with ⟨_, _, _, hp, hps, _⟩
  by_cases hi : i < s1.promBps.size
  · have hi2 : i < s2.promBps.size := by omega
    simp only [Array.getD, hi, hi2, ↓reduceDIte]
    exact hps i hi hi2
  · have hi2 : ¬ i < s2.promBps.size := by omega
    simp only [Array.getD, hi, hi2, ↓reduceDIte]
    exact arrayLe_refl _

private theorem sdpb_getD_le {s1 s2 : CircuitState} (hs : StateLe s1 s2) (i bw : Nat) :
    Bit4.arrayLe (s1.sdpbs.getD i (sdpbAllX bw)).mem (s2.sdpbs.getD i (sdpbAllX bw)).mem ∧
    Bit4.arrayLe (s1.sdpbs.getD i (sdpbAllX bw)).bpReg (s2.sdpbs.getD i (sdpbAllX bw)).bpReg := by
  rcases hs with ⟨_, _, _, _, _, hsb, hsbs, _⟩
  by_cases hi : i < s1.sdpbs.size
  · have hi2 : i < s2.sdpbs.size := by omega
    simp only [Array.getD, hi, hi2, ↓reduceDIte]
    exact hsbs i hi hi2
  · have hi2 : ¬ i < s2.sdpbs.size := by omega
    simp only [Array.getD, hi, hi2, ↓reduceDIte]
    exact ⟨arrayLe_refl _, arrayLe_refl _⟩

private theorem sdpx9b_getD_le {s1 s2 : CircuitState} (hs : StateLe s1 s2) (i : Nat) :
    Bit4.arrayLe (s1.sdpx9bs.getD i sdpx9bAllX).mem (s2.sdpx9bs.getD i sdpx9bAllX).mem ∧
    Bit4.arrayLe (s1.sdpx9bs.getD i sdpx9bAllX).bpReg (s2.sdpx9bs.getD i sdpx9bAllX).bpReg := by
  rcases hs with ⟨_, _, _, _, _, _, _, hx, hxs, _⟩
  by_cases hi : i < s1.sdpx9bs.size
  · have hi2 : i < s2.sdpx9bs.size := by omega
    simp only [Array.getD, hi, hi2, ↓reduceDIte]
    exact hxs i hi hi2
  · have hi2 : ¬ i < s2.sdpx9bs.size := by omega
    simp only [Array.getD, hi, hi2, ↓reduceDIte]
    exact ⟨arrayLe_refl _, arrayLe_refl _⟩

private theorem dsp_getD_le {s1 s2 : CircuitState} (hs : StateLe s1 s2) (i wa wb : Nat) :
    Bit4.arrayLe (s1.dsps.getD i (dspAllX wa wb)).regA (s2.dsps.getD i (dspAllX wa wb)).regA ∧
    Bit4.arrayLe (s1.dsps.getD i (dspAllX wa wb)).regB (s2.dsps.getD i (dspAllX wa wb)).regB := by
  rcases hs with ⟨_, _, _, _, _, _, _, _, _, hdsp, hdsps⟩
  by_cases hi : i < s1.dsps.size
  · have hi2 : i < s2.dsps.size := by omega
    simp only [Array.getD, hi, hi2, ↓reduceDIte]
    exact hdsps i hi hi2
  · have hi2 : ¬ i < s2.dsps.size := by omega
    simp only [Array.getD, hi, hi2, ↓reduceDIte]
    exact ⟨arrayLe_refl _, arrayLe_refl _⟩

private theorem array_eq_of_bvToBit4s_le {n : Nat} (v : BitVec n) {a b : Array Bit4}
    (ha : a = bvToBit4s v) (hle : Bit4.arrayLe a b) : b = bvToBit4s v := by
  subst ha
  apply Array.ext
  · exact hle.1.symm
  · intro i hb ha'
    have hbit := hle.2 i ha' hb
    have hget : (bvToBit4s v)[i]'ha' = Bit4.ofBool (v.getLsbD i) := by
      simp [bvToBit4s, BitVec.getLsbD]
    rw [hget] at hbit
    exact (eq_of_ofBool_le hbit).trans hget.symm

private theorem array_eq_of_ofFn_ofBool_le {n : Nat} (f : Fin n → Bool) {a b : Array Bit4}
    (ha : a = Array.ofFn fun k => Bit4.ofBool (f k)) (hle : Bit4.arrayLe a b) :
    b = Array.ofFn fun k => Bit4.ofBool (f k) := by
  subst ha
  apply Array.ext
  · exact hle.1.symm
  · intro i hb ha'
    have hbit := hle.2 i ha' hb
    have hi : i < n := by simpa using ha'
    have hget : (Array.ofFn fun k => Bit4.ofBool (f k))[i]'ha' = Bit4.ofBool (f ⟨i, hi⟩) := by
      simp
    rw [hget] at hbit
    exact (eq_of_ofBool_le hbit).trans hget.symm

private theorem dsp_eq_of_le {na nb : Nat} (va : BitVec na) (vb : BitVec nb)
    {d1 d2 : DspRegState}
    (h1 : d1 = { regA := bvToBit4s va, regB := bvToBit4s vb })
    (hle : Bit4.arrayLe d1.regA d2.regA ∧ Bit4.arrayLe d1.regB d2.regB) :
    d2 = { regA := bvToBit4s va, regB := bvToBit4s vb } := by
  cases d2 with
  | mk rA rB =>
    rw [h1] at hle
    congr 1
    · exact array_eq_of_bvToBit4s_le va rfl hle.1
    · exact array_eq_of_bvToBit4s_le vb rfl hle.2

/-! ## 3. Upward Closure of `CoreServiceRel` Under `StateLe` -/

private theorem rxHwState_mono {s1 s2 : CircuitState} (hs : StateLe s1 s2) {r : RxRegs}
    (h : RxHwState s1 r) : RxHwState s2 r :=
  ⟨dff_getD_eq_of_le hs _ _ h.1, dff_getD_eq_of_le hs _ _ h.2.1, dff_getD_eq_of_le hs _ _ h.2.2.1,
   dffBitsEq_mono hs h.2.2.2.1, dffBitsEq_mono hs h.2.2.2.2.1, dffBitsEq_mono hs h.2.2.2.2.2.1,
   dffBitsEq_mono hs h.2.2.2.2.2.2.1, dffBitsEq_mono hs h.2.2.2.2.2.2.2⟩

private theorem svcTxHwState_mono {s1 s2 : CircuitState} (hs : StateLe s1 s2) {sv : SvcTxRegs}
    (h : SvcTxHwState s1 sv) : SvcTxHwState s2 sv :=
  ⟨dffBitsEq_mono hs h.1, dffBitsEq_mono hs h.2.1, dff_getD_eq_of_le hs _ _ h.2.2.1,
   dffBitsEq_mono hs h.2.2.2.1, dffBitsEq_mono hs h.2.2.2.2.1, dffBitsEq_mono hs h.2.2.2.2.2.1,
   dffBitsEq_mono hs h.2.2.2.2.2.2.1, dffBitsEq_mono hs h.2.2.2.2.2.2.2.1,
   dffBitsEq_mono hs h.2.2.2.2.2.2.2.2.1, dffBitsEq_mono hs h.2.2.2.2.2.2.2.2.2.1,
   dffBitsEq_mono hs h.2.2.2.2.2.2.2.2.2.2.1, dff_getD_eq_of_le hs _ _ h.2.2.2.2.2.2.2.2.2.2.2.1,
   dffBitsEq_mono hs h.2.2.2.2.2.2.2.2.2.2.2.2.1, dff_getD_eq_of_le hs _ _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   dffBitsEq_mono hs h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dffBitsEq_mono hs h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   dffBitsEq_mono hs h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem coreCtrlHwState_mono {s1 s2 : CircuitState} (hs : StateLe s1 s2) {c : CoreCtrlRegs}
    (h : CoreCtrlHwState s1 c) : CoreCtrlHwState s2 c :=
  ⟨dff_getD_eq_of_le hs _ _ h.1, dff_getD_eq_of_le hs _ _ h.2.1,
   dffBitsEq_mono hs h.2.2.1, dffBitsEq_mono hs h.2.2.2.1, dffBitsEq_mono hs h.2.2.2.2.1,
   dffBitsEq_mono hs h.2.2.2.2.2.1, dffBitsEq_mono hs h.2.2.2.2.2.2.1,
   dffBitsEq_mono hs h.2.2.2.2.2.2.2.1, dffBitsEq_mono hs h.2.2.2.2.2.2.2.2.1,
   dffBitsEq_mono hs h.2.2.2.2.2.2.2.2.2⟩

private theorem expHwState_mono {s1 s2 : CircuitState} (hs : StateLe s1 s2) {e : ExpRegs}
    (h : ExpHwState s1 e) : ExpHwState s2 e := by
  refine ⟨dff_getD_eq_of_le hs _ _ h.1, Bit4.le_trans h.2.1 (arrayLe_getD hs.1 _),
          dff_getD_eq_of_le hs _ _ h.2.2.1, ?_⟩
  intro hk p hp
  exact array_eq_of_ofFn_ofBool_le (fun b : Fin 4 => e.romVal.getLsbD (4 * p + b.val))
    (h.2.2.2 hk p hp) (promBp_getD_le hs (161 + p) 4)

private theorem rootHwState_mono {s1 s2 : CircuitState} (hs : StateLe s1 s2) {rt : RootRegs}
    (h : RootHwState s1 rt) : RootHwState s2 rt :=
  ⟨dff_getD_eq_of_le hs _ _ h.1, dff_getD_eq_of_le hs _ _ h.2.1,
   dffBitsEq_mono hs h.2.2.1, dffBitsEq_mono hs h.2.2.2.1, dffBitsEq_mono hs h.2.2.2.2.1,
   dffBitsEq_mono hs h.2.2.2.2.2.1, dffBitsEq_mono hs h.2.2.2.2.2.2⟩

private theorem divHwState_mono {s1 s2 : CircuitState} (hs : StateLe s1 s2) {dv : DivRegs}
    (h : DivHwState s1 dv) : DivHwState s2 dv :=
  ⟨dff_getD_eq_of_le hs _ _ h.1, dff_getD_eq_of_le hs _ _ h.2.1, dff_getD_eq_of_le hs _ _ h.2.2.1,
   dff_getD_eq_of_le hs _ _ h.2.2.2.1, dff_getD_eq_of_le hs _ _ h.2.2.2.2.1,
   dffBitsEq_mono hs h.2.2.2.2.2.1, dffBitsEq_mono hs h.2.2.2.2.2.2.1,
   dffBitsEq_mono hs h.2.2.2.2.2.2.2.1, dffBitsEq_mono hs h.2.2.2.2.2.2.2.2.1,
   dffBitsEq_mono hs h.2.2.2.2.2.2.2.2.2.1, dffBitsEq_mono hs h.2.2.2.2.2.2.2.2.2.2⟩

private theorem mulHwState_mono {s1 s2 : CircuitState} (hs : StateLe s1 s2) {ml : MulRegs}
    (h : MulHwState s1 ml) : MulHwState s2 ml := by
  refine ⟨dffBitsDual_mono hs h.1, dffBitsDual_mono hs h.2.1, dffBitsDual_mono hs h.2.2.1, ?_, ?_⟩
  · intro hk
    rcases h.2.2.2.1 hk with ⟨hd0, hd1⟩
    exact ⟨dsp_eq_of_le _ _ hd0 (dsp_getD_le hs 0 27 36),
           dsp_eq_of_le _ _ hd1 (dsp_getD_le hs 1 27 36)⟩
  · intro hk
    exact dsp_eq_of_le _ _ (h.2.2.2.2 hk) (dsp_getD_le hs 2 27 18)

private theorem dffScalarPairHw_mono {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    {qSpecs opSpecs : Array DffPinSpec} {bits : Nat} {val : Int} {wr : Bool}
    {latVal : BitVec bits} {latK : Bool}
    (h : DffScalarPairHw s1 qSpecs opSpecs bits val wr latVal latK) :
    DffScalarPairHw s2 qSpecs opSpecs bits val wr latVal latK :=
  ⟨fun k hk => Bit4.le_trans (h.1 k hk) (arrayLe_getD hs.1 _),
   fun k hk => Bit4.le_trans (h.2 k hk) (arrayLe_getD hs.1 _)⟩

private theorem ram16BankHw_mono {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    {ramOffset nNibbles : Nat} {qSpecs : Array DffPinSpec} {ram : RamState}
    {wr : Addr → Bool} {mkAddr : Nat → Addr} {latVal : BitVec (4 * nNibbles)} {latK : Bool}
    (h : Ram16BankHw s1 ramOffset nNibbles qSpecs ram wr mkAddr latVal latK) :
    Ram16BankHw s2 ramOffset nNibbles qSpecs ram wr mkAddr latVal latK :=
  ⟨fun e he k hk b hb => Bit4.le_trans (h.1 e he k hk b hb) (arrayLe_getD (ram16_getD_le hs _) _),
   fun k hk => Bit4.le_trans (h.2 k hk) (arrayLe_getD hs.1 _)⟩

private theorem scratchSdpbSliceHw_mono {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    {sdpbIdx bw off bits nEntries : Nat} {ram : RamState} {wr : Addr → Bool}
    {mkAddr : Nat → Addr} {latVal : BitVec bits} {latK : Bool}
    (h : ScratchSdpbSliceHw s1 sdpbIdx bw off bits nEntries ram wr mkAddr latVal latK) :
    ScratchSdpbSliceHw s2 sdpbIdx bw off bits nEntries ram wr mkAddr latVal latK :=
  ⟨fun e he b hb => Bit4.le_trans (h.1 e he b hb) (arrayLe_getD (sdpb_getD_le hs sdpbIdx bw).1 _),
   fun b hb => Bit4.le_trans (h.2 b hb) (arrayLe_getD (sdpb_getD_le hs sdpbIdx bw).2 _)⟩

private theorem kvSdpbBankHw_mono {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    {baseIdx : Nat} {isHi : Bool} {bank : Bank} {ram : RamState} {wr : Addr → Bool}
    {latVal : BitVec 16} {latK : Bool}
    (h : KvSdpbBankHw s1 baseIdx isHi bank ram wr latVal latK) :
    KvSdpbBankHw s2 baseIdx isHi bank ram wr latVal latK :=
  fun p hp =>
    ⟨fun e he pos hpos m hm => Bit4.le_trans ((h p hp).1 e he pos hpos m hm) (arrayLe_getD (sdpb_getD_le hs (baseIdx + p) 1).1 _),
     Bit4.le_trans (h p hp).2 (arrayLe_getD (sdpb_getD_le hs (baseIdx + p) 1).2 _)⟩

private theorem coreMemHwState_mono {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    {ram : RamState} {wr : Addr → Bool} {lat : CoreReadLatches}
    {sv : BitVec 64} {sk : Bool} {wb : BitVec 4}
    (h : CoreMemHwState s1 ram wr lat sv sk wb) :
    CoreMemHwState s2 ram wr lat sv sk wb :=
  { hToken  := dffScalarPairHw_mono hs h.hToken
    hSs     := dffScalarPairHw_mono hs h.hSs
    hDen    := dffScalarPairHw_mono hs h.hDen
    hA      := dffScalarPairHw_mono hs h.hA
    hB      := dffScalarPairHw_mono hs h.hB
    hB279   := dff_getD_eq_of_le hs 279 _ h.hB279
    hC      := dffScalarPairHw_mono hs h.hC
    hE      := dffScalarPairHw_mono hs h.hE
    hBest   := dffScalarPairHw_mono hs h.hBest
    hWinner := dffScalarPairHw_mono hs h.hWinner
    hSimple := fun k hk => Bit4.le_trans (h.hSimple k hk) (arrayLe_getD hs.1 _)
    hMax    := ram16BankHw_mono hs h.hMax
    hSum    := ram16BankHw_mono hs h.hSum
    hScore0 := scratchSdpbSliceHw_mono hs h.hScore0
    hScore1 := scratchSdpbSliceHw_mono hs h.hScore1
    hScore2 := scratchSdpbSliceHw_mono hs h.hScore2
    hProb0  := scratchSdpbSliceHw_mono hs h.hProb0
    hProb1  := scratchSdpbSliceHw_mono hs h.hProb1
    hLogit0 := scratchSdpbSliceHw_mono hs h.hLogit0
    hLogit1 := scratchSdpbSliceHw_mono hs h.hLogit1
    hGate0  := scratchSdpbSliceHw_mono hs h.hGate0
    hGate1  := scratchSdpbSliceHw_mono hs h.hGate1
    hUp0    := scratchSdpbSliceHw_mono hs h.hUp0
    hUp1    := scratchSdpbSliceHw_mono hs h.hUp1
    hAtt0   := scratchSdpbSliceHw_mono hs h.hAtt0
    hAtt1   := scratchSdpbSliceHw_mono hs h.hAtt1
    hQ0     := scratchSdpbSliceHw_mono hs h.hQ0
    hQ1     := scratchSdpbSliceHw_mono hs h.hQ1
    hOut0   := scratchSdpbSliceHw_mono hs h.hOut0
    hOut1   := scratchSdpbSliceHw_mono hs h.hOut1
    hK0     := scratchSdpbSliceHw_mono hs h.hK0
    hK1     := scratchSdpbSliceHw_mono hs h.hK1
    hV0     := scratchSdpbSliceHw_mono hs h.hV0
    hV1     := scratchSdpbSliceHw_mono hs h.hV1
    hX0     := scratchSdpbSliceHw_mono hs h.hX0
    hN0     := scratchSdpbSliceHw_mono hs h.hN0
    hKc0    := kvSdpbBankHw_mono hs h.hKc0
    hKc1    := kvSdpbBankHw_mono hs h.hKc1
    hVc0    := kvSdpbBankHw_mono hs h.hVc0
    hVc1    := kvSdpbBankHw_mono hs h.hVc1
    hKcSel  := Bit4.le_trans h.hKcSel (arrayLe_getD hs.1 _)
    hVcSel  := Bit4.le_trans h.hVcSel (arrayLe_getD hs.1 _)
    hRotary := fun b hb => Bit4.le_trans (h.hRotary b hb) (arrayLe_getD (promBp_getD_le hs 0 16) b)
    hWeight := fun hk =>
      ⟨dffBitsEq_mono hs (h.hWeight hk).1,
       fun b hb => eq_of_ofBool_le ((h.hWeight hk).2 b hb ▸ arrayLe_getD (promBp_getD_le hs (1 + wb.toNat * 10 + b) 1) 0)⟩ }

private theorem tapeBpHw_mono {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    {tv : BitVec 9} {tk : Bool} (h : TapeBpHw s1 tv tk) : TapeBpHw s2 tv tk :=
  fun hk b hb => eq_of_ofBool_le (h hk b hb ▸ arrayLe_getD (sdpx9b_getD_le hs 0).2 b)

private theorem tapeRamRefines_mono {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    {tape : List Nat} (h : TapeRamRefines (s1.sdpx9bs.getD 0 sdpx9bAllX) tape) :
    TapeRamRefines (s2.sdpx9bs.getD 0 sdpx9bAllX) tape := by
  have hle := sdpx9b_getD_le hs 0
  refine ⟨hle.1.1.symm.trans h.1, hle.2.1.symm.trans h.2.1, h.2.2.1, fun a ha => ?_⟩
  refine ⟨(h.2.2.2 a ha).1, fun b hb => ?_⟩
  exact eq_of_ofBool_le ((h.2.2.2 a ha).2 b hb ▸ arrayLe_getD hle.1 (a * 9 + b))

/-- `CoreServiceRel` is upward-closed under `StateLe`. -/
theorem coreServiceRel_mono {s1 s2 : CircuitState} (hs : StateLe s1 s2)
    {sp : ServiceState} {ghost : ObserverGhost} (h : CoreServiceRel s1 sp ghost) :
    CoreServiceRel s2 sp ghost := by
  rcases h with ⟨w, hinv⟩
  exact ⟨w, {
    hRxHw        := rxHwState_mono hs hinv.hRxHw
    hSvcHw       := svcTxHwState_mono hs hinv.hSvcHw
    hCtrlHw      := coreCtrlHwState_mono hs hinv.hCtrlHw
    hExpHw       := expHwState_mono hs hinv.hExpHw
    hRootHw      := rootHwState_mono hs hinv.hRootHw
    hDivHw       := divHwState_mono hs hinv.hDivHw
    hMulHw       := mulHwState_mono hs hinv.hMulHw
    hMemHw       := coreMemHwState_mono hs hinv.hMemHw
    hTapeBp      := tapeBpHw_mono hs hinv.hTapeBp
    hRxRef       := hinv.hRxRef
    hSvcRef      := ⟨tapeRamRefines_mono hs hinv.hSvcRef.1, hinv.hSvcRef.2⟩
    hCtrlGood    := hinv.hCtrlGood
    hPlan        := hinv.hPlan
    hIndex       := hinv.hIndex
    hAge         := hinv.hAge
    hTxIdle      := hinv.hTxIdle
    hTapeLt      := hinv.hTapeLt
    hTokLt       := hinv.hTokLt
    hBusyTxn     := hinv.hBusyTxn
    hExecBusy    := hinv.hExecBusy
    hExecIdle    := hinv.hExecIdle
    hLatInv      := hinv.hLatInv
    hExpInv      := hinv.hExpInv
    hRootInv     := hinv.hRootInv
    hDivInv      := hinv.hDivInv
    hMulInv      := hinv.hMulInv
    hSimpInv     := hinv.hSimpInv
    hGhostOwn    := hinv.hGhostOwn
    hGhostIdl    := hinv.hGhostIdl
    hGhostFet    := hinv.hGhostFet
    hGhostNoLate := hinv.hGhostNoLate
  }⟩

/-! ## 4. Observer Invariance Under `Bit4.arrayLe` -/

private theorem evalProbeWord_mono {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    (bits : Array ProbeBit) {v : Nat} (h : evalProbeWord w1 bits = some v) :
    evalProbeWord w2 bits = some v := by
  unfold evalProbeWord at h ⊢
  apply bitsToOptionNat_mono _ h
  refine ⟨by simp, fun i hi1 hi2 => ?_⟩
  simp only [Array.getElem_map]
  exact evalProbeBit_mono hw _

private theorem controlSample_mono {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    (name : String) {v : Nat} (h : controlSample name w1 = some v) :
    controlSample name w2 = some v := by
  unfold controlSample at h ⊢
  cases hf : findContact controlContacts name with
  | none => rw [hf] at h; cases h
  | some bits => rw [hf] at h; exact evalProbeWord_mono hw bits h

private theorem issuedConnectedWord_mono {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    (name : String) {v : Nat} (h : issuedConnectedWord name w1 = some v) :
    issuedConnectedWord name w2 = some v := by
  unfold issuedConnectedWord at h ⊢
  cases hf : findContact physicalIssuePins name with
  | none => rw [hf] at h; cases h
  | some bits => rw [hf] at h; exact evalProbeWord_mono hw bits h

private theorem issuedPinWord_mono {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    (name : String) {v : Nat} (h : issuedPinWord name w1 = some v) :
    issuedPinWord name w2 = some v :=
  issuedConnectedWord_mono hw ("formal/" ++ name) h

private theorem combineContact_mono {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    (name : String) {v : Nat} (h : combineContact name w1 = some v) :
    combineContact name w2 = some v := by
  unfold combineContact at h ⊢
  cases hf : findContact multiplyPolarityContacts name with
  | none => rw [hf] at h; cases h
  | some bits => rw [hf] at h; exact evalProbeWord_mono hw bits h

private theorem observedUartTx_mono {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    {b : Bool} (h : observedUartTx w1 = some b) :
    observedUartTx w2 = some b := by
  unfold observedUartTx at h ⊢
  have hbit := arrayLe_getD hw wire_uart_tx_d
  cases h1 : w1.getD wire_uart_tx_d .x <;> rw [h1] at h hbit
  · cases h; rw [Bit4.eq_of_zero_le hbit]; rfl
  · cases h; rw [Bit4.eq_of_one_le hbit]; rfl
  · cases h
  · cases h

private theorem laneAddress_mono {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    (lane : LaneContact) (writep : Bool) {a : Addr} (h : laneAddress lane writep w1 = some a) :
    laneAddress lane writep w2 = some a := by
  unfold laneAddress at h ⊢
  cases hr : evalProbeWord w1 (if writep then lane.wa else lane.ra) with
  | none => rw [hr] at h; simp [probeAddress] at h
  | some n => rw [hr] at h; rw [evalProbeWord_mono hw _ hr]; exact h

private theorem laneWord_mono {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    (lane : LaneContact) (writep : Bool) {v : Int} (h : laneWord lane writep w1 = some v) :
    laneWord lane writep w2 = some v := by
  unfold laneWord at h ⊢
  dsimp only at h ⊢
  cases hr : evalProbeWord w1 (if writep then lane.wd else lane.rd) with
  | none => rw [hr] at h; cases h
  | some n => rw [hr] at h; rw [evalProbeWord_mono hw _ hr]; exact h

private theorem checkTerminalAliases_mono {pre1 pre2 post1 post2 : Array Bit4}
    (hpre : Bit4.arrayLe pre1 pre2) (hpost : Bit4.arrayLe post1 post2)
    (fields : List (String × Bool)) (h : checkTerminalAliases fields pre1 post1 = true) :
    checkTerminalAliases fields pre2 post2 = true := by
  unfold checkTerminalAliases at h ⊢
  induction fields with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h ⊢
    rcases f with ⟨name, isPost⟩
    have h1 := h.1
    dsimp only at h1 ⊢
    have hsnap : Bit4.arrayLe (if isPost then post1 else pre1) (if isPost then post2 else pre2) := by
      cases isPost <;> assumption
    cases hc : issuedConnectedWord name (if isPost then post1 else pre1) with
    | none => rw [hc] at h1; cases h1
    | some w =>
      cases hp : issuedPinWord name (if isPost then post1 else pre1) with
      | none => rw [hc, hp] at h1; cases h1
      | some f' =>
        rw [hc, hp] at h1
        rw [issuedConnectedWord_mono hsnap name hc, issuedPinWord_mono hsnap name hp]
        exact ⟨h1, ih h.2⟩

private theorem slowPinFieldGood_mono {pre1 pre2 post1 post2 : Array Bit4}
    (hpre : Bit4.arrayLe pre1 pre2) (hpost : Bit4.arrayLe post1 post2)
    (base : String) (width expected : Nat)
    (h : slowPinFieldGood base width expected pre1 post1 = true) :
    slowPinFieldGood base width expected pre2 post2 = true := by
  unfold slowPinFieldGood at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨⟨⟨⟨checkTerminalAliases_mono hpre hpost _ h1,
            issuedPinWord_mono hpre _ h2⟩,
           issuedPinWord_mono hpost _ h3⟩,
          issuedPinWord_mono hpre _ h4⟩,
         issuedPinWord_mono hpre _ h5⟩

private theorem combineSelectionGood_mono {pre1 pre2 : Array Bit4} (hpre : Bit4.arrayLe pre1 pre2)
    (op : Op) (h : combineSelectionGood op pre1 = true) :
    combineSelectionGood op pre2 = true := by
  unfold combineSelectionGood at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨⟨⟨combineContact_mono hpre _ h1, combineContact_mono hpre _ h2⟩,
          combineContact_mono hpre _ h3⟩, combineContact_mono hpre _ h4⟩

private theorem authenticateIssuePayload_mono {pre1 pre2 post1 post2 : Array Bit4}
    (hpre : Bit4.arrayLe pre1 pre2) (hpost : Bit4.arrayLe post1 post2)
    (cls : IssueClass) (op : Op) (args : List (Option Addr × Int))
    (h : authenticateIssuePayload cls op args pre1 post1 = true) :
    authenticateIssuePayload cls op args pre2 post2 = true := by
  unfold authenticateIssuePayload at h ⊢
  dsimp only at h ⊢
  have hab :
      (issuedPinWord "native-arg0" pre1 == some (logheadNat 64 (args.getD 0 (none, 0)).2) &&
       (opArity op < 2 || issuedPinWord "native-arg1" pre1 == some (logheadNat 64 (args.getD 1 (none, 0)).2)) &&
       checkTerminalAliases [("native-arg0", false), ("native-arg1", false)] pre1 post1 &&
       issuedPinWord "native-arg0" pre1 == issuedPinWord "sub-native-arg0" pre1 &&
       issuedPinWord "native-arg1" pre1 == issuedPinWord "sub-native-arg1" pre1) = true := by
    cases hb : (issuedPinWord "native-arg0" pre1 == some (logheadNat 64 (args.getD 0 (none, 0)).2) &&
       (opArity op < 2 || issuedPinWord "native-arg1" pre1 == some (logheadNat 64 (args.getD 1 (none, 0)).2)) &&
       checkTerminalAliases [("native-arg0", false), ("native-arg1", false)] pre1 post1 &&
       issuedPinWord "native-arg0" pre1 == issuedPinWord "sub-native-arg0" pre1 &&
       issuedPinWord "native-arg1" pre1 == issuedPinWord "sub-native-arg1" pre1)
    · rw [hb] at h; cases h
    · rfl
  simp only [hab, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  have hab2 :
      (issuedPinWord "native-arg0" pre2 == some (logheadNat 64 (args.getD 0 (none, 0)).2) &&
       (opArity op < 2 || issuedPinWord "native-arg1" pre2 == some (logheadNat 64 (args.getD 1 (none, 0)).2)) &&
       checkTerminalAliases [("native-arg0", false), ("native-arg1", false)] pre2 post2 &&
       issuedPinWord "native-arg0" pre2 == issuedPinWord "sub-native-arg0" pre2 &&
       issuedPinWord "native-arg1" pre2 == issuedPinWord "sub-native-arg1" pre2) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hab ⊢
    rcases hab with ⟨⟨⟨⟨ha0, ha1⟩, hta⟩, hsub0⟩, hsub1⟩
    have ha0' := issuedPinWord_mono hpre "native-arg0" ha0
    have hta' := checkTerminalAliases_mono hpre hpost _ hta
    have harg1Some : ∃ w1, issuedPinWord "native-arg1" pre1 = some w1 := by
      unfold checkTerminalAliases at hta
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte] at hta
      have h1 := hta.2
      cases hc : issuedConnectedWord "native-arg1" pre1 <;> rw [hc] at h1
      · cases h1
      · cases hp : issuedPinWord "native-arg1" pre1 <;> rw [hp] at h1
        · cases h1
        · exact ⟨_, rfl⟩
    rcases harg1Some with ⟨w1, hw1⟩
    have hw1' := issuedPinWord_mono hpre "native-arg1" hw1
    have hsub0' : issuedPinWord "sub-native-arg0" pre2 = some (logheadNat 64 (args.getD 0 (none, 0)).2) :=
      issuedPinWord_mono hpre "sub-native-arg0" (hsub0.symm.trans ha0)
    have hsub1' : issuedPinWord "sub-native-arg1" pre2 = some w1 :=
      issuedPinWord_mono hpre "sub-native-arg1" (hsub1.symm.trans hw1)
    refine ⟨⟨⟨⟨ha0', ?_⟩, hta'⟩, by rw [ha0', hsub0']⟩, by rw [hw1', hsub1']⟩
    rcases ha1 with hlt | ha1eq
    · exact Or.inl hlt
    · exact Or.inr (issuedPinWord_mono hpre "native-arg1" ha1eq)
  simp only [hab2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases cls with
  | fast =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
    rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨⟨⟨checkTerminalAliases_mono hpre hpost _ h1, issuedPinWord_mono hpre _ h2⟩,
             issuedPinWord_mono hpost _ h3⟩, ?_⟩
    cases op with
    | embed =>
      rw [h2] at h4; rw [issuedPinWord_mono hpre _ h2]; exact h4
    | lut =>
      simp only [beq_iff_eq] at h4 ⊢
      exact issuedPinWord_mono hpre _ h4
    | _ => exact h4
  | general =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨combineSelectionGood_mono hpre _ h1,
                     checkTerminalAliases_mono hpre hpost _ h2⟩,
                    issuedPinWord_mono hpre _ h3⟩,
                   issuedPinWord_mono hpre _ h4⟩,
                  h5.imp id (issuedPinWord_mono hpre _)⟩,
                 issuedPinWord_mono hpost _ h6⟩,
                issuedPinWord_mono hpre _ h7⟩,
               issuedPinWord_mono hpre _ h8⟩,
              issuedPinWord_mono hpre _ h9⟩,
             issuedPinWord_mono hpre _ h10⟩, h11⟩
  | trained =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, combineSelectionGood_mono hpre _ h2⟩,
                     checkTerminalAliases_mono hpre hpost _ h3⟩,
                    issuedPinWord_mono hpre _ h4⟩,
                   issuedPinWord_mono hpre _ h5⟩,
                  issuedPinWord_mono hpre _ h6⟩,
                 issuedPinWord_mono hpost _ h7⟩,
                issuedPinWord_mono hpre _ h8⟩,
               issuedPinWord_mono hpre _ h9⟩, h10⟩, h11⟩, h12⟩
  | root =>
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨slowPinFieldGood_mono hpre hpost _ _ _ h.1, h.2⟩
  | divider =>
    simp only [Bool.and_eq_true] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨⟨⟨⟨⟨slowPinFieldGood_mono hpre hpost _ _ _ h1,
               slowPinFieldGood_mono hpre hpost _ _ _ h2⟩,
              slowPinFieldGood_mono hpre hpost _ _ _ h3⟩,
             slowPinFieldGood_mono hpre hpost _ _ _ h4⟩, h5⟩, h6⟩
  | unobserved _ => cases h

private def noInvalidEvents (evs : List Event) : Prop :=
  ∀ e ∈ evs, match e with | .invalid _ => False | _ => True

private theorem noInvalidEvents_append {a b : List Event} :
    noInvalidEvents (a ++ b) ↔ noInvalidEvents a ∧ noInvalidEvents b := by
  constructor
  · intro h; exact ⟨fun e he => h e (List.mem_append_left b he), fun e he => h e (List.mem_append_right a he)⟩
  · rintro ⟨ha, hb⟩ e he
    rcases List.mem_append.mp he with h1 | h2
    · exact ha e h1
    · exact hb e h2

private theorem activePhysicalRowsAux_eq_of_le {pre1 pre2 post1 post2 : Array Bit4}
    (hpre : Bit4.arrayLe pre1 pre2) (hpost : Bit4.arrayLe post1 post2)
    (writep : Bool) (idx : Nat) (lanes : List LaneContact)
    (hvalid : ∀ r ∈ activePhysicalRowsAux writep pre1 post1 idx lanes,
      r.unobsEn = false ∧ r.addr.isSome = true ∧ r.val.isSome = true) :
    activePhysicalRowsAux writep pre2 post2 idx lanes =
      activePhysicalRowsAux writep pre1 post1 idx lanes := by
  induction lanes generalizing idx with
  | nil => rfl
  | cons lane rest ih =>
    unfold activePhysicalRowsAux at hvalid ⊢
    have hbit := evalProbeBit_mono hpre (if writep then lane.we else lane.re)
    cases h1 : evalProbeBit pre1 (if writep then lane.we else lane.re) <;> rw [h1] at hvalid hbit
    · rw [Bit4.eq_of_zero_le hbit]
      exact ih (idx + 1) hvalid
    · rw [Bit4.eq_of_one_le hbit]
      have hhead := hvalid _ List.mem_cons_self
      have htail := fun r hr => hvalid r (List.mem_cons_of_mem _ hr)
      rw [ih (idx + 1) htail]
      rcases Option.isSome_iff_exists.mp hhead.2.1 with ⟨a, ha⟩
      rcases Option.isSome_iff_exists.mp hhead.2.2 with ⟨v, hv⟩
      have hsnap : Bit4.arrayLe (if writep then pre1 else post1) (if writep then pre2 else post2) := by
        cases writep <;> assumption
      dsimp only at ha hv
      have ha' := laneAddress_mono hpre lane writep ha
      have hv' := laneWord_mono hsnap lane writep hv
      rw [ha, hv, ha', hv']
    · exact False.elim (by have := (hvalid _ List.mem_cons_self).1; cases this)
    · exact False.elim (by have := (hvalid _ List.mem_cons_self).1; cases this)

private theorem laneRowsToEvents_valid_rows {isWrite : Bool} {owner : Option Nat} {rows : List ActiveRow}
    (h : noInvalidEvents (laneRowsToEvents isWrite owner rows)) :
    ∀ r ∈ rows, r.unobsEn = false ∧ r.addr.isSome = true ∧ r.val.isSome = true := by
  intro r hr
  have hev := h _ (List.mem_map_of_mem hr)
  cases hu : r.unobsEn
  · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hev
    cases owner with
    | none => exact False.elim hev
    | some _ =>
      cases ha : r.addr with
      | none => rw [ha] at hev; exact False.elim hev
      | some _ =>
        cases hv : r.val with
        | none => rw [ha, hv] at hev; exact False.elim hev
        | some _ => exact ⟨rfl, rfl, rfl⟩
  · simp [hu] at hev

private theorem romKind_beq_iff (x1 x2 : RomKind) : (x1 == x2) = true ↔ x1 = x2 := by
  cases x1 <;> cases x2 <;> decide

private theorem bank_beq_iff (x1 x2 : Bank) : (x1 == x2) = true ↔ x1 = x2 := by
  cases x1 <;> cases x2 <;> decide

private theorem addr_beq_iff (x1 x2 : Addr) : (x1 == x2) = true ↔ x1 = x2 := by
  cases x1 <;> cases x2 <;>
    simp [BEq.beq, instBEqAddr.beq, show ∀ u w : RomKind, (instBEqRomKind.beq u w = true) ↔ u = w from romKind_beq_iff,
          show ∀ u w : Bank, (instBEqBank.beq u w = true) ↔ u = w from bank_beq_iff]

private theorem optionAddr_beq_iff (x1 x2 : Option Addr) : (instBEqOption.beq x1 x2 = true) ↔ x1 = x2 := by
  cases x1 with
  | none => cases x2 <;> simp [instBEqOption.beq]
  | some u =>
    cases x2 with
    | none => simp [instBEqOption.beq]
    | some w =>
      change (u == w) = true ↔ some u = some w
      rw [addr_beq_iff, Option.some.injEq]

private theorem optionInt_beq_iff (x1 x2 : Option Int) : (instBEqOption.beq x1 x2 = true) ↔ x1 = x2 := by
  cases x1 <;> cases x2 <;> simp [instBEqOption.beq, BEq.beq]

private theorem activeRow_beq_iff (x1 x2 : ActiveRow) : (x1 == x2) = true ↔ x1 = x2 := by
  cases x1; cases x2
  simp [BEq.beq, instBEqActiveRow.beq, optionAddr_beq_iff, optionInt_beq_iff]

private theorem removeFirst_mem_iff (row r : ActiveRow) (l : List ActiveRow) (hl : row ∈ l) :
    (r = row ∨ r ∈ removeFirst row l) ↔ r ∈ l := by
  induction l with
  | nil => cases hl
  | cons x xs ihx =>
    unfold removeFirst
    by_cases hrx : row = x
    · subst hrx
      have heq : (row == row) = true := (activeRow_beq_iff row row).mpr rfl
      simp [heq]
    · have hne : (row == x) = false := by
        cases hb : (row == x)
        · rfl
        · exact absurd ((activeRow_beq_iff row x).mp hb) hrx
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      have hxs : row ∈ xs := by
        rcases List.mem_cons.mp hl with h1 | h2
        · exact absurd h1 hrx
        · exact h2
      have hih := ihx hxs
      constructor
      · rintro (rfl | hrx' | hrm)
        · exact Or.inr hxs
        · exact Or.inl hrx'
        · exact Or.inr (hih.mp (Or.inr hrm))
      · rintro (rfl | hrm)
        · exact Or.inr (Or.inl rfl)
        · rcases hih.mpr hrm with rfl | hrm'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hrm')

private theorem orderPhysicalReads_mem_iff (roles : List ObserverRole) (active : List ActiveRow) (r : ActiveRow) :
    r ∈ orderPhysicalReads roles active ↔ r ∈ active := by
  induction roles generalizing active with
  | nil => rfl
  | cons role rs ih =>
    unfold orderPhysicalReads
    dsimp only
    cases hf : active.find? (fun row => row.bank == observerRoleBank role) with
    | none => exact ih active
    | some row =>
      have hrm : row ∈ active := List.mem_of_find?_eq_some hf
      simp only [List.mem_cons, ih (removeFirst row active)]
      exact removeFirst_mem_iff row r active hrm

private theorem observedIssueClasses_eq_of_le {pre1 pre2 post1 post2 : Array Bit4}
    (hpre : Bit4.arrayLe pre1 pre2) (hpost : Bit4.arrayLe post1 post2)
    (hnoUnobs : ∀ c ∈ observedIssueClasses pre1 post1, match c with | .unobserved _ => False | _ => True) :
    observedIssueClasses pre2 post2 = observedIssueClasses pre1 post1 := by
  have hSamp : ∀ (cls : IssueClass) (name : String),
      (∀ c ∈ sampledStrobe cls name pre1, match c with | .unobserved _ => False | _ => True) →
      sampledStrobe cls name pre2 = sampledStrobe cls name pre1 := by
    intro cls name h
    unfold sampledStrobe at h ⊢
    cases hc : controlSample name pre1 with
    | none => rw [hc] at h; exact False.elim (h _ List.mem_cons_self)
    | some v =>
      rw [controlSample_mono hpre name hc]
  have hSlow : ∀ (cls : IssueClass) (name : String),
      (∀ c ∈ slowLaunchStrobe cls name pre1 post1, match c with | .unobserved _ => False | _ => True) →
      slowLaunchStrobe cls name pre2 post2 = slowLaunchStrobe cls name pre1 post1 := by
    intro cls name h
    unfold slowLaunchStrobe at h ⊢
    cases h1 : controlSample name pre1 <;> cases h2 : controlSample name post1 <;> rw [h1, h2] at h
    · exact False.elim (h _ List.mem_cons_self)
    · rename_i v2
      cases v2 with
      | zero =>
        rw [controlSample_mono hpost name h2]
        cases controlSample name pre2 with
        | none => rfl
        | some w => cases w <;> rfl
      | succ k2 =>
        cases k2 <;> exact False.elim (h _ List.mem_cons_self)
    · rename_i v1
      cases v1 with
      | zero => exact False.elim (h _ List.mem_cons_self)
      | succ k1 =>
        cases k1 with
        | zero =>
          rw [controlSample_mono hpre name h1]
          simp only [Nat.zero_add]
          cases controlSample name post2 with
          | none => rfl
          | some w =>
            cases w with
            | zero => rfl
            | succ _ => simp
        | succ _ => exact False.elim (h _ List.mem_cons_self)
    · rename_i v1 v2
      rw [controlSample_mono hpre name h1, controlSample_mono hpost name h2]
  unfold observedIssueClasses at hnoUnobs ⊢
  rw [hSamp .fast ":fast" (fun c hc => hnoUnobs c (by simp [hc])),
      hSamp .general ":general" (fun c hc => hnoUnobs c (by simp [hc])),
      hSamp .trained ":trained" (fun c hc => hnoUnobs c (by simp [hc])),
      hSlow .divider ":divider" (fun c hc => hnoUnobs c (by simp [hc])),
      hSlow .root ":root" (fun c hc => hnoUnobs c (by simp [hc]))]

private theorem option_mapM_mono {α β : Type} (f1 f2 : α → Option β)
    (hf : ∀ a b, f1 a = some b → f2 a = some b) :
    ∀ (l : List α) {bs : List β}, l.mapM f1 = some bs → l.mapM f2 = some bs := by
  intro l
  induction l with
  | nil => intro bs h; exact h
  | cons a rest ih =>
    intro bs h
    simp only [List.mapM_cons, Bind.bind, Option.bind] at h ⊢
    cases h1 : f1 a with
    | none => rw [h1] at h; cases h
    | some b =>
      rw [h1] at h
      rw [hf a b h1]
      cases h2 : rest.mapM f1 with
      | none => rw [h2] at h; cases h
      | some bs' =>
        rw [h2] at h
        rw [ih h2]
        exact h

private theorem observedIssueArgs_mono {pre1 pre2 : Array Bit4} (hpre : Bit4.arrayLe pre1 pre2)
    (roles : List ObserverRole) (fetched : List FetchedEntry) (iOpt : Option Nat)
    {args : List (Option Addr × Int)}
    (h : observedIssueArgs roles fetched iOpt pre1 = some args) :
    observedIssueArgs roles fetched iOpt pre2 = some args := by
  unfold observedIssueArgs at h ⊢
  refine option_mapM_mono _ _ (fun role x h1 => ?_) roles h
  cases role with
  | imm _ => exact h1
  | idxI => exact h1
  | bank b =>
    dsimp only at h1 ⊢
    cases hf : fetched.find? (fun f => f.bank == b) with
    | none => rw [hf] at h1; cases h1
    | some f =>
      rw [hf] at h1
      dsimp only at h1 ⊢
      cases ha : f.addr with
      | none => rw [ha] at h1; cases h1
      | some addr =>
        rw [ha] at h1
        cases hl : observerLanes[f.laneIdx]? with
        | none => rw [hl] at h1; cases h1
        | some lane =>
          rw [hl] at h1
          dsimp only at h1 ⊢
          cases hw : laneWord lane false pre1 with
          | none => rw [hw] at h1; cases h1
          | some v => rw [hw] at h1; rw [laneWord_mono hpre lane false hw]; exact h1

private theorem hwRecoverDestOfMask_mono {pre1 pre2 : Array Bit4} (hpre : Bit4.arrayLe pre1 pre2)
    (mask : Nat) {dst : Addr} (h : hwRecoverDestOfMask mask pre1 = some dst) :
    hwRecoverDestOfMask mask pre2 = some dst := by
  unfold hwRecoverDestOfMask at h ⊢
  cases hsel : selectedDestLanes mask with
  | nil => rw [hsel] at h; cases h
  | cons idx rest =>
    rw [hsel] at h
    cases rest with
    | cons _ _ => cases h
    | nil =>
      dsimp only at h ⊢
      cases hl : observerLanes[idx]? with
      | none => rw [hl] at h; cases h
      | some lane => rw [hl] at h; exact laneAddress_mono hpre lane true h

private theorem hwRecoverPhysicalDestination_mono {pre1 pre2 : Array Bit4} (hpre : Bit4.arrayLe pre1 pre2)
    (pc ell i j k pos : Nat) (op : Op) {dst : Addr}
    (h : hwRecoverPhysicalDestination pc ell i j k pos op pre1 = some dst) :
    hwRecoverPhysicalDestination pc ell i j k pos op pre2 = some dst := by
  unfold hwRecoverPhysicalDestination at h ⊢
  exact hwRecoverDestOfMask_mono hpre _ h

private theorem list_flatMap_congr {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem opt6_bind_mono {α β γ : Type}
    (f1 f2 : Nat → Nat → Nat → Nat → Nat → Nat → α → Option β)
    (hf : ∀ pc ell i j k pos op {dst}, f1 pc ell i j k pos op = some dst → f2 pc ell i j k pos op = some dst)
    (pcOpt ellOpt iOpt jOpt kOpt posOpt : Option Nat) (dec : Option (α × γ)) {dst : β}
    (h : (do let pc ← pcOpt; let ell ← ellOpt; let i ← iOpt; let j ← jOpt; let k ← kOpt; let pos ← posOpt
             let (op, _) ← dec; f1 pc ell i j k pos op) = some dst) :
    (do let pc ← pcOpt; let ell ← ellOpt; let i ← iOpt; let j ← jOpt; let k ← kOpt; let pos ← posOpt
        let (op, _) ← dec; f2 pc ell i j k pos op) = some dst := by
  cases pcOpt with | none => cases h | some pc =>
  cases ellOpt with | none => cases h | some ell =>
  cases iOpt with | none => cases h | some i =>
  cases jOpt with | none => cases h | some j =>
  cases kOpt with | none => cases h | some k =>
  cases posOpt with | none => cases h | some pos =>
  cases dec with | none => cases h | some pr =>
  rcases pr with ⟨op, _⟩
  exact hf pc ell i j k pos op h

private theorem issueClassesToEvents_eq_of_le {pre1 pre2 post1 post2 : Array Bit4}
    (hpre : Bit4.arrayLe pre1 pre2) (hpost : Bit4.arrayLe post1 post2)
    (classes : List IssueClass) (owner : Option Nat)
    (pcOpt ellOpt iOpt jOpt kOpt posOpt : Option Nat) (fetched : List FetchedEntry)
    (hnoInv : noInvalidEvents (issueClassesToEvents classes owner pcOpt ellOpt iOpt jOpt kOpt posOpt fetched pre1 post1)) :
    (∀ c ∈ classes, match c with | .unobserved _ => False | _ => True) ∧
    issueClassesToEvents classes owner pcOpt ellOpt iOpt jOpt kOpt posOpt fetched pre2 post2 =
      issueClassesToEvents classes owner pcOpt ellOpt iOpt jOpt kOpt posOpt fetched pre1 post1 := by
  cases classes with
  | nil =>
    exact ⟨fun _ hc => (nomatch hc),
      (issueClassesToEvents_nil owner pcOpt ellOpt iOpt jOpt kOpt posOpt fetched pre2 post2).trans
      (issueClassesToEvents_nil owner pcOpt ellOpt iOpt jOpt kOpt posOpt fetched pre1 post1).symm⟩
  | cons c cs =>
    unfold issueClassesToEvents at hnoInv ⊢
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hnoInv ⊢
    generalize pcOpt.bind hwDecodePc = dec at hnoInv ⊢
    generalize hrecFn : hwRecoverPhysicalDestination = recFn at hnoInv ⊢
    have hrecMono : ∀ pc ell i j k pos op {dst},
        recFn pc ell i j k pos op pre1 = some dst →
        recFn pc ell i j k pos op pre2 = some dst := by
      rw [← hrecFn]
      exact fun pc ell i j k pos op _ h => hwRecoverPhysicalDestination_mono hpre pc ell i j k pos op h
    clear hrecFn
    generalize hdst1eq : (do
        let pc ← pcOpt; let ell ← ellOpt; let i ← iOpt; let j ← jOpt; let k ← kOpt; let pos ← posOpt
        let (op, _) ← dec; recFn pc ell i j k pos op pre1) = d1 at hnoInv ⊢
    generalize hdst2eq : (do
        let pc ← pcOpt; let ell ← ellOpt; let i ← iOpt; let j ← jOpt; let k ← kOpt; let pos ← posOpt
        let (op, _) ← dec; recFn pc ell i j k pos op pre2) = d2
    cases owner with
    | none =>
      have hfirst := fun e he => hnoInv e (List.mem_flatMap.mpr ⟨c, List.mem_cons_self, he⟩)
      exact False.elim (hfirst _ List.mem_cons_self)
    | some o =>
      cases dec with
      | none =>
        have hfirst := fun e he => hnoInv e (List.mem_flatMap.mpr ⟨c, List.mem_cons_self, he⟩)
        exact False.elim (hfirst _ List.mem_cons_self)
      | some pr =>
        rcases pr with ⟨op, roles⟩
        cases d1 with
        | none =>
          have hfirst := fun e he => hnoInv e (List.mem_flatMap.mpr ⟨c, List.mem_cons_self, he⟩)
          exact False.elim (hfirst _ List.mem_cons_self)
        | some dst =>
          have hd2 : d2 = some dst :=
            hdst2eq.symm.trans (opt6_bind_mono
              (fun pc ell i j k pos op => recFn pc ell i j k pos op pre1)
              (fun pc ell i j k pos op => recFn pc ell i j k pos op pre2)
              hrecMono pcOpt ellOpt iOpt jOpt kOpt posOpt (some (op, roles)) hdst1eq)
          subst hd2
          refine ⟨?_, ?_⟩
          · intro x hx
            have hxi := fun e he => hnoInv e (List.mem_flatMap.mpr ⟨x, hx, he⟩)
            dsimp only at hxi
            cases hrec : classRecognizesOp x op
            · simp only [hrec, Bool.not_false, ↓reduceIte] at hxi
              exact False.elim (hxi _ List.mem_cons_self)
            · cases x <;> simp [classRecognizesOp] at hrec ⊢
          · apply list_flatMap_congr
            intro x hx
            have hxi := fun e he => hnoInv e (List.mem_flatMap.mpr ⟨x, hx, he⟩)
            dsimp only at hxi ⊢
            cases hrec : classRecognizesOp x op
            · simp only [hrec, Bool.not_false, ↓reduceIte] at hxi
              exact False.elim (hxi _ List.mem_cons_self)
            · simp only [hrec, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hxi ⊢
              cases hargs : observedIssueArgs roles fetched iOpt pre1 with
              | none => rw [hargs] at hxi; exact False.elim (hxi _ List.mem_cons_self)
              | some args =>
                rw [hargs] at hxi
                rw [observedIssueArgs_mono hpre roles fetched iOpt hargs]
                dsimp only at hxi ⊢
                cases hauth : authenticateIssuePayload x op args pre1 post1
                · simp only [hauth, Bool.false_eq_true, ↓reduceIte] at hxi
                  exact False.elim (hxi _ List.mem_cons_self)
                · rw [authenticateIssuePayload_mono hpre hpost x op args hauth]

private theorem append8_congr {α : Type} {a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 g1 g2 h1 h2 : List α}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2)
    (he : e1 = e2) (hf : f1 = f2) (hg : g1 = g2) (hh : h1 = h2) :
    a1 ++ b1 ++ c1 ++ d1 ++ e1 ++ f1 ++ g1 ++ h1 =
    a2 ++ b2 ++ c2 ++ d2 ++ e2 ++ f2 ++ g2 ++ h2 := by
  subst ha hb hc hd he hf hg hh; rfl

private theorem observeBoardEdge_uartTx (pre post : Array Bit4) (edge : Nat) (ghost : ObserverGhost) :
    (observeBoardEdge pre post edge ghost).1.uartTx = observedUartTx post := rfl

/-- **Main Observer Monotonicity Lemma**:
    If `pre1 ≤ pre2`, `post1 ≤ post2`, all sampled control contacts are binary on `(pre1, post1)`
    (with `:respond` binary whenever `:done = some 1`), `observedUartTx post1 = some b`, and
    `observeBoardEdge pre1 post1 edge ghost` emits NO `.invalid` events, then
    `observeBoardEdge pre2 post2 edge ghost = observeBoardEdge pre1 post1 edge ghost`! -/
theorem observeBoardEdge_eq_of_arrayLe {pre1 pre2 post1 post2 : Array Bit4}
    (hpre : Bit4.arrayLe pre1 pre2) (hpost : Bit4.arrayLe post1 post2)
    (edge : Nat) (ghost : ObserverGhost)
    (hDone  : (controlSample ":done" pre1).isSome = true)
    (hResp  : controlSample ":done" pre1 = some 1 → (controlSample ":respond" pre1).isSome = true)
    (hBPre  : (controlSample ":busy" pre1).isSome = true)
    (hBPost : (controlSample ":busy" post1).isSome = true)
    (hPc    : (controlSample ":pc" pre1).isSome = true)
    (hAge   : (controlSample ":age" pre1).isSome = true)
    (hEll   : (controlSample ":ell" pre1).isSome = true)
    (hI     : (controlSample ":i" pre1).isSome = true)
    (hJ     : (controlSample ":j" pre1).isSome = true)
    (hK     : (controlSample ":k" pre1).isSome = true)
    (hPos   : (controlSample ":pos" pre1).isSome = true)
    (hTx    : (observedUartTx post1).isSome = true)
    (hNoInv : noInvalidEvents (observeBoardEdge pre1 post1 edge ghost).1.events) :
    observeBoardEdge pre2 post2 edge ghost = observeBoardEdge pre1 post1 edge ghost := by
  unfold observeBoardEdge at hNoInv ⊢
  dsimp only at hNoInv ⊢
  rw [noInvalidEvents_append, noInvalidEvents_append, noInvalidEvents_append,
      noInvalidEvents_append, noInvalidEvents_append, noInvalidEvents_append,
      noInvalidEvents_append] at hNoInv
  rcases hNoInv with ⟨⟨⟨⟨⟨⟨⟨hRstNI, hClrNI⟩, hReadNI⟩, hIssNI⟩, hWriteNI⟩, hWinNI⟩, hTapeNI⟩, hStrNI⟩
  have hRstEq : controlSample ":rst" pre2 = controlSample ":rst" pre1 := by
    cases hr : controlSample ":rst" pre1 with
    | none => rw [hr] at hRstNI; exact False.elim (hRstNI _ List.mem_cons_self)
    | some v => exact controlSample_mono hpre ":rst" hr
  have hPermEq : controlSample ":permit" pre2 = controlSample ":permit" pre1 := by
    cases hp : controlSample ":permit" pre1 with
    | none => rw [hp] at hClrNI; exact False.elim (hClrNI _ List.mem_cons_self)
    | some v => exact controlSample_mono hpre ":permit" hp
  have hCtrlEq : ∀ name, (controlSample name pre1).isSome = true →
      controlSample name pre2 = controlSample name pre1 := by
    intro name h
    rcases Option.isSome_iff_exists.mp h with ⟨v, hv⟩
    rw [hv, controlSample_mono hpre name hv]
  have hDoneEq := hCtrlEq ":done" hDone
  have hBPreEq := hCtrlEq ":busy" hBPre
  have hBPostEq : controlSample ":busy" post2 = controlSample ":busy" post1 := by
    rcases Option.isSome_iff_exists.mp hBPost with ⟨v, hv⟩
    rw [hv, controlSample_mono hpost ":busy" hv]
  have hPcEq  := hCtrlEq ":pc" hPc
  have hAgeEq := hCtrlEq ":age" hAge
  have hEllEq := hCtrlEq ":ell" hEll
  have hIEq   := hCtrlEq ":i" hI
  have hJEq   := hCtrlEq ":j" hJ
  have hKEq   := hCtrlEq ":k" hK
  have hPosEq := hCtrlEq ":pos" hPos
  have hTxEq : observedUartTx post2 = observedUartTx post1 := by
    rcases Option.isSome_iff_exists.mp hTx with ⟨b, hb⟩
    rw [hb, observedUartTx_mono hpost hb]
  have hReadsEq : activePhysicalRows false pre2 post2 = activePhysicalRows false pre1 post1 := by
    apply activePhysicalRowsAux_eq_of_le hpre hpost false 0 observerLanes.toList
    intro r hr
    have hmem : r ∈ orderPhysicalReads (match (controlSample ":pc" pre1).bind hwDecodePc with
        | some (_, rs) => rs | none => []) (activePhysicalRows false pre1 post1) :=
      (orderPhysicalReads_mem_iff _ _ r).mpr hr
    exact laneRowsToEvents_valid_rows hReadNI r hmem
  have hWritesEq : activePhysicalRows true pre2 post2 = activePhysicalRows true pre1 post1 := by
    apply activePhysicalRowsAux_eq_of_le hpre hpost true 0 observerLanes.toList
    intro r hr
    by_cases ht : r.bank == ":tape"
    · exact laneRowsToEvents_valid_rows hTapeNI r (List.mem_filter.mpr ⟨hr, ht⟩)
    · have hnt : (r.bank != ":tape") = true := by simp [bne, ht]
      exact laneRowsToEvents_valid_rows hWriteNI r (List.mem_filter.mpr ⟨hr, hnt⟩)
  have hIss := issueClassesToEvents_eq_of_le hpre hpost (observedIssueClasses pre1 post1)
    ghost.owner (controlSample ":pc" pre1) (controlSample ":ell" pre1)
    (controlSample ":i" pre1) (controlSample ":j" pre1) (controlSample ":k" pre1)
    (controlSample ":pos" pre1) ghost.fetched hIssNI
  have hClsEq : observedIssueClasses pre2 post2 = observedIssueClasses pre1 post1 :=
    observedIssueClasses_eq_of_le hpre hpost hIss.1
  have hIssEq :
      issueClassesToEvents (observedIssueClasses pre2 post2) ghost.owner
        (controlSample ":pc" pre2) (controlSample ":ell" pre2) (controlSample ":i" pre2)
        (controlSample ":j" pre2) (controlSample ":k" pre2) (controlSample ":pos" pre2)
        ghost.fetched pre2 post2 =
      issueClassesToEvents (observedIssueClasses pre1 post1) ghost.owner
        (controlSample ":pc" pre1) (controlSample ":ell" pre1) (controlSample ":i" pre1)
        (controlSample ":j" pre1) (controlSample ":k" pre1) (controlSample ":pos" pre1)
        ghost.fetched pre1 post1 := by
    rw [hClsEq, hPcEq, hEllEq, hIEq, hJEq, hKEq, hPosEq]
    exact hIss.2
  have hStr1 : checkTerminalAliases physicalStrobeFields pre1 post1 = true := by
    cases hs : checkTerminalAliases physicalStrobeFields pre1 post1
    · rw [hs] at hStrNI; exact False.elim (hStrNI _ List.mem_cons_self)
    · rfl
  have hStr2 : checkTerminalAliases physicalStrobeFields pre2 post2 = true :=
    checkTerminalAliases_mono hpre hpost physicalStrobeFields hStr1
  refine Prod.ext ?_ ?_
  · rw [hTxEq]
    apply congrArg (EdgeRecord.mk _)
    refine append8_congr
      (by rw [hRstEq])
      (by rw [hPermEq])
      (by rw [hPcEq, hReadsEq])
      hIssEq
      (by rw [hWritesEq])
      ?_
      (by rw [hDoneEq, hWritesEq])
      (by rw [hStr1, hStr2])
    rw [hDoneEq, hWritesEq]
    cases hd1 : (controlSample ":done" pre1 == some 1)
    · rfl
    · have hdEq : controlSample ":done" pre1 = some 1 := beq_iff_eq.mp hd1
      have hREq := hCtrlEq ":respond" (hResp hdEq)
      rw [hREq]
      simp only [hd1, Bool.true_and] at hWinNI ⊢
      cases hcond : (!(List.filter (fun r => r.bank == ":tape") (activePhysicalRows true pre1 post1)).isEmpty ||
                     controlSample ":respond" pre1 == some 1)
      · rfl
      · simp only [hcond, ↓reduceIte] at hWinNI ⊢
        cases hg : ghost.owner with
        | none => rfl
        | some o =>
          rw [hg] at hWinNI
          cases hw : controlSample ":winner" pre1 with
          | none => rw [hw] at hWinNI; exact False.elim (hWinNI _ List.mem_cons_self)
          | some w => rw [controlSample_mono hpre ":winner" hw]
  · rw [hRstEq, hPermEq, hDoneEq, hBPreEq, hBPostEq, hAgeEq, hPcEq, hReadsEq]

/-! ## 5. `tpV2EffectsOk` Implies Zero `.invalid` Events -/

private theorem tpReads_noInvalid (args : List (Option Addr × Int)) (owner : Nat) :
    noInvalidEvents (tpReads args owner) := by
  induction args with
  | nil => intro e he; cases he
  | cons a rest ih =>
    intro e he
    unfold tpReads at he
    simp only [List.filterMap_cons] at he
    cases ha : a.1 with
    | none =>
      rw [ha] at he
      exact ih e he
    | some addr =>
      rw [ha] at he
      rcases List.mem_cons.mp he with rfl | hmem
      · trivial
      · exact ih e hmem

private theorem tpEngine_noInvalid (rom : RomFn) (s : ServiceState) :
    noInvalidEvents (tpEngine rom s).2.1 := by
  unfold tpEngine
  cases s.plan with
  | nil => intro e he; cases he
  | cons blk rest =>
    dsimp only
    generalize htxn : (if s.age == 0 then tpTransaction (tpDecode blk s.index) s.ram rom s.tape
                       else s.txn.getD { op := .copy, args := [], dst := .scalar .a, val := 0 }) = txn
    have hBase : noInvalidEvents (if s.age == 0 then
          tpReads (if txn.op == .embed || txn.op == .lut then txn.args.dropLast else txn.args) s.owner
        else if s.age == 1 && (txn.op == .embed || txn.op == .lut) then
          tpReads (match txn.args.getLast? with | some x => [x] | none => []) s.owner
        else if s.age == 2 then
          [.issue s.owner txn.op txn.args txn.dst]
        else if s.age == tpSlot txn.op - 1 then
          [.write s.owner txn.dst txn.val]
        else []) := by
      split
      · exact tpReads_noInvalid _ _
      · split
        · exact tpReads_noInvalid _ _
        · split
          · intro e he; rcases List.mem_singleton.mp he with rfl; trivial
          · split
            · intro e he; rcases List.mem_singleton.mp he with rfl; trivial
            · intro e he; cases he
    split
    · exact hBase
    · split
      · exact hBase
      · rw [noInvalidEvents_append]
        refine ⟨hBase, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | h2
        · trivial
        · rcases List.mem_singleton.mp h2 with rfl; trivial

private theorem tpDispatch_noInvalid (rom : RomFn) (pkt : Option (List Nat)) (edge : Nat) (s : ServiceState) :
    noInvalidEvents (tpDispatch rom pkt edge s).2.1 := by
  unfold tpDispatch
  dsimp only
  cases hk : tpKind pkt with
  | none =>
    simp only
    split
    · exact tpEngine_noInvalid rom s
    · intro e he; cases he
  | some k =>
    cases k with
    | clear =>
      simp only
      split
      · intro e he; rcases List.mem_singleton.mp he with rfl; trivial
      · split
        · exact tpEngine_noInvalid rom s
        · intro e he; cases he
    | malformed =>
      simp only
      split
      · exact tpEngine_noInvalid rom s
      · intro e he; cases he
    | append =>
      simp only
      split
      · exact tpEngine_noInvalid rom s
      · split
        · intro e he; rcases List.mem_singleton.mp he with rfl; trivial
        · intro e he; cases he
    | step =>
      simp only
      split
      · exact tpEngine_noInvalid rom s
      · split
        · intro e he; cases he
        · intro e he; cases he

private theorem tpCycle_noInvalid (pins : Bool × Bool) (edge : Nat) (rom : RomFn) (s : ServiceState) :
    noInvalidEvents (tpCycle pins edge rom s).2.1 := by
  rcases pins with ⟨rst, rx⟩
  unfold tpCycle
  cases rst with
  | false => intro e he; rcases List.mem_singleton.mp he with rfl; trivial
  | true =>
    dsimp only
    cases htx : s.tx.isSome with
    | true => simp; intro e he; cases he
    | false =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact tpDispatch_noInvalid rom _ edge _

private theorem tpV2MatchReads_sub (expected observed seen : List Event)
    (h : tpV2MatchReads expected observed seen = true) :
    ∀ e ∈ observed, e ∈ expected := by
  induction expected generalizing observed seen with
  | nil =>
    intro e he
    unfold tpV2MatchReads at h
    cases observed with
    | nil => cases he
    | cons _ _ => cases h
  | cons x xs ih =>
    intro e he
    unfold tpV2MatchReads at h
    cases observed with
    | nil => cases he
    | cons o os =>
      dsimp only at h
      split at h
      · rename_i hxo
        have hEq : x = o := beq_iff_eq.mp hxo
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hEq ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem x (ih os (x :: seen) h e hmem)
      · simp only [Bool.and_eq_true] at h
        exact List.mem_cons_of_mem x (ih (o :: os) seen h.2 e he)

private theorem tpV2EffectsOk_noInvalid {expected observed : List Event}
    (h : tpV2EffectsOk expected observed = true) (hexp : noInvalidEvents expected) :
    noInvalidEvents observed := by
  unfold tpV2EffectsOk at h
  split at h
  · intro e he
    exact hexp e (tpV2MatchReads_sub expected observed [] h e he)
  · have hEq : expected = observed := beq_iff_eq.mp h
    rw [← hEq]; exact hexp

/-! ## 6. Exact Gowin `prim_sim.v` Reset & Step Refinement Theorems -/

private theorem wire4_cone_valid :
    checkConeCells serviceNetlist #[3734] #[.lut3 0xef 4 5 6 7] = true := by
  native_decide

private theorem wire2534_cone_valid :
    checkConeCells serviceNetlist #[2488] #[.lut3 0x40 2534 5395 3805 5396] = true := by
  native_decide

private theorem wire2534_zero_of_valid_false (st : CircuitState) (wSeed : Array Bit4)
    (hwsz : wSeed.size = serviceNetlist.numWires)
    (h5396 : (evalCombAll serviceNetlist st wSeed).getD 5396 .x = .zero) :
    (evalCombAll serviceNetlist st wSeed).getD 2534 .x = .zero := by
  have hc := checkConeCells_sound serviceNetlist #[2488] #[.lut3 0x40 2534 5395 3805 5396]
    serviceNetlist_ssa wire2534_cone_valid st wSeed hwsz
  have h2534 := hc 0 (by decide)
  dsimp only [CombCellEq] at h2534
  rw [h2534, h5396]
  cases (evalCombAll serviceNetlist st wSeed).getD 5395 .x <;>
    cases (evalCombAll serviceNetlist st wSeed).getD 3805 .x <;> decide

private theorem wire4_one_of_done_permit (st : CircuitState) (wSeed : Array Bit4)
    (hwsz : wSeed.size = serviceNetlist.numWires)
    (h6 : (evalCombAll serviceNetlist st wSeed).getD 6 .x = .one)
    (h7 : (evalCombAll serviceNetlist st wSeed).getD 7 .x = .one) :
    (evalCombAll serviceNetlist st wSeed).getD 4 .x = .one := by
  have hc := checkConeCells_sound serviceNetlist #[3734] #[.lut3 0xef 4 5 6 7]
    serviceNetlist_ssa wire4_cone_valid st wSeed hwsz
  have h4 := hc 0 (by decide)
  dsimp only [CombCellEq] at h4
  rw [h4, h6, h7]
  cases (evalCombAll serviceNetlist st wSeed).getD 5 .x <;> decide

private theorem allX_reset_probes_ok (rx : Bool) :
    let r := evalObservedRise serviceNetlist serviceRoms (allXState serviceNetlist) (AssertedReset.serviceInputs false rx)
    controlSample ":rst" r.2.1 = some 0 ∧
    controlSample ":permit" r.2.1 = some 1 ∧
    controlSample ":done" r.2.1 = some 0 ∧
    observedUartTx r.2.2 = some true ∧
    all47LanesSilent r.2.1 = true ∧
    observedIssueClasses r.2.1 r.2.2 = [] ∧
    checkTerminalAliases physicalStrobeFields r.2.1 r.2.2 = true := by
  cases rx <;> native_decide

private theorem bit4_beq_zero_iff (b : Bit4) : (b == .zero) = true ↔ b = .zero := by
  cases b <;> decide

private theorem activePhysicalRows_nil_of_silent (writep : Bool) (preW postW : Array Bit4)
    (h : all47LanesSilent preW = true) :
    activePhysicalRows writep preW postW = [] := by
  unfold all47LanesSilent at h
  have hall : ∀ l ∈ observerLanes.toList, evalProbeBit preW l.re = .zero ∧ evalProbeBit preW l.we = .zero := by
    intro l hl
    have h1 := Array.all_eq_true.mp h
    rcases List.mem_iff_getElem.mp hl with ⟨i, hi, rfl⟩
    have hi' : i < observerLanes.size := by simpa using hi
    have h2 := h1 i hi'
    simp only [Bool.and_eq_true, bit4_beq_zero_iff] at h2
    simpa [Array.getElem_toList] using h2
  have haux : ∀ (idx : Nat) (ls : List LaneContact),
      (∀ l ∈ ls, evalProbeBit preW l.re = .zero ∧ evalProbeBit preW l.we = .zero) →
      activePhysicalRowsAux writep preW postW idx ls = [] := by
    intro idx ls
    induction ls generalizing idx with
    | nil => intro _; rfl
    | cons l rest ih =>
      intro hl
      unfold activePhysicalRowsAux
      have h1 := hl l List.mem_cons_self
      cases writep
      · simp only [Bool.false_eq_true, ↓reduceIte, h1.1]
        exact ih (idx + 1) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      · simp only [↓reduceIte, h1.2]
        exact ih (idx + 1) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
  exact haux 0 observerLanes.toList hall

private theorem all47LanesSilent_mono {w1 w2 : Array Bit4} (hw : Bit4.arrayLe w1 w2)
    (h : all47LanesSilent w1 = true) : all47LanesSilent w2 = true := by
  unfold all47LanesSilent at h ⊢
  rw [Array.all_eq_true] at h ⊢
  intro i hi
  have h1 := h i hi
  simp only [Bool.and_eq_true, bit4_beq_zero_iff] at h1 ⊢
  exact ⟨Bit4.eq_of_zero_le (h1.1 ▸ evalProbeBit_mono hw _),
         Bit4.eq_of_zero_le (h1.2 ▸ evalProbeBit_mono hw _)⟩

/-- Generic one-way simulation transfer for asserted reset record: holds for ANY
    transition result `rV` simulated by `evalObservedRise` (including `evalObservedRiseGowin`
    and `evalObservedRiseVerilog lib`). -/
theorem s14_asserted_reset_emits_board_record_of_sim
    (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup) (rx : Bool)
    (edge : Nat) (ghost : ObserverGhost)
    (rV : CircuitState × Array Bit4 × Array Bit4)
    (hsim : let rL := evalObservedRise serviceNetlist serviceRoms powerup (AssertedReset.serviceInputs false rx)
            StateLe rL.1 rV.1 ∧ Bit4.arrayLe rL.2.1 rV.2.1 ∧ Bit4.arrayLe rL.2.2 rV.2.2) :
    observeBoardEdge rV.2.1 rV.2.2 edge ghost =
      ({ uartTx := some true, events := [.reset] }, ObserverGhost.empty) := by
  have hmono := evalObservedRise_mono serviceNetlist serviceNetlist_dsp_wf serviceRoms
    (allXState_le serviceNetlist powerup hsh) hsh (AssertedReset.serviceInputs false rx)
  have hpre : Bit4.arrayLe
      (evalObservedRise serviceNetlist serviceRoms (allXState serviceNetlist) (AssertedReset.serviceInputs false rx)).2.1
      rV.2.1 :=
    arrayLe_trans hmono.2.1 hsim.2.1
  have hpost : Bit4.arrayLe
      (evalObservedRise serviceNetlist serviceRoms (allXState serviceNetlist) (AssertedReset.serviceInputs false rx)).2.2
      rV.2.2 :=
    arrayLe_trans hmono.2.2 hsim.2.2
  rcases allX_reset_probes_ok rx with ⟨hRst, hPerm, hDone, hTx, hSil, hIss, hStr⟩
  have hSilG := all47LanesSilent_mono hpre hSil
  exact observeBoardEdge_reset_record _ _ edge ghost
    (controlSample_mono hpre ":rst" hRst)
    (controlSample_mono hpre ":permit" hPerm)
    (controlSample_mono hpre ":done" hDone)
    (observedUartTx_mono hpost hTx)
    (activePhysicalRows_nil_of_silent false _ _ hSilG)
    (activePhysicalRows_nil_of_silent true _ _ hSilG)
    (by rw [observedIssueClasses_eq_of_le hpre hpost (by rw [hIss]; intro _ h; cases h)]; exact hIss)
    (checkTerminalAliases_mono hpre hpost physicalStrobeFields hStr)

theorem s14_asserted_reset_emits_board_record_gowin
    (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup) (rx : Bool)
    (edge : Nat) (ghost : ObserverGhost) :
    let rG := evalObservedRiseGowin serviceNetlist serviceRoms powerup (AssertedReset.serviceInputs false rx)
    observeBoardEdge rG.2.1 rG.2.2 edge ghost =
      ({ uartTx := some true, events := [.reset] }, ObserverGhost.empty) :=
  s14_asserted_reset_emits_board_record_of_sim powerup hsh rx edge ghost _
    (evalObservedRise_simulates_gowin serviceNetlist serviceNetlist_dsp_wf serviceRoms
      (stateLe_refl powerup) hsh (AssertedReset.serviceInputs false rx))

/-- Generic one-way simulation transfer for reset establishment. -/
theorem core_service_reset_establishes_of_sim
    (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup)
    (b1 : Bool) (h279 : powerup.dffs.getD 279 .x = Bit4.ofBool b1) (rx : Bool)
    (rV : CircuitState × Array Bit4 × Array Bit4)
    (hsim : let rL := evalObservedRise serviceNetlist serviceRoms powerup (AssertedReset.serviceInputs false rx)
            StateLe rL.1 rV.1 ∧ Bit4.arrayLe rL.2.1 rV.2.1 ∧ Bit4.arrayLe rL.2.2 rV.2.2) :
    CoreServiceRel rV.1 tpReset ObserverGhost.empty := by
  have hrelL : CoreServiceRel
      (evalObservedRise serviceNetlist serviceRoms powerup (AssertedReset.serviceInputs false rx)).1
      tpReset ObserverGhost.empty := by
    rw [evalObservedRise_serviceInputs_eq_svcInputs]
    exact core_service_reset_establishes powerup hsh b1 h279 rx
  exact coreServiceRel_mono hsim.1 hrelL

/-- Under exact Gowin `prim_sim.v` 4-state semantics, an asserted reset edge from ANY
    arbitrary 4-state `powerup` with 2-state `dff 279` establishes `CoreServiceRel` at `tpReset`. -/
theorem core_service_reset_establishes_gowin
    (powerup : CircuitState) (hsh : StateShape serviceNetlist powerup)
    (b1 : Bool) (h279 : powerup.dffs.getD 279 .x = Bit4.ofBool b1) (rx : Bool) :
    CoreServiceRel
      (evalObservedRiseGowin serviceNetlist serviceRoms powerup (AssertedReset.serviceInputs false rx)).1
      tpReset ObserverGhost.empty :=
  core_service_reset_establishes_of_sim powerup hsh b1 h279 rx _
    (evalObservedRise_simulates_gowin serviceNetlist serviceNetlist_dsp_wf serviceRoms
      (stateLe_refl powerup) hsh (AssertedReset.serviceInputs false rx))

private theorem wireBitsEq_of_dffRange {n : Nat} (specs : Array DffPinSpec)
    (hval : checkDffSpecs serviceNetlist specs = true)
    (dffIdxs qWires : Array Nat) (off : Nat) (v : BitVec n)
    (hmatch : ∀ k : Fin n, off + k.val < specs.size ∧
      (specs.getD (off + k.val) default).idx = dffIdxs.getD k.val 0 ∧
      (specs.getD (off + k.val) default).q = qWires.getD k.val 0)
    (st : CircuitState) (hsh : StateShape serviceNetlist st) (rst rx : Bool)
    (h : dffBitsEq st dffIdxs v) :
    wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) qWires v := by
  intro k hk
  rcases hmatch ⟨k, hk⟩ with ⟨hbound, hidx, hq⟩
  have hwire := dffSpec_q_wire specs hval (off + k) hbound st hsh rst rx
  have hget : specs[off + k]'hbound = specs.getD (off + k) default := by
    simp [Array.getD, hbound]
  rw [hget, hq, hidx] at hwire
  exact hwire.trans (h k hk)

private theorem ctrl_contact_defs :
    0 < coreCtrlDffs.size ∧
    1 < rootDffs.size ∧
    3 < divCtrlDffs.size ∧
    0 < expDffs.size ∧
    (expDffs.getD 0 default).idx = exp_valid_dff ∧
    (expDffs.getD 0 default).q = 5396 ∧
    findContact controlContacts ":busy"    = some #[.wire 93] ∧
    findContact controlContacts ":done"    = some #[.wire 6] ∧
    findContact controlContacts ":respond" = some #[.wire 4] ∧
    findContact controlContacts ":pc"  = some (#[1182, 2240, 1181, 2241, 2148, 2151, 2154, 2157].map .wire) ∧
    findContact controlContacts ":age" = some (#[768, 769, 2093, 2097, 2099, 2102, 2105].map .wire) ∧
    findContact controlContacts ":ell" = some (#[282, 283, 284].map .wire) ∧
    findContact controlContacts ":i"   = some (#[1270, 1267, 1264, 1260, 1257, 1254, 1251, 1248, 1245].map .wire) ∧
    findContact controlContacts ":j"   = some (#[1995, 1993, 1991, 1989, 1987, 1985, 1983, 1961].map .wire) ∧
    findContact controlContacts ":k"   = some (#[2066, 2065, 2067].map .wire) ∧
    findContact controlContacts ":pos" = some (#[951, 952, 947, 5174, 940, 936, 932].map .wire) ∧
    (∀ k : Fin 8, 2 + k.val < coreCtrlDffs.size ∧ (coreCtrlDffs.getD (2 + k.val) default).idx = ctrl_pc_dffs.getD k.val 0 ∧ (coreCtrlDffs.getD (2 + k.val) default).q = (#[1182, 2240, 1181, 2241, 2148, 2151, 2154, 2157] : Array Nat).getD k.val 0) ∧
    (∀ k : Fin 7, 10 + k.val < coreCtrlDffs.size ∧ (coreCtrlDffs.getD (10 + k.val) default).idx = ctrl_age_dffs.getD k.val 0 ∧ (coreCtrlDffs.getD (10 + k.val) default).q = (#[768, 769, 2093, 2097, 2099, 2102, 2105] : Array Nat).getD k.val 0) ∧
    (∀ k : Fin 3, 31 + k.val < coreCtrlDffs.size ∧ (coreCtrlDffs.getD (31 + k.val) default).idx = ctrl_ell_dffs.getD k.val 0 ∧ (coreCtrlDffs.getD (31 + k.val) default).q = (#[282, 283, 284] : Array Nat).getD k.val 0) ∧
    (∀ k : Fin 9, 34 + k.val < coreCtrlDffs.size ∧ (coreCtrlDffs.getD (34 + k.val) default).idx = ctrl_ii_dffs.getD k.val 0 ∧ (coreCtrlDffs.getD (34 + k.val) default).q = (#[1270, 1267, 1264, 1260, 1257, 1254, 1251, 1248, 1245] : Array Nat).getD k.val 0) ∧
    (∀ k : Fin 8, 43 + k.val < coreCtrlDffs.size ∧ (coreCtrlDffs.getD (43 + k.val) default).idx = ctrl_jj_dffs.getD k.val 0 ∧ (coreCtrlDffs.getD (43 + k.val) default).q = (#[1995, 1993, 1991, 1989, 1987, 1985, 1983, 1961] : Array Nat).getD k.val 0) ∧
    (∀ k : Fin 3, 51 + k.val < coreCtrlDffs.size ∧ (coreCtrlDffs.getD (51 + k.val) default).idx = ctrl_kk_dffs.getD k.val 0 ∧ (coreCtrlDffs.getD (51 + k.val) default).q = (#[2066, 2065, 2067] : Array Nat).getD k.val 0) ∧
    (∀ k : Fin 7, 17 + k.val < coreCtrlDffs.size ∧ (coreCtrlDffs.getD (17 + k.val) default).idx = ctrl_pos_dffs.getD k.val 0 ∧ (coreCtrlDffs.getD (17 + k.val) default).q = (#[951, 952, 947, 5174, 940, 936, 932] : Array Nat).getD k.val 0) := by
  native_decide

private theorem coreCtrlGood_bvBounds' {c : CoreCtrlRegs} {len : Nat} (hg : CoreCtrlGood c len) :
    c.pc < 104#8 ∧ c.ell < 5#3 ∧
    c.ii.zeroExtend 10 < pcNi c.pc ∧
    c.jj.zeroExtend 10 < pcNj c.pc c.pos ∧
    c.kk.zeroExtend 10 < pcNk c.pc := by
  rcases hg with ⟨_, hpc, hell, hii, hjj, hkk, _, _⟩
  refine ⟨BitVec.lt_def.mpr hpc, BitVec.lt_def.mpr hell, ?_, ?_, ?_⟩
  · rw [BitVec.lt_def, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.ii.isLt; omega)]; exact hii
  · rw [BitVec.lt_def, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.jj.isLt; omega)]; exact hjj
  · rw [BitVec.lt_def, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.kk.isLt; omega)]; exact hkk

private theorem prod3_eq {α β γ : Type} {p : α × β × γ} {a : α} {b : β} {c : γ}
    (h : p = (a, b, c)) : p.1 = a ∧ p.2.1 = b ∧ p.2.2 = c := by
  cases h; exact ⟨rfl, rfl, rfl⟩

/-- **Generic One-Edge One-Way Simulation Refinement Step**:
    For ANY transition outcome `rG` simulated by `evalObservedRise` (`hsim`),
    one rising edge preserves `CoreServiceRel` and matches `tpCycle`! -/
theorem core_service_step_refines_of_sim
    (st : CircuitState) (sp : ServiceState) (ghost : ObserverGhost)
    (pins : Bool × Bool) (edge : Nat)
    (hsh : StateShape serviceNetlist st)
    (hrel : CoreServiceRel st sp ghost)
    (rG : CircuitState × Array Bit4 × Array Bit4)
    (hsim : let rL := evalObservedRise serviceNetlist serviceRoms st (AssertedReset.serviceInputs pins.1 pins.2)
            StateLe rL.1 rG.1 ∧ Bit4.arrayLe rL.2.1 rG.2.1 ∧ Bit4.arrayLe rL.2.2 rG.2.2) :
    let obsG := observeBoardEdge rG.2.1 rG.2.2 edge ghost
    let cyc := tpCycle pins edge netlistRomFn sp
    CoreServiceRel rG.1 cyc.1 obsG.2 ∧
    obsG.1.uartTx = some (tpTxPin cyc.1.tx) ∧
    tpV2EffectsOk cyc.2.1 obsG.1.events = true := by
  rcases pins with ⟨rst, rx⟩
  cases rst with
  | false =>
    rcases hrel with ⟨w, hinv⟩
    have hRecG := s14_asserted_reset_emits_board_record_of_sim st hsh rx edge ghost rG hsim
    have hResetRel := core_service_reset_establishes_of_sim st hsh (w.lat.b.getLsbD 1) hinv.hMemHw.hB279 rx rG hsim
    dsimp only [tpCycle]
    simp only [Bool.not_false, ↓reduceIte]
    rw [hRecG]
    exact ⟨hResetRel, rfl, rfl⟩
  | true =>
    have hstepL := core_service_step_refines st sp ghost (true, rx) edge hsh hrel
    let rL := evalObservedRise serviceNetlist serviceRoms st (AssertedReset.serviceInputs true rx)
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let st1 := stepSeqEdge serviceNetlist serviceRoms st preW false
    let postW := evalCombAll serviceNetlist st1 (seedAll serviceNetlist st1 (svcInputs true rx))
    have hRstHigh : evalObservedRise serviceNetlist serviceRoms st (svcInputs true rx) = (st1, preW, postW) :=
      evalObservedRise_rstHigh_service serviceRoms st hsh rx
        (stepSeqEdge_shape serviceNetlist serviceNetlist_dsp_wf serviceRoms hsh preW)
    have hInpEq := evalObservedRise_serviceInputs_eq_svcInputs serviceNetlist serviceRoms st true rx
    rcases prod3_eq (hInpEq.trans hRstHigh) with ⟨hst1Eq, hpreEq, hpostEq0⟩
    have hpostEq : rL.2.2 = evalCombAll serviceNetlist rL.1 (seedAll serviceNetlist rL.1 (svcInputs true rx)) := by
      rw [hpostEq0, hst1Eq]
    rcases hrel with ⟨w, hinv⟩
    rcases hstepL.1 with ⟨w', hinv'⟩
    have hshL1 : StateShape serviceNetlist rL.1 :=
      evalObservedRise_shape serviceNetlist serviceNetlist_dsp_wf serviceRoms hsh (AssertedReset.serviceInputs true rx)
    rcases ctrl_contact_defs with ⟨hCtrlSz, hRootSz, hDivSz, hExpSz, hExpIdx, hExpQ,
                                    hfBusy, hfDone, hfResp, hfPc, hfAge, hfEll, hfI, hfJ, hfK, hfPos,
                                    hmPc, hmAge, hmEll, hmI, hmJ, hmK, hmPos⟩
    have hCtrlQ : ∀ (s0 : CircuitState) (hs0 : StateShape serviceNetlist s0) (c0 : CoreCtrlRegs),
        CoreCtrlHwState s0 c0 →
        let W := evalCombAll serviceNetlist s0 (seedAll serviceNetlist s0 (svcInputs true rx))
        controlSample ":busy" W = some (if c0.busy then 1 else 0) ∧
        controlSample ":pc" W = some c0.pc.toNat ∧
        controlSample ":age" W = some c0.age.toNat ∧
        controlSample ":ell" W = some c0.ell.toNat ∧
        controlSample ":i" W = some c0.ii.toNat ∧
        controlSample ":j" W = some c0.jj.toNat ∧
        controlSample ":k" W = some c0.kk.toNat ∧
        controlSample ":pos" W = some c0.pos.toNat := by
      intro s0 hs0 c0 hc0 W
      rcases hc0 with ⟨hb, _, hpc, hage, hpos, _, hell, hii, hjj, hkk⟩
      exact ⟨controlSample_bit W ":busy" 93 c0.busy hfBusy
               ((dffSpec_q_wire coreCtrlDffs coreCtrlDffs_valid 0 hCtrlSz s0 hs0 true rx).trans hb),
             controlSample_word W ":pc" _ c0.pc rfl hfPc (wireBitsEq_of_dffRange coreCtrlDffs coreCtrlDffs_valid ctrl_pc_dffs _ 2 c0.pc hmPc s0 hs0 true rx hpc),
             controlSample_word W ":age" _ c0.age rfl hfAge (wireBitsEq_of_dffRange coreCtrlDffs coreCtrlDffs_valid ctrl_age_dffs _ 10 c0.age hmAge s0 hs0 true rx hage),
             controlSample_word W ":ell" _ c0.ell rfl hfEll (wireBitsEq_of_dffRange coreCtrlDffs coreCtrlDffs_valid ctrl_ell_dffs _ 31 c0.ell hmEll s0 hs0 true rx hell),
             controlSample_word W ":i" _ c0.ii rfl hfI (wireBitsEq_of_dffRange coreCtrlDffs coreCtrlDffs_valid ctrl_ii_dffs _ 34 c0.ii hmI s0 hs0 true rx hii),
             controlSample_word W ":j" _ c0.jj rfl hfJ (wireBitsEq_of_dffRange coreCtrlDffs coreCtrlDffs_valid ctrl_jj_dffs _ 43 c0.jj hmJ s0 hs0 true rx hjj),
             controlSample_word W ":k" _ c0.kk rfl hfK (wireBitsEq_of_dffRange coreCtrlDffs coreCtrlDffs_valid ctrl_kk_dffs _ 51 c0.kk hmK s0 hs0 true rx hkk),
             controlSample_word W ":pos" _ c0.pos rfl hfPos (wireBitsEq_of_dffRange coreCtrlDffs coreCtrlDffs_valid ctrl_pos_dffs _ 17 c0.pos hmPos s0 hs0 true rx hpos)⟩
    have hPreC := hCtrlQ st hsh w.c hinv.hCtrlHw
    have hPostC := hCtrlQ rL.1 hshL1 w'.c hinv'.hCtrlHw
    have hBusyW : preW.getD 93 .x = Bit4.ofBool w.c.busy :=
      (dffSpec_q_wire coreCtrlDffs coreCtrlDffs_valid 0 hCtrlSz st hsh true rx).trans hinv.hCtrlHw.1
    have hPermStart := service_permit_start_equiv st hsh rx w.sv hinv.hSvcHw w.r.byteValid w.r.byteOut
      hinv.hRxHw.2.2.1 hinv.hRxHw.2.2.2.2.2.2.2 w.c.busy hBusyW
    rcases hPermStart with ⟨_, hPermW, h56, hStartW, _, _, _, _, _, _, _, _⟩
    have hBnd := coreCtrlGood_bvBounds' hinv.hCtrlGood
    let out0 := svcCombEval w.sv w.r.byteValid w.r.byteOut w.c.busy false 0#9
    let permB := out0.permit
    let startB := out0.start
    have hStartNotBusy : (startB && w.c.busy) = false := by
      cases hb : w.c.busy
      · simp
      · simp [startB, out0, hb]
    have h2532 : preW.getD 2532 .x = Bit4.ofBool w.rt.busy :=
      (dffSpec_q_wire rootDffs rootDffs_valid 0 (by omega) st hsh true rx).trans hinv.hRootHw.1
    have h2533 : preW.getD 2533 .x = Bit4.ofBool w.rt.valid :=
      (dffSpec_q_wire rootDffs rootDffs_valid 1 hRootSz st hsh true rx).trans hinv.hRootHw.2.1
    have h3866 : preW.getD 3866 .x = Bit4.ofBool w.dv.busy :=
      (dffSpec_q_wire divCtrlDffs divCtrlDffs_valid 0 (by omega) st hsh true rx).trans hinv.hDivHw.1
    have h3865 : preW.getD 3865 .x = Bit4.ofBool w.dv.valid :=
      (dffSpec_q_wire divCtrlDffs divCtrlDffs_valid 2 (by omega) st hsh true rx).trans hinv.hDivHw.2.2.2.1
    have h3867 : preW.getD 3867 .x = Bit4.ofBool w.dv.fault :=
      (dffSpec_q_wire divCtrlDffs divCtrlDffs_valid 3 hDivSz st hsh true rx).trans hinv.hDivHw.2.2.2.2.1
    have h2534 : preW.getD 2534 .x = Bit4.ofBool w.e.valid := by
      by_cases hreq : (w.c.toStatus.busy && permB && !w.c.toStatus.fault &&
          (w.c.toStatus.age == 1#7) && isLutPc w.c.toStatus.pc) = true
      · have hage1 : w.c.age = 1#7 := by
          simp only [CoreCtrlRegs.toStatus, Bool.and_eq_true, beq_iff_eq] at hreq
          exact hreq.1.2
        have hvF : w.e.valid = false := by
          rw [hinv.hExpInv.2.1, hage1]; simp
        have h5396 : preW.getD 5396 .x = .zero := by
          have hw := dffSpec_q_wire expDffs expDffs_valid 0 hExpSz st hsh true rx
          have hget : expDffs[0]'hExpSz = expDffs.getD 0 default := by simp [Array.getD, hExpSz]
          rw [hget, hExpQ, hExpIdx] at hw
          rw [hw, hinv.hExpHw.1, hvF]; rfl
        rw [hvF]
        exact wire2534_zero_of_valid_false st (seedAll serviceNetlist st (svcInputs true rx))
          (seedAll_size serviceNetlist st (svcInputs true rx)) h5396
      · exact (exp_step_equiv st hsh rx permB w.c.toStatus w.e 0#64 false
          hinv.hCtrlHw.toStatus hinv.hExpHw hinv.hExpInv.1 hPermW
          (wireBitsDual_false _ _ _) (ofDual_x _ _) (ofDual_x _ _) (ofDual_x _ _) (ofDual_x _ _)
          (fun h => absurd h hreq)).2.2.1
    let doneB := w.c.busy && permB && !w.c.fault && pcIsFinalAge w.c.pc w.c.age &&
        (w.c.pc == 103#8) && (w.c.ii == 511#9)
    have hDoneW : preW.getD 6 .x = Bit4.ofBool doneB :=
      (core_ctrl_step_equiv serviceRoms st hsh rx permB startB w.sv.length w.sv.cached
        w.rt.busy w.rt.valid w.e.valid w.dv.valid w.dv.busy w.dv.fault w.c hinv.hCtrlHw
        hinv.hSvcHw.2.2.2.1 hinv.hSvcHw.2.2.2.2.1 hPermW h56 hStartW
        h2532 h2533 h2534 h3865 h3866 h3867
        hBnd.1 hBnd.2.1 hBnd.2.2.1 hBnd.2.2.2.1 hBnd.2.2.2.2 hStartNotBusy).2.1
    have hDoneVal : controlSample ":done" rL.2.1 = some (if doneB then 1 else 0) := by
      rw [hpreEq]; exact controlSample_bit _ ":done" 6 doneB hfDone hDoneW
    have hDoneSome : (controlSample ":done" rL.2.1).isSome = true := by
      rw [hDoneVal]; rfl
    have hRespSome : controlSample ":done" rL.2.1 = some 1 → (controlSample ":respond" rL.2.1).isSome = true := by
      intro hd1
      rw [hDoneVal] at hd1
      have hdbT : doneB = true := by cases hdb : doneB <;> simp [hdb] at hd1 ⊢
      have hpermT : permB = true := by
        simp only [doneB, Bool.and_eq_true] at hdbT
        exact hdbT.1.1.1.1.2
      have h6one : preW.getD 6 .x = .one := by rw [hDoneW, hdbT]; rfl
      have h7one : preW.getD 7 .x = .one := by
        rw [hPermW]; change Bit4.ofBool permB = .one; rw [hpermT]; rfl
      have h4one := wire4_one_of_done_permit st (seedAll serviceNetlist st (svcInputs true rx))
        (seedAll_size serviceNetlist st (svcInputs true rx)) h6one h7one
      rw [hpreEq, controlSample_bit _ ":respond" 4 true hfResp h4one]; rfl
    have hNoInvL : noInvalidEvents (observeBoardEdge rL.2.1 rL.2.2 edge ghost).1.events :=
      tpV2EffectsOk_noInvalid hstepL.2.2 (tpCycle_noInvalid (true, rx) edge netlistRomFn sp)
    have hObsEq : observeBoardEdge rG.2.1 rG.2.2 edge ghost = observeBoardEdge rL.2.1 rL.2.2 edge ghost :=
      observeBoardEdge_eq_of_arrayLe hsim.2.1 hsim.2.2 edge ghost
        hDoneSome hRespSome
        (by rw [hpreEq, hPreC.1]; rfl)
        (by rw [hpostEq, hPostC.1]; rfl)
        (by rw [hpreEq, hPreC.2.1]; rfl)
        (by rw [hpreEq, hPreC.2.2.1]; rfl)
        (by rw [hpreEq, hPreC.2.2.2.1]; rfl)
        (by rw [hpreEq, hPreC.2.2.2.2.1]; rfl)
        (by rw [hpreEq, hPreC.2.2.2.2.2.1]; rfl)
        (by rw [hpreEq, hPreC.2.2.2.2.2.2.1]; rfl)
        (by rw [hpreEq, hPreC.2.2.2.2.2.2.2]; rfl)
        (by have hTxEq : observedUartTx rL.2.2 = some (tpTxPin (tpCycle (true, rx) edge netlistRomFn sp).1.tx) :=
              (observeBoardEdge_uartTx rL.2.1 rL.2.2 edge ghost).symm.trans hstepL.2.1
            rw [hTxEq]; rfl)
        hNoInvL
    refine ⟨?_, ?_, ?_⟩
    · rw [hObsEq]; exact coreServiceRel_mono hsim.1 ⟨w', hinv'⟩
    · rw [hObsEq]; exact hstepL.2.1
    · rw [hObsEq]; exact hstepL.2.2

/-- **Main One-Edge Gowin `prim_sim.v` Refinement Step**:
    For EVERY state `st` (`StateShape serviceNetlist st`) satisfying `CoreServiceRel st sp ghost`,
    and EVERY `(rst, rx)` input pair, one rising edge under exact Gowin `prim_sim.v` semantics
    (`evalObservedRiseGowin`) preserves `CoreServiceRel` and matches `tpCycle`! -/
theorem core_service_step_refines_gowin
    (st : CircuitState) (sp : ServiceState) (ghost : ObserverGhost)
    (pins : Bool × Bool) (edge : Nat)
    (hsh : StateShape serviceNetlist st)
    (hrel : CoreServiceRel st sp ghost) :
    let rG := evalObservedRiseGowin serviceNetlist serviceRoms st (AssertedReset.serviceInputs pins.1 pins.2)
    let obsG := observeBoardEdge rG.2.1 rG.2.2 edge ghost
    let cyc := tpCycle pins edge netlistRomFn sp
    CoreServiceRel rG.1 cyc.1 obsG.2 ∧
    obsG.1.uartTx = some (tpTxPin cyc.1.tx) ∧
    tpV2EffectsOk cyc.2.1 obsG.1.events = true :=
  core_service_step_refines_of_sim st sp ghost pins edge hsh hrel _
    (evalObservedRise_simulates_gowin serviceNetlist serviceNetlist_dsp_wf serviceRoms
      (stateLe_refl st) hsh (AssertedReset.serviceInputs pins.1 pins.2))

/-- Exact kernel-verified regression for the fitted 16-bit rotary `pROM` (`rom_0`):
    with `BIT_WIDTH = 16`, `READ_MODE = 0`, `RESET_MODE = "SYNC"`, `CE = 1`, `RESET = 0`,
    `AD[13:1] = 0`, and `AD[0] = X`, `promNextGowin` returns `16'h4000` (matching Gowin
    `prim_sim.v` / Icarus Verilog), while conservative `promNext` returns `16'hxxxx`. -/
theorem prom_rotary_low_ad_x_gowin_exact :
    let ad := (Array.replicate 14 Bit4.zero).set! 0 .x
    promNextGowin rom_0 16 (Array.replicate 16 .zero) .one .zero ad = Bit4.natToBits 16 0x4000 ∧
    promNext rom_0 16 (Array.replicate 16 .zero) .one .zero ad = Bit4.allX 16 := by
  decide +kernel

/-- Exact witness for the cold-start `core.w10_product[25]` (wire 773) behavior under
    Gowin `prim_sim.v` with `GSR.GSRO = 1'b1` (no GSR pulse): starting from
    `gowinSimInitialState serviceNetlist` with `service_rst_n = 0, uart_rx_d = 1`, after
    the first rising edge settles, `core.w10_product[25]` is `Bit4.x` (matching Icarus
    Verilog + `prim_sim.v`) while `uart_tx_d` is `Bit4.one` (idle). -/
theorem gowinSimInitialState_edge1_w10_product_25_is_x :
    let r := evalObservedRiseGowin serviceNetlist serviceRoms
      (gowinSimInitialState serviceNetlist) (AssertedReset.serviceInputs false true)
    r.2.2.getD 773 .zero = .x ∧
    r.2.2.getD Stories260k.Generated.Service.wire_uart_tx_d .x = .one := by
  native_decide

end Stories260k.Proof.GowinTransfer
