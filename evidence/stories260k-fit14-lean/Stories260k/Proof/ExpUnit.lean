/-
  Gate-level equivalence & ROM-bound exactness proof for `chip/service/core/exponential`
  (`board1_fixed_attention_exp_lut_sync`, 3 DFFs + 8 Gowin `pROM`s `proms[161..168]`,
  178 comb cells) directly inside the full flattened 16,102-wire `serviceNetlist`.

  Proves:
  1. `exp_rom_all_valid`: every entry `idx ∈ [0, 4096)` of `serviceRoms[161..168]`
     matches `RomBinding.decodeExpWord idx` bit-for-bit AND satisfies `1 ≤ val ≤ 2^30`
     (so `invalid_encoding` is never triggered for any valid lookup!).
  2. `exp_reset_establishes`: asserted reset establishes `ExpHwState` & `ExpGood` from
     any arbitrary 4-state powerup state.
  3. `exp_step_equiv`: single-cycle 3-state gate-level equivalence directly on
     16,102-wire `serviceNetlist` (ignoring arbitrary `X` on `arg0` on non-LUT cycles
     and arbitrary `X` in cold pROMs when `response_valid_q = false`), proving
     `ExpHwState`, `ExpGood`, `exp_ok (wire 2534) = e.valid`, and exact pROM output wires.
  4. `exp_step_matches_rom`: after an `OP_LUT` `age = 1` lookup of `arg0 : BitVec 64`,
     `expValueOf e'` equals `netlistRomFn .exp 0 0 (max 0 (min 4096 arg0.toInt)).toNat`!
-/

import Std.Tactic.BVDecide
import Stories260k.Proof.ConeEngine
import Stories260k.Proof.ArithCones
import Stories260k.Proof.ArithCommon
import Stories260k.Proof.RomBinding
import Stories260k.Proof.MulUnit

namespace Stories260k.Proof.ExpUnit

open Stories260k Stories260k.Primitives Stories260k.Netlist Stories260k.Spec
open Stories260k.Generated.RomData Stories260k.Generated.Service
open Stories260k.Proof.ConeEngine Stories260k.Proof.ArithCones
open Stories260k.Proof.ArithCommon Stories260k.Proof.RomBinding Stories260k.Proof.MulUnit

/-! ## 1. Exhaustive Verification of All 4,096 Entries in `serviceRoms[161..168]` -/

/-- Check for every `idx < n` that `decodeExpWord idx` is in `[1, 2^30]` and matches
    all 8 Gowin `pROM` nibbles (`serviceRoms[161..168]`) bit-for-bit (zero intermediate arrays!). -/
private def checkExpEntry (idx : Nat) : Bool :=
  let w := (decodeExpWord idx).toNat
  let row := idx / 64
  let col := idx % 64
  decide (1 ≤ w) && decide (w ≤ 1073741824) &&
  (Array.ofFn (n := 8) fun p =>
    let rowVal := (serviceRoms.getD (161 + p.val) #[]).getD row 0
    (Array.ofFn (n := 4) fun b =>
      rowVal.testBit (4 * col + b.val) == w.testBit (4 * p.val + b.val)).all id).all id

private def checkExpRangeAux (idx : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 => if checkExpEntry idx then checkExpRangeAux (idx + 1) rem else false

private theorem checkExpRangeAux_valid : checkExpRangeAux 0 4096 = true := by native_decide

private theorem checkExpRangeAux_sound (start rem : Nat) (h : checkExpRangeAux start rem = true) :
    ∀ idx, start ≤ idx → idx < start + rem → checkExpEntry idx = true := by
  induction rem generalizing start with
  | zero => intro idx h1 h2; omega
  | succ rem ih =>
    unfold checkExpRangeAux at h
    split at h
    · rename_i hcur
      intro idx h1 h2
      by_cases heq : idx = start
      · subst heq; exact hcur
      · exact ih (start + 1) h idx (by omega) (by omega)
    · cases h

theorem decodeExpWord_nonneg (idx : Nat) : 0 ≤ decodeExpWord idx := by
  unfold decodeExpWord
  split
  · decide
  · exact Int.natCast_nonneg _

theorem exp_rom_entry_valid (idx : Nat) (hidx : idx < 4096) :
    let w := (decodeExpWord idx).toNat
    1 ≤ w ∧ w ≤ 1073741824 ∧
    ∀ (p : Nat), p < 8 → ∀ (b : Nat), b < 4 →
      ((serviceRoms.getD (161 + p) #[]).getD (idx / 64) 0).testBit (4 * (idx % 64) + b) =
        w.testBit (4 * p + b) := by
  have h1 := checkExpRangeAux_sound 0 4096 checkExpRangeAux_valid idx (Nat.zero_le _) hidx
  unfold checkExpEntry at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  refine ⟨h1.1.1, h1.1.2, fun p hp b hb => ?_⟩
  have h2 := Array.all_eq_true.mp h1.2 p (by simp [hp])
  simp only [Array.getElem_ofFn] at h2
  have h3 := Array.all_eq_true.mp h2 b (by simp [hb])
  simp only [Array.getElem_ofFn, id_eq, beq_iff_eq] at h3
  exact h3

/-! ## 2. Verified `serviceNetlist.proms[161..168]` Pin Specs -/

private def checkExpPromSpecs (net : Netlist) : Bool :=
  decide (169 ≤ net.proms.size) &&
  (Array.ofFn (n := 8) fun p =>
    let pr := net.proms.getD (161 + p.val) default
    pr.bitWidth == 4 && pr.romIdx == 161 + p.val &&
    pr.ce == 8015 && pr.rst == 8017 &&
    pr.ad == #[8017, 8017] ++ expIdxWires &&
    pr.dout == expPromOutWires.extract (4 * p.val) (4 * p.val + 4)).all id

private theorem checkExpPromSpecs_valid : checkExpPromSpecs serviceNetlist = true := by native_decide

private theorem array_getD_eq_getElem {α : Type} (a : Array α) (i : Nat) (d : α) (hi : i < a.size) :
    a.getD i d = a[i]'hi := by
  simp only [Array.getD, hi, ↓reduceDIte]; rfl

private theorem expProm_spec_gen (net : Netlist) (h : checkExpPromSpecs net = true)
    (p : Nat) (hp : p < 8) :
    ∃ (hi : 161 + p < net.proms.size),
      (net.proms[161 + p]'hi).bitWidth = 4 ∧
      (net.proms[161 + p]'hi).romIdx = 161 + p ∧
      (net.proms[161 + p]'hi).ce = 8015 ∧
      (net.proms[161 + p]'hi).rst = 8017 ∧
      (net.proms[161 + p]'hi).ad = #[8017, 8017] ++ expIdxWires ∧
      (net.proms[161 + p]'hi).dout = expPromOutWires.extract (4 * p) (4 * p + 4) := by
  unfold checkExpPromSpecs at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hi : 161 + p < net.proms.size := by omega
  have h1 := Array.all_eq_true.mp h.2 p (by simp [hp])
  simp only [Array.getElem_ofFn, id_eq, Bool.and_eq_true, beq_iff_eq] at h1
  rw [array_getD_eq_getElem net.proms (161 + p) default hi] at h1
  exact ⟨hi, h1.1.1.1.1.1, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩

/-! ## 3. Hardware State, Invariant, & Exact 1-Cycle RTL Model -/

structure ExpRegs where
  valid      : Bool
  endpt      : Bool
  endptKnown : Bool
  rangeFault : Bool
  romVal     : BitVec 32
  romKnown   : Bool
  deriving DecidableEq, Repr

def expReset : ExpRegs :=
  { valid := false, endpt := false, endptKnown := false, rangeFault := false,
    romVal := 0#32, romKnown := false }

/-- Clamped 12-bit pROM index (`0` if `arg0 < 0` or `arg0 ≥ 4096`, else `arg0[11:0]`). -/
abbrev expClampIdx12 (arg0 : BitVec 64) : BitVec 12 :=
  if arg0.getLsbD 63 || arg0.getLsbD 12 || (arg0.extractLsb' 13 50 != 0#50) then 0#12
  else arg0.extractLsb' 0 12

/-- Endpoint select predicate (`arg0 ≥ 4096` as signed 64-bit integer). -/
abbrev expIsEndpt (arg0 : BitVec 64) : Bool :=
  !arg0.getLsbD 63 && (arg0.getLsbD 12 || (arg0.extractLsb' 13 50 != 0#50))

/-- Output value `exp_value[30:0]` when `valid = true` and `ExpGood e`. -/
def expValueOf (e : ExpRegs) : BitVec 31 :=
  if e.endpt then 121#31 else e.romVal.truncate 31

def ExpHwState (st : CircuitState) (e : ExpRegs) : Prop :=
  st.dffs.getD exp_valid_dff .x = Bit4.ofBool e.valid ∧
  ofDual e.endpt e.endptKnown ≤ st.dffs.getD exp_endpt_dff .x ∧
  st.dffs.getD exp_range_dff .x = Bit4.ofBool e.rangeFault ∧
  (e.romKnown = true → ∀ (p : Nat), p < 8 →
    st.promBps.getD (161 + p) (Bit4.allX 4) =
      Array.ofFn (n := 4) fun b => Bit4.ofBool (e.romVal.getLsbD (4 * p + b.val)))

/-- Validity invariant ensuring `range_fault_o` stays 0 and every active response is well-encoded. -/
def ExpGood (e : ExpRegs) : Prop :=
  e.rangeFault = false ∧
  (e.valid = true →
    e.endptKnown = true ∧
    (e.endpt = false → e.romKnown = true ∧ 1 ≤ e.romVal.toNat ∧ e.romVal.toNat ≤ 1073741824))

/-- Exact 1-cycle RTL transition of `board1_fixed_attention_exp_lut_sync` when `rstN = true`
    (assuming `ExpGood e`, so `range_fault` remains `false`). -/
def expStep (permit : Bool) (c : CoreStatus) (arg0 : BitVec 64) (e : ExpRegs) : ExpRegs :=
  let live := c.busy && permit && !c.fault
  let reqValid := live && (c.age == 1#7) && isLutPc c.pc
  let endptIn := expIsEndpt arg0
  let promCe := reqValid && !endptIn
  let idx12 := expClampIdx12 arg0
  { valid := reqValid
    endpt := if reqValid then endptIn else e.endpt
    endptKnown := if reqValid then true else e.endptKnown
    rangeFault := false
    romVal := if promCe then BitVec.ofNat 32 (decodeExpWord idx12.toNat).toNat else e.romVal
    romKnown := if promCe then true else e.romKnown }

/-! ## 4. Reset Establishes `ExpHwState` & `ExpGood` From Arbitrary 4-State Powerup -/

private theorem expDffs_0 : expDffs[0]'(by decide) =
    { idx := 1762, kind := .dffce, q := 5396, d := 7996, ce := 8016, ctrl := 278 } := rfl
private theorem expDffs_1 : expDffs[1]'(by decide) =
    { idx := 1763, kind := .dffre, q := 3782, d := 7997, ce := 7996, ctrl := 8017 } := rfl
private theorem expDffs_2 : expDffs[2]'(by decide) =
    { idx := 1764, kind := .dffce, q := 5395, d := 7, ce := 7998, ctrl := 278 } := rfl

theorem exp_reset_establishes (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx : Bool) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs false rx))
    let st1 := stepSeqEdge serviceNetlist roms st preW false
    ExpHwState st1 expReset ∧ ExpGood expReset := by
  intro preW st1
  have h278 : preW.getD 278 .x = .one := wire278_eq st hsh false rx
  have h0 := dffSpec_next expDffs expDffs_valid 0 (by decide) roms st preW
  have h2 := dffSpec_next expDffs expDffs_valid 2 (by decide) roms st preW
  dsimp only at h0 h2
  rw [expDffs_0] at h0
  rw [expDffs_2] at h2
  dsimp only at h0 h2
  rw [h278] at h0 h2
  exact ⟨⟨h0, ofDual_x _ _, h2, fun h => nomatch h⟩, ⟨rfl, fun h => nomatch h⟩⟩

/-! ## 5. Single-Cycle 3-State Gate-Level Equivalence Inside Full `serviceNetlist` -/

abbrev arg0Lo12Wires : Array Nat :=
  #[696, 693, 690, 687, 684, 681, 678, 675, 672, 669, 666, 663]

private theorem expProm_out_wires_gen (net : Netlist) (hchk : checkExpPromSpecs net = true)
    (st : CircuitState) (W : Array Bit4)
    (hpromSeed : ∀ i (hi : i < net.proms.size) j (_ : j < (net.proms[i]'hi).dout.size)
      (_ : j < (net.proms[i]'hi).bitWidth),
      W.getD ((net.proms[i]'hi).dout[j]) .x =
        (st.promBps.getD i (Bit4.allX (net.proms[i]'hi).bitWidth)).getD j .x)
    (romVal : BitVec 32) (romKnown : Bool)
    (hprom : romKnown = true → ∀ (p : Nat), p < 8 →
      st.promBps.getD (161 + p) (Bit4.allX 4) =
        Array.ofFn (n := 4) fun b => Bit4.ofBool (romVal.getLsbD (4 * p + b.val))) :
    wireBitsDual W expPromOutWires romVal romKnown := by
  cases romKnown
  · exact wireBitsDual_false _ _ _
  · apply wireBitsDual_of_eq
    intro k hk
    have hp : k / 4 < 8 := by omega
    have hb : k % 4 < 4 := Nat.mod_lt k (by omega)
    rcases expProm_spec_gen net hchk (k / 4) hp with ⟨hi, hbw, _, _, _, _, hdout⟩
    have hdoutSz : (net.proms[161 + k / 4]'hi).dout.size = 4 := by
      rw [hdout]; simp [expPromOutWires]; omega
    have hseed := hpromSeed (161 + k / 4) hi (k % 4)
      (by omega) (by rw [hbw]; exact hb)
    have hbp := hprom rfl (k / 4) hp
    rw [hbw] at hseed
    rw [hbp] at hseed
    have hgetOut : (net.proms[161 + k / 4]'hi).dout[k % 4]'(by omega) =
        expPromOutWires.getD k 0 := by
      have heq : (expPromOutWires.extract (4 * (k / 4)) (4 * (k / 4) + 4))[k % 4]'(by simp [expPromOutWires]; omega) =
          expPromOutWires.getD k 0 := by
        rw [Array.getElem_extract, Array.getD]
        have hk4 : 4 * (k / 4) + k % 4 = k := by omega
        simp only [hk4, show k < expPromOutWires.size by simp [expPromOutWires]; omega, ↓reduceDIte]
        rfl
      have hcast : ∀ (a b : Array WireId) (hab : a = b) (i : Nat) (ha : i < a.size) (hb : i < b.size),
          a[i]'ha = b[i]'hb := by
        intro a b hab; subst hab; intro _ _ _; rfl
      exact (hcast _ _ hdout (k % 4) (by omega) (by simp [expPromOutWires]; omega)).trans heq
    rw [hgetOut] at hseed
    rw [hseed]
    rw [array_getD_eq_getElem _ _ _ (by simp [hb])]
    simp only [Array.getElem_ofFn]
    have hk4 : 4 * (k / 4) + k % 4 = k := by omega
    rw [hk4]

theorem expProm_out_wires (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rstN rx : Bool) (romVal : BitVec 32) (romKnown : Bool)
    (hprom : romKnown = true → ∀ (p : Nat), p < 8 →
      st.promBps.getD (161 + p) (Bit4.allX 4) =
        Array.ofFn (n := 4) fun b => Bit4.ofBool (romVal.getLsbD (4 * p + b.val))) :
    wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rstN rx)))
      expPromOutWires romVal romKnown :=
  expProm_out_wires_gen serviceNetlist checkExpPromSpecs_valid st _
    (service_seed_wires st hsh rstN rx).2.2.2.2.1 romVal romKnown hprom

private theorem exp_valid_encoding_ok (romVal : BitVec 32)
    (hlo : 1 ≤ romVal.toNat) (hhi : romVal.toNat ≤ 1073741824) :
    (!romVal.getLsbD 31 && (romVal != 0#32) && (romVal ≤ 1073741824#32)) = true := by
  have h31 : romVal.getLsbD 31 = false := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : romVal.toNat / 2 ^ 31 = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]
  have hne : (romVal != 0#32) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro h0; rw [h0] at hlo; simp at hlo
  have hle : decide (romVal ≤ 1073741824#32) = true := by
    rw [decide_eq_true_eq, BitVec.le_def]
    simpa using hhi
  rw [h31, hne, hle]; rfl

private def expReqValidConeIndices : Array Nat := #[137, 138, 139, 141, 144, 148, 152, 153, 154, 155, 156, 157, 158, 159, 164, 165, 166, 167, 168, 169, 171, 173, 174, 175, 176, 178, 183, 186, 190, 191, 192, 193, 197, 201, 208, 209, 211, 304, 305, 401, 404, 408, 409, 431, 432, 436, 437, 438, 440, 441, 443, 448, 479, 485, 486, 487, 495, 502, 503, 522, 524, 526, 540, 541, 542, 546, 548, 552, 554, 555, 556, 558, 566, 567, 568, 577, 578, 579, 580, 581, 582, 601, 604, 606, 610, 613, 615, 616, 619, 620, 622, 623, 633, 707, 716, 719, 720, 728, 739, 751, 752, 890, 898, 908, 925, 927, 1026, 1081, 1086, 1161, 1188, 1256, 1260, 1276, 1313, 1314, 1326, 1328, 1366, 1369, 1372, 1373, 1436, 1512, 1513, 1518, 1520, 1742, 1743, 1852, 1941, 1949, 1961, 1979, 1988, 2063, 2064, 2073, 2075, 2295, 2322, 2352, 2364, 2367, 2368, 2537, 2556, 2722, 3562, 3638, 3731]
private def expReqValidConeCells : Array CombCell := #[
  .lut4 0x100 2238 2148 2151 2157 2154,
  .lut4 0x1000 2239 1182 2240 1181 2241,
  .lut4 0x100 551 1182 2240 1181 2241,
  .lut4 0x100 554 2151 2154 2157 2148,
  .lut4 0x1000 1975 2148 2157 2154 2151,
  .lut4 0x4000 2004 2240 1182 1181 2241,
  .lut4 0x100 2117 2148 2154 2157 2151,
  .lut4 0x1000 2118 2240 1181 1182 2241,
  .lut4 0x1 2236 2148 2151 2154 2157,
  .lut4 0x1 2237 1182 2240 1181 2241,
  .lut4 0x1000 2243 1182 2241 1181 2240,
  .lut4 0x4000 2245 2241 2240 1181 1182,
  .lut4 0x4000 2246 1182 2240 1181 2241,
  .lut4 0x1 2288 2097 2099 2102 2105,
  .lut4 0x100 2516 1182 1181 2241 2240,
  .lut4 0x4000 2519 1181 2240 1182 2241,
  .lut4 0x1000 2520 2154 2157 2148 2151,
  .lut4 0x1000 2521 2151 2157 2154 2148,
  .lut4 0x100 2523 1182 2240 2241 1181,
  .lut4 0x8000 2528 1182 2240 1181 2241,
  .lut4 0x100 2652 2240 1181 2241 1182,
  .lut2 0x4 2675 2240 1181,
  .lut3 0x80 2679 1182 2240 2241,
  .lut2 0x1 2687 1182 2240,
  .lut3 0xe7 4000 2240 1181 2241,
  .lut4 0x1000 2694 1181 2241 1182 2240,
  .lut3 0x40 3632 2241 1181 2240,
  .lut3 0x80 4637 2240 1181 2241,
  .lut3 0x10 4159 1181 2241 2240,
  .lut3 0x10 3814 1182 1181 2241,
  .lut2 0x4 3643 1182 2240,
  .lut4 0x1000 3860 2240 2241 1181 1182,
  .lut3 0x40 3815 2240 1182 2241,
  .lut4 0x1800 4111 1182 2240 1181 2241,
  .lut2 0x4 4924 2241 1181,
  .lut2 0x8 4932 1182 2240,
  .lut3 0x7c 4705 1181 2240 2241,
  .vcc 8016,
  .gnd 8017,
  .lut2 0x8 4943 2241 2238,
  .lut4 0x1555 5012 2239 1182 2240 2241,
  .lut4 0x800 4667 2241 554 1181 2240,
  .lut4 0x800 1998 2241 554 2240 1181,
  .lut3 0x35 1183 2117 554 2241,
  .lut2 0x8 3555 2117 2239,
  .lut4 0x400 2013 2241 2117 2240 1181,
  .lut4 0x8000 2123 2240 1181 2241 2117,
  .lut2 0x8 4716 551 2236,
  .lut4 0x800 5011 2241 2236 2240 1181,
  .lut4 0x400 5006 2241 2236 2240 1181,
  .lut2 0x8 4654 2237 1975,
  .lut2 0x8 2303 1975 2243,
  .lut3 0x1 4945 551 2118 2245,
  .lut4 0x777 1977 1975 2243 1975 2245,
  .lut4 0x777 553 2237 2117 2246 554,
  .lut2 0x8 1177 2246 2238,
  .lut2 0x8 2690 2117 2519,
  .lut2 0x8 1891 2520 2243,
  .lut2 0x8 2183 2520 2237,
  .lut4 0x777 4970 2520 2245 2236 2239,
  .lut4 0x200 3666 2520 1182 1181 2241,
  .lut4 0x5553 4971 2236 2520 1182 2240,
  .lut4 0x777 1174 2238 2004 2521 2237,
  .lut2 0x8 1202 2521 2118,
  .lut2 0x8 2674 2521 2246,
  .lut4 0x777 3721 2520 2246 2521 2004,
  .lut4 0x777 4642 2004 2117 551 2521,
  .lut4 0x200 3640 2521 1181 2241 2240,
  .lut4 0x777 1173 554 2523 2521 2243,
  .lut2 0x8 1294 2238 2523,
  .lut2 0x8 1326 2520 2523,
  .lut2 0x8 3857 2236 2523,
  .lut4 0x777 1178 2528 2238 2521 2516,
  .lut2 0x8 1301 2520 2528,
  .lut4 0x777 2227 2237 1975 2521 2528,
  .lut4 0x777 1956 2528 554 2652 2117,
  .lut2 0x8 2021 2520 2652,
  .lut2 0x8 2226 2521 2652,
  .lut2 0x8 2656 2236 2652,
  .lut4 0x777 3635 554 2118 2652 2117,
  .lut2 0x8 3667 2652 1975,
  .lut4 0x777 4522 554 2237 2521 2652,
  .lut2 0x8 4714 2652 2238,
  .lut4 0x777 4709 2516 2238 2652 1975,
  .lut4 0x4000 1287 2241 1182 2521 2675,
  .lut4 0x6000 1305 1181 2241 2687 2238,
  .lut3 0x10 3907 1182 4000 554,
  .lut3 0x40 3899 4000 2521 1182,
  .lut2 0x8 2027 2520 2694,
  .lut4 0x777 2287 554 2694 2236 2679,
  .lut4 0x100 3996 2151 2154 2157 2694,
  .lut2 0x8 4707 1975 2694,
  .lut3 0x80 3665 1182 554 3632,
  .lut4 0x777 4969 2117 4159 554 2528,
  .lut4 0x6000 3897 1181 2241 3643 2238,
  .lut4 0xfe00 4747 2237 3860 2118 2238,
  .lut3 0xe0 5010 3860 2516 2238,
  .lut4 0x777 2467 3814 2520 2236 3815,
  .lut2 0x8 2897 2117 4111,
  .lut4 0x7000 4708 2241 1181 2521 4932,
  .lut3 0x40 3811 4705 1182 554,
  .lut3 0x4 2529 1181 2240 1183,
  .lut4 0x1f 4725 2004 2237 2238 2123,
  .lut4 0xef 4719 2241 2240 554 5011,
  .lut3 0x10 5013 2243 2694 4945,
  .lut3 0x70 3664 2694 1975 1977,
  .lut4 0x7000 3720 551 2236 553 1174,
  .lut3 0x70 1464 2236 3860 3721,
  .lut4 0x7 4717 2117 2004 1998 3640,
  .lut4 0x700 4668 2238 4637 2674 2227,
  .lut2 0x8 2006 553 1956,
  .lut4 0x111 4671 2656 1301 2652 2238,
  .lut4 0xbf 4649 1181 4943 1182 3667,
  .lut4 0xd00 4670 4924 4971 3555 4522,
  .lut4 0x1 4710 5006 1287 1294 1202,
  .lut4 0x7 4722 2245 2236 1301 1287,
  .lut3 0x40 3870 3907 1173 1178,
  .lut3 0x7 4718 2118 2236 3899,
  .lut4 0x1 4723 2027 1891 1177 1305,
  .lut4 0x80a2 3816 2241 2520 2675 2287,
  .lut4 0xbf 4644 1181 2521 2687 3996,
  .lut4 0x1 3813 4707 2021 2690 2183,
  .lut3 0x7 4672 2118 2520 3665,
  .lut4 0x7 4706 2239 2521 2013 3897,
  .lut4 0x7 4720 2245 2520 2013 3897,
  .lut4 0x4000 4669 4747 4969 4642 4970,
  .lut4 0xf0bb 4715 5010 1174 2243 2521,
  .lut4 0xd00 3826 2123 1182 1326 4719,
  .lut4 0x7077 4724 2528 2238 5013 554,
  .lut4 0xc500 4721 3857 5012 2521 2006,
  .lut4 0x1000 3818 4708 1891 4709 4710,
  .lut4 0x1000 3722 2021 4667 4668 3870,
  .lut4 0x4000 3825 4716 4717 4718 1977,
  .lut4 0x1000 3829 2674 2226 4722 4723,
  .lut4 0x7f00 3817 2241 2238 2687 4644,
  .lut4 0x4000 3812 1998 3721 4672 4706,
  .lut4 0x4000 3827 4654 4720 1464 4649,
  .lut4 0x8000 3723 4669 4670 4671 4672,
  .lut4 0x1 3824 4714 2529 3666 4715,
  .lut4 0x4000 3830 2897 4724 3664 4725,
  .lut4 0x1f00 3828 2243 2694 2236 4721,
  .lut4 0x1000 2468 2027 3816 3817 3818,
  .lut4 0x4000 2466 3811 3635 3812 3813,
  .lut4 0x8000 2347 3720 3721 3722 3723,
  .lut4 0x8000 2479 3824 3825 3826 3827,
  .lut4 0x2000 2480 3828 3816 3829 3830,
  .lut4 0x4000 1130 2303 2466 2467 2468,
  .lut4 0x4000 2428 1130 2347 2479 2480,
  .lut4 0x4000 2234 2541 93 1 7,
  .lut3 0x40 770 2093 2234 2288,
  .lut4 0x4000 7996 769 768 770 2428,
]
private theorem expReqValidConeValid : checkConeCells serviceNetlist expReqValidConeIndices expReqValidConeCells = true := by native_decide

private def expClampConeIndices : Array Nat :=
  #[3424, 3425, 3426, 3427, 3428, 3429, 3430, 3431, 3432, 3433, 3434, 3435, 3436, 3859]
private def expClampConeCells : Array CombCell := #[
  .lut4 0x1000 2158 2159 2160 696 2161,
  .lut4 0x1000 2162 2159 2160 693 2161,
  .lut4 0x1000 2163 2159 2160 690 2161,
  .lut4 0x1000 2164 2159 2160 687 2161,
  .lut4 0x1000 2165 2159 2160 684 2161,
  .lut4 0x1000 2166 2159 2160 681 2161,
  .lut4 0x1000 2167 2159 2160 678 2161,
  .lut4 0x1000 2168 2159 2160 675 2161,
  .lut4 0x1000 2169 2159 2160 672 2161,
  .lut4 0x1000 2170 2159 2160 669 2161,
  .lut4 0x1000 2171 2159 2160 666 2161,
  .lut4 0x1000 2172 660 2159 2161 663,
  .lut3 0xd 7997 2161 660 2159,
  .lut4 0xf200 8015 2161 660 2159 7996,
]
private theorem expClampConeValid :
    checkConeCells serviceNetlist expClampConeIndices expClampConeCells = true := by native_decide

private def expEncConeIndices : Array Nat :=
  #[298, 299, 300, 301, 302, 303, 806, 807, 808, 1655, 2250]
private def expEncConeCells : Array CombCell := #[
  .lut4 0x1 8007 5082 5081 5080 5079,
  .lut4 0x1 8008 4701 4699 4697 4693,
  .lut4 0x1 8009 3782 5022 5020 4735,
  .lut4 0x1 8010 4998 5088 2426 5087,
  .lut4 0x1 8011 4726 5007 4703 3806,
  .lut4 0x1 8012 4744 5018 5016 5014,
  .lut4 0x100 8002 5085 5084 5083 8007,
  .lut4 0x8000 8003 8008 8009 8010 8011,
  .lut4 0x100 8004 5078 4974 5171 8012,
  .lut4 0x4000 4972 5086 8002 8003 8004,
  .lut3 0x4b 3805 3782 3783 4972,
]
private theorem expEncConeValid :
    checkConeCells serviceNetlist expEncConeIndices expEncConeCells = true := by native_decide

private def expOutConeIndices : Array Nat := #[2488, 3593]
private def expOutConeCells : Array CombCell := #[
  .lut3 0x40 2534 5395 3805 5396,
  .lut3 0x2f 7998 5396 3805 7,
]
private theorem expOutConeValid :
    checkConeCells serviceNetlist expOutConeIndices expOutConeCells = true := by native_decide

/-- Sub-lemma A: 151-cell 100% 2-state `reqValid` cone (`7996, 8016, 8017` + `exp_valid_dff`). -/
private theorem exp_req_valid_step (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool) (c : CoreStatus)
    (hstatus : CoreStatusHw st c)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let reqValid := c.busy && permit && !c.fault && (c.age == 1#7) && isLutPc c.pc
    preW.getD 7996 .x = Bit4.ofBool reqValid ∧
    preW.getD 8016 .x = Bit4.ofBool true ∧
    preW.getD 8017 .x = Bit4.ofBool false ∧
    (stepSeqEdge serviceNetlist roms st preW false).dffs.getD exp_valid_dff .x = Bit4.ofBool reqValid := by
  intro preW reqValid
  rcases hstatus with ⟨hcbusy, hcfault, hcpc, hcage⟩
  have hw_1 := (service_seed_wires st hsh true rx).2.1
  have hw_278 : preW.getD 278 .x = Bit4.ofBool false := wire278_eq st hsh true rx
  have hCells := checkConeCells_sound serviceNetlist expReqValidConeIndices expReqValidConeCells
    serviceNetlist_ssa expReqValidConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  have hWires : preW.getD 7996 .x = Bit4.ofBool reqValid ∧
      preW.getD 8016 .x = Bit4.ofBool true ∧
      preW.getD 8017 .x = Bit4.ofBool false := by
    unpack_dff_bits
    bind_dff_wires coreStatusDffs_valid st hsh true rx
    unroll_cone_2state hCells
    reduce_bit_goals
    clear_netlist_hyps
    rcases c with ⟨cbusy, cfault, cpc, cage⟩
    dsimp only [reqValid]
    bv_decide
  refine ⟨hWires.1, hWires.2.1, hWires.2.2, ?_⟩
  have hn := dffSpec_next expDffs expDffs_valid 0 (by decide) roms st preW
  dsimp only at hn
  rw [expDffs_0] at hn
  dsimp only at hn
  rw [hw_278, hWires.2.1, hWires.1] at hn
  cases hrv : reqValid <;> (rw [hrv] at hn; exact hn)

/-- Sub-lemma B: 14-cell depth-1 3-state clamp cone (`7997, 8015, expIdxWires` + `exp_endpt_dff`). -/
private theorem exp_clamp_step (roms : Array (Array Nat)) (st : CircuitState)
    (rx : Bool) (reqValid : Bool)
    (eendpt eendptK : Bool) (arg0 : BitVec 64) (argKnown : Bool)
    (hendpt : ofDual eendpt eendptK ≤ st.dffs.getD exp_endpt_dff .x)
    (h7996 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7996 .x =
      Bit4.ofBool reqValid)
    (h8017 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 8017 .x =
      Bit4.ofBool false)
    (hargLo12 : wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      arg0Lo12Wires (arg0.extractLsb' 0 12) argKnown)
    (h660 : ofDual (arg0.getLsbD 12) argKnown ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 660 .x)
    (h2159 : ofDual (arg0.getLsbD 63) argKnown ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2159 .x)
    (h2160 : ofDual (arg0.getLsbD 12 && (arg0.extractLsb' 0 12 != 0#12)) argKnown ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2160 .x)
    (h2161 : ofDual (arg0.extractLsb' 13 50 == 0#50) argKnown ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2161 .x)
    (hneedArg : reqValid = true → argKnown = true) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let endptIn := expIsEndpt arg0
    ofDual (if reqValid then endptIn else eendpt) (if reqValid then true else eendptK) ≤
      (stepSeqEdge serviceNetlist roms st preW false).dffs.getD exp_endpt_dff .x ∧
    preW.getD 8015 .x = Bit4.ofBool (reqValid && !endptIn) ∧
    wireBitsDual preW expIdxWires (expClampIdx12 arg0) (reqValid && !endptIn) := by
  intro preW endptIn
  have hCells := checkConeCells_sound serviceNetlist expClampConeIndices expClampConeCells
    serviceNetlist_ssa expClampConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  have hAll :
      ofDual (if reqValid then endptIn else eendpt) (if reqValid then true else eendptK) ≤
        (stepSeqEdge serviceNetlist roms st preW false).dffs.getD exp_endpt_dff .x ∧
      preW.getD 8015 .x = Bit4.ofBool (reqValid && !endptIn) ∧
      ofDual ((expClampIdx12 arg0).getLsbD 0)  (reqValid && !endptIn) ≤ preW.getD 2158 .x ∧
      ofDual ((expClampIdx12 arg0).getLsbD 1)  (reqValid && !endptIn) ≤ preW.getD 2162 .x ∧
      ofDual ((expClampIdx12 arg0).getLsbD 2)  (reqValid && !endptIn) ≤ preW.getD 2163 .x ∧
      ofDual ((expClampIdx12 arg0).getLsbD 3)  (reqValid && !endptIn) ≤ preW.getD 2164 .x ∧
      ofDual ((expClampIdx12 arg0).getLsbD 4)  (reqValid && !endptIn) ≤ preW.getD 2165 .x ∧
      ofDual ((expClampIdx12 arg0).getLsbD 5)  (reqValid && !endptIn) ≤ preW.getD 2166 .x ∧
      ofDual ((expClampIdx12 arg0).getLsbD 6)  (reqValid && !endptIn) ≤ preW.getD 2167 .x ∧
      ofDual ((expClampIdx12 arg0).getLsbD 7)  (reqValid && !endptIn) ≤ preW.getD 2168 .x ∧
      ofDual ((expClampIdx12 arg0).getLsbD 8)  (reqValid && !endptIn) ≤ preW.getD 2169 .x ∧
      ofDual ((expClampIdx12 arg0).getLsbD 9)  (reqValid && !endptIn) ≤ preW.getD 2170 .x ∧
      ofDual ((expClampIdx12 arg0).getLsbD 10) (reqValid && !endptIn) ≤ preW.getD 2171 .x ∧
      ofDual ((expClampIdx12 arg0).getLsbD 11) (reqValid && !endptIn) ≤ preW.getD 2172 .x := by
    unpack_wire_bits
    unroll_cone_3state hCells
    step_dff_3state expDffs_valid roms st true rx
    reduce_bit_goals
    clear_netlist_hyps
    dsimp only [endptIn] at hneedArg ⊢
    bv_decide
  rcases hAll with ⟨h1, h2, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11⟩
  refine ⟨h1, h2, ?_⟩
  intro k hk
  match k with
  | 0 => exact i0 | 1 => exact i1 | 2 => exact i2 | 3 => exact i3
  | 4 => exact i4 | 5 => exact i5 | 6 => exact i6 | 7 => exact i7
  | 8 => exact i8 | 9 => exact i9 | 10 => exact i10 | 11 => exact i11
  | _ + 12 => omega

/-- Sub-lemma C1 (pure kernel): when `endpt = 1` (`3782 = .one`), wire `3805 = .one`
    regardless of any 4-state `X` values on `expPromOutWires`! -/
private theorem exp_enc_endpt_true (st : CircuitState)
    (rx : Bool)
    (h3782 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 3782 .x = .one) :
    (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 3805 .x = .one := by
  have hCells := checkConeCells_sound serviceNetlist expEncConeIndices expEncConeCells
    serviceNetlist_ssa expEncConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  have hc2 := hCells 2 (by decide)
  have hc7 := hCells 7 (by decide)
  have hc9 := hCells 9 (by decide)
  have hc10 := hCells 10 (by decide)
  dsimp only [expEncConeCells, CombCellEq] at hc2 hc7 hc9 hc10
  have h8009 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 8009 .x = .zero := by
    rw [hc2, h3782]
    generalize (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 5022 .x = b1
    generalize (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 5020 .x = b2
    generalize (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 4735 .x = b3
    cases b1 <;> cases b2 <;> cases b3 <;> decide
  have h8003 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 8003 .x = .zero := by
    rw [hc7, h8009]
    generalize (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 8008 .x = b0
    generalize (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 8010 .x = b2
    generalize (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 8011 .x = b3
    cases b0 <;> cases b2 <;> cases b3 <;> decide
  have h4972 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 4972 .x = .zero := by
    rw [hc9, h8003]
    generalize (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 5086 .x = b0
    generalize (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 8002 .x = b1
    generalize (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 8004 .x = b3
    cases b0 <;> cases b1 <;> cases b3 <;> decide
  rw [hc10, h3782, h4972]
  generalize (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 3783 .x = b1
  cases b1 <;> decide

/-- Sub-lemma C2 (11-cell 100% 2-state): when `endpt = 0` (`3782 = .zero`) and `romVal` is valid,
    wire `3805 = .one`! -/
private theorem exp_enc_rom_known (st : CircuitState)
    (rx : Bool) (romVal : BitVec 32)
    (h3782 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 3782 .x =
      Bit4.ofBool false)
    (hpromEq : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      expPromOutWires romVal)
    (hok : (!romVal.getLsbD 31 && (romVal != 0#32) && (romVal ≤ 1073741824#32)) = true) :
    (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 3805 .x =
      Bit4.ofBool true := by
  have hCells := checkConeCells_sound serviceNetlist expEncConeIndices expEncConeCells
    serviceNetlist_ssa expEncConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  unpack_wire_bits
  unroll_cone_2state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

/-- Sub-lemma D (2-cell 3-state): `exp_ok (2534)` and `range_fault_o (exp_range_dff)`! -/
private theorem exp_out_step (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool) (evalid : Bool)
    (hvalid : st.dffs.getD exp_valid_dff .x = Bit4.ofBool evalid)
    (hrange : st.dffs.getD exp_range_dff .x = Bit4.ofBool false)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (h3805 : ofDual true evalid ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 3805 .x) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    (stepSeqEdge serviceNetlist roms st preW false).dffs.getD exp_range_dff .x = Bit4.ofBool false ∧
    preW.getD 2534 .x = Bit4.ofBool evalid := by
  intro preW
  have hw_278 : preW.getD 278 .x = Bit4.ofBool false := wire278_eq st hsh true rx
  have hCells := checkConeCells_sound serviceNetlist expOutConeIndices expOutConeCells
    serviceNetlist_ssa expOutConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  bind_dff_wires expDffs_valid st hsh true rx
  unroll_cone_3state hCells
  step_dff_3state expDffs_valid roms st true rx
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

/-- Combined single-cycle gate lemma (assembled from the 4 fast sub-lemmas above, < 1s total!). -/
private theorem exp_cone_step_raw (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool)
    (c : CoreStatus) (e : ExpRegs) (arg0 : BitVec 64) (argKnown : Bool)
    (hstatus : CoreStatusHw st c)
    (hvalid : st.dffs.getD exp_valid_dff .x = Bit4.ofBool e.valid)
    (hendpt : ofDual e.endpt e.endptKnown ≤ st.dffs.getD exp_endpt_dff .x)
    (hrange : st.dffs.getD exp_range_dff .x = Bit4.ofBool e.rangeFault)
    (hpromW : wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      expPromOutWires e.romVal e.romKnown)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (hargLo12 : wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      arg0Lo12Wires (arg0.extractLsb' 0 12) argKnown)
    (h660 : ofDual (arg0.getLsbD 12) argKnown ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 660 .x)
    (h2159 : ofDual (arg0.getLsbD 63) argKnown ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2159 .x)
    (h2160 : ofDual (arg0.getLsbD 12 && (arg0.extractLsb' 0 12 != 0#12)) argKnown ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2160 .x)
    (h2161 : ofDual (arg0.extractLsb' 13 50 == 0#50) argKnown ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2161 .x)
    (hneedArg : (c.busy && permit && !c.fault && (c.age == 1#7) && isLutPc c.pc) = true → argKnown = true)
    (hgoodRF : e.rangeFault = false)
    (hgoodEnc : e.valid = true →
      e.endptKnown = true ∧
      (e.endpt = false → e.romKnown = true ∧
        (!e.romVal.getLsbD 31 && (e.romVal != 0#32) && (e.romVal ≤ 1073741824#32)) = true)) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let live := c.busy && permit && !c.fault
    let reqValid := live && (c.age == 1#7) && isLutPc c.pc
    let endptIn := expIsEndpt arg0
    (stepSeqEdge serviceNetlist roms st preW false).dffs.getD exp_valid_dff .x = Bit4.ofBool reqValid ∧
    ofDual (if reqValid then endptIn else e.endpt) (if reqValid then true else e.endptKnown) ≤
      (stepSeqEdge serviceNetlist roms st preW false).dffs.getD exp_endpt_dff .x ∧
    (stepSeqEdge serviceNetlist roms st preW false).dffs.getD exp_range_dff .x = Bit4.ofBool false ∧
    preW.getD 8015 .x = Bit4.ofBool (reqValid && !endptIn) ∧
    preW.getD 8017 .x = Bit4.ofBool false ∧
    preW.getD 2534 .x = Bit4.ofBool e.valid ∧
    ofDual true e.valid ≤ preW.getD 3805 .x ∧
    wireBitsDual preW expIdxWires (expClampIdx12 arg0) (reqValid && !endptIn) := by
  intro preW live reqValid endptIn
  rcases exp_req_valid_step roms st hsh rx permit c hstatus hpermit with ⟨h7996, _, h8017, hval1⟩
  rcases exp_clamp_step roms st rx reqValid e.endpt e.endptKnown arg0 argKnown
    hendpt h7996 h8017 hargLo12 h660 h2159 h2160 h2161 hneedArg with ⟨hend1, h8015, hidxW⟩
  have h3805 : ofDual true e.valid ≤ preW.getD 3805 .x := by
    cases hv : e.valid
    · exact ofDual_x _ _
    · rcases hgoodEnc hv with ⟨hek, hrom⟩
      have hq3782 : preW.getD 3782 .x = Bit4.ofBool e.endpt := by
        have hq := dffSpec_q_wire expDffs expDffs_valid 1 (by decide) st hsh true rx
        rw [expDffs_1] at hq
        dsimp only at hq
        rw [hq]
        have ht := hendpt; rw [hek] at ht; exact eq_of_ofDual_le ht
      cases he : e.endpt
      · rcases hrom he with ⟨hrk, hok⟩
        have h3782F : preW.getD 3782 .x = Bit4.ofBool false := by rw [hq3782, he]
        have hpromEq : wireBitsEq preW expPromOutWires e.romVal := by
          intro k hk; have ht := hpromW k hk; rw [hrk] at ht; exact eq_of_ofDual_le ht
        have h1 := exp_enc_rom_known st rx e.romVal h3782F hpromEq hok
        rw [h1]; exact Bit4.le_refl _
      · have h3782T : preW.getD 3782 .x = .one := by rw [hq3782, he]; rfl
        have h1 := exp_enc_endpt_true st rx h3782T
        rw [h1]; exact Bit4.le_refl _
  rw [hgoodRF] at hrange
  rcases exp_out_step roms st hsh rx permit e.valid hvalid hrange hpermit h3805 with ⟨hrf1, h2534⟩
  exact ⟨hval1, hend1, hrf1, h8015, h8017, h2534, h3805, hidxW⟩

private theorem stepSeqEdge_prom_getD (net : Netlist) (roms : Array (Array Nat))
    (st : CircuitState) (preW : Array Bit4)
    (i : Nat) (hi : i < net.proms.size) :
    (stepSeqEdge net roms st preW false).promBps.getD i
      (Bit4.allX (net.proms[i]'hi).bitWidth) =
      let p := net.proms[i]'hi
      promNext (roms.getD p.romIdx #[]) p.bitWidth
        (st.promBps.getD i (Bit4.allX p.bitWidth))
        (preW.getD p.ce .x) (preW.getD p.rst .x) (getWires preW p.ad) := by
  unfold stepSeqEdge
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [array_getD_eq_getElem _ _ _ (by simp [hi])]
  simp only [Array.getElem_ofFn]
  have hpi : net.proms[(⟨i, hi⟩ : Fin net.proms.size)]! = net.proms[i]'hi :=
    getElem!_pos net.proms i hi
  simp only [hpi]

private theorem getWires_expAd (W : Array Bit4) (idx12 : BitVec 12)
    (h8017 : W.getD 8017 .x = Bit4.ofBool false)
    (hidx : wireBitsEq W expIdxWires idx12) :
    getWires W (#[8017, 8017] ++ expIdxWires) = bvToBit4s (idx12 ++ 0#2) := by
  apply Array.ext
  · simp [getWires, bvToBit4s, expIdxWires]
  · intro k hk1 hk2
    simp only [getWires, Array.getElem_map, bvToBit4s, Array.getElem_ofFn]
    have hk' : k < 14 := by simp [bvToBit4s] at hk2; exact hk2
    by_cases hk2lt : k < 2
    · have hcat : (#[8017, 8017] ++ expIdxWires)[k]'(by simp [expIdxWires]; omega) = 8017 := by
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> rfl
      rw [hcat, h8017]
      congr 1
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> (rw [BitVec.getLsbD_append]; rfl)
    · have hcat : (#[8017, 8017] ++ expIdxWires)[k]'(by simp [expIdxWires]; omega) = expIdxWires.getD (k - 2) 0 := by
        rw [Array.getElem_append_right (by simp; omega), Array.getD]
        simp [expIdxWires, show k - 2 < 12 by omega]
      rw [hcat, hidx (k - 2) (by omega)]
      congr 1
      rw [BitVec.getLsbD_append]
      simp only [hk2lt, ↓reduceIte]

/-- Direct single-cycle 3-state gate-level equivalence of `chip/service/core/exponential`
    (3 DFFs + 8 pROMs + `exp_ok` wire `2534` + `!invalid_encoding` wire `3805`) inside
    16,102-wire `serviceNetlist` when `rstN = true`! -/
theorem exp_step_equiv (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rx permit : Bool) (c : CoreStatus) (e : ExpRegs)
    (arg0 : BitVec 64) (argKnown : Bool)
    (hstatus : CoreStatusHw st c)
    (hexp : ExpHwState st e)
    (hgood : ExpGood e)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (hargLo12 : wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      arg0Lo12Wires (arg0.extractLsb' 0 12) argKnown)
    (h660 : ofDual (arg0.getLsbD 12) argKnown ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 660 .x)
    (h2159 : ofDual (arg0.getLsbD 63) argKnown ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2159 .x)
    (h2160 : ofDual (arg0.getLsbD 12 && (arg0.extractLsb' 0 12 != 0#12)) argKnown ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2160 .x)
    (h2161 : ofDual (arg0.extractLsb' 13 50 == 0#50) argKnown ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2161 .x)
    (hneedArg : (c.busy && permit && !c.fault && (c.age == 1#7) && isLutPc c.pc) = true → argKnown = true) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    ExpHwState (stepSeqEdge serviceNetlist serviceRoms st preW false) (expStep permit c arg0 e) ∧
    ExpGood (expStep permit c arg0 e) ∧
    preW.getD 2534 .x = Bit4.ofBool e.valid ∧
    (e.valid = true → preW.getD 3805 .x = Bit4.ofBool true ∧
      preW.getD 3782 .x = Bit4.ofBool e.endpt ∧
      (e.endpt = false → wireBitsEq preW expPromOutWires e.romVal)) := by
  intro preW
  rcases hexp with ⟨hvalid, hendpt, hrange, hprom⟩
  have hpromW := expProm_out_wires st hsh true rx e.romVal e.romKnown hprom
  have hgoodEnc : e.valid = true →
      e.endptKnown = true ∧
      (e.endpt = false → e.romKnown = true ∧
        (!e.romVal.getLsbD 31 && (e.romVal != 0#32) && (e.romVal ≤ 1073741824#32)) = true) := by
    intro hv
    rcases hgood.2 hv with ⟨hek, hrom⟩
    refine ⟨hek, fun he => ?_⟩
    rcases hrom he with ⟨hrk, hlo, hhi⟩
    exact ⟨hrk, exp_valid_encoding_ok e.romVal hlo hhi⟩
  have hraw := exp_cone_step_raw serviceRoms st hsh rx permit c e arg0 argKnown
    hstatus hvalid hendpt hrange hpromW hpermit hargLo12 h660 h2159 h2160 h2161
    hneedArg hgood.1 hgoodEnc
  rcases hraw with ⟨hv1, he1, hr1, h8015, h8017, h2534, h3805, hidxW⟩
  -- Prove 8 pROMs sequential update (`promBps[161..168]`)
  have hprom1 : (expStep permit c arg0 e).romKnown = true → ∀ (p : Nat), p < 8 →
      (stepSeqEdge serviceNetlist serviceRoms st preW false).promBps.getD (161 + p) (Bit4.allX 4) =
        Array.ofFn (n := 4) fun b => Bit4.ofBool ((expStep permit c arg0 e).romVal.getLsbD (4 * p + b.val)) := by
    dsimp only [expStep]
    intro hrk p hp
    rcases expProm_spec_gen serviceNetlist checkExpPromSpecs_valid p hp with ⟨hi, hbw, hromIdx, hce, hrst, had, _⟩
    have hstep := stepSeqEdge_prom_getD serviceNetlist serviceRoms st preW (161 + p) hi
    dsimp only at hstep
    rw [hbw, hromIdx, hce, hrst, had, h8017, h8015] at hstep
    by_cases hfire : (c.busy && permit && !c.fault && (c.age == 1#7) && isLutPc c.pc && !expIsEndpt arg0) = true
    · simp only [hfire, ↓reduceIte]
      rw [hfire] at hstep
      simp only [Bit4.ofBool, promNext] at hstep
      rw [hstep]
      have hidxEq : wireBitsEq preW expIdxWires (expClampIdx12 arg0) := by
        intro k hk
        have ht := hidxW k hk
        rw [hfire] at ht
        exact eq_of_ofDual_le ht
      rw [getWires_expAd preW (expClampIdx12 arg0) h8017 hidxEq]
      unfold promLookup
      rw [bitsToOptionNat_bvToBit4s]
      dsimp only
      have hadVal : (expClampIdx12 arg0 ++ 0#2).toNat = 4 * (expClampIdx12 arg0).toNat := by
        rw [BitVec.toNat_append, Nat.shiftLeft_eq]
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero]
        omega
      have halign : ((4 * (expClampIdx12 arg0).toNat) >>> 2) <<< 2 = 4 * (expClampIdx12 arg0).toNat := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        omega
      apply Array.ext
      · simp
      · intro b hb1 hb2
        simp only [Array.getElem_ofFn, hadVal, halign]
        have hb4 : b < 4 := by simp at hb2; exact hb2
        have hidxLt : (expClampIdx12 arg0).toNat < 4096 := (expClampIdx12 arg0).isLt
        have hrow : (4 * (expClampIdx12 arg0).toNat + b) / 256 = (expClampIdx12 arg0).toNat / 64 := by omega
        have hcol : (4 * (expClampIdx12 arg0).toNat + b) % 256 = 4 * ((expClampIdx12 arg0).toNat % 64) + b := by omega
        rw [hrow, hcol]
        have hentry := (exp_rom_entry_valid (expClampIdx12 arg0).toNat hidxLt).2.2 p hp b hb4
        rw [hentry]
        apply congrArg Bit4.ofBool
        rw [BitVec.getLsbD_ofNat]
        have h4pb : 4 * p + b < 32 := by omega
        simp only [h4pb, decide_true, Bool.true_and]
    · have hfireF : (c.busy && permit && !c.fault && (c.age == 1#7) && isLutPc c.pc && !expIsEndpt arg0) = false := by
        cases h : (c.busy && permit && !c.fault && (c.age == 1#7) && isLutPc c.pc && !expIsEndpt arg0)
        · rfl
        · exact absurd h hfire
      simp only [hfireF, Bool.false_eq_true, ↓reduceIte] at hrk ⊢
      rw [hfireF] at hstep
      simp only [Bit4.ofBool, promNext] at hstep
      rw [hstep]
      exact hprom hrk p hp
  -- Prove `ExpGood (expStep permit c arg0 e)`
  have hgood1 : ExpGood (expStep permit c arg0 e) := by
    refine ⟨rfl, ?_⟩
    dsimp only [expStep]
    intro hreq
    simp only [hreq, ↓reduceIte]
    refine ⟨trivial, fun hnotEnd => ?_⟩
    simp only [hnotEnd, Bool.not_false, Bool.and_true, ↓reduceIte]
    have hent := exp_rom_entry_valid (expClampIdx12 arg0).toNat (expClampIdx12 arg0).isLt
    have hlt32 : (decodeExpWord (expClampIdx12 arg0).toNat).toNat < 2 ^ 32 := by omega
    refine ⟨trivial, ?_, ?_⟩
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]; exact hent.1
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]; exact hent.2.1
  -- Assemble all conclusions
  refine ⟨⟨hv1, he1, hr1, hprom1⟩, hgood1, h2534, ?_⟩
  intro hv
  rcases hgood.2 hv with ⟨hek, hrom⟩
  have h3805' : ofDual true true ≤ preW.getD 3805 .x := by
    have ht := h3805; rw [hv] at ht; exact ht
  refine ⟨eq_of_ofDual_le h3805', ?_, ?_⟩
  · have hq := dffSpec_q_wire expDffs expDffs_valid 1 (by decide) st hsh true rx
    rw [expDffs_1] at hq
    dsimp only at hq
    rw [hq]
    have hendpt' : ofDual e.endpt true ≤ st.dffs.getD exp_endpt_dff .x := by rw [← hek]; exact hendpt
    exact eq_of_ofDual_le hendpt'
  · intro he
    have hrk := (hrom he).1
    intro k hk
    have hpk : ofDual (e.romVal.getLsbD k) true ≤ preW.getD (expPromOutWires.getD k 0) .x := by
      rw [← hrk]; exact hpromW k hk
    exact eq_of_ofDual_le hpk

/-! ## 6. Exact Functional Correspondence With `netlistRomFn .exp 0 0` -/

/-- After an `OP_LUT` `age = 1` lookup of `arg0 : BitVec 64`, `expValueOf` matches
    `netlistRomFn .exp 0 0 (max 0 (min 4096 arg0.toInt)).toNat`! -/
theorem exp_step_matches_rom (permit : Bool) (c : CoreStatus) (arg0 : BitVec 64) (e : ExpRegs)
    (hfire : (c.busy && permit && !c.fault && (c.age == 1#7) && isLutPc c.pc) = true) :
    let e' := expStep permit c arg0 e
    e'.valid = true ∧
    Int.ofNat (expValueOf e').toNat = netlistRomFn .exp 0 0 (max 0 (min 4096 arg0.toInt)).toNat := by
  intro e'
  have hval : e'.valid = true := hfire
  refine ⟨hval, ?_⟩
  dsimp only [e', expStep, expValueOf, netlistRomFn]
  simp only [hfire, ↓reduceIte]
  have hhiNat : (arg0.extractLsb' 13 50).toNat = (arg0.toNat / 2 ^ 13) % 2 ^ 50 := by
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  have hloNat : (arg0.extractLsb' 0 12).toNat = arg0.toNat % 2 ^ 12 := by
    simp [BitVec.extractLsb']
  have h63 : arg0.getLsbD 63 = decide (2 * arg0.toNat ≥ 2 ^ 64) := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    have hlt := arg0.isLt
    by_cases h : 2 * arg0.toNat ≥ 2 ^ 64
    · have hdiv : arg0.toNat / 2 ^ 63 = 1 := by omega
      simp [h, hdiv]
    · have hdiv : arg0.toNat / 2 ^ 63 = 0 := by omega
      simp [h, hdiv]
  have h12 : arg0.getLsbD 12 = decide ((arg0.toNat / 2 ^ 12) % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    have hlt2 := Nat.mod_lt (arg0.toNat / 2 ^ 12) (by omega : 0 < 2)
    generalize (arg0.toNat / 2 ^ 12) % 2 = m at hlt2 ⊢
    match m with | 0 => rfl | 1 => rfl | _ + 2 => omega
  have hne50 : (arg0.extractLsb' 13 50 != 0#50) = decide ((arg0.toNat / 2 ^ 13) % 2 ^ 50 ≠ 0) := by
    cases h : (arg0.extractLsb' 13 50 != 0#50)
    · simp only [bne_eq_false_iff_eq] at h
      have hz : (arg0.toNat / 2 ^ 13) % 2 ^ 50 = 0 := by rw [← hhiNat, h]; rfl
      simp [hz]
    · simp only [bne_iff_ne, ne_eq] at h
      have hnz : (arg0.toNat / 2 ^ 13) % 2 ^ 50 ≠ 0 := by
        intro hz; apply h; apply BitVec.eq_of_toNat_eq; rw [hhiNat, hz]; rfl
      simp [hnz]
  have haLt := arg0.isLt
  by_cases hneg : 2 * arg0.toNat ≥ 2 ^ 64
  · -- Negative `arg0`: clamped to 0!
    have haNeg : arg0.toInt < 0 := by unfold BitVec.toInt; split <;> omega
    have hclamp : (max 0 (min 4096 arg0.toInt)).toNat = 0 := by omega
    have h63T : arg0.getLsbD 63 = true := by rw [h63]; exact decide_eq_true hneg
    have hendF : expIsEndpt arg0 = false := by unfold expIsEndpt; rw [h63T]; rfl
    have hidx0 : expClampIdx12 arg0 = 0#12 := by unfold expClampIdx12; rw [h63T]; rfl
    simp only [hendF, Bool.false_eq_true, Bool.not_false, Bool.and_true, ↓reduceIte,
      hidx0, BitVec.toNat_ofNat, Nat.zero_mod, hclamp]
    have hent := exp_rom_entry_valid 0 (by omega)
    have hlt31 : (decodeExpWord 0).toNat < 2 ^ 31 := by omega
    have hlt32 : (decodeExpWord 0).toNat < 2 ^ 32 := by omega
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt hlt31]
    exact Int.toNat_of_nonneg (decodeExpWord_nonneg 0)
  · -- Non-negative `arg0`: `arg0.toInt = arg0.toNat`
    have haVal : arg0.toInt = (arg0.toNat : Int) := by
      unfold BitVec.toInt; have : 2 * arg0.toNat < 2 ^ 64 := by omega
      simp [this]
    have h63F : arg0.getLsbD 63 = false := by rw [h63]; exact decide_eq_false hneg
    by_cases hge4096 : 4096 ≤ arg0.toNat
    · -- `arg0 ≥ 4096`: endpoint 4096 ↦ 121!
      have hclamp : (max 0 (min 4096 arg0.toInt)).toNat = 4096 := by omega
      have hbitOr : (arg0.getLsbD 12 || (arg0.extractLsb' 13 50 != 0#50)) = true := by
        rw [h12, hne50]
        by_cases hdiv : (arg0.toNat / 2 ^ 13) % 2 ^ 50 ≠ 0
        · simp [hdiv]
        · have hlt8192 : arg0.toNat < 8192 := by omega
          have hbit12 : (arg0.toNat / 2 ^ 12) % 2 = 1 := by omega
          simp [hbit12]
      have hendT : expIsEndpt arg0 = true := by unfold expIsEndpt; rw [h63F, hbitOr]; rfl
      simp only [hendT, ↓reduceIte, hclamp]
      rfl
    · -- `0 ≤ arg0 < 4096`: direct pROM lookup at `arg0.toNat`!
      have hlt4096 : arg0.toNat < 4096 := by omega
      have hclamp : (max 0 (min 4096 arg0.toInt)).toNat = arg0.toNat := by omega
      have h12F : arg0.getLsbD 12 = false := by
        rw [h12]; have : (arg0.toNat / 2 ^ 12) % 2 = 0 := by omega
        simp [this]
      have hneF : (arg0.extractLsb' 13 50 != 0#50) = false := by
        rw [hne50]; have : (arg0.toNat / 2 ^ 13) % 2 ^ 50 = 0 := by omega
        simp [this]
      have hendF : expIsEndpt arg0 = false := by unfold expIsEndpt; rw [h63F, h12F, hneF]; rfl
      have hidxEq : (expClampIdx12 arg0).toNat = arg0.toNat := by
        unfold expClampIdx12
        rw [h63F, h12F, hneF]
        simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hloNat]
        exact Nat.mod_eq_of_lt hlt4096
      simp only [hendF, Bool.false_eq_true, Bool.not_false, Bool.and_true, ↓reduceIte, hidxEq, hclamp]
      have hent := exp_rom_entry_valid arg0.toNat hlt4096
      have hlt31 : (decodeExpWord arg0.toNat).toNat < 2 ^ 31 := by omega
      have hlt32 : (decodeExpWord arg0.toNat).toNat < 2 ^ 32 := by omega
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt hlt31]
      exact Int.toNat_of_nonneg (decodeExpWord_nonneg arg0.toNat)

/-- Exact observer read-enable and read-address wires for `lane_44` (`:exp` ROM `0..4095`) and
    `lane_45` (`:exp` endpoint `4096`) inside `serviceNetlist` when `rstN = true`! -/
theorem exp_observer_wires (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rx permit : Bool) (c : CoreStatus) (e : ExpRegs)
    (arg0 : BitVec 64) (argKnown : Bool)
    (hstatus : CoreStatusHw st c)
    (hexp : ExpHwState st e)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (hargLo12 : wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      arg0Lo12Wires (arg0.extractLsb' 0 12) argKnown)
    (h660 : ofDual (arg0.getLsbD 12) argKnown ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 660 .x)
    (h2159 : ofDual (arg0.getLsbD 63) argKnown ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2159 .x)
    (h2160 : ofDual (arg0.getLsbD 12 && (arg0.extractLsb' 0 12 != 0#12)) argKnown ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2160 .x)
    (h2161 : ofDual (arg0.extractLsb' 13 50 == 0#50) argKnown ≤
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 2161 .x)
    (hneedArg : (c.busy && permit && !c.fault && (c.age == 1#7) && isLutPc c.pc) = true → argKnown = true) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let reqValid := c.busy && permit && !c.fault && (c.age == 1#7) && isLutPc c.pc
    preW.getD 8015 .x = Bit4.ofBool (reqValid && !expIsEndpt arg0) ∧
    Bit4.and (preW.getD 7996 .x) (preW.getD 7997 .x) = Bit4.ofBool (reqValid && expIsEndpt arg0) ∧
    wireBitsDual preW expIdxWires (expClampIdx12 arg0) (reqValid && !expIsEndpt arg0) := by
  intro preW reqValid
  rcases exp_req_valid_step serviceRoms st hsh rx permit c hstatus hpermit with ⟨h7996, _, h8017, _⟩
  rcases exp_clamp_step serviceRoms st rx reqValid e.endpt e.endptKnown arg0 argKnown
    hexp.2.1 h7996 h8017 hargLo12 h660 h2159 h2160 h2161 hneedArg with ⟨_, h8015, hidxW⟩
  refine ⟨h8015, ?_, hidxW⟩
  rw [h7996]
  cases hrv : reqValid
  · dsimp only [reqValid] at hrv; rw [hrv]; rfl
  · have hak := hneedArg hrv
    rw [hak] at h660 h2159 h2161
    have h660E := eq_of_ofDual_le h660
    have h2159E := eq_of_ofDual_le h2159
    have h2161E := eq_of_ofDual_le h2161
    have hCells := checkConeCells_sound serviceNetlist expClampConeIndices expClampConeCells
      serviceNetlist_ssa expClampConeValid st (seedAll serviceNetlist st (svcInputs true rx)) (seedAll_size _ _ _)
    have h7997 := hCells 12 (by decide)
    have hspec12 : expClampConeCells[12]'(by decide) = .lut3 0xd 7997 2161 660 2159 := rfl
    rw [hspec12] at h7997
    dsimp only [CombCellEq] at h7997
    dsimp only [reqValid] at hrv
    rw [hrv, h7997, h2161E, h660E, h2159E]
    unfold expIsEndpt
    simp only [bne]
    cases arg0.getLsbD 63 <;> cases arg0.getLsbD 12 <;> cases (arg0.extractLsb' 13 50 == 0#50) <;> rfl

end Stories260k.Proof.ExpUnit
