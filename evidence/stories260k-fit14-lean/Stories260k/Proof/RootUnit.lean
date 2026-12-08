/-
  Gate-level equivalence & 23-cycle exact arithmetic proof for `chip/service/core/root`
  (`board0_exact_isqrt_u45_iterative`, 144 DFFs, 359 comb cells) directly inside
  the full flattened 16,102-wire `serviceNetlist`.

  Proves:
  1. `root_reset_establishes`: asserted reset clears all 144 DFFs from any 4-state powerup.
  2. `root_step_equiv`: single-cycle 3-state gate-level equivalence (X on `arg0` is ignored
     whenever `!(live && age == 2 && isRootPc pc)`!).
  3. `root_23_cycles_exact`: pure-Lean 23-step digit-by-digit square root invariant proving
     after 23 cycles `busy = false, valid = true, res.toNat = (Spec.tpIsqrt x.toNat).toNat`.
-/

import Std.Tactic.BVDecide
import Stories260k.Proof.ConeEngine
import Stories260k.Proof.ArithCones
import Stories260k.Proof.ArithCommon
import Stories260k.Spec.Program

namespace Stories260k.Proof.RootUnit

open Stories260k Stories260k.Netlist Stories260k.Spec
open Stories260k.Generated.Service Stories260k.Proof.ConeEngine
open Stories260k.Proof.ArithCones Stories260k.Proof.ArithCommon

/-! ## 1. Hardware State & Exact 1-Cycle RTL Model -/

structure RootRegs where
  busy  : Bool
  valid : Bool
  iter  : BitVec 5
  rad   : BitVec 46
  rem   : BitVec 45
  root  : BitVec 23
  res   : BitVec 23
  deriving DecidableEq, Repr

def rootReset : RootRegs :=
  { busy := false, valid := false, iter := 0#5, rad := 0#46, rem := 0#45, root := 0#23, res := 0#23 }

def RootHwState (st : CircuitState) (r : RootRegs) : Prop :=
  st.dffs.getD root_busy_dff .x = Bit4.ofBool r.busy ∧
  st.dffs.getD root_valid_dff .x = Bit4.ofBool r.valid ∧
  dffBitsEq st root_iter_dffs r.iter ∧
  dffBitsEq st root_rad_dffs r.rad ∧
  dffBitsEq st root_rem_dffs r.rem ∧
  dffBitsEq st root_root_dffs r.root ∧
  dffBitsEq st root_res_dffs r.res

/-- Exact 1-cycle RTL transition of `board0_exact_isqrt_u45_iterative` when `rst = false`
    (`service_rst_n = true`), parameterized by `permit = !cancel`, core status `c`, and `arg0[44:0]`. -/
abbrev rootStep (permit : Bool) (c : CoreStatus) (arg0 : BitVec 45) (r : RootRegs) : RootRegs :=
  let live := c.busy && permit && !c.fault
  let isRoot := isRootPc c.pc
  let reqValid := live && (c.age == 2#7) && isRoot
  let reqReady := permit && !r.busy && !r.valid
  let reqFire := reqValid && reqReady
  let respReady := live && (c.age == 127#7) && isRoot
  let respRetire := r.valid && respReady
  let shiftedRem : BitVec 47 := r.rem ++ r.rad.extractLsb' 44 2
  let trial : BitVec 47 := (r.root.zeroExtend 47 <<< 2) ||| 1#47
  let ge : Bool := trial ≤ shiftedRem
  let reducedRem : BitVec 45 := (if ge then shiftedRem - trial else shiftedRem).truncate 45
  let shiftedRoot : BitVec 23 := r.root.extractLsb' 0 22 ++ BitVec.ofBool ge
  let lastIter := r.iter == 22#5
  { busy := if !permit then false else if reqFire then true else if r.busy then !lastIter else r.busy
    valid :=
      if !permit then false
      else if reqFire then (if respRetire then false else r.valid)
      else if r.busy && lastIter then true
      else if respRetire then false
      else r.valid
    iter :=
      if !permit then 0#5
      else if reqFire then 0#5
      else if r.busy && !lastIter then r.iter + 1#5
      else r.iter
    rad :=
      if !permit then 0#46
      else if reqFire then 0#1 ++ arg0
      else if r.busy then r.rad.extractLsb' 0 44 ++ 0#2
      else r.rad
    rem :=
      if !permit then 0#45
      else if reqFire then 0#45
      else if r.busy then reducedRem
      else r.rem
    root :=
      if !permit then 0#23
      else if reqFire then 0#23
      else if r.busy then shiftedRoot
      else r.root
    res :=
      if !permit then 0#23
      else if reqFire then 0#23
      else if r.busy && lastIter then shiftedRoot
      else if respRetire then 0#23
      else r.res }

/-! ## 2. Reset Establishes `RootHwState` From Arbitrary 4-State Powerup -/

private theorem rootDffs_all_ctrl_zero : checkAllDffCtrlZero rootDffs 278 = true := by native_decide

theorem root_reset_establishes (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx : Bool) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs false rx))
    RootHwState (stepSeqEdge serviceNetlist roms st preW false) rootReset := by
  intro preW
  have h278 : preW.getD 278 .x = .one := wire278_eq st hsh false rx
  have hall := dffSpecs_reset_all_zero rootDffs 278 rootDffs_valid rootDffs_all_ctrl_zero roms st preW h278
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dff_zero_of_reset _ rootDffs root_busy_dff hall (by native_decide)
  · exact dff_zero_of_reset _ rootDffs root_valid_dff hall (by native_decide)
  · exact dffBitsEq_zero_of_reset _ rootDffs root_iter_dffs hall (by native_decide)
  · exact dffBitsEq_zero_of_reset _ rootDffs root_rad_dffs hall (by native_decide)
  · exact dffBitsEq_zero_of_reset _ rootDffs root_rem_dffs hall (by native_decide)
  · exact dffBitsEq_zero_of_reset _ rootDffs root_root_dffs hall (by native_decide)
  · exact dffBitsEq_zero_of_reset _ rootDffs root_res_dffs hall (by native_decide)

/-! ## 3. Single-Cycle 3-State Gate-Level Equivalence Inside Full `serviceNetlist` -/

abbrev arg0Lo45Wires : Array Nat :=
  #[696, 693, 690, 687, 684, 681, 678, 675, 672, 669, 666, 663, 660, 657, 654,
    651, 648, 645, 642, 639, 636, 633, 630, 627, 624, 621, 618, 615, 612, 609,
    606, 603, 600, 597, 594, 591, 588, 585, 582, 579, 576, 573, 570, 567, 564]

/-- Direct gate-level equivalence of all 144 `chip/service/core/root` DFFs inside 16,102-wire
    `serviceNetlist` when `rst = false`, with exact 3-state X-isolation on `arg0[44:0]`
    (when `argKnown = false` on non-issue cycles, arbitrary `X` on `arg0` cannot corrupt `root`). -/
theorem root_step_equiv (roms : Array (Array Nat)) (st : CircuitState)
    (hsh : StateShape serviceNetlist st) (rx permit : Bool)
    (c : CoreStatus) (r : RootRegs) (arg0 : BitVec 45) (argKnown : Bool)
    (hstatus : CoreStatusHw st c)
    (hroot : RootHwState st r)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit)
    (harg : wireBitsDual (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      arg0Lo45Wires arg0 argKnown)
    (hargNeeded : (permit && c.busy && !c.fault && (c.age == 2#7) && isRootPc c.pc && !r.busy && !r.valid) = true →
      argKnown = true) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    RootHwState (stepSeqEdge serviceNetlist roms st preW false) (rootStep permit c arg0 r) := by
  intro preW
  rcases hstatus with ⟨hcbusy, hcfault, hcpc, hcage⟩
  rcases hroot with ⟨hrbusy, hrvalid, hriter, hrrad, hrrem, hrroot, hrres⟩
  have hw_1 := (service_seed_wires st hsh true rx).2.1
  have hw_278 : preW.getD 278 .x = Bit4.ofBool false := wire278_eq st hsh true rx
  have hCells := checkConeCells_sound serviceNetlist rootConeIndices rootConeCells
    serviceNetlist_ssa rootConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  unpack_dff_bits
  bind_dff_wires coreStatusDffs_valid st hsh true rx
  bind_dff_wires rootDffs_valid st hsh true rx
  unpack_wire_bits
  unroll_cone_3state hCells
  step_dff_3state rootDffs_valid roms st true rx
  dsimp only [RootHwState, rootStep]
  reduce_bit_goals
  clear_netlist_hyps
  rcases c with ⟨cbusy, cfault, cpc, cage⟩
  rcases r with ⟨rbusy, rvalid, riter, rrad, rrem, rroot, rres⟩
  dsimp only at hargNeeded ⊢
  bv_decide

/-! ## 4. Pure-Lean 23-Cycle Exactness Theorem (`res = Spec.tpIsqrt arg0`) -/

/-- Single busy iteration of `rootStep` (when `permit = true`, `r.busy = true`, `reqFire = false`). -/
def rootBusyStep (r : RootRegs) : RootRegs :=
  let shiftedRem : BitVec 47 := r.rem ++ r.rad.extractLsb' 44 2
  let trial : BitVec 47 := (r.root.zeroExtend 47 <<< 2) ||| 1#47
  let ge : Bool := trial ≤ shiftedRem
  let reducedRem : BitVec 45 := (if ge then shiftedRem - trial else shiftedRem).truncate 45
  let shiftedRoot : BitVec 23 := r.root.extractLsb' 0 22 ++ BitVec.ofBool ge
  let lastIter := r.iter == 22#5
  { busy := !lastIter
    valid := if lastIter then true else r.valid
    iter := if lastIter then r.iter else r.iter + 1#5
    rad := r.rad.extractLsb' 0 44 ++ 0#2
    rem := reducedRem
    root := shiftedRoot
    res := if lastIter then shiftedRoot else r.res }

def rootBusyIter : Nat → RootRegs → RootRegs
  | 0, r => r
  | k + 1, r => rootBusyIter k (rootBusyStep r)

/-- Loop invariant after `k` busy steps (`0 ≤ k ≤ 23`) from radicand `x : BitVec 45`. -/
def RootInv (x : BitVec 45) (k : Nat) (r : RootRegs) : Prop :=
  k ≤ 23 ∧
  (k < 23 → r.busy = true ∧ r.valid = false ∧ r.iter.toNat = k) ∧
  (k = 23 → r.busy = false ∧ r.valid = true ∧ r.res = r.root) ∧
  r.rad.toNat = (x.toNat % 2 ^ (2 * (23 - k))) * 2 ^ (2 * k) ∧
  r.root.toNat * r.root.toNat + r.rem.toNat = x.toNat / 2 ^ (2 * (23 - k)) ∧
  r.rem.toNat ≤ 2 * r.root.toNat ∧
  r.root.toNat < 2 ^ k

theorem rootInv_zero (x : BitVec 45) :
    RootInv x 0 { busy := true, valid := false, iter := 0#5, rad := 0#1 ++ x, rem := 0#45, root := 0#23, res := 0#23 } := by
  have hx : x.toNat < 2 ^ 45 := x.isLt
  have hrad : (0#1 ++ x).toNat = x.toNat := by
    simp [BitVec.toNat_append]
  refine ⟨by omega, fun _ => ⟨rfl, rfl, rfl⟩, fun h => by omega, ?_, ?_, ?_, ?_⟩
  · rw [hrad]; simp only [Nat.sub_zero, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · simp only [BitVec.toNat_ofNat, Nat.sub_zero]
    exact (Nat.div_eq_of_lt (by omega)).symm
  · simp
  · simp

private theorem pow2_two_mul_succ (m : Nat) : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
  rw [Nat.mul_add, Nat.pow_add]; omega

private theorem div_pow2_step (n m : Nat) :
    n / 2 ^ (2 * m) = 4 * (n / 2 ^ (2 * (m + 1))) + (n % 2 ^ (2 * (m + 1))) / 2 ^ (2 * m) := by
  have hp : 2 ^ (2 * (m + 1)) = 2 ^ (2 * m) * 4 := by
    rw [pow2_two_mul_succ]; omega
  have hpos : 0 < 2 ^ (2 * m) := Nat.two_pow_pos _
  have h1 : 2 ^ (2 * m) * (4 * (n / 2 ^ (2 * (m + 1)))) + n % 2 ^ (2 * (m + 1)) = n := by
    calc 2 ^ (2 * m) * (4 * (n / 2 ^ (2 * (m + 1)))) + n % 2 ^ (2 * (m + 1))
        = (2 ^ (2 * m) * 4) * (n / 2 ^ (2 * (m + 1))) + n % 2 ^ (2 * (m + 1)) := by
          rw [Nat.mul_assoc]
      _ = 2 ^ (2 * (m + 1)) * (n / 2 ^ (2 * (m + 1))) + n % 2 ^ (2 * (m + 1)) := by
          rw [← hp]
      _ = n := Nat.div_add_mod n (2 ^ (2 * (m + 1)))
  calc n / 2 ^ (2 * m)
      = (2 ^ (2 * m) * (4 * (n / 2 ^ (2 * (m + 1)))) + n % 2 ^ (2 * (m + 1))) / 2 ^ (2 * m) := by
        rw [h1]
    _ = 4 * (n / 2 ^ (2 * (m + 1))) + n % 2 ^ (2 * (m + 1)) / 2 ^ (2 * m) :=
        Nat.mul_add_div hpos _ _

private theorem mod_pow2_step (n m : Nat) :
    n % 2 ^ (2 * m) = (n % 2 ^ (2 * (m + 1))) % 2 ^ (2 * m) := by
  have hp : 2 ^ (2 * (m + 1)) = 2 ^ (2 * m) * 4 := by
    rw [pow2_two_mul_succ]; omega
  rw [hp, Nat.mod_mul_right_mod]

theorem rootInv_step (x : BitVec 45) (k : Nat) (hk : k < 23) (r : RootRegs)
    (hinv : RootInv x k r) :
    RootInv x (k + 1) (rootBusyStep r) := by
  rcases hinv with ⟨_, hlt, _, hrad, hsq, hrem, hrootLt⟩
  rcases hlt hk with ⟨hbusy, hvalid, hiter⟩
  have hrootLt22 : r.root.toNat < 2 ^ 22 := by
    have : 2 ^ k ≤ 2 ^ 22 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hremLt : r.rem.toNat < 2 ^ 23 := by omega
  -- Compute exact Nat value of top 2 bits of `r.rad`
  have hm : 23 - k = (22 - k) + 1 := by omega
  have hpow44 : 2 ^ 44 = 2 ^ (2 * (22 - k)) * 2 ^ (2 * k) := by
    rw [← Nat.pow_add]; congr 1; omega
  have htop2 : (r.rad.extractLsb' 44 2).toNat = (x.toNat % 2 ^ (2 * (23 - k))) / 2 ^ (2 * (22 - k)) := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [hrad, hpow44, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
    have hlt4 : (x.toNat % 2 ^ (2 * (23 - k))) / 2 ^ (2 * (22 - k)) < 4 := by
      have hmodlt : x.toNat % 2 ^ (2 * (23 - k)) < 2 ^ (2 * (23 - k)) := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hp4 : 2 ^ (2 * (23 - k)) = 4 * 2 ^ (2 * (22 - k)) := by
        rw [hm, pow2_two_mul_succ]
      exact Nat.div_lt_of_lt_mul (by omega)
    exact Nat.mod_eq_of_lt hlt4
  have htop2Lt : (r.rad.extractLsb' 44 2).toNat < 4 := (r.rad.extractLsb' 44 2).isLt
  -- Compute exact Nat values of `shiftedRem` and `trial`
  have hsr : (r.rem ++ r.rad.extractLsb' 44 2).toNat =
      4 * r.rem.toNat + (r.rad.extractLsb' 44 2).toNat := by
    have hb : ∀ (a : BitVec 45) (b : BitVec 2), a ++ b = (a.zeroExtend 47 <<< 2) + b.zeroExtend 47 := by
      bv_decide
    rw [hb, BitVec.toNat_add, BitVec.toNat_shiftLeft]
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    have ha : r.rem.toNat < 2 ^ 45 := r.rem.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega
  have htrial : ((r.root.zeroExtend 47 <<< 2) ||| 1#47).toNat = 4 * r.root.toNat + 1 := by
    have heq : ((r.root.zeroExtend 47 <<< 2) ||| 1#47) = (r.root.zeroExtend 47 <<< 2) + 1#47 := by
      bv_decide
    rw [heq, BitVec.toNat_add, BitVec.toNat_shiftLeft]
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have hlt23 : r.root.toNat < 2 ^ 23 := r.root.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hradNext : (r.rad.extractLsb' 0 44 ++ 0#2).toNat =
      (x.toNat % 2 ^ (2 * (23 - (k + 1)))) * 2 ^ (2 * (k + 1)) := by
    rw [BitVec.toNat_append]
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, Nat.zero_mod, Nat.or_zero]
    rw [hrad, hpow44, Nat.mul_mod_mul_right]
    have h22 : 23 - (k + 1) = 22 - k := by omega
    rw [h22, hm, ← mod_pow2_step x.toNat (22 - k)]
    rw [Nat.shiftLeft_eq]
    have hp : 2 ^ (2 * k) * 2 ^ 2 = 2 ^ (2 * (k + 1)) := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    calc (x.toNat % 2 ^ (2 * (22 - k))) * 2 ^ (2 * k) * 2 ^ 2
        = (x.toNat % 2 ^ (2 * (22 - k))) * (2 ^ (2 * k) * 2 ^ 2) := Nat.mul_assoc _ _ _
      _ = (x.toNat % 2 ^ (2 * (22 - k))) * 2 ^ (2 * (k + 1)) := by rw [hp]
  have hprefixStep : x.toNat / 2 ^ (2 * (23 - (k + 1))) =
      4 * (r.root.toNat * r.root.toNat + r.rem.toNat) + (r.rad.extractLsb' 44 2).toNat := by
    have h22 : 23 - (k + 1) = 22 - k := by omega
    rw [h22, htop2, hsq, hm]
    exact div_pow2_step x.toNat (22 - k)
  -- Split on `ge`
  dsimp only [rootBusyStep]
  have hge_iff : decide (((r.root.zeroExtend 47 <<< 2) ||| 1#47) ≤ (r.rem ++ r.rad.extractLsb' 44 2)) =
      decide (4 * r.root.toNat + 1 ≤ 4 * r.rem.toNat + (r.rad.extractLsb' 44 2).toNat) := by
    simp only [BitVec.le_def, htrial, hsr]
  have hshRoot : ∀ (b : Bool), (r.root.extractLsb' 0 22 ++ BitVec.ofBool b).toNat =
      2 * r.root.toNat + b.toNat := by
    intro b
    have hb : ∀ (a : BitVec 22) (c : BitVec 1), a ++ c = (a.zeroExtend 23 <<< 1) + c.zeroExtend 23 := by
      bv_decide
    rw [hb, BitVec.toNat_add, BitVec.toNat_shiftLeft]
    simp only [BitVec.extractLsb', BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.shiftRight_zero, Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt hrootLt22]
    cases b <;> simp [BitVec.ofBool] <;> omega
  have hiter_eq : (r.iter == 22#5) = decide (k = 22) := by
    cases h : (r.iter == 22#5)
    · simp only [beq_eq_false_iff_ne] at h
      have hne : k ≠ 22 := by
        intro heq; apply h; apply BitVec.eq_of_toNat_eq; simp [hiter, heq]
      simp [hne]
    · simp only [beq_iff_eq] at h
      have heq : k = 22 := by rw [← hiter, h]; rfl
      simp [heq]
  have hiter_inc : k < 22 → (r.iter + 1#5).toNat = k + 1 := by
    intro hk22
    rw [BitVec.toNat_add, hiter]
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨by omega, ?_, ?_, hradNext, ?_, ?_, ?_⟩
  · intro hk1
    have hk22 : k ≠ 22 := by omega
    rw [hiter_eq]; simp only [hk22, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hvalid, hiter_inc (by omega)⟩
  · intro hk1
    have hk22 : k = 22 := by omega
    rw [hiter_eq]; simp only [hk22, decide_true, Bool.not_true, ↓reduceIte]
    exact ⟨trivial, trivial, trivial⟩
  · -- `root'^2 + rem' = prefix(k+1)`
    by_cases hge : 4 * r.root.toNat + 1 ≤ 4 * r.rem.toNat + (r.rad.extractLsb' 44 2).toNat
    · have hgeB : decide (((r.root.zeroExtend 47 <<< 2) ||| 1#47) ≤ (r.rem ++ r.rad.extractLsb' 44 2)) = true := by
        rw [hge_iff]; exact decide_eq_true hge
      dsimp only
      rw [hgeB]
      simp only [↓reduceIte, hshRoot true, Bool.toNat_true, BitVec.truncate, BitVec.toNat_setWidth]
      have hsub : ((r.rem ++ r.rad.extractLsb' 44 2) - ((r.root.zeroExtend 47 <<< 2) ||| 1#47)).toNat =
          4 * r.rem.toNat + (r.rad.extractLsb' 44 2).toNat - (4 * r.root.toNat + 1) := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htrial, hsr]; exact hge), hsr, htrial]
      rw [hsub, Nat.mod_eq_of_lt (by omega), hprefixStep]
      have hsq1 : (2 * r.root.toNat + 1) * (2 * r.root.toNat + 1) =
          4 * (r.root.toNat * r.root.toNat) + 4 * r.root.toNat + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have : 2 * r.root.toNat * (2 * r.root.toNat) = 4 * (r.root.toNat * r.root.toNat) := by
          rw [Nat.mul_assoc 2, Nat.mul_left_comm r.root.toNat 2, ← Nat.mul_assoc 2 2]
        omega
      rw [hsq1, Nat.mul_add]
      omega
    · have hgeB : decide (((r.root.zeroExtend 47 <<< 2) ||| 1#47) ≤ (r.rem ++ r.rad.extractLsb' 44 2)) = false := by
        rw [hge_iff]; exact decide_eq_false hge
      dsimp only
      rw [hgeB]
      simp only [Bool.false_eq_true, ↓reduceIte, hshRoot false, Bool.toNat_false,
        BitVec.truncate, BitVec.toNat_setWidth, hsr, hprefixStep]
      rw [Nat.mod_eq_of_lt (by omega)]
      have hsq0 : (2 * r.root.toNat + 0) * (2 * r.root.toNat + 0) =
          4 * (r.root.toNat * r.root.toNat) := by
        simp only [Nat.add_zero]
        rw [Nat.mul_assoc 2, Nat.mul_left_comm r.root.toNat 2, ← Nat.mul_assoc 2 2]
      rw [hsq0, Nat.mul_add]
      omega
  · -- `rem' ≤ 2 * root'`
    by_cases hge : 4 * r.root.toNat + 1 ≤ 4 * r.rem.toNat + (r.rad.extractLsb' 44 2).toNat
    · have hgeB : decide (((r.root.zeroExtend 47 <<< 2) ||| 1#47) ≤ (r.rem ++ r.rad.extractLsb' 44 2)) = true := by
        rw [hge_iff]; exact decide_eq_true hge
      dsimp only
      rw [hgeB]
      simp only [↓reduceIte, hshRoot true, Bool.toNat_true, BitVec.truncate, BitVec.toNat_setWidth]
      have hsub : ((r.rem ++ r.rad.extractLsb' 44 2) - ((r.root.zeroExtend 47 <<< 2) ||| 1#47)).toNat =
          4 * r.rem.toNat + (r.rad.extractLsb' 44 2).toNat - (4 * r.root.toNat + 1) := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htrial, hsr]; exact hge), hsr, htrial]
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hgeB : decide (((r.root.zeroExtend 47 <<< 2) ||| 1#47) ≤ (r.rem ++ r.rad.extractLsb' 44 2)) = false := by
        rw [hge_iff]; exact decide_eq_false hge
      dsimp only
      rw [hgeB]
      simp only [Bool.false_eq_true, ↓reduceIte, hshRoot false, Bool.toNat_false,
        BitVec.truncate, BitVec.toNat_setWidth, hsr]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  · -- `root' < 2 ^ (k + 1)`
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hb := hshRoot (decide ((r.root.zeroExtend 47 <<< 2 ||| 1#47) ≤ (r.rem ++ r.rad.extractLsb' 44 2)))
    have hbool : (decide ((r.root.zeroExtend 47 <<< 2 ||| 1#47) ≤ (r.rem ++ r.rad.extractLsb' 44 2))).toNat ≤ 1 := by
      cases (decide ((r.root.zeroExtend 47 <<< 2 ||| 1#47) ≤ (r.rem ++ r.rad.extractLsb' 44 2))) <;> decide
    dsimp only
    rw [hb]; omega

theorem rootBusyIter_inv (x : BitVec 45) (k m : Nat) (hkm : k + m ≤ 23) (r : RootRegs)
    (hinv : RootInv x k r) :
    RootInv x (k + m) (rootBusyIter m r) := by
  induction m generalizing k r with
  | zero => exact hinv
  | succ m ih =>
    have h1 := rootInv_step x k (by omega) r hinv
    have h2 := ih (k + 1) (by omega) (rootBusyStep r) h1
    have hkm' : k + 1 + m = k + (m + 1) := by omega
    rw [hkm'] at h2
    exact h2

/-! ## 5. Equivalence With `Spec.tpIsqrt` -/

private theorem nat_lt_pow_log2_succ (n : Nat) (hn : n ≠ 0) : n < 2 ^ (Nat.log2 n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n < 2
    · have : n = 1 := by omega
      subst this; decide
    · have hge : 2 ≤ n := by omega
      rw [Nat.log2_def]
      simp only [hge, ↓reduceIte]
      have hdiv_ne : n / 2 ≠ 0 := by omega
      have hsub := ih (n / 2) (by omega) hdiv_ne
      rw [Nat.pow_succ]
      omega

theorem tpRootIter_spec (n bit acc : Nat)
    (hlo : acc * acc ≤ n) (hhi : n < (acc + (1 <<< bit)) * (acc + (1 <<< bit))) :
    let r := tpRootIter n bit acc
    r * r ≤ n ∧ n < (r + 1) * (r + 1) := by
  induction bit generalizing acc with
  | zero =>
    simpa [tpRootIter] using And.intro hlo hhi
  | succ bit ih =>
    unfold tpRootIter
    have h2 : 1 <<< (bit + 1) = (1 <<< bit) + (1 <<< bit) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    by_cases h : (acc + (1 <<< bit)) * (acc + (1 <<< bit)) ≤ n
    · simp only [h, ↓reduceIte]
      apply ih (acc + (1 <<< bit)) h
      simpa [h2, Nat.add_assoc] using hhi
    · simp only [h, ↓reduceIte]
      exact ih acc hlo (Nat.lt_of_not_ge h)

theorem tpIsqrt_bounds (n : Nat) :
    let r := (tpIsqrt (Int.ofNat n)).toNat
    r * r ≤ n ∧ n < (r + 1) * (r + 1) := by
  have hnotneg : ¬ ((n : Int) < 0) := by omega
  have hdef : (tpIsqrt (Int.ofNat n)).toNat = tpRootIter n (natBitLength n) 0 := by
    unfold tpIsqrt
    change (Int.ofNat (tpRootIter (if (n : Int) < 0 then 0 else n) (natBitLength (if (n : Int) < 0 then 0 else n)) 0)).toNat = _
    simp [hnotneg]
  rw [hdef]
  apply tpRootIter_spec n (natBitLength n) 0 (by omega)
  simp only [Nat.zero_add, Nat.shiftLeft_eq, Nat.one_mul]
  unfold natBitLength
  by_cases hn : n = 0
  · subst hn; decide
  · simp only [beq_iff_eq, hn, ↓reduceIte]
    have hlt : n < 2 ^ (Nat.log2 n + 1) := nat_lt_pow_log2_succ n hn
    have hpos : 1 ≤ 2 ^ (Nat.log2 n + 1) := Nat.one_le_two_pow
    have hmul : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem isqrt_unique {n r1 r2 : Nat}
    (h1 : r1 * r1 ≤ n ∧ n < (r1 + 1) * (r1 + 1))
    (h2 : r2 * r2 ≤ n ∧ n < (r2 + 1) * (r2 + 1)) : r1 = r2 := by
  by_cases hlt : r1 < r2
  · have : (r1 + 1) * (r1 + 1) ≤ r2 * r2 := Nat.mul_le_mul (by omega) (by omega)
    omega
  · by_cases hgt : r2 < r1
    · have : (r2 + 1) * (r2 + 1) ≤ r1 * r1 := Nat.mul_le_mul (by omega) (by omega)
      omega
    · omega

/-- After 23 busy cycles from initial load of `x : BitVec 45`, `root` finishes with
    `busy = false, valid = true`, and `Int.ofNat res.toNat = Spec.tpIsqrt (Int.ofNat x.toNat)`. -/
theorem root_23_cycles_exact (x : BitVec 45) :
    let r0 : RootRegs := { busy := true, valid := false, iter := 0#5, rad := 0#1 ++ x, rem := 0#45, root := 0#23, res := 0#23 }
    let r23 := rootBusyIter 23 r0
    r23.busy = false ∧ r23.valid = true ∧
    Int.ofNat r23.res.toNat = tpIsqrt (Int.ofNat x.toNat) := by
  intro r0 r23
  have hinv := rootBusyIter_inv x 0 23 (by omega) r0 (rootInv_zero x)
  rcases hinv with ⟨_, _, h23, _, hsq, hrem, _⟩
  rcases h23 rfl with ⟨hbusy, hvalid, hres⟩
  simp only [Nat.sub_self, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at hsq
  have hbounds : r23.root.toNat * r23.root.toNat ≤ x.toNat ∧
      x.toNat < (r23.root.toNat + 1) * (r23.root.toNat + 1) := by
    have hmul : (r23.root.toNat + 1) * (r23.root.toNat + 1) =
        r23.root.toNat * r23.root.toNat + 2 * r23.root.toNat + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    dsimp only [r23] at hmul ⊢
    omega
  have heq : r23.root.toNat = (tpIsqrt (Int.ofNat x.toNat)).toNat :=
    isqrt_unique hbounds (tpIsqrt_bounds x.toNat)
  have hnonneg : 0 ≤ tpIsqrt (Int.ofNat x.toNat) := by
    unfold tpIsqrt; simp
  refine ⟨hbusy, hvalid, ?_⟩
  rw [hres, heq]
  exact Int.toNat_of_nonneg hnonneg

/-- Exact observer CE/VCC wires for `root/radicand_shift_q/CE` (`7879` and `7906`) when `rstN = true`! -/
theorem root_observer_wires (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rx permit : Bool) (c : CoreStatus) (r : RootRegs)
    (hstatus : CoreStatusHw st c) (hroot : RootHwState st r)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x =
      Bit4.ofBool permit) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let reqFire := permit && c.busy && !c.fault && (c.age == 2#7) && isRootPc c.pc && !r.busy && !r.valid
    preW.getD 7906 .x = .one ∧
    preW.getD 7879 .x = Bit4.ofBool (!permit || reqFire || r.busy) := by
  intro preW reqFire
  rcases hstatus with ⟨hcbusy, hcfault, hcpc, hcage⟩
  rcases hroot with ⟨hrbusy, hrvalid, hriter, hrrad, hrrem, hrroot, hrres⟩
  have hw_1 := (service_seed_wires st hsh true rx).2.1
  have hw_278 : preW.getD 278 .x = Bit4.ofBool false := wire278_eq st hsh true rx
  have harg : wireBitsDual preW arg0Lo45Wires 0#45 false := wireBitsDual_false _ _ _
  have hCells := checkConeCells_sound serviceNetlist rootConeIndices rootConeCells
    serviceNetlist_ssa rootConeValid st (seedAll serviceNetlist st (svcInputs true rx))
    (seedAll_size _ _ _)
  unpack_dff_bits
  bind_dff_wires coreStatusDffs_valid st hsh true rx
  bind_dff_wires rootDffs_valid st hsh true rx
  unpack_wire_bits
  unroll_cone_3state hCells
  change preW.getD 7906 .x = Bit4.ofBool true ∧ preW.getD 7879 .x = Bit4.ofBool (!permit || reqFire || r.busy)
  reduce_bit_goals
  clear_netlist_hyps
  rcases c with ⟨cbusy, cfault, cpc, cage⟩
  rcases r with ⟨rbusy, rvalid, riter, rrad, rrem, rroot, rres⟩
  dsimp only [reqFire]
  bv_decide

end Stories260k.Proof.RootUnit
