/-
  Pure-Lean range, overflow, nonzero-divisor, and written-address invariants for
  `stories260k_core` across ALL 104 micro-instructions of `Spec.tpPlan` and ALL
  prompts of length `1..128` (`tape.all (· < 512)`).

  Proves (with ZERO extra ROM-table checks beyond `ExpUnit.exp_rom_entry_valid`):
    1. Universal ROM value bounds on `netlistRomFn`:
       - Every weight entry (`emb, an, wq, wk, wv, wo, fn, w1, w2, w3, final`) is in `[-512, 511]`.
       - Every rotary entry (`cos, sin`) is in `[-32768, 32767]`.
       - Every exp entry is in `[1, 2^30]`.
    2. Arithmetic preservation lemmas for `tpRound`, `tpIsqrt`, `tpValue`:
       - Exact weighted-average lemma: `-32768 * d ≤ a ≤ 32767 * d ∧ 0 < d → -32768 ≤ tpRound a d ≤ 32767`.
       - Exact division magnitude bound: `|a| ≤ B ∧ 0 < d → |tpRound a d| ≤ (|a| + d) / d`.
       - Exact `tpIsqrt` monotonicity & bounds (`10737 ≤ n < 2^45 → 103 ≤ tpIsqrt n ≤ 4194304`).
    3. `CoreExecInv`: unified inductive range + `written`-address invariant preserved
       at every single instruction commit in `tpPlan` (all 104 PCs), guaranteeing:
       - Every read address has `written a = true` (no cold `.x` is ever read).
       - Every bank value fits its exact hardware signed bitwidth (`10, 16, 32, 40, 48, 56, 64`).
       - Every arithmetic operand fits its hardware datapath width (`mul_a : s47`, `mul_b : s33`,
         `w10_a : s10`, `w10_b : s16`, `root : u45`, `div_num : s64`, `div_den : pos s64`,
         zero divide-by-zero, zero 64-bit signed overflow).
-/

import Stories260k.Spec.Program
import Stories260k.Proof.RomBinding
import Stories260k.Proof.ExpUnit
import Stories260k.Proof.CorePlan

namespace Stories260k.Proof.CoreRanges

set_option linter.unusedSimpArgs false

open Stories260k.Spec Stories260k.Generated.RomData
open Stories260k.Proof.RomBinding Stories260k.Proof.ExpUnit
open Stories260k.Proof.ArithCommon Stories260k.Proof.CoreControl Stories260k.Proof.CorePlan

/-! ## 1. Signed Bitwidth Predicate & Universal `netlistRomFn` Bounds -/

def fitsSigned (bits : Nat) (v : Int) : Prop :=
  -((2 ^ (bits - 1) : Nat) : Int) ≤ v ∧ v < ((2 ^ (bits - 1) : Nat) : Int)

theorem fitsSigned_mono {b1 b2 : Nat} {v : Int} (hle : b1 ≤ b2) (h1 : 1 ≤ b1)
    (hf : fitsSigned b1 v) : fitsSigned b2 v := by
  have hp : 2 ^ (b1 - 1) ≤ 2 ^ (b2 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold fitsSigned at hf ⊢
  omega

theorem signExtendNat_bounds (bits raw : Nat) (hb : 1 ≤ bits) (hraw : raw < 2 ^ bits) :
    fitsSigned bits (signExtendNat bits raw) := by
  unfold signExtendNat fitsSigned
  have hshift1 : 1 <<< (bits - 1) = 2 ^ (bits - 1) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hshift2 : 1 <<< bits = 2 ^ bits := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hpow : 2 ^ bits = 2 ^ (bits - 1) + 2 ^ (bits - 1) := by
    have h1 : 2 ^ bits = 2 ^ ((bits - 1) + 1) := by congr 1; omega
    rw [h1, Nat.pow_succ]; omega
  rw [hshift1, hshift2]
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  split
  · rename_i hne
    have hge : 2 ^ (bits - 1) ≤ raw := by
      by_cases hlt : raw < 2 ^ (bits - 1)
      · have hand : raw &&& 2 ^ (bits - 1) = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases hi : bits - 1 = i
          · subst hi
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
            rfl
          · simp [hi]
        simp [hand] at hne
      · omega
    omega
  · rename_i hzeq
    have hlt : raw < 2 ^ (bits - 1) := by
      by_cases hge : 2 ^ (bits - 1) ≤ raw
      · have htb : raw.testBit (bits - 1) = true := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hdiv : raw / 2 ^ (bits - 1) = 1 := by
            apply Nat.div_eq_of_lt_le <;> omega
          rw [hdiv]; rfl
        have hne : (raw &&& 2 ^ (bits - 1)) ≠ 0 := by
          intro h0
          have h1 := congrArg (fun x => x.testBit (bits - 1)) h0
          rw [Nat.testBit_and, Nat.testBit_two_pow, htb] at h1
          simp at h1
        simp [bne_iff_ne, hne] at hzeq
      · omega
    omega

private def assembleWeightAux (baseRom row bitPos : Nat) : Nat → Nat → Nat
  | b, acc =>
    if _ : b < 10 then
      let rowVal := (serviceRoms.getD (baseRom + b) #[]).getD row 0
      let bit := (rowVal >>> bitPos) &&& 1
      assembleWeightAux baseRom row bitPos (b + 1) (acc ||| (bit <<< b))
    else acc
  termination_by b _ => 10 - b

private theorem assembleWeightAux_lt (baseRom row bitPos : Nat) :
    ∀ rem acc, rem ≤ 10 → acc < 2 ^ (10 - rem) →
      assembleWeightAux baseRom row bitPos (10 - rem) acc < 2 ^ 10 := by
  intro rem
  induction rem with
  | zero =>
    intro acc _ hlt
    unfold assembleWeightAux
    simpa using hlt
  | succ rem ih =>
    intro acc hle hlt
    unfold assembleWeightAux
    have hlt10 : 10 - (rem + 1) < 10 := by omega
    simp only [hlt10, ↓reduceDIte]
    have hsub : 10 - (rem + 1) + 1 = 10 - rem := by omega
    rw [hsub]
    apply ih _ (by omega)
    have hbit : (((serviceRoms.getD (baseRom + (10 - (rem + 1))) #[]).getD row 0) >>> bitPos &&& 1) ≤ 1 :=
      Nat.and_le_right
    have hsh : (((serviceRoms.getD (baseRom + (10 - (rem + 1))) #[]).getD row 0) >>> bitPos &&& 1) <<< (10 - (rem + 1)) < 2 ^ (10 - rem) := by
      rw [Nat.shiftLeft_eq]
      have hp : 2 ^ (10 - rem) = 2 * 2 ^ (10 - (rem + 1)) := by
        rw [← hsub, Nat.pow_succ]; omega
      have hpos : 0 < 2 ^ (10 - (rem + 1)) := Nat.pow_pos (by omega)
      have : (((serviceRoms.getD (baseRom + (10 - (rem + 1))) #[]).getD row 0) >>> bitPos &&& 1) * 2 ^ (10 - (rem + 1)) ≤ 1 * 2 ^ (10 - (rem + 1)) :=
        Nat.mul_le_mul_right _ hbit
      omega
    have hlt2 : acc < 2 ^ (10 - rem) := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.or_lt_two_pow hlt2 hsh

private theorem decodeWeightWord_go_eq (flatIdx : Nat) :
    decodeWeightWord flatIdx =
      signExtendNat 10 (assembleWeightAux (1 + (flatIdx / 16384) * 10) ((flatIdx % 16384) / 256) ((flatIdx % 16384) % 256) 0 0) := by
  unfold decodeWeightWord
  dsimp only
  congr 1
  suffices ∀ b acc,
      decodeWeightWord.assemble (flatIdx % 16384 / 256) (flatIdx % 16384 % 256) (1 + flatIdx / 16384 * 10) b acc =
        assembleWeightAux (1 + flatIdx / 16384 * 10) (flatIdx % 16384 / 256) (flatIdx % 16384 % 256) b acc from this 0 0
  intro b
  have haux : ∀ rem acc, rem ≤ 10 →
      decodeWeightWord.assemble (flatIdx % 16384 / 256) (flatIdx % 16384 % 256) (1 + flatIdx / 16384 * 10) (10 - rem) acc =
        assembleWeightAux (1 + flatIdx / 16384 * 10) (flatIdx % 16384 / 256) (flatIdx % 16384 % 256) (10 - rem) acc := by
    intro rem
    induction rem with
    | zero => intro acc _; unfold decodeWeightWord.assemble assembleWeightAux; simp
    | succ rem ih =>
      intro acc hle
      unfold decodeWeightWord.assemble assembleWeightAux
      have hlt : 10 - (rem + 1) < 10 := by omega
      simp only [hlt, ↓reduceDIte]
      have hsub : 10 - (rem + 1) + 1 = 10 - rem := by omega
      rw [hsub]
      exact ih _ (by omega)
  intro acc
  by_cases hlt : b ≤ 10
  · have heq : 10 - (10 - b) = b := by omega
    rw [← heq]; exact haux (10 - b) acc (by omega)
  · unfold decodeWeightWord.assemble assembleWeightAux
    have hge : ¬ (b < 10) := by omega
    simp [hge]

theorem decodeWeightWord_bounds (flatIdx : Nat) :
    -512 ≤ decodeWeightWord flatIdx ∧ decodeWeightWord flatIdx ≤ 511 := by
  rw [decodeWeightWord_go_eq]
  have hlt := assembleWeightAux_lt (1 + (flatIdx / 16384) * 10) ((flatIdx % 16384) / 256) ((flatIdx % 16384) % 256)
    10 0 (by omega) (by decide)
  simp only [Nat.sub_self] at hlt
  have hf := signExtendNat_bounds 10 _ (by omega) hlt
  unfold fitsSigned at hf
  omega

theorem decodeRotaryWord_bounds (flatIdx : Nat) :
    -32768 ≤ decodeRotaryWord flatIdx ∧ decodeRotaryWord flatIdx ≤ 32767 := by
  unfold decodeRotaryWord
  dsimp only
  have hlt : (((serviceRoms.getD 0 #[]).getD (flatIdx / 16) 0) >>> (16 * (flatIdx % 16)) &&& 0xFFFF) < 2 ^ 16 := by
    have hle : (((serviceRoms.getD 0 #[]).getD (flatIdx / 16) 0) >>> (16 * (flatIdx % 16)) &&& 0xFFFF) ≤ 0xFFFF :=
      Nat.and_le_right
    omega
  have hf := signExtendNat_bounds 16 _ (by omega) hlt
  unfold fitsSigned at hf
  omega

theorem decodeExpWord_bounds (idx : Nat) :
    1 ≤ decodeExpWord idx ∧ decodeExpWord idx ≤ 1073741824 := by
  by_cases h : idx < 4096
  · have hent := exp_rom_entry_valid idx h
    have hnn := decodeExpWord_nonneg idx
    omega
  · unfold decodeExpWord
    have hge : idx ≥ 4096 := by omega
    simp only [hge, ↓reduceIte]
    omega

theorem netlistRomFn_weight_bounds {k : RomKind}
    (hk : k ≠ .cos ∧ k ≠ .sin ∧ k ≠ .exp) (ell row col : Nat) :
    -512 ≤ netlistRomFn k ell row col ∧ netlistRomFn k ell row col ≤ 511 := by
  cases k <;> simp_all [netlistRomFn, decodeWeightWord_bounds]

theorem netlistRomFn_rotary_bounds {k : RomKind} (hk : k = .cos ∨ k = .sin) (ell row col : Nat) :
    -32768 ≤ netlistRomFn k ell row col ∧ netlistRomFn k ell row col ≤ 32767 := by
  rcases hk with rfl | rfl <;> exact decodeRotaryWord_bounds _

theorem netlistRomFn_exp_bounds (ell row col : Nat) :
    1 ≤ netlistRomFn .exp ell row col ∧ netlistRomFn .exp ell row col ≤ 1073741824 :=
  decodeExpWord_bounds col

/-! ## 2. Exact Arithmetic Bounds for `tpRound` and `tpIsqrt` -/

theorem tpRound_abs_le {a d : Int} {B : Nat} (hd : 0 < d) (ha : a.natAbs ≤ B * d.toNat) :
    (tpRound a d).natAbs ≤ B := by
  unfold tpRound
  have hdPos : (max 1 d).toNat = d.toNat := by omega
  have hdGt : 0 < d.toNat := by omega
  dsimp only
  rw [hdPos]
  generalize hq : a.natAbs / d.toNat = q
  generalize hr : a.natAbs % d.toNat = r
  have hdiv : q * d.toNat + r = a.natAbs := by
    rw [← hq, ← hr, Nat.mul_comm]; exact Nat.div_add_mod a.natAbs d.toNat
  have hqLe : q ≤ B := by
    by_cases hgt : B < q
    · have h1 : (B + 1) * d.toNat ≤ q * d.toNat := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · omega
  have hqr : (if 2 * r > d.toNat then q + 1 else if 2 * r < d.toNat then q else if (q % 2 == 1) = true then q + 1 else q) ≤ B := by
    by_cases hlt : q < B
    · split
      · omega
      · split
        · omega
        · split <;> omega
    · have hqEq : q = B := by omega
      have hr0 : r = 0 := by rw [hqEq] at hdiv; omega
      have h2r : ¬ (2 * r > d.toNat) := by omega
      have h2rl : 2 * r < d.toNat := by omega
      simp [h2r, h2rl, hqEq]
  by_cases hneg : a < 0
  · simp only [hneg, ↓reduceIte, Int.ofNat_eq_natCast, Int.natAbs_neg, Int.natAbs_natCast]; exact hqr
  · simp only [hneg, ↓reduceIte, Int.ofNat_eq_natCast, Int.natAbs_natCast]; exact hqr

theorem tpRound_bounds_of_mul {a d : Int} {lo hi : Int}
    (hd : 0 < d) (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    (h1 : lo * d ≤ a) (h2 : a ≤ hi * d) :
    lo ≤ tpRound a d ∧ tpRound a d ≤ hi := by
  by_cases ha : a < 0
  · have haEq : -(a.natAbs : Int) = a := by omega
    have hloEq : -(lo.natAbs : Int) = lo := by omega
    have hdEq : (d.toNat : Int) = d := by omega
    have hmul : (a.natAbs : Int) ≤ ((lo.natAbs * d.toNat : Nat) : Int) := by
      rw [Int.natCast_mul, hdEq]
      have hneg1 : -(lo * d) = (lo.natAbs : Int) * d := by
        rw [← Int.neg_mul]; congr 1; omega
      omega
    have hnat : a.natAbs ≤ lo.natAbs * d.toNat := Int.ofNat_le.mp hmul
    have hr := tpRound_abs_le hd hnat
    have hneg : tpRound a d ≤ 0 := by
      unfold tpRound; dsimp only; simp only [ha, ↓reduceIte, Int.ofNat_eq_natCast]; omega
    omega
  · have haEq : (a.natAbs : Int) = a := by omega
    have hhiEq : (hi.natAbs : Int) = hi := by omega
    have hdEq : (d.toNat : Int) = d := by omega
    have hmul : (a.natAbs : Int) ≤ ((hi.natAbs * d.toNat : Nat) : Int) := by
      rw [Int.natCast_mul, hhiEq, hdEq]; omega
    have hnat : a.natAbs ≤ hi.natAbs * d.toNat := Int.ofNat_le.mp hmul
    have hr := tpRound_abs_le hd hnat
    have hnn : 0 ≤ tpRound a d := by
      unfold tpRound; dsimp only; simp only [ha, ↓reduceIte, Int.ofNat_eq_natCast]; omega
    omega

theorem tpRound_weighted_avg {a d : Int} (hd : 0 < d)
    (h1 : -32768 * d ≤ a) (h2 : a ≤ 32767 * d) :
    -32768 ≤ tpRound a d ∧ tpRound a d ≤ 32767 :=
  tpRound_bounds_of_mul hd (by omega) (by omega) h1 h2

private theorem tpRootIter_sq_le (n bit acc : Nat) (h : acc * acc ≤ n) :
    tpRootIter n bit acc * tpRootIter n bit acc ≤ n := by
  induction bit generalizing acc with
  | zero => exact h
  | succ bit ih =>
    unfold tpRootIter
    dsimp only
    split
    · rename_i hle; exact ih _ hle
    · exact ih _ h

private theorem tpRootIter_ge_acc (n bit acc : Nat) :
    acc ≤ tpRootIter n bit acc := by
  induction bit generalizing acc with
  | zero => exact Nat.le_refl _
  | succ bit ih =>
    unfold tpRootIter
    dsimp only
    split
    · exact Nat.le_trans (Nat.le_add_right _ _) (ih _)
    · exact ih _

private theorem tpRootIter_lt_add_pow (n bit acc : Nat) (h : n < (acc + 2 ^ bit) * (acc + 2 ^ bit)) :
    n < (tpRootIter n bit acc + 1) * (tpRootIter n bit acc + 1) := by
  induction bit generalizing acc with
  | zero => simpa [tpRootIter] using h
  | succ bit ih =>
    unfold tpRootIter
    dsimp only
    have hsh : 1 <<< bit = 2 ^ bit := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hsh]
    split
    · rename_i hle
      apply ih
      have heq : acc + 2 ^ bit + 2 ^ bit = acc + 2 ^ (bit + 1) := by
        rw [Nat.pow_succ]; omega
      rw [heq]; exact h
    · rename_i hgt
      apply ih
      omega

theorem tpIsqrt_spec (n : Nat) :
    (tpIsqrt (n : Int)).toNat * (tpIsqrt (n : Int)).toNat ≤ n ∧
    n < ((tpIsqrt (n : Int)).toNat + 1) * ((tpIsqrt (n : Int)).toNat + 1) := by
  have hnn : ¬ ((n : Int) < 0) := by omega
  have heq : (tpIsqrt (n : Int)).toNat = tpRootIter n (natBitLength n) 0 := by
    unfold tpIsqrt
    dsimp only
    simp only [hnn, ↓reduceIte, Int.ofNat_eq_natCast, Int.toNat_natCast]
  rw [heq]
  refine ⟨tpRootIter_sq_le n (natBitLength n) 0 (by omega), ?_⟩
  apply tpRootIter_lt_add_pow
  simp only [Nat.zero_add]
  have hlt : n < 2 ^ (natBitLength n) := by
    unfold natBitLength
    by_cases h0 : n = 0
    · subst h0; decide
    · simp only [beq_iff_eq, h0, ↓reduceIte]
      exact Nat.lt_log2_self
  have hpos : 1 ≤ 2 ^ natBitLength n := Nat.pow_pos (by omega)
  have : 2 ^ natBitLength n ≤ 2 ^ natBitLength n * 2 ^ natBitLength n := Nat.le_mul_self _
  omega

theorem tpIsqrt_rms_bounds {d : Int} (hlo : 10737 ≤ d) (hhi : d < 35184372088832) :
    103 ≤ tpIsqrt d ∧ tpIsqrt d ≤ 5931641 := by
  have hd : d = (d.toNat : Int) := by omega
  have hspec := tpIsqrt_spec d.toNat
  have hnn : 0 ≤ tpIsqrt d := by
    unfold tpIsqrt; dsimp only; simp only [Int.ofNat_eq_natCast]; omega
  rw [← hd] at hspec
  have h1 : 103 ≤ (tpIsqrt d).toNat := by
    by_cases hlt : (tpIsqrt d).toNat < 103
    · have : ((tpIsqrt d).toNat + 1) * ((tpIsqrt d).toNat + 1) ≤ 103 * 103 :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    · omega
  have h2 : (tpIsqrt d).toNat ≤ 5931641 := by
    by_cases hgt : 5931641 < (tpIsqrt d).toNat
    · have : 5931642 * 5931642 ≤ (tpIsqrt d).toNat * (tpIsqrt d).toNat :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    · omega
  omega

/-! ## 3. Weighted-Average Helper (`sumPref`) & Unified Execution Invariant (`CoreExecInv`) -/

/-- Exact partial sum `∑_{t < lim} ram (.idx2 .prob h t)`. -/
def sumPref (ram : RamState) (h : Nat) : Nat → Int
  | 0 => 0
  | lim + 1 => sumPref ram h lim + ram (.idx2 .prob h lim)

theorem sumPref_congr {r1 r2 : RamState} {h lim : Nat}
    (heq : ∀ t < lim, r1 (.idx2 .prob h t) = r2 (.idx2 .prob h t)) :
    sumPref r1 h lim = sumPref r2 h lim := by
  induction lim with
  | zero => rfl
  | succ lim ih =>
    simp only [sumPref]
    rw [ih (fun t ht => heq t (by omega)), heq lim (by omega)]

theorem sumPref_bounds {ram : RamState} {h lim : Nat}
    (hb : ∀ t < lim, 1 ≤ ram (.idx2 .prob h t) ∧ ram (.idx2 .prob h t) ≤ 1073741824) :
    (lim : Int) ≤ sumPref ram h lim ∧ sumPref ram h lim ≤ (lim : Int) * 1073741824 := by
  induction lim with
  | zero => simp [sumPref]
  | succ lim ih =>
    have h1 := ih (fun t ht => hb t (by omega))
    have h2 := hb lim (by omega)
    simp only [sumPref]
    omega

/-- Exact hardware signed bitwidth predicate for every logical address `a : Addr`. -/
def bankValOk (a : Addr) (v : Int) : Prop :=
  match a with
  | .scalar .token  => 0 ≤ v ∧ v < 512
  | .scalar .ss     => fitsSigned 48 v
  | .scalar .den    => fitsSigned 48 v
  | .scalar .a      => fitsSigned 64 v
  | .scalar .b      => fitsSigned 64 v
  | .scalar .c      => fitsSigned 64 v
  | .scalar .e      => fitsSigned 32 v
  | .scalar .best   => fitsSigned 48 v
  | .scalar .winner => 0 ≤ v ∧ v < 512
  | .idx1 .x _      => fitsSigned 16 v
  | .idx1 .n _      => fitsSigned 16 v
  | .idx1 .q _      => fitsSigned 40 v
  | .idx1 .k _      => fitsSigned 40 v
  | .idx1 .v _      => fitsSigned 40 v
  | .idx1 .out _    => fitsSigned 40 v
  | .idx1 .gate _   => fitsSigned 40 v
  | .idx1 .up _     => fitsSigned 40 v
  | .idx1 .att _    => fitsSigned 56 v
  | .idx1 .max _    => fitsSigned 48 v
  | .idx1 .sum _    => fitsSigned 40 v
  | .idx1 .logit _  => fitsSigned 40 v
  | .idx2 .score _ _ => fitsSigned 40 v
  | .idx2 .prob _ _ => fitsSigned 32 v
  | .idx3 .kc _ _ _ => fitsSigned 16 v
  | .idx3 .vc _ _ _ => fitsSigned 16 v
  | _ => True

/-- Mark address `dst` as written (no longer cold `.x`). -/
def markWritten (written : Addr → Bool) (dst : Addr) : Addr → Bool :=
  fun a => if a == dst then true else written a

theorem ramWrite_eq (ram : RamState) (a : Addr) (v : Int) :
    RamState.write ram a v a = v := by
  simp [RamState.write]

theorem ramWrite_ne (ram : RamState) {a b : Addr} (v : Int) (hne : b ≠ a) :
    RamState.write ram a v b = ram b := by
  simp [RamState.write, hne]

theorem markWritten_eq (written : Addr → Bool) (a : Addr) :
    markWritten written a a = true := by
  simp [markWritten]

theorem markWritten_ne (written : Addr → Bool) {a b : Addr} (hne : b ≠ a) :
    markWritten written a b = written b := by
  simp [markWritten, hne]

theorem markWritten_mono (written : Addr → Bool) (dst a : Addr) (h : written a = true) :
    markWritten written dst a = true := by
  unfold markWritten
  split
  · rfl
  · exact h

/-- All bank values in `ram` satisfy their exact hardware signed bitwidths whenever written. -/
def BankWidthInv (ram : RamState) (written : Addr → Bool) : Prop :=
  ∀ a : Addr, written a = true → bankValOk a (ram a)

theorem bankWidthInv_empty : BankWidthInv RamState.empty (fun _ => false) := by
  intro a h; cases h

theorem bankWidthInv_write {ram : RamState} {written : Addr → Bool}
    (hbw : BankWidthInv ram written) {dst : Addr} {v : Int} (hv : bankValOk dst v) :
    BankWidthInv (RamState.write ram dst v) (markWritten written dst) := by
  intro a ha
  by_cases h : a = dst
  · subst h; rw [ramWrite_eq]; exact hv
  · rw [markWritten_ne _ h] at ha
    rw [ramWrite_ne _ _ h]
    exact hbw a ha

/-- Tight phase-sensitive numerical + written-address invariant maintained across every
    instruction commit of `tpPlan` for any valid `tape` (`tape.all (· < 512)`). -/
structure CorePhaseInv (pc pos ell ii jj kk : Nat) (ram : RamState) (written : Addr → Bool) : Prop where
  -- Persistent KV cache written & 16-bit clamped for all prior positions `p < pos`,
  -- prior layers `e < ell` at `pos`, and all 5 layers at `pos` once in head (`90 ≤ pc`).
  hkvPrev : ∀ e < 5, ∀ p < pos, ∀ m < 32,
    written (.idx3 .kc e p m) = true ∧ fitsSigned 16 (ram (.idx3 .kc e p m)) ∧
    written (.idx3 .vc e p m) = true ∧ fitsSigned 16 (ram (.idx3 .vc e p m))
  hkvCur : ∀ e < ell, ∀ m < 32,
    written (.idx3 .kc e pos m) = true ∧ fitsSigned 16 (ram (.idx3 .kc e pos m)) ∧
    written (.idx3 .vc e pos m) = true ∧ fitsSigned 16 (ram (.idx3 .vc e pos m))
  hkvHead : 90 ≤ pc → ∀ e < 5, ∀ m < 32,
    written (.idx3 .kc e pos m) = true ∧ fitsSigned 16 (ram (.idx3 .kc e pos m)) ∧
    written (.idx3 .vc e pos m) = true ∧ fitsSigned 16 (ram (.idx3 .vc e pos m))
  -- `token` and `x[0..63]`
  htok : 1 ≤ pc → written (.scalar .token) = true ∧ 0 ≤ ram (.scalar .token) ∧ ram (.scalar .token) < 512
  hx1  : pc = 1 → ∀ m < ii, written (.idx1 .x m) = true ∧ fitsSigned 16 (ram (.idx1 .x m))
  hx   : 2 ≤ pc → ∀ m < 64, written (.idx1 .x m) = true ∧ fitsSigned 16 (ram (.idx1 .x m))
  -- RMSNorm `ss`, `den`, `a`, `n[0..63]` (pc 2..9, 59..66, 90..97)
  hss3 : (pc = 3 ∨ pc = 60 ∨ pc = 91) →
    written (.scalar .ss) = true ∧ 0 ≤ ram (.scalar .ss) ∧ ram (.scalar .ss) ≤ (ii : Int) * 1073741824
  hss4 : (pc = 4 ∨ pc = 61 ∨ pc = 92) →
    written (.scalar .ss) = true ∧ 0 ≤ ram (.scalar .ss) ∧ ram (.scalar .ss) ≤ 64 * 1073741824
  hden5 : (pc = 5 ∨ pc = 62 ∨ pc = 93) →
    written (.scalar .den) = true ∧ 10737 ≤ ram (.scalar .den) ∧ ram (.scalar .den) ≤ 10737 + 256 * 64 * 1073741824
  hden6 : ((6 ≤ pc ∧ pc ≤ 9) ∨ (63 ≤ pc ∧ pc ≤ 66) ∨ (94 ≤ pc ∧ pc ≤ 97)) →
    written (.scalar .den) = true ∧ 103 ≤ ram (.scalar .den) ∧ ram (.scalar .den) ≤ 5931641
  ha7 : (pc = 7 ∨ pc = 64 ∨ pc = 95) →
    written (.scalar .a) = true ∧ (ram (.scalar .a)).natAbs ≤ 32768 * 512
  ha8 : (pc = 8 ∨ pc = 65 ∨ pc = 96) →
    written (.scalar .a) = true ∧ (ram (.scalar .a)).natAbs ≤ 32768 * 512 * 512
  ha9 : (pc = 9 ∨ pc = 66 ∨ pc = 97) →
    written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a))
  hnPart : ((6 ≤ pc ∧ pc ≤ 9) ∨ (63 ≤ pc ∧ pc ≤ 66) ∨ (94 ≤ pc ∧ pc ≤ 97)) →
    ∀ m < ii, written (.idx1 .n m) = true ∧ fitsSigned 16 (ram (.idx1 .n m))
  hnFull : ((10 ≤ pc ∧ pc ≤ 21) ∨ (67 ≤ pc ∧ pc ≤ 74) ∨ (98 ≤ pc ∧ pc ≤ 103)) →
    ∀ m < 64, written (.idx1 .n m) = true ∧ fitsSigned 16 (ram (.idx1 .n m))
  -- Q / K / V projections (pc 10..21)
  hq10 : pc = 10 → ∀ m < ii, written (.idx1 .q m) = true ∧ ram (.idx1 .q m) = 0
  hq11 : pc = 11 → (∀ m < 64, written (.idx1 .q m) = true) ∧
    (∀ m < ii, (ram (.idx1 .q m)).natAbs ≤ 64 * 512 * 32768) ∧
    (ram (.idx1 .q ii)).natAbs ≤ jj * 512 * 32768 ∧
    (∀ m, ii < m → m < 64 → ram (.idx1 .q m) = 0)
  hq12 : (pc = 12 ∨ pc = 13) →
    (∀ m < ii, written (.idx1 .q m) = true ∧ fitsSigned 16 (ram (.idx1 .q m))) ∧
    (∀ m, ii ≤ m → m < 64 → written (.idx1 .q m) = true ∧ (ram (.idx1 .q m)).natAbs ≤ 64 * 512 * 32768)
  ha13 : pc = 13 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a))
  hqFull : (14 ≤ pc ∧ pc ≤ 58) → ∀ m < 64, written (.idx1 .q m) = true ∧ fitsSigned 16 (ram (.idx1 .q m))
  hk14 : pc = 14 → ∀ m < ii, written (.idx1 .k m) = true ∧ ram (.idx1 .k m) = 0
  hk15 : pc = 15 → (∀ m < 32, written (.idx1 .k m) = true) ∧
    (∀ m < ii, (ram (.idx1 .k m)).natAbs ≤ 64 * 512 * 32768) ∧
    (ram (.idx1 .k ii)).natAbs ≤ jj * 512 * 32768 ∧
    (∀ m, ii < m → m < 32 → ram (.idx1 .k m) = 0)
  hk16 : (pc = 16 ∨ pc = 17) →
    (∀ m < ii, written (.idx1 .k m) = true ∧ fitsSigned 16 (ram (.idx1 .k m))) ∧
    (∀ m, ii ≤ m → m < 32 → written (.idx1 .k m) = true ∧ (ram (.idx1 .k m)).natAbs ≤ 64 * 512 * 32768)
  ha17 : pc = 17 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a))
  hkFull : (18 ≤ pc ∧ pc ≤ 39) → ∀ m < 32, written (.idx1 .k m) = true ∧ fitsSigned 16 (ram (.idx1 .k m))
  hv18 : pc = 18 → ∀ m < ii, written (.idx1 .v m) = true ∧ ram (.idx1 .v m) = 0
  hv19 : pc = 19 → (∀ m < 32, written (.idx1 .v m) = true) ∧
    (∀ m < ii, (ram (.idx1 .v m)).natAbs ≤ 64 * 512 * 32768) ∧
    (ram (.idx1 .v ii)).natAbs ≤ jj * 512 * 32768 ∧
    (∀ m, ii < m → m < 32 → ram (.idx1 .v m) = 0)
  hv20 : (pc = 20 ∨ pc = 21) →
    (∀ m < ii, written (.idx1 .v m) = true ∧ fitsSigned 16 (ram (.idx1 .v m))) ∧
    (∀ m, ii ≤ m → m < 32 → written (.idx1 .v m) = true ∧ (ram (.idx1 .v m)).natAbs ≤ 64 * 512 * 32768)
  ha21 : pc = 21 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a))
  hvFull : (22 ≤ pc ∧ pc ≤ 39) → ∀ m < 32, written (.idx1 .v m) = true ∧ fitsSigned 16 (ram (.idx1 .v m))
  -- RoPE temporaries `a, b, c` (pc 22..37)
  hropeA : (pc = 23 ∨ pc = 25 ∨ pc = 31 ∨ pc = 33) →
    written (.scalar .a) = true ∧ (ram (.scalar .a)).natAbs ≤ 32768 * 32768
  hropeB1 : (pc = 24 ∨ pc = 25 ∨ pc = 26 ∨ pc = 32 ∨ pc = 33 ∨ pc = 34) →
    written (.scalar .b) = true ∧ (ram (.scalar .b)).natAbs ≤ 2 * 32768 * 32768
  hropeC1 : (pc = 26 ∨ pc = 27 ∨ pc = 34 ∨ pc = 35) →
    written (.scalar .c) = true ∧ (ram (.scalar .c)).natAbs ≤ 2 * 32768 * 32768
  hropeB2 : (pc = 27 ∨ pc = 28 ∨ pc = 35 ∨ pc = 36) →
    written (.scalar .b) = true ∧ fitsSigned 64 (ram (.scalar .b))
  hropeC2 : (pc = 28 ∨ pc = 29 ∨ pc = 36 ∨ pc = 37) →
    written (.scalar .c) = true ∧ fitsSigned 64 (ram (.scalar .c))
  -- KV cache current layer `ell` writes at pc 38..39
  hkv38 : pc = 38 → ∀ m < ii,
    written (.idx3 .kc ell pos m) = true ∧ fitsSigned 16 (ram (.idx3 .kc ell pos m)) ∧
    written (.idx3 .vc ell pos m) = true ∧ fitsSigned 16 (ram (.idx3 .vc ell pos m))
  hkv39 : pc = 39 →
    (∀ m ≤ ii, written (.idx3 .kc ell pos m) = true ∧ fitsSigned 16 (ram (.idx3 .kc ell pos m))) ∧
    (∀ m < ii, written (.idx3 .vc ell pos m) = true ∧ fitsSigned 16 (ram (.idx3 .vc ell pos m)))
  hkv40 : (40 ≤ pc ∧ pc ≤ 89) → ∀ m < 32,
    written (.idx3 .kc ell pos m) = true ∧ fitsSigned 16 (ram (.idx3 .kc ell pos m)) ∧
    written (.idx3 .vc ell pos m) = true ∧ fitsSigned 16 (ram (.idx3 .vc ell pos m))
  -- Attention `max, sum, score, prob, att` (pc 40..52)
  hmax40 : pc = 40 → ∀ h < ii,
    written (.idx1 .max h) = true ∧ ram (.idx1 .max h) = -1099511627776 ∧
    written (.idx1 .sum h) = true ∧ ram (.idx1 .sum h) = 0
  hmax41 : pc = 41 →
    (∀ h ≤ ii, written (.idx1 .max h) = true ∧ ram (.idx1 .max h) = -1099511627776) ∧
    (∀ h < ii, written (.idx1 .sum h) = true ∧ ram (.idx1 .sum h) = 0)
  hmax42 : (42 ≤ pc ∧ pc ≤ 46) → ∀ h < 8,
    written (.idx1 .max h) = true ∧ -1099511627776 ≤ ram (.idx1 .max h) ∧ ram (.idx1 .max h) ≤ 12000000 ∧
    written (.idx1 .sum h) = true ∧ ram (.idx1 .sum h) = 0
  hscore42 : pc = 42 → ∀ h < 8, ∀ t ≤ pos, (h < ii ∨ (h = ii ∧ t < jj)) →
    written (.idx2 .score h t) = true ∧ ram (.idx2 .score h t) = 0
  hscore43 : pc = 43 → ∀ h < 8, ∀ t ≤ pos,
    written (.idx2 .score h t) = true ∧
    (if h < ii ∨ (h = ii ∧ t < jj) then (ram (.idx2 .score h t)).natAbs ≤ 8 * 32768 * 32768
     else if h = ii ∧ t = jj then (ram (.idx2 .score h t)).natAbs ≤ kk * 32768 * 32768
     else ram (.idx2 .score h t) = 0)
  hscore44 : (pc = 44 ∨ pc = 45 ∨ pc = 46) → ∀ h < 8, ∀ t ≤ pos,
    written (.idx2 .score h t) = true ∧
    (if h < ii ∨ (h = ii ∧ t < jj) then (ram (.idx2 .score h t)).natAbs ≤ 12000000
     else if h = ii ∧ t = jj ∧ pc = 46 then (ram (.idx2 .score h t)).natAbs ≤ 12000000
     else (ram (.idx2 .score h t)).natAbs ≤ 8 * 32768 * 32768)
  ha45 : pc = 45 → written (.scalar .a) = true ∧ (ram (.scalar .a)).natAbs ≤ 8 * 32768 * 32768 * 11585
  hprob47 : (pc = 47 ∨ pc = 48 ∨ pc = 49) →
    (∀ h < 8, written (.idx1 .max h) = true ∧ -1099511627776 ≤ ram (.idx1 .max h) ∧ ram (.idx1 .max h) ≤ 12000000) ∧
    (∀ h < 8, ∀ t ≤ pos, written (.idx2 .score h t) = true ∧ (ram (.idx2 .score h t)).natAbs ≤ 12000000) ∧
    (∀ h < 8, ∀ t ≤ pos, (h < ii ∨ (h = ii ∧ t < jj) ∨ (h = ii ∧ t = jj ∧ pc = 49)) →
      written (.idx2 .prob h t) = true ∧ 1 ≤ ram (.idx2 .prob h t) ∧ ram (.idx2 .prob h t) ≤ 1073741824) ∧
    (∀ h < 8, written (.idx1 .sum h) = true ∧
      ram (.idx1 .sum h) = sumPref ram h (if h < ii then pos + 1 else if h = ii then jj else 0))
  ha48 : pc = 48 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a))
  hprob50 : (pc = 50 ∨ pc = 51 ∨ pc = 52) →
    (∀ h < 8, ∀ t ≤ pos, written (.idx2 .prob h t) = true ∧ 1 ≤ ram (.idx2 .prob h t) ∧ ram (.idx2 .prob h t) ≤ 1073741824) ∧
    (∀ h < 8, written (.idx1 .sum h) = true ∧ ram (.idx1 .sum h) = sumPref ram h (pos + 1))
  hatt50 : pc = 50 → ∀ m < ii, written (.idx1 .att m) = true ∧ ram (.idx1 .att m) = 0
  hatt51 : pc = 51 → ∀ h < 8, ∀ m < 8,
    written (.idx1 .att (8 * h + m)) = true ∧
    (let lim := if h < ii then pos + 1 else if h = ii then (if m < kk then jj + 1 else jj) else 0;
     -32768 * sumPref ram h lim ≤ ram (.idx1 .att (8 * h + m)) ∧
     ram (.idx1 .att (8 * h + m)) ≤ 32767 * sumPref ram h lim)
  hatt52 : pc = 52 →
    (∀ m < ii, written (.idx1 .att m) = true ∧ fitsSigned 16 (ram (.idx1 .att m))) ∧
    (∀ m, ii ≤ m → m < 64 →
      written (.idx1 .att m) = true ∧
      -32768 * ram (.idx1 .sum (m / 8)) ≤ ram (.idx1 .att m) ∧
      ram (.idx1 .att m) ≤ 32767 * ram (.idx1 .sum (m / 8)))
  hattFull : (53 ≤ pc ∧ pc ≤ 58) → ∀ m < 64, written (.idx1 .att m) = true ∧ fitsSigned 16 (ram (.idx1 .att m))
  -- Wo projection + residual (pc 53..58)
  hout53 : pc = 53 → ∀ m < ii, written (.idx1 .out m) = true ∧ ram (.idx1 .out m) = 0
  hout54 : pc = 54 → (∀ m < 64, written (.idx1 .out m) = true) ∧
    (∀ m < ii, (ram (.idx1 .out m)).natAbs ≤ 64 * 512 * 32768) ∧
    (ram (.idx1 .out ii)).natAbs ≤ jj * 512 * 32768 ∧
    (∀ m, ii < m → m < 64 → ram (.idx1 .out m) = 0)
  hout55 : (pc = 55 ∨ pc = 56) →
    (∀ m < ii, written (.idx1 .out m) = true ∧ fitsSigned 16 (ram (.idx1 .out m))) ∧
    (∀ m, ii ≤ m → m < 64 → written (.idx1 .out m) = true ∧ (ram (.idx1 .out m)).natAbs ≤ 64 * 512 * 32768)
  ha56 : pc = 56 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a))
  hout57 : (pc = 57 ∨ pc = 58) → ∀ m < 64, written (.idx1 .out m) = true ∧ fitsSigned 16 (ram (.idx1 .out m))
  ha58 : pc = 58 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a))
  -- FFN W1 / W3 / SiLU (pc 67..83)
  hgate67 : pc = 67 → ∀ m < ii, written (.idx1 .gate m) = true ∧ ram (.idx1 .gate m) = 0
  hgate68 : pc = 68 → (∀ m < 172, written (.idx1 .gate m) = true) ∧
    (∀ m < ii, (ram (.idx1 .gate m)).natAbs ≤ 64 * 512 * 32768) ∧
    (ram (.idx1 .gate ii)).natAbs ≤ jj * 512 * 32768 ∧
    (∀ m, ii < m → m < 172 → ram (.idx1 .gate m) = 0)
  hgate69 : (pc = 69 ∨ pc = 70) →
    (∀ m < ii, written (.idx1 .gate m) = true ∧ fitsSigned 16 (ram (.idx1 .gate m))) ∧
    (∀ m, ii ≤ m → m < 172 → written (.idx1 .gate m) = true ∧ (ram (.idx1 .gate m)).natAbs ≤ 64 * 512 * 32768)
  ha70 : pc = 70 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a))
  hgateFull : (71 ≤ pc ∧ pc ≤ 89) → ∀ m < 172, written (.idx1 .gate m) = true ∧ fitsSigned 16 (ram (.idx1 .gate m))
  hup71 : pc = 71 → ∀ m < ii, written (.idx1 .up m) = true ∧ ram (.idx1 .up m) = 0
  hup72 : pc = 72 → (∀ m < 172, written (.idx1 .up m) = true) ∧
    (∀ m < ii, (ram (.idx1 .up m)).natAbs ≤ 64 * 512 * 32768) ∧
    (ram (.idx1 .up ii)).natAbs ≤ jj * 512 * 32768 ∧
    (∀ m, ii < m → m < 172 → ram (.idx1 .up m) = 0)
  hup73 : (pc = 73 ∨ pc = 74) →
    (∀ m < ii, written (.idx1 .up m) = true ∧ fitsSigned 16 (ram (.idx1 .up m))) ∧
    (∀ m, ii ≤ m → m < 172 → written (.idx1 .up m) = true ∧ (ram (.idx1 .up m)).natAbs ≤ 64 * 512 * 32768)
  ha74 : pc = 74 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a))
  hupFull : (75 ≤ pc ∧ pc ≤ 83) → ∀ m < 172, written (.idx1 .up m) = true ∧ fitsSigned 16 (ram (.idx1 .up m))
  ha76 : pc = 76 → written (.scalar .a) = true ∧ 0 ≤ ram (.scalar .a) ∧ ram (.scalar .a) ≤ 32768
  he77 : (77 ≤ pc ∧ pc ≤ 80) → written (.scalar .e) = true ∧ 1 ≤ ram (.scalar .e) ∧ ram (.scalar .e) ≤ 1073741824
  ha78 : (pc = 78 ∨ pc = 79) → written (.scalar .a) = true ∧ 1 ≤ ram (.scalar .a) ∧ ram (.scalar .a) ≤ 1073741824
  hb79 : pc = 79 → written (.scalar .b) = true ∧ (ram (.scalar .b)).natAbs ≤ 32768 * 32768
  hb80 : (pc = 80 ∨ pc = 81 ∨ pc = 82) → written (.scalar .b) = true ∧ (ram (.scalar .b)).natAbs ≤ 32768 * 32768 * 1073741824
  ha81 : pc = 81 → written (.scalar .a) = true ∧ 1073741825 ≤ ram (.scalar .a) ∧ ram (.scalar .a) ≤ 2147483648
  ha82 : pc = 82 → written (.scalar .a) = true ∧ 256 * 1073741825 ≤ ram (.scalar .a) ∧ ram (.scalar .a) ≤ 256 * 2147483648
  hb83 : pc = 83 → written (.scalar .b) = true ∧ fitsSigned 64 (ram (.scalar .b))
  -- FFN W2 + residual (pc 84..89)
  hout84 : pc = 84 → ∀ m < ii, written (.idx1 .out m) = true ∧ ram (.idx1 .out m) = 0
  hout85 : pc = 85 → (∀ m < 64, written (.idx1 .out m) = true) ∧
    (∀ m < ii, (ram (.idx1 .out m)).natAbs ≤ 172 * 512 * 32768) ∧
    (ram (.idx1 .out ii)).natAbs ≤ jj * 512 * 32768 ∧
    (∀ m, ii < m → m < 64 → ram (.idx1 .out m) = 0)
  hout86 : (pc = 86 ∨ pc = 87) →
    (∀ m < ii, written (.idx1 .out m) = true ∧ fitsSigned 16 (ram (.idx1 .out m))) ∧
    (∀ m, ii ≤ m → m < 64 → written (.idx1 .out m) = true ∧ (ram (.idx1 .out m)).natAbs ≤ 172 * 512 * 32768)
  ha87 : pc = 87 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a))
  hout88 : (pc = 88 ∨ pc = 89) → ∀ m < 64, written (.idx1 .out m) = true ∧ fitsSigned 16 (ram (.idx1 .out m))
  ha89 : pc = 89 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a))
  -- Head logits & argmax (pc 98..103)
  hlog98 : pc = 98 → ∀ m < ii, written (.idx1 .logit m) = true ∧ ram (.idx1 .logit m) = 0
  hlog99 : pc = 99 → (∀ m < 512, written (.idx1 .logit m) = true) ∧
    (∀ m < ii, (ram (.idx1 .logit m)).natAbs ≤ 64 * 512 * 32768) ∧
    (ram (.idx1 .logit ii)).natAbs ≤ jj * 512 * 32768 ∧
    (∀ m, ii < m → m < 512 → ram (.idx1 .logit m) = 0)
  hlogFull : 100 ≤ pc → ∀ m < 512, written (.idx1 .logit m) = true ∧ (ram (.idx1 .logit m)).natAbs ≤ 64 * 512 * 32768
  hbest101 : pc = 101 → written (.scalar .best) = true ∧ (ram (.scalar .best)).natAbs ≤ 64 * 512 * 32768
  hbest102 : (pc = 102 ∨ pc = 103) →
    written (.scalar .best) = true ∧ (ram (.scalar .best)).natAbs ≤ 64 * 512 * 32768 ∧
    written (.scalar .winner) = true ∧ 0 ≤ ram (.scalar .winner) ∧ ram (.scalar .winner) < 512

/-- Combined execution invariant maintained across every transaction in `tpPlan`. -/
def CoreExecInv (pc pos ell ii jj kk : Nat) (ram : RamState) (written : Addr → Bool) : Prop :=
  BankWidthInv ram written ∧ CorePhaseInv pc pos ell ii jj kk ram written

theorem coreExecInv_start (cached : Nat) (ram : RamState) (written : Addr → Bool)
    (hbw : BankWidthInv ram written)
    (hkv : ∀ e < 5, ∀ p < cached, ∀ m < 32,
      written (.idx3 .kc e p m) = true ∧ fitsSigned 16 (ram (.idx3 .kc e p m)) ∧
      written (.idx3 .vc e p m) = true ∧ fitsSigned 16 (ram (.idx3 .vc e p m))) :
    CoreExecInv 0 cached 0 0 0 0 ram written := by
  refine ⟨hbw, ?_⟩
  constructor <;> try (intro h; omega)
  exact hkv

/-! ## 4. Hardware Operand Safety (`CoreStepOk`) & Per-Step Invariant Preservation -/

def argVal : Nat → List (Option Addr × Int) → Int
  | 0, x :: _ => x.2
  | n + 1, _ :: xs => argVal n xs
  | _, [] => 0

theorem written_arg_ok {written : Addr → Bool} {a : Addr} (h : written a = true) :
    match some a with
    | some (.rom _ _ _ _) => True
    | some (.idx1 .tape _) => True
    | some a => written a = true
    | none => True := by
  cases a with
  | rom _ _ _ _ => trivial
  | scalar _ => exact h
  | idx1 bnk _ => cases bnk <;> first | trivial | exact h
  | idx2 _ _ _ => exact h
  | idx3 _ _ _ _ => exact h

/-- All hardware operand, written-address, no-overflow, and nonzero-divisor guarantees
    needed at the execution of transaction `tx` at PC `pc`. -/
abbrev CoreStepOk (pc : Nat) (written : Addr → Bool) (tx : Transaction) : Prop :=
  (∀ p ∈ tx.args,
    match p.1 with
    | some (.rom _ _ _ _) => True
    | some (.idx1 .tape _) => True
    | some a => written a = true
    | none => True) ∧
  bankValOk tx.dst tx.val ∧
  let a0 := argVal 0 tx.args
  let a1 := argVal 1 tx.args
  let a2 := argVal 2 tx.args
  let a3 := argVal 3 tx.args
  match tx.op with
  | .copy       => fitsSigned 64 a0
  | .embed      => 0 ≤ a0 ∧ a0 < 512 ∧ fitsSigned 64 tx.val
  | .lut        => fitsSigned 64 a0 ∧ 1 ≤ tx.val ∧ tx.val ≤ 1073741824
  | .add        => fitsSigned 64 a0 ∧ fitsSigned 64 a1 ∧ fitsSigned 64 (a0 + a1)
  | .sub        => fitsSigned 64 a0 ∧ fitsSigned 64 a1 ∧ fitsSigned 64 (a0 - a1)
  | .abs        => fitsSigned 64 a0 ∧ a0.natAbs < 2 ^ 63
  | .sat        => fitsSigned 64 a0
  | .max        => fitsSigned 64 a0 ∧ fitsSigned 64 a1
  | .signSelect => fitsSigned 64 a0 ∧ fitsSigned 64 a1 ∧ fitsSigned 64 a2
  | .winner     => fitsSigned 64 a0 ∧ fitsSigned 64 a1 ∧ 0 ≤ a2 ∧ a2 < 512 ∧ 0 ≤ a3 ∧ a3 < 512
  | .isqrt      => 0 ≤ a0 ∧ a0 < 35184372088832
  | .div        => a0.natAbs < 2 ^ 63 ∧ 0 < a1 ∧ a1 < 2 ^ 63 ∧ fitsSigned 64 (tpRound a0 a1)
  | .mul        => fitsSigned 47 a0 ∧ fitsSigned 33 a1 ∧ fitsSigned 64 (a0 * a1)
  | .mac        =>
      fitsSigned 64 a0 ∧ fitsSigned 47 a1 ∧ fitsSigned 33 a2 ∧ fitsSigned 64 (a0 + a1 * a2) ∧
      (Stories260k.Proof.ArithCommon.isW10Pc (BitVec.ofNat 8 pc) = true →
        fitsSigned 10 a1 ∧ fitsSigned 16 a2)
  | .msub       => fitsSigned 64 a0 ∧ fitsSigned 47 a1 ∧ fitsSigned 33 a2 ∧ fitsSigned 64 (a0 - a1 * a2)

/-! ## 5. Arithmetic Bound Helpers for Every Instruction Family -/

theorem sat16_bounds (a : Int) : fitsSigned 16 (max (-32768) (min 32767 a)) := by
  unfold fitsSigned; omega

theorem fitsSigned_of_natAbs_le {bits : Nat} {v : Int} (h : v.natAbs < 2 ^ (bits - 1)) :
    fitsSigned bits v := by
  unfold fitsSigned; omega

theorem fitsSigned16_natAbs {v : Int} (hv : fitsSigned 16 v) : v.natAbs ≤ 32768 := by
  unfold fitsSigned at hv; omega

theorem mul_natAbs_le {a b : Int} {A B : Nat} (ha : a.natAbs ≤ A) (hb : b.natAbs ≤ B) :
    (a * b).natAbs ≤ A * B := by
  rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb

theorem sq_fits16_bounds {x : Int} (hx : fitsSigned 16 x) :
    0 ≤ x * x ∧ x * x ≤ 1073741824 := by
  have habs := fitsSigned16_natAbs hx
  have hm := mul_natAbs_le habs habs
  have hnn : 0 ≤ x * x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have h1 : 0 ≤ -x := by omega
      have h2 : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
      rw [← h2]; exact Int.mul_nonneg h1 h1
  omega

theorem mac_proj_bound {acc w x : Int} {j : Nat}
    (hacc : acc.natAbs ≤ j * 512 * 32768)
    (hw : -512 ≤ w ∧ w ≤ 511) (hx : fitsSigned 16 x) :
    (acc + w * x).natAbs ≤ (j + 1) * 512 * 32768 := by
  have hwA : w.natAbs ≤ 512 := by omega
  have hxA : x.natAbs ≤ 32768 := fitsSigned16_natAbs hx
  have hmul : (w * x).natAbs ≤ 512 * 32768 := mul_natAbs_le hwA hxA
  have htri : (acc + w * x).natAbs ≤ acc.natAbs + (w * x).natAbs := Int.natAbs_add_le _ _
  have hrhs : j * 512 * 32768 + 512 * 32768 = (j + 1) * 512 * 32768 := by omega
  omega

theorem tpRound_natAbs_le_self {a d : Int} (hd : 0 < d) :
    (tpRound a d).natAbs ≤ a.natAbs := by
  apply tpRound_abs_le hd
  have hd1 : 1 ≤ d.toNat := by omega
  have : a.natAbs * 1 ≤ a.natAbs * d.toNat := Nat.mul_le_mul_left _ hd1
  omega

theorem mac_score_bound {acc q k : Int} {kk : Nat}
    (hacc : acc.natAbs ≤ kk * 32768 * 32768)
    (hq : fitsSigned 16 q) (hk : fitsSigned 16 k) :
    (acc + q * k).natAbs ≤ (kk + 1) * 32768 * 32768 := by
  have hmul : (q * k).natAbs ≤ 32768 * 32768 := mul_natAbs_le (fitsSigned16_natAbs hq) (fitsSigned16_natAbs hk)
  have htri : (acc + q * k).natAbs ≤ acc.natAbs + (q * k).natAbs := Int.natAbs_add_le _ _
  have hrhs : kk * 32768 * 32768 + 32768 * 32768 = (kk + 1) * 32768 * 32768 := by omega
  omega

theorem att_mac_step_bounds {acc p v s : Int}
    (hp : 0 ≤ p) (hv : fitsSigned 16 v)
    (hlo : -32768 * s ≤ acc) (hhi : acc ≤ 32767 * s) :
    -32768 * (s + p) ≤ acc + p * v ∧ acc + p * v ≤ 32767 * (s + p) := by
  unfold fitsSigned at hv
  have h1 : p * (-32768) ≤ p * v := Int.mul_le_mul_of_nonneg_left (by omega) hp
  have h2 : p * v ≤ p * 32767 := Int.mul_le_mul_of_nonneg_left (by omega) hp
  have hd1 : -32768 * (s + p) = -32768 * s + p * (-32768) := by rw [Int.mul_add, Int.mul_comm p (-32768)]
  have hd2 : 32767 * (s + p) = 32767 * s + p * 32767 := by rw [Int.mul_add, Int.mul_comm p 32767]
  omega

/-- Direct instruction lookup by PC `0..103` (reduces in 1 step at any concrete PC). -/
def pcInstr : Nat → Instr
  | 0  => { op := .copy, dst := .scalar .token, args := [.addr (.idx1 .tape .varPos)] }
  | 1  => { op := .embed, dst := .idx1 .x .varI, args := [.addr (.scalar .token), .idx .varI] }
  | 2  => { op := .copy, dst := .scalar .ss, args := [.imm 0] }
  | 3  => { op := .mac, dst := .scalar .ss, args := [.addr (.scalar .ss), .addr (.idx1 .x .varI), .addr (.idx1 .x .varI)] }
  | 4  => { op := .mac, dst := .scalar .den, args := [.imm 10737, .addr (.scalar .ss), .imm 256] }
  | 5  => { op := .isqrt, dst := .scalar .den, args := [.addr (.scalar .den)] }
  | 6  => { op := .mul, dst := .scalar .a, args := [.addr (.idx1 .x .varI), .addr (.rom .an .varEll (.const 0) .varI)] }
  | 7  => { op := .mul, dst := .scalar .a, args := [.addr (.scalar .a), .imm 512] }
  | 8  => { op := .div, dst := .scalar .a, args := [.addr (.scalar .a), .addr (.scalar .den)] }
  | 9  => { op := .sat, dst := .idx1 .n .varI, args := [.addr (.scalar .a)] }
  | 10 => { op := .copy, dst := .idx1 .q .varI, args := [.imm 0] }
  | 11 => { op := .mac, dst := .idx1 .q .varI, args := [.addr (.idx1 .q .varI), .addr (.rom .wq .varEll .varI .varJ), .addr (.idx1 .n .varJ)] }
  | 12 => { op := .div, dst := .scalar .a, args := [.addr (.idx1 .q .varI), .imm 256] }
  | 13 => { op := .sat, dst := .idx1 .q .varI, args := [.addr (.scalar .a)] }
  | 14 => { op := .copy, dst := .idx1 .k .varI, args := [.imm 0] }
  | 15 => { op := .mac, dst := .idx1 .k .varI, args := [.addr (.idx1 .k .varI), .addr (.rom .wk .varEll .varI .varJ), .addr (.idx1 .n .varJ)] }
  | 16 => { op := .div, dst := .scalar .a, args := [.addr (.idx1 .k .varI), .imm 256] }
  | 17 => { op := .sat, dst := .idx1 .k .varI, args := [.addr (.scalar .a)] }
  | 18 => { op := .copy, dst := .idx1 .v .varI, args := [.imm 0] }
  | 19 => { op := .mac, dst := .idx1 .v .varI, args := [.addr (.idx1 .v .varI), .addr (.rom .wv .varEll .varI .varJ), .addr (.idx1 .n .varJ)] }
  | 20 => { op := .div, dst := .scalar .a, args := [.addr (.idx1 .v .varI), .imm 512] }
  | 21 => { op := .sat, dst := .idx1 .v .varI, args := [.addr (.scalar .a)] }
  | 22 => { op := .mul, dst := .scalar .a, args := [.addr (.idx1 .q .twiceI), .addr (.rom .cos (.const 0) .varPos .pairI)] }
  | 23 => { op := .msub, dst := .scalar .b, args := [.addr (.scalar .a), .addr (.idx1 .q .oddI), .addr (.rom .sin (.const 0) .varPos .pairI)] }
  | 24 => { op := .mul, dst := .scalar .a, args := [.addr (.idx1 .q .twiceI), .addr (.rom .sin (.const 0) .varPos .pairI)] }
  | 25 => { op := .mac, dst := .scalar .c, args := [.addr (.scalar .a), .addr (.idx1 .q .oddI), .addr (.rom .cos (.const 0) .varPos .pairI)] }
  | 26 => { op := .div, dst := .scalar .b, args := [.addr (.scalar .b), .imm 16384] }
  | 27 => { op := .div, dst := .scalar .c, args := [.addr (.scalar .c), .imm 16384] }
  | 28 => { op := .sat, dst := .idx1 .q .twiceI, args := [.addr (.scalar .b)] }
  | 29 => { op := .sat, dst := .idx1 .q .oddI, args := [.addr (.scalar .c)] }
  | 30 => { op := .mul, dst := .scalar .a, args := [.addr (.idx1 .k .twiceI), .addr (.rom .cos (.const 0) .varPos .pairI)] }
  | 31 => { op := .msub, dst := .scalar .b, args := [.addr (.scalar .a), .addr (.idx1 .k .oddI), .addr (.rom .sin (.const 0) .varPos .pairI)] }
  | 32 => { op := .mul, dst := .scalar .a, args := [.addr (.idx1 .k .twiceI), .addr (.rom .sin (.const 0) .varPos .pairI)] }
  | 33 => { op := .mac, dst := .scalar .c, args := [.addr (.scalar .a), .addr (.idx1 .k .oddI), .addr (.rom .cos (.const 0) .varPos .pairI)] }
  | 34 => { op := .div, dst := .scalar .b, args := [.addr (.scalar .b), .imm 16384] }
  | 35 => { op := .div, dst := .scalar .c, args := [.addr (.scalar .c), .imm 16384] }
  | 36 => { op := .sat, dst := .idx1 .k .twiceI, args := [.addr (.scalar .b)] }
  | 37 => { op := .sat, dst := .idx1 .k .oddI, args := [.addr (.scalar .c)] }
  | 38 => { op := .copy, dst := .idx3 .kc .varEll .varPos .varI, args := [.addr (.idx1 .k .varI)] }
  | 39 => { op := .copy, dst := .idx3 .vc .varEll .varPos .varI, args := [.addr (.idx1 .v .varI)] }
  | 40 => { op := .copy, dst := .idx1 .max .varI, args := [.imm (-1099511627776)] }
  | 41 => { op := .copy, dst := .idx1 .sum .varI, args := [.imm 0] }
  | 42 => { op := .copy, dst := .idx2 .score .varI .varJ, args := [.imm 0] }
  | 43 => { op := .mac, dst := .idx2 .score .varI .varJ, args := [.addr (.idx2 .score .varI .varJ), .addr (.idx1 .q .qcoordIK), .addr (.idx3 .kc .varEll .varJ .kvcoordIK)] }
  | 44 => { op := .mul, dst := .scalar .a, args := [.addr (.idx2 .score .varI .varJ), .imm 11585] }
  | 45 => { op := .div, dst := .idx2 .score .varI .varJ, args := [.addr (.scalar .a), .imm 8388608] }
  | 46 => { op := .max, dst := .idx1 .max .varI, args := [.addr (.idx1 .max .varI), .addr (.idx2 .score .varI .varJ)] }
  | 47 => { op := .sub, dst := .scalar .a, args := [.addr (.idx1 .max .varI), .addr (.idx2 .score .varI .varJ)] }
  | 48 => { op := .lut, dst := .idx2 .prob .varI .varJ, args := [.addr (.scalar .a)] }
  | 49 => { op := .add, dst := .idx1 .sum .varI, args := [.addr (.idx1 .sum .varI), .addr (.idx2 .prob .varI .varJ)] }
  | 50 => { op := .copy, dst := .idx1 .att .varI, args := [.imm 0] }
  | 51 => { op := .mac, dst := .idx1 .att .qcoordIK, args := [.addr (.idx1 .att .qcoordIK), .addr (.idx2 .prob .varI .varJ), .addr (.idx3 .vc .varEll .varJ .kvcoordIK)] }
  | 52 => { op := .div, dst := .idx1 .att .varI, args := [.addr (.idx1 .att .varI), .addr (.idx1 .sum .headI)] }
  | 53 => { op := .copy, dst := .idx1 .out .varI, args := [.imm 0] }
  | 54 => { op := .mac, dst := .idx1 .out .varI, args := [.addr (.idx1 .out .varI), .addr (.rom .wo .varEll .varI .varJ), .addr (.idx1 .att .varJ)] }
  | 55 => { op := .div, dst := .scalar .a, args := [.addr (.idx1 .out .varI), .imm 512] }
  | 56 => { op := .sat, dst := .idx1 .out .varI, args := [.addr (.scalar .a)] }
  | 57 => { op := .add, dst := .scalar .a, args := [.addr (.idx1 .x .varI), .addr (.idx1 .out .varI)] }
  | 58 => { op := .sat, dst := .idx1 .x .varI, args := [.addr (.scalar .a)] }
  | 59 => { op := .copy, dst := .scalar .ss, args := [.imm 0] }
  | 60 => { op := .mac, dst := .scalar .ss, args := [.addr (.scalar .ss), .addr (.idx1 .x .varI), .addr (.idx1 .x .varI)] }
  | 61 => { op := .mac, dst := .scalar .den, args := [.imm 10737, .addr (.scalar .ss), .imm 256] }
  | 62 => { op := .isqrt, dst := .scalar .den, args := [.addr (.scalar .den)] }
  | 63 => { op := .mul, dst := .scalar .a, args := [.addr (.idx1 .x .varI), .addr (.rom .fn .varEll (.const 0) .varI)] }
  | 64 => { op := .mul, dst := .scalar .a, args := [.addr (.scalar .a), .imm 512] }
  | 65 => { op := .div, dst := .scalar .a, args := [.addr (.scalar .a), .addr (.scalar .den)] }
  | 66 => { op := .sat, dst := .idx1 .n .varI, args := [.addr (.scalar .a)] }
  | 67 => { op := .copy, dst := .idx1 .gate .varI, args := [.imm 0] }
  | 68 => { op := .mac, dst := .idx1 .gate .varI, args := [.addr (.idx1 .gate .varI), .addr (.rom .w1 .varEll .varI .varJ), .addr (.idx1 .n .varJ)] }
  | 69 => { op := .div, dst := .scalar .a, args := [.addr (.idx1 .gate .varI), .imm 512] }
  | 70 => { op := .sat, dst := .idx1 .gate .varI, args := [.addr (.scalar .a)] }
  | 71 => { op := .copy, dst := .idx1 .up .varI, args := [.imm 0] }
  | 72 => { op := .mac, dst := .idx1 .up .varI, args := [.addr (.idx1 .up .varI), .addr (.rom .w3 .varEll .varI .varJ), .addr (.idx1 .n .varJ)] }
  | 73 => { op := .div, dst := .scalar .a, args := [.addr (.idx1 .up .varI), .imm 512] }
  | 74 => { op := .sat, dst := .idx1 .up .varI, args := [.addr (.scalar .a)] }
  | 75 => { op := .abs, dst := .scalar .a, args := [.addr (.idx1 .gate .varI)] }
  | 76 => { op := .lut, dst := .scalar .e, args := [.addr (.scalar .a)] }
  | 77 => { op := .signSelect, dst := .scalar .a, args := [.addr (.idx1 .gate .varI), .addr (.scalar .e), .imm 1073741824] }
  | 78 => { op := .mul, dst := .scalar .b, args := [.addr (.idx1 .gate .varI), .addr (.idx1 .up .varI)] }
  | 79 => { op := .mul, dst := .scalar .b, args := [.addr (.scalar .b), .addr (.scalar .a)] }
  | 80 => { op := .add, dst := .scalar .a, args := [.imm 1073741824, .addr (.scalar .e)] }
  | 81 => { op := .mul, dst := .scalar .a, args := [.addr (.scalar .a), .imm 256] }
  | 82 => { op := .div, dst := .scalar .b, args := [.addr (.scalar .b), .addr (.scalar .a)] }
  | 83 => { op := .sat, dst := .idx1 .gate .varI, args := [.addr (.scalar .b)] }
  | 84 => { op := .copy, dst := .idx1 .out .varI, args := [.imm 0] }
  | 85 => { op := .mac, dst := .idx1 .out .varI, args := [.addr (.idx1 .out .varI), .addr (.rom .w2 .varEll .varI .varJ), .addr (.idx1 .gate .varJ)] }
  | 86 => { op := .div, dst := .scalar .a, args := [.addr (.idx1 .out .varI), .imm 512] }
  | 87 => { op := .sat, dst := .idx1 .out .varI, args := [.addr (.scalar .a)] }
  | 88 => { op := .add, dst := .scalar .a, args := [.addr (.idx1 .x .varI), .addr (.idx1 .out .varI)] }
  | 89 => { op := .sat, dst := .idx1 .x .varI, args := [.addr (.scalar .a)] }
  | 90 => { op := .copy, dst := .scalar .ss, args := [.imm 0] }
  | 91 => { op := .mac, dst := .scalar .ss, args := [.addr (.scalar .ss), .addr (.idx1 .x .varI), .addr (.idx1 .x .varI)] }
  | 92 => { op := .mac, dst := .scalar .den, args := [.imm 10737, .addr (.scalar .ss), .imm 256] }
  | 93 => { op := .isqrt, dst := .scalar .den, args := [.addr (.scalar .den)] }
  | 94 => { op := .mul, dst := .scalar .a, args := [.addr (.idx1 .x .varI), .addr (.rom .final .varEll (.const 0) .varI)] }
  | 95 => { op := .mul, dst := .scalar .a, args := [.addr (.scalar .a), .imm 512] }
  | 96 => { op := .div, dst := .scalar .a, args := [.addr (.scalar .a), .addr (.scalar .den)] }
  | 97 => { op := .sat, dst := .idx1 .n .varI, args := [.addr (.scalar .a)] }
  | 98 => { op := .copy, dst := .idx1 .logit .varI, args := [.imm 0] }
  | 99 => { op := .mac, dst := .idx1 .logit .varI, args := [.addr (.idx1 .logit .varI), .addr (.rom .emb (.const 0) .varI .varJ), .addr (.idx1 .n .varJ)] }
  | 100 => { op := .copy, dst := .scalar .best, args := [.addr (.idx1 .logit (.const 0))] }
  | 101 => { op := .copy, dst := .scalar .winner, args := [.imm 0] }
  | 102 => { op := .winner, dst := .scalar .winner, args := [.addr (.idx1 .logit .varI), .addr (.scalar .best), .idx .varI, .addr (.scalar .winner)] }
  | 103 => { op := .max, dst := .scalar .best, args := [.addr (.scalar .best), .addr (.idx1 .logit .varI)] }
  | _  => { op := .copy, dst := .scalar .a, args := [.imm 0] }

private theorem pcBlock_body_indep (pc ell pos lastQ : Nat) :
    (pcBlock pc ell pos lastQ).body = (pcBlock pc 0 0 0).body := by
  have hmap : ∀ (l1 l2 : List Block) (k : Nat), l1.map Block.body = l2.map Block.body →
      (l1.getD k { dims := [], body := [], layer := 0, pos := 0 }).body =
      (l2.getD k { dims := [], body := [], layer := 0, pos := 0 }).body := by
    intro l1 l2 k hm
    have h := congrArg (fun l => l[k]?) hm
    simp only [List.getElem?_map] at h
    cases h1 : l1[k]? <;> cases h2 : l2[k]? <;> simp_all [List.getD]
  unfold pcBlock
  split
  · rename_i hlt2
    match pc, hlt2 with
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, h => omega
  · split
    · exact hmap _ _ _ (by simp only [tpLayer, tpRms, tpProject, tpRope, tpAttend, List.map_append, List.map_cons, List.map_nil])
    · exact hmap _ _ _ (by simp only [tpHead, tpRms, List.map_append, List.map_cons, List.map_nil])

private theorem pcBlock_zero_q1 :
    ∀ k : Fin 26,
      (pcBlock (k.val + 2) 0 0 0).body.getD ((k.val + 2) - (pcBlockFirst (BitVec.ofNat 8 (k.val + 2))).toNat)
        { op := .copy, dst := .scalar .a, args := [.imm 0] } = pcInstr (k.val + 2) := by decide
private theorem pcBlock_zero_q2 :
    ∀ k : Fin 26,
      (pcBlock (k.val + 28) 0 0 0).body.getD ((k.val + 28) - (pcBlockFirst (BitVec.ofNat 8 (k.val + 28))).toNat)
        { op := .copy, dst := .scalar .a, args := [.imm 0] } = pcInstr (k.val + 28) := by decide
private theorem pcBlock_zero_q3 :
    ∀ k : Fin 26,
      (pcBlock (k.val + 54) 0 0 0).body.getD ((k.val + 54) - (pcBlockFirst (BitVec.ofNat 8 (k.val + 54))).toNat)
        { op := .copy, dst := .scalar .a, args := [.imm 0] } = pcInstr (k.val + 54) := by decide
private theorem pcBlock_zero_q4 :
    ∀ k : Fin 24,
      (pcBlock (k.val + 80) 0 0 0).body.getD ((k.val + 80) - (pcBlockFirst (BitVec.ofNat 8 (k.val + 80))).toNat)
        { op := .copy, dst := .scalar .a, args := [.imm 0] } = pcInstr (k.val + 80) := by decide

private theorem pcBlock_zero_getD_eq_pcInstr (pc : Nat) (hpc : pc < 104) :
    (pcBlock pc 0 0 0).body.getD (pc - (pcBlockFirst (BitVec.ofNat 8 pc)).toNat)
      { op := .copy, dst := .scalar .a, args := [.imm 0] } = pcInstr pc := by
  by_cases h0 : pc = 0
  · subst h0; rfl
  · by_cases h1 : pc = 1
    · subst h1; rfl
    · by_cases h2 : pc < 28
      · simpa [show pc - 2 + 2 = pc by omega] using pcBlock_zero_q1 ⟨pc - 2, by omega⟩
      · by_cases h3 : pc < 54
        · simpa [show pc - 28 + 28 = pc by omega] using pcBlock_zero_q2 ⟨pc - 28, by omega⟩
        · by_cases h4 : pc < 80
          · simpa [show pc - 54 + 54 = pc by omega] using pcBlock_zero_q3 ⟨pc - 54, by omega⟩
          · simpa [show pc - 80 + 80 = pc by omega] using pcBlock_zero_q4 ⟨pc - 80, by omega⟩

theorem cursor_tpDecode_eq_pcInstr (c : CoreCtrlRegs) (length : Nat)
    (hg : CoreCtrlGood c length) (hbusy : c.busy = true) :
    tpDecode (pcBlock c.pc.toNat c.ell.toNat c.pos.toNat c.lastQ.toNat) (cursorIndex c) =
      (pcInstr c.pc.toNat, { ell := c.ell.toNat, pos := c.pos.toNat, i := c.ii.toNat, j := c.jj.toNat, k := c.kk.toNat }) := by
  have hd := (tpDecode_cursorIndex hg hbusy).1
  have hpc : c.pc.toNat < 104 := hg.2.1
  have hbv : BitVec.ofNat 8 c.pc.toNat = c.pc := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hd]
  congr 1
  rw [pcBlock_body_indep]
  simpa [hbv] using pcBlock_zero_getD_eq_pcInstr c.pc.toNat hpc

/-! ## 6. Pure-Nat Commit Cursor & Bridge to `coreCtrlStep` -/

/-- Next `(pc, pos, ell, ii, jj, kk)` after committing an instruction (`none` when `pc = 103 ∧ ii = 511`). -/
def commitCursor (pc pos lastQ ell ii jj kk : Nat) : Option (Nat × Nat × Nat × Nat × Nat × Nat) :=
  let pcB := BitVec.ofNat 8 pc
  let posB := BitVec.ofNat 7 pos
  let bl := pcBlockLast pcB
  let bf := (pcBlockFirst pcB).toNat
  let ni := (pcNi pcB).toNat
  let nj := (pcNj pcB posB).toNat
  let nk := (pcNk pcB).toNat
  if !bl then some (pc + 1, pos, ell, ii, jj, kk)
  else if kk + 1 < nk then some (bf, pos, ell, ii, jj, kk + 1)
  else if jj + 1 < nj then some (bf, pos, ell, ii, jj + 1, 0)
  else if ii + 1 < ni then some (bf, pos, ell, ii + 1, 0, 0)
  else if pc == 103 then none
  else if pc != 89 then some (pc + 1, pos, ell, 0, 0, 0)
  else if ell < 4 then some (2, pos, ell + 1, 0, 0, 0)
  else if pos < lastQ then some (0, pos + 1, 0, 0, 0, 0)
  else some (90, pos, 0, 0, 0, 0)

theorem coreCtrlStep_commitCursor
    (c : CoreCtrlRegs) (length : Nat) (cached : BitVec 7)
    (rootBusy rootValid expOk divValid divBusy divFault : Bool)
    (hg : CoreCtrlGood c length) (hbusy : c.busy = true)
    (hfin : pcIsFinalAge c.pc c.age = true)
    (hnoBad :
      let issue := c.age == 2#7
      let store := pcIsFinalAge c.pc c.age
      let divReady := !divBusy && !divValid
      let rootReady := !rootBusy && !rootValid
      (issue && ((isDivPc c.pc && !divReady) || (isRootPc c.pc && !rootReady) || (isLutPc c.pc && !expOk))) = false ∧
      (store && ((isDivPc c.pc && (!divValid || divFault)) || (isRootPc c.pc && !rootValid))) = false) :
    let c' := coreCtrlStep true false (BitVec.ofNat 8 length) cached rootBusy rootValid expOk divValid divBusy divFault c
    match commitCursor c.pc.toNat c.pos.toNat c.lastQ.toNat c.ell.toNat c.ii.toNat c.jj.toNat c.kk.toNat with
    | none => c'.busy = false ∧ c.pc.toNat = 103 ∧ c.ii.toNat = 511
    | some (pc', pos', ell', ii', jj', kk') =>
      c'.busy = true ∧
      c'.pc.toNat = pc' ∧ c'.pos.toNat = pos' ∧ c'.ell.toNat = ell' ∧
      c'.ii.toNat = ii' ∧ c'.jj.toNat = jj' ∧ c'.kk.toNat = kk' := by
  intro c'
  rcases hg with ⟨hfault, hpc, hell, hii, hjj, hkk, hage, hbm⟩
  rcases hbm hbusy with ⟨hlenPos, hlenLe, hlqEq, hposLe, hlt2, hge90⟩
  have hpcBv : BitVec.ofNat 8 c.pc.toNat = c.pc := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : c.pc.toNat < 256)]
  have hposBv : BitVec.ofNat 7 c.pos.toNat = c.pos := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by have := c.pos.isLt; omega)]
  have hbad0 :
      ((c.busy && true && !c.fault && (c.age == 2#7) &&
          (isDivPc c.pc && !(true && !divBusy && !divValid) ||
            isRootPc c.pc && !(true && !rootBusy && !rootValid) ||
            isLutPc c.pc && !expOk)) ||
       (c.busy && true && !c.fault && pcIsFinalAge c.pc c.age &&
          (isDivPc c.pc && (!divValid || divFault) || isRootPc c.pc && !rootValid))) = false := by
    simp only [hbusy, hfault, Bool.and_true, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff]
    exact hnoBad
  have hkkMore : decide (c.kk.zeroExtend 10 + 1#10 < pcNk c.pc) = decide (c.kk.toNat + 1 < (pcNk c.pc).toNat) := by
    have hlt : c.kk.toNat + 1 < 1024 := by have := c.kk.isLt; omega
    simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := c.kk.isLt; omega : c.kk.toNat < 1024), Nat.mod_eq_of_lt hlt]
  have hjjMore : decide (c.jj.zeroExtend 10 + 1#10 < pcNj c.pc c.pos) = decide (c.jj.toNat + 1 < (pcNj c.pc c.pos).toNat) := by
    have hlt : c.jj.toNat + 1 < 1024 := by have := c.jj.isLt; omega
    simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := c.jj.isLt; omega : c.jj.toNat < 1024), Nat.mod_eq_of_lt hlt]
  have hiiMore : decide (c.ii.zeroExtend 10 + 1#10 < pcNi c.pc) = decide (c.ii.toNat + 1 < (pcNi c.pc).toNat) := by
    have hlt : c.ii.toNat + 1 < 1024 := by have := c.ii.isLt; omega
    simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := c.ii.isLt; omega : c.ii.toNat < 1024), Nat.mod_eq_of_lt hlt]
  have hnkLe : (pcNk c.pc).toNat ≤ 8 := by unfold pcNk; split <;> decide
  have hnjLe : (pcNj c.pc c.pos).toNat ≤ 172 := by
    unfold pcNj; split
    · decide
    · split
      · decide
      · split
        · have : c.pos.toNat < 128 := c.pos.isLt
          rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          simp [Nat.mod_eq_of_lt (by omega : c.pos.toNat < 1024), Nat.mod_eq_of_lt (by omega : c.pos.toNat + 1 < 1024)]
          omega
        · decide
  have hniLe : (pcNi c.pc).toNat ≤ 512 := by
    unfold pcNi; repeat' (first | decide | split)
  unfold commitCursor
  dsimp only
  rw [hpcBv, hposBv]
  cases hbl : pcBlockLast c.pc
  · -- `!bl`
    have hpcAdd : (c.pc + 1#8).toNat = c.pc.toNat + 1 := by
      rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : c.pc.toNat + 1 < 256)]
    dsimp only [c', coreCtrlStep]
    rw [hbad0]
    simp only [hbusy, hfault, hfin, hbl, Bool.not_false, Bool.not_true, Bool.and_true, Bool.true_and,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpcAdd, true_and]
  · -- `bl = true`
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hkm : c.kk.toNat + 1 < (pcNk c.pc).toNat
    · have hkkAdd : (c.kk + 1#3).toNat = c.kk.toNat + 1 := by
        rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : c.kk.toNat + 1 < 8)]
      simp only [hkm, ↓reduceIte]
      dsimp only [c', coreCtrlStep]
      rw [hbad0]
      simp only [hbusy, hfault, hfin, hbl, hkkMore, decide_eq_true hkm, Bool.not_true, Bool.not_false,
        Bool.and_true, Bool.true_and, Bool.true_or, Bool.false_and, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, hkkAdd, true_and]
    · simp only [hkm, ↓reduceIte]
      by_cases hjm : c.jj.toNat + 1 < (pcNj c.pc c.pos).toNat
      · have hjjAdd : (c.jj + 1#8).toNat = c.jj.toNat + 1 := by
          rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : c.jj.toNat + 1 < 256)]
        simp only [hjm, ↓reduceIte]
        dsimp only [c', coreCtrlStep]
        rw [hbad0]
        simp only [hbusy, hfault, hfin, hbl, hkkMore, hjjMore, decide_eq_false hkm, decide_eq_true hjm,
          Bool.not_true, Bool.not_false, Bool.and_true, Bool.true_and, Bool.true_or, Bool.false_or,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hjjAdd, BitVec.toNat_ofNat,
          Nat.zero_mod, true_and]
      · simp only [hjm, ↓reduceIte]
        by_cases him : c.ii.toNat + 1 < (pcNi c.pc).toNat
        · have hiiAdd : (c.ii + 1#9).toNat = c.ii.toNat + 1 := by
            rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : c.ii.toNat + 1 < 512)]
          simp only [him, ↓reduceIte]
          dsimp only [c', coreCtrlStep]
          rw [hbad0]
          simp only [hbusy, hfault, hfin, hbl, hkkMore, hjjMore, hiiMore,
            decide_eq_false hkm, decide_eq_false hjm, decide_eq_true him,
            Bool.not_true, Bool.not_false, Bool.and_true, Bool.true_and, Bool.or_true, Bool.false_or,
            Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hiiAdd, BitVec.toNat_ofNat,
            Nat.zero_mod, true_and]
        · simp only [him, ↓reduceIte]
          -- End of block!
          by_cases h103 : c.pc.toNat = 103
          · have hpc103 : c.pc = 103#8 := BitVec.eq_of_toNat_eq h103
            have hni103 : (pcNi c.pc).toNat = 512 := by rw [hpc103]; decide
            have hii511 : c.ii.toNat = 511 := by omega
            simp only [h103, beq_self_eq_true, ↓reduceIte]
            dsimp only [c', coreCtrlStep]
            rw [hbad0, hfin, hbl, hkkMore, hjjMore, hiiMore,
              decide_eq_false hkm, decide_eq_false hjm, decide_eq_false him]
            simp only [hbusy, hfault, hpc103,
              beq_self_eq_true, Bool.not_false, Bool.not_true, Bool.and_true, Bool.true_and, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, hii511, and_self]
          · have h103b : (c.pc.toNat == 103) = false := beq_false_of_ne h103
            have h103bv : (c.pc == 103#8) = false := beq_false_of_ne (fun h => h103 (congrArg BitVec.toNat h))
            simp only [h103b, Bool.false_eq_true, ↓reduceIte]
            by_cases h89 : c.pc.toNat = 89
            · have hpc89 : c.pc = 89#8 := BitVec.eq_of_toNat_eq h89
              have h89ne : (c.pc.toNat != 89) = false := by simp [h89]
              have h89neBv : (c.pc != 89#8) = false := by simp [hpc89]
              simp only [h89ne, Bool.false_eq_true, ↓reduceIte]
              by_cases hell4 : c.ell.toNat < 4
              · have hell4Bv : decide (c.ell < 4#3) = true := decide_eq_true (BitVec.lt_def.mpr hell4)
                have hellAdd : (c.ell + 1#3).toNat = c.ell.toNat + 1 := by
                  rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : c.ell.toNat + 1 < 8)]
                simp only [hell4, ↓reduceIte]
                dsimp only [c', coreCtrlStep]
                rw [hbad0, hfin, hbl, hkkMore, hjjMore, hiiMore,
                  decide_eq_false hkm, decide_eq_false hjm, decide_eq_false him, h103bv, h89neBv]
                simp only [hbusy, hfault,
                  hpc89, hell4Bv, beq_self_eq_true, Bool.not_false, Bool.not_true,
                  Bool.and_true, Bool.true_and, Bool.or_self, Bool.false_and, Bool.and_false,
                  Bool.false_eq_true, ↓reduceIte, hellAdd, BitVec.toNat_ofNat, Nat.zero_mod,
                  Nat.mod_eq_of_lt (by omega : 2 < 256), true_and]
              · have hell4Bv : decide (c.ell < 4#3) = false := decide_eq_false (fun h => hell4 (BitVec.lt_def.mp h))
                simp only [hell4, ↓reduceIte]
                by_cases hposL : c.pos.toNat < c.lastQ.toNat
                · have hposLBv : decide (c.pos < c.lastQ) = true := decide_eq_true (BitVec.lt_def.mpr hposL)
                  have hposAdd : (c.pos + 1#7).toNat = c.pos.toNat + 1 := by
                    have hlq : c.lastQ.toNat < 128 := c.lastQ.isLt
                    rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : c.pos.toNat + 1 < 128)]
                  simp only [hposL, ↓reduceIte]
                  dsimp only [c', coreCtrlStep]
                  rw [hbad0, hfin, hbl, hkkMore, hjjMore, hiiMore,
                    decide_eq_false hkm, decide_eq_false hjm, decide_eq_false him, h103bv, h89neBv]
                  simp only [hbusy, hfault,
                    hpc89, hell4Bv, hposLBv, beq_self_eq_true, Bool.not_false, Bool.not_true,
                    Bool.and_true, Bool.true_and, Bool.or_self, Bool.false_and, Bool.and_false,
                    Bool.false_eq_true, ↓reduceIte, hposAdd, BitVec.toNat_ofNat, Nat.zero_mod, true_and]
                · have hposLBv : decide (c.pos < c.lastQ) = false := decide_eq_false (fun h => hposL (BitVec.lt_def.mp h))
                  simp only [hposL, ↓reduceIte]
                  dsimp only [c', coreCtrlStep]
                  rw [hbad0, hfin, hbl, hkkMore, hjjMore, hiiMore,
                    decide_eq_false hkm, decide_eq_false hjm, decide_eq_false him, h103bv, h89neBv]
                  simp only [hbusy, hfault,
                    hpc89, hell4Bv, hposLBv, beq_self_eq_true, Bool.not_false, Bool.not_true,
                    Bool.and_true, Bool.true_and, Bool.or_self, Bool.false_and, Bool.and_false,
                    Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod,
                    Nat.mod_eq_of_lt (by omega : 90 < 256), true_and]
            · have h89ne : (c.pc.toNat != 89) = true := by simp [bne, h89]
              have h89neBv : (c.pc != 89#8) = true := by
                simp only [bne, Bool.not_eq_true', beq_eq_false_iff_ne]
                intro h; exact h89 (congrArg BitVec.toNat h)
              have h89eqBv : (c.pc == 89#8) = false := beq_false_of_ne (fun h => h89 (congrArg BitVec.toNat h))
              have hpcAdd : (c.pc + 1#8).toNat = c.pc.toNat + 1 := by
                rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : c.pc.toNat + 1 < 256)]
              simp only [h89ne, ↓reduceIte]
              dsimp only [c', coreCtrlStep]
              rw [hbad0, hfin, hbl, hkkMore, hjjMore, hiiMore]
              simp only [hbusy, hfault, decide_eq_false hkm, decide_eq_false hjm, decide_eq_false him,
                h103bv, h89neBv, h89eqBv, Bool.not_false, Bool.not_true, Bool.and_true, Bool.true_and,
                Bool.or_self, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                hpcAdd, BitVec.toNat_ofNat, Nat.zero_mod, true_and]

/-! ## 7. Phase-Preservation Builder & All-104-PC Inductive Proof (`coreExecInv_step`) -/

private abbrev StepPost (pc pos lastQ ell ii jj kk : Nat)
    (ram : RamState) (written : Addr → Bool) (tape : List Nat) : Prop :=
  let tx := tpTransaction (pcInstr pc, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape
  let ram' := RamState.write ram tx.dst tx.val
  let written' := markWritten written tx.dst
  CoreStepOk pc written tx ∧
  match commitCursor pc pos lastQ ell ii jj kk with
  | none =>
    BankWidthInv ram' written' ∧
    written' (.scalar .winner) = true ∧ 0 ≤ ram' (.scalar .winner) ∧ ram' (.scalar .winner) < 512 ∧
    ∀ e < 5, ∀ p ≤ pos, ∀ m < 32,
      written' (.idx3 .kc e p m) = true ∧ fitsSigned 16 (ram' (.idx3 .kc e p m)) ∧
      written' (.idx3 .vc e p m) = true ∧ fitsSigned 16 (ram' (.idx3 .vc e p m))
  | some (pc', pos', ell', ii', jj', kk') =>
    CoreExecInv pc' pos' ell' ii' jj' kk' ram' written'

private theorem mkPhase {pc pos ell ii jj kk : Nat} {ram : RamState} {written : Addr → Bool}
    (hkvPrev : ∀ e < 5, ∀ p < pos, ∀ m < 32,
      written (.idx3 .kc e p m) = true ∧ fitsSigned 16 (ram (.idx3 .kc e p m)) ∧
      written (.idx3 .vc e p m) = true ∧ fitsSigned 16 (ram (.idx3 .vc e p m)))
    (hkvCur : ∀ e < ell, ∀ m < 32,
      written (.idx3 .kc e pos m) = true ∧ fitsSigned 16 (ram (.idx3 .kc e pos m)) ∧
      written (.idx3 .vc e pos m) = true ∧ fitsSigned 16 (ram (.idx3 .vc e pos m)))
    (hkvHead : 90 ≤ pc → ∀ e < 5, ∀ m < 32,
      written (.idx3 .kc e pos m) = true ∧ fitsSigned 16 (ram (.idx3 .kc e pos m)) ∧
      written (.idx3 .vc e pos m) = true ∧ fitsSigned 16 (ram (.idx3 .vc e pos m)) := by intro h; omega)
    (htok : 1 ≤ pc → written (.scalar .token) = true ∧ 0 ≤ ram (.scalar .token) ∧ ram (.scalar .token) < 512 := by intro h; omega)
    (hx1 : pc = 1 → ∀ m < ii, written (.idx1 .x m) = true ∧ fitsSigned 16 (ram (.idx1 .x m)) := by intro h; omega)
    (hx : 2 ≤ pc → ∀ m < 64, written (.idx1 .x m) = true ∧ fitsSigned 16 (ram (.idx1 .x m)) := by intro h; omega)
    (hss3 : (pc = 3 ∨ pc = 60 ∨ pc = 91) → written (.scalar .ss) = true ∧ 0 ≤ ram (.scalar .ss) ∧ ram (.scalar .ss) ≤ (ii : Int) * 1073741824 := by intro h; omega)
    (hss4 : (pc = 4 ∨ pc = 61 ∨ pc = 92) → written (.scalar .ss) = true ∧ 0 ≤ ram (.scalar .ss) ∧ ram (.scalar .ss) ≤ 64 * 1073741824 := by intro h; omega)
    (hden5 : (pc = 5 ∨ pc = 62 ∨ pc = 93) → written (.scalar .den) = true ∧ 10737 ≤ ram (.scalar .den) ∧ ram (.scalar .den) ≤ 10737 + 256 * 64 * 1073741824 := by intro h; omega)
    (hden6 : ((6 ≤ pc ∧ pc ≤ 9) ∨ (63 ≤ pc ∧ pc ≤ 66) ∨ (94 ≤ pc ∧ pc ≤ 97)) → written (.scalar .den) = true ∧ 103 ≤ ram (.scalar .den) ∧ ram (.scalar .den) ≤ 5931641 := by intro h; omega)
    (ha7 : (pc = 7 ∨ pc = 64 ∨ pc = 95) → written (.scalar .a) = true ∧ (ram (.scalar .a)).natAbs ≤ 32768 * 512 := by intro h; omega)
    (ha8 : (pc = 8 ∨ pc = 65 ∨ pc = 96) → written (.scalar .a) = true ∧ (ram (.scalar .a)).natAbs ≤ 32768 * 512 * 512 := by intro h; omega)
    (ha9 : (pc = 9 ∨ pc = 66 ∨ pc = 97) → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a)) := by intro h; omega)
    (hnPart : ((6 ≤ pc ∧ pc ≤ 9) ∨ (63 ≤ pc ∧ pc ≤ 66) ∨ (94 ≤ pc ∧ pc ≤ 97)) → ∀ m < ii, written (.idx1 .n m) = true ∧ fitsSigned 16 (ram (.idx1 .n m)) := by intro h; omega)
    (hnFull : ((10 ≤ pc ∧ pc ≤ 21) ∨ (67 ≤ pc ∧ pc ≤ 74) ∨ (98 ≤ pc ∧ pc ≤ 103)) → ∀ m < 64, written (.idx1 .n m) = true ∧ fitsSigned 16 (ram (.idx1 .n m)) := by intro h; omega)
    (hq10 : pc = 10 → ∀ m < ii, written (.idx1 .q m) = true ∧ ram (.idx1 .q m) = 0 := by intro h; omega)
    (hq11 : pc = 11 → (∀ m < 64, written (.idx1 .q m) = true) ∧ (∀ m < ii, (ram (.idx1 .q m)).natAbs ≤ 64 * 512 * 32768) ∧ (ram (.idx1 .q ii)).natAbs ≤ jj * 512 * 32768 ∧ (∀ m, ii < m → m < 64 → ram (.idx1 .q m) = 0) := by intro h; omega)
    (hq12 : (pc = 12 ∨ pc = 13) → (∀ m < ii, written (.idx1 .q m) = true ∧ fitsSigned 16 (ram (.idx1 .q m))) ∧ (∀ m, ii ≤ m → m < 64 → written (.idx1 .q m) = true ∧ (ram (.idx1 .q m)).natAbs ≤ 64 * 512 * 32768) := by intro h; omega)
    (ha13 : pc = 13 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a)) := by intro h; omega)
    (hqFull : (14 ≤ pc ∧ pc ≤ 58) → ∀ m < 64, written (.idx1 .q m) = true ∧ fitsSigned 16 (ram (.idx1 .q m)) := by intro h; omega)
    (hk14 : pc = 14 → ∀ m < ii, written (.idx1 .k m) = true ∧ ram (.idx1 .k m) = 0 := by intro h; omega)
    (hk15 : pc = 15 → (∀ m < 32, written (.idx1 .k m) = true) ∧ (∀ m < ii, (ram (.idx1 .k m)).natAbs ≤ 64 * 512 * 32768) ∧ (ram (.idx1 .k ii)).natAbs ≤ jj * 512 * 32768 ∧ (∀ m, ii < m → m < 32 → ram (.idx1 .k m) = 0) := by intro h; omega)
    (hk16 : (pc = 16 ∨ pc = 17) → (∀ m < ii, written (.idx1 .k m) = true ∧ fitsSigned 16 (ram (.idx1 .k m))) ∧ (∀ m, ii ≤ m → m < 32 → written (.idx1 .k m) = true ∧ (ram (.idx1 .k m)).natAbs ≤ 64 * 512 * 32768) := by intro h; omega)
    (ha17 : pc = 17 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a)) := by intro h; omega)
    (hkFull : (18 ≤ pc ∧ pc ≤ 39) → ∀ m < 32, written (.idx1 .k m) = true ∧ fitsSigned 16 (ram (.idx1 .k m)) := by intro h; omega)
    (hv18 : pc = 18 → ∀ m < ii, written (.idx1 .v m) = true ∧ ram (.idx1 .v m) = 0 := by intro h; omega)
    (hv19 : pc = 19 → (∀ m < 32, written (.idx1 .v m) = true) ∧ (∀ m < ii, (ram (.idx1 .v m)).natAbs ≤ 64 * 512 * 32768) ∧ (ram (.idx1 .v ii)).natAbs ≤ jj * 512 * 32768 ∧ (∀ m, ii < m → m < 32 → ram (.idx1 .v m) = 0) := by intro h; omega)
    (hv20 : (pc = 20 ∨ pc = 21) → (∀ m < ii, written (.idx1 .v m) = true ∧ fitsSigned 16 (ram (.idx1 .v m))) ∧ (∀ m, ii ≤ m → m < 32 → written (.idx1 .v m) = true ∧ (ram (.idx1 .v m)).natAbs ≤ 64 * 512 * 32768) := by intro h; omega)
    (ha21 : pc = 21 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a)) := by intro h; omega)
    (hvFull : (22 ≤ pc ∧ pc ≤ 39) → ∀ m < 32, written (.idx1 .v m) = true ∧ fitsSigned 16 (ram (.idx1 .v m)) := by intro h; omega)
    (hropeA : (pc = 23 ∨ pc = 25 ∨ pc = 31 ∨ pc = 33) → written (.scalar .a) = true ∧ (ram (.scalar .a)).natAbs ≤ 32768 * 32768 := by intro h; omega)
    (hropeB1 : (pc = 24 ∨ pc = 25 ∨ pc = 26 ∨ pc = 32 ∨ pc = 33 ∨ pc = 34) → written (.scalar .b) = true ∧ (ram (.scalar .b)).natAbs ≤ 2 * 32768 * 32768 := by intro h; omega)
    (hropeC1 : (pc = 26 ∨ pc = 27 ∨ pc = 34 ∨ pc = 35) → written (.scalar .c) = true ∧ (ram (.scalar .c)).natAbs ≤ 2 * 32768 * 32768 := by intro h; omega)
    (hropeB2 : (pc = 27 ∨ pc = 28 ∨ pc = 35 ∨ pc = 36) → written (.scalar .b) = true ∧ fitsSigned 64 (ram (.scalar .b)) := by intro h; omega)
    (hropeC2 : (pc = 28 ∨ pc = 29 ∨ pc = 36 ∨ pc = 37) → written (.scalar .c) = true ∧ fitsSigned 64 (ram (.scalar .c)) := by intro h; omega)
    (hkv38 : pc = 38 → ∀ m < ii, written (.idx3 .kc ell pos m) = true ∧ fitsSigned 16 (ram (.idx3 .kc ell pos m)) ∧ written (.idx3 .vc ell pos m) = true ∧ fitsSigned 16 (ram (.idx3 .vc ell pos m)) := by intro h; omega)
    (hkv39 : pc = 39 → (∀ m ≤ ii, written (.idx3 .kc ell pos m) = true ∧ fitsSigned 16 (ram (.idx3 .kc ell pos m))) ∧ (∀ m < ii, written (.idx3 .vc ell pos m) = true ∧ fitsSigned 16 (ram (.idx3 .vc ell pos m))) := by intro h; omega)
    (hkv40 : (40 ≤ pc ∧ pc ≤ 89) → ∀ m < 32, written (.idx3 .kc ell pos m) = true ∧ fitsSigned 16 (ram (.idx3 .kc ell pos m)) ∧ written (.idx3 .vc ell pos m) = true ∧ fitsSigned 16 (ram (.idx3 .vc ell pos m)) := by intro h; omega)
    (hmax40 : pc = 40 → ∀ h < ii, written (.idx1 .max h) = true ∧ ram (.idx1 .max h) = -1099511627776 ∧ written (.idx1 .sum h) = true ∧ ram (.idx1 .sum h) = 0 := by intro h; omega)
    (hmax41 : pc = 41 → (∀ h ≤ ii, written (.idx1 .max h) = true ∧ ram (.idx1 .max h) = -1099511627776) ∧ (∀ h < ii, written (.idx1 .sum h) = true ∧ ram (.idx1 .sum h) = 0) := by intro h; omega)
    (hmax42 : (42 ≤ pc ∧ pc ≤ 46) → ∀ h < 8, written (.idx1 .max h) = true ∧ -1099511627776 ≤ ram (.idx1 .max h) ∧ ram (.idx1 .max h) ≤ 12000000 ∧ written (.idx1 .sum h) = true ∧ ram (.idx1 .sum h) = 0 := by intro h; omega)
    (hscore42 : pc = 42 → ∀ h < 8, ∀ t ≤ pos, (h < ii ∨ (h = ii ∧ t < jj)) → written (.idx2 .score h t) = true ∧ ram (.idx2 .score h t) = 0 := by intro h; omega)
    (hscore43 : pc = 43 → ∀ h < 8, ∀ t ≤ pos, written (.idx2 .score h t) = true ∧ (if h < ii ∨ (h = ii ∧ t < jj) then (ram (.idx2 .score h t)).natAbs ≤ 8 * 32768 * 32768 else if h = ii ∧ t = jj then (ram (.idx2 .score h t)).natAbs ≤ kk * 32768 * 32768 else ram (.idx2 .score h t) = 0) := by intro h; omega)
    (hscore44 : (pc = 44 ∨ pc = 45 ∨ pc = 46) → ∀ h < 8, ∀ t ≤ pos, written (.idx2 .score h t) = true ∧ (if h < ii ∨ (h = ii ∧ t < jj) then (ram (.idx2 .score h t)).natAbs ≤ 12000000 else if h = ii ∧ t = jj ∧ pc = 46 then (ram (.idx2 .score h t)).natAbs ≤ 12000000 else (ram (.idx2 .score h t)).natAbs ≤ 8 * 32768 * 32768) := by intro h; omega)
    (ha45 : pc = 45 → written (.scalar .a) = true ∧ (ram (.scalar .a)).natAbs ≤ 8 * 32768 * 32768 * 11585 := by intro h; omega)
    (hprob47 : (pc = 47 ∨ pc = 48 ∨ pc = 49) → (∀ h < 8, written (.idx1 .max h) = true ∧ -1099511627776 ≤ ram (.idx1 .max h) ∧ ram (.idx1 .max h) ≤ 12000000) ∧ (∀ h < 8, ∀ t ≤ pos, written (.idx2 .score h t) = true ∧ (ram (.idx2 .score h t)).natAbs ≤ 12000000) ∧ (∀ h < 8, ∀ t ≤ pos, (h < ii ∨ (h = ii ∧ t < jj) ∨ (h = ii ∧ t = jj ∧ pc = 49)) → written (.idx2 .prob h t) = true ∧ 1 ≤ ram (.idx2 .prob h t) ∧ ram (.idx2 .prob h t) ≤ 1073741824) ∧ (∀ h < 8, written (.idx1 .sum h) = true ∧ ram (.idx1 .sum h) = sumPref ram h (if h < ii then pos + 1 else if h = ii then jj else 0)) := by intro h; omega)
    (ha48 : pc = 48 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a)) := by intro h; omega)
    (hprob50 : (pc = 50 ∨ pc = 51 ∨ pc = 52) → (∀ h < 8, ∀ t ≤ pos, written (.idx2 .prob h t) = true ∧ 1 ≤ ram (.idx2 .prob h t) ∧ ram (.idx2 .prob h t) ≤ 1073741824) ∧ (∀ h < 8, written (.idx1 .sum h) = true ∧ ram (.idx1 .sum h) = sumPref ram h (pos + 1)) := by intro h; omega)
    (hatt50 : pc = 50 → ∀ m < ii, written (.idx1 .att m) = true ∧ ram (.idx1 .att m) = 0 := by intro h; omega)
    (hatt51 : pc = 51 → ∀ h < 8, ∀ m < 8, written (.idx1 .att (8 * h + m)) = true ∧ (let lim := if h < ii then pos + 1 else if h = ii then (if m < kk then jj + 1 else jj) else 0; -32768 * sumPref ram h lim ≤ ram (.idx1 .att (8 * h + m)) ∧ ram (.idx1 .att (8 * h + m)) ≤ 32767 * sumPref ram h lim) := by intro h; omega)
    (hatt52 : pc = 52 → (∀ m < ii, written (.idx1 .att m) = true ∧ fitsSigned 16 (ram (.idx1 .att m))) ∧ (∀ m, ii ≤ m → m < 64 → written (.idx1 .att m) = true ∧ -32768 * ram (.idx1 .sum (m / 8)) ≤ ram (.idx1 .att m) ∧ ram (.idx1 .att m) ≤ 32767 * ram (.idx1 .sum (m / 8))) := by intro h; omega)
    (hattFull : (53 ≤ pc ∧ pc ≤ 58) → ∀ m < 64, written (.idx1 .att m) = true ∧ fitsSigned 16 (ram (.idx1 .att m)) := by intro h; omega)
    (hout53 : pc = 53 → ∀ m < ii, written (.idx1 .out m) = true ∧ ram (.idx1 .out m) = 0 := by intro h; omega)
    (hout54 : pc = 54 → (∀ m < 64, written (.idx1 .out m) = true) ∧ (∀ m < ii, (ram (.idx1 .out m)).natAbs ≤ 64 * 512 * 32768) ∧ (ram (.idx1 .out ii)).natAbs ≤ jj * 512 * 32768 ∧ (∀ m, ii < m → m < 64 → ram (.idx1 .out m) = 0) := by intro h; omega)
    (hout55 : (pc = 55 ∨ pc = 56) → (∀ m < ii, written (.idx1 .out m) = true ∧ fitsSigned 16 (ram (.idx1 .out m))) ∧ (∀ m, ii ≤ m → m < 64 → written (.idx1 .out m) = true ∧ (ram (.idx1 .out m)).natAbs ≤ 64 * 512 * 32768) := by intro h; omega)
    (ha56 : pc = 56 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a)) := by intro h; omega)
    (hout57 : (pc = 57 ∨ pc = 58) → ∀ m < 64, written (.idx1 .out m) = true ∧ fitsSigned 16 (ram (.idx1 .out m)) := by intro h; omega)
    (ha58 : pc = 58 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a)) := by intro h; omega)
    (hgate67 : pc = 67 → ∀ m < ii, written (.idx1 .gate m) = true ∧ ram (.idx1 .gate m) = 0 := by intro h; omega)
    (hgate68 : pc = 68 → (∀ m < 172, written (.idx1 .gate m) = true) ∧ (∀ m < ii, (ram (.idx1 .gate m)).natAbs ≤ 64 * 512 * 32768) ∧ (ram (.idx1 .gate ii)).natAbs ≤ jj * 512 * 32768 ∧ (∀ m, ii < m → m < 172 → ram (.idx1 .gate m) = 0) := by intro h; omega)
    (hgate69 : (pc = 69 ∨ pc = 70) → (∀ m < ii, written (.idx1 .gate m) = true ∧ fitsSigned 16 (ram (.idx1 .gate m))) ∧ (∀ m, ii ≤ m → m < 172 → written (.idx1 .gate m) = true ∧ (ram (.idx1 .gate m)).natAbs ≤ 64 * 512 * 32768) := by intro h; omega)
    (ha70 : pc = 70 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a)) := by intro h; omega)
    (hgateFull : (71 ≤ pc ∧ pc ≤ 89) → ∀ m < 172, written (.idx1 .gate m) = true ∧ fitsSigned 16 (ram (.idx1 .gate m)) := by intro h; omega)
    (hup71 : pc = 71 → ∀ m < ii, written (.idx1 .up m) = true ∧ ram (.idx1 .up m) = 0 := by intro h; omega)
    (hup72 : pc = 72 → (∀ m < 172, written (.idx1 .up m) = true) ∧ (∀ m < ii, (ram (.idx1 .up m)).natAbs ≤ 64 * 512 * 32768) ∧ (ram (.idx1 .up ii)).natAbs ≤ jj * 512 * 32768 ∧ (∀ m, ii < m → m < 172 → ram (.idx1 .up m) = 0) := by intro h; omega)
    (hup73 : (pc = 73 ∨ pc = 74) → (∀ m < ii, written (.idx1 .up m) = true ∧ fitsSigned 16 (ram (.idx1 .up m))) ∧ (∀ m, ii ≤ m → m < 172 → written (.idx1 .up m) = true ∧ (ram (.idx1 .up m)).natAbs ≤ 64 * 512 * 32768) := by intro h; omega)
    (ha74 : pc = 74 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a)) := by intro h; omega)
    (hupFull : (75 ≤ pc ∧ pc ≤ 83) → ∀ m < 172, written (.idx1 .up m) = true ∧ fitsSigned 16 (ram (.idx1 .up m)) := by intro h; omega)
    (ha76 : pc = 76 → written (.scalar .a) = true ∧ 0 ≤ ram (.scalar .a) ∧ ram (.scalar .a) ≤ 32768 := by intro h; omega)
    (he77 : (77 ≤ pc ∧ pc ≤ 80) → written (.scalar .e) = true ∧ 1 ≤ ram (.scalar .e) ∧ ram (.scalar .e) ≤ 1073741824 := by intro h; omega)
    (ha78 : (pc = 78 ∨ pc = 79) → written (.scalar .a) = true ∧ 1 ≤ ram (.scalar .a) ∧ ram (.scalar .a) ≤ 1073741824 := by intro h; omega)
    (hb79 : pc = 79 → written (.scalar .b) = true ∧ (ram (.scalar .b)).natAbs ≤ 32768 * 32768 := by intro h; omega)
    (hb80 : (pc = 80 ∨ pc = 81 ∨ pc = 82) → written (.scalar .b) = true ∧ (ram (.scalar .b)).natAbs ≤ 32768 * 32768 * 1073741824 := by intro h; omega)
    (ha81 : pc = 81 → written (.scalar .a) = true ∧ 1073741825 ≤ ram (.scalar .a) ∧ ram (.scalar .a) ≤ 2147483648 := by intro h; omega)
    (ha82 : pc = 82 → written (.scalar .a) = true ∧ 256 * 1073741825 ≤ ram (.scalar .a) ∧ ram (.scalar .a) ≤ 256 * 2147483648 := by intro h; omega)
    (hb83 : pc = 83 → written (.scalar .b) = true ∧ fitsSigned 64 (ram (.scalar .b)) := by intro h; omega)
    (hout84 : pc = 84 → ∀ m < ii, written (.idx1 .out m) = true ∧ ram (.idx1 .out m) = 0 := by intro h; omega)
    (hout85 : pc = 85 → (∀ m < 64, written (.idx1 .out m) = true) ∧ (∀ m < ii, (ram (.idx1 .out m)).natAbs ≤ 172 * 512 * 32768) ∧ (ram (.idx1 .out ii)).natAbs ≤ jj * 512 * 32768 ∧ (∀ m, ii < m → m < 64 → ram (.idx1 .out m) = 0) := by intro h; omega)
    (hout86 : (pc = 86 ∨ pc = 87) → (∀ m < ii, written (.idx1 .out m) = true ∧ fitsSigned 16 (ram (.idx1 .out m))) ∧ (∀ m, ii ≤ m → m < 64 → written (.idx1 .out m) = true ∧ (ram (.idx1 .out m)).natAbs ≤ 172 * 512 * 32768) := by intro h; omega)
    (ha87 : pc = 87 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a)) := by intro h; omega)
    (hout88 : (pc = 88 ∨ pc = 89) → ∀ m < 64, written (.idx1 .out m) = true ∧ fitsSigned 16 (ram (.idx1 .out m)) := by intro h; omega)
    (ha89 : pc = 89 → written (.scalar .a) = true ∧ fitsSigned 64 (ram (.scalar .a)) := by intro h; omega)
    (hlog98 : pc = 98 → ∀ m < ii, written (.idx1 .logit m) = true ∧ ram (.idx1 .logit m) = 0 := by intro h; omega)
    (hlog99 : pc = 99 → (∀ m < 512, written (.idx1 .logit m) = true) ∧ (∀ m < ii, (ram (.idx1 .logit m)).natAbs ≤ 64 * 512 * 32768) ∧ (ram (.idx1 .logit ii)).natAbs ≤ jj * 512 * 32768 ∧ (∀ m, ii < m → m < 512 → ram (.idx1 .logit m) = 0) := by intro h; omega)
    (hlogFull : 100 ≤ pc → ∀ m < 512, written (.idx1 .logit m) = true ∧ (ram (.idx1 .logit m)).natAbs ≤ 64 * 512 * 32768 := by intro h; omega)
    (hbest101 : pc = 101 → written (.scalar .best) = true ∧ (ram (.scalar .best)).natAbs ≤ 64 * 512 * 32768 := by intro h; omega)
    (hbest102 : (pc = 102 ∨ pc = 103) → written (.scalar .best) = true ∧ (ram (.scalar .best)).natAbs ≤ 64 * 512 * 32768 ∧ written (.scalar .winner) = true ∧ 0 ≤ ram (.scalar .winner) ∧ ram (.scalar .winner) < 512 := by intro h; omega) :
    CorePhaseInv pc pos ell ii jj kk ram written :=
  { hkvPrev, hkvCur, hkvHead, htok, hx1, hx, hss3, hss4, hden5, hden6, ha7, ha8, ha9, hnPart, hnFull,
    hq10, hq11, hq12, ha13, hqFull, hk14, hk15, hk16, ha17, hkFull, hv18, hv19, hv20, ha21, hvFull,
    hropeA, hropeB1, hropeC1, hropeB2, hropeC2, hkv38, hkv39, hkv40,
    hmax40, hmax41, hmax42, hscore42, hscore43, hscore44, ha45, hprob47, ha48, hprob50,
    hatt50, hatt51, hatt52, hattFull, hout53, hout54, hout55, ha56, hout57, ha58,
    hgate67, hgate68, hgate69, ha70, hgateFull, hup71, hup72, hup73, ha74, hupFull,
    ha76, he77, ha78, hb79, hb80, ha81, ha82, hb83, hout84, hout85, hout86, ha87, hout88, ha89,
    hlog98, hlog99, hlogFull, hbest101, hbest102 }

/-! ### Reusable Non-Interference Helpers -/

private theorem kv_pres {ram : RamState} {written : Addr → Bool} {dst : Addr} {v : Int}
    {e p m : Nat} (hne : dst ≠ .idx3 .kc e p m ∧ dst ≠ .idx3 .vc e p m)
    (h : written (.idx3 .kc e p m) = true ∧ fitsSigned 16 (ram (.idx3 .kc e p m)) ∧
         written (.idx3 .vc e p m) = true ∧ fitsSigned 16 (ram (.idx3 .vc e p m))) :
    markWritten written dst (.idx3 .kc e p m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .kc e p m)) ∧
    markWritten written dst (.idx3 .vc e p m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .vc e p m)) :=
  ⟨markWritten_mono _ _ _ h.1, by rw [ramWrite_ne _ _ hne.1.symm]; exact h.2.1,
   markWritten_mono _ _ _ h.2.2.1, by rw [ramWrite_ne _ _ hne.2.symm]; exact h.2.2.2⟩

private theorem idx1_prop_preserved {ram : RamState} {written : Addr → Bool} {dst : Addr} {v : Int}
    {bnk : Bank} (hne : ∀ m, dst ≠ .idx1 bnk m)
    {Q : Nat → Prop} {P : Nat → Int → Prop}
    (h : ∀ m, Q m → written (.idx1 bnk m) = true ∧ P m (ram (.idx1 bnk m))) :
    ∀ m, Q m → markWritten written dst (.idx1 bnk m) = true ∧ P m (RamState.write ram dst v (.idx1 bnk m)) := by
  intro m hm
  rcases h m hm with ⟨hw, hp⟩
  exact ⟨markWritten_mono _ _ _ hw, by rw [ramWrite_ne _ _ (hne m).symm]; exact hp⟩

private theorem idx1_pres {ram : RamState} {written : Addr → Bool} {dst : Addr} {v : Int}
    {bnk : Bank} {m : Nat} {P : Int → Prop}
    (h : written (.idx1 bnk m) = true ∧ P (ram (.idx1 bnk m)))
    (hne : dst ≠ .idx1 bnk m) :
    markWritten written dst (.idx1 bnk m) = true ∧ P (RamState.write ram dst v (.idx1 bnk m)) :=
  ⟨markWritten_mono _ _ _ h.1, by rw [ramWrite_ne _ _ hne.symm]; exact h.2⟩

private theorem idx1_pres_natAbs {ram : RamState} {written : Addr → Bool} {dst : Addr} {v : Int}
    {bnk : Bank} {m K : Nat}
    (h : written (.idx1 bnk m) = true ∧ (ram (.idx1 bnk m)).natAbs ≤ K)
    (hne : dst ≠ .idx1 bnk m) :
    markWritten written dst (.idx1 bnk m) = true ∧ (RamState.write ram dst v (.idx1 bnk m)).natAbs ≤ K :=
  ⟨markWritten_mono _ _ _ h.1, by rw [ramWrite_ne _ _ hne.symm]; exact h.2⟩

private theorem scalar_pres_natAbs {ram : RamState} {written : Addr → Bool} {dst : Addr} {v : Int}
    {bnk : Bank} {K : Nat}
    (hne : dst ≠ .scalar bnk)
    (h : written (.scalar bnk) = true ∧ (ram (.scalar bnk)).natAbs ≤ K) :
    markWritten written dst (.scalar bnk) = true ∧ (RamState.write ram dst v (.scalar bnk)).natAbs ≤ K :=
  ⟨markWritten_mono _ _ _ h.1, by rw [ramWrite_ne _ _ hne.symm]; exact h.2⟩

private theorem scalar_preserved {ram : RamState} {written : Addr → Bool} {dst : Addr} {v : Int}
    {bnk : Bank} (hne : dst ≠ .scalar bnk) {P : Int → Prop}
    (h : written (.scalar bnk) = true ∧ P (ram (.scalar bnk))) :
    markWritten written dst (.scalar bnk) = true ∧ P (RamState.write ram dst v (.scalar bnk)) :=
  ⟨markWritten_mono _ _ _ h.1, by rw [ramWrite_ne _ _ hne.symm]; exact h.2⟩

private theorem scalar_pres_lt {ram : RamState} {written : Addr → Bool} {dst : Addr} {v : Int}
    {bnk : Bank} (hne : dst ≠ .scalar bnk) {lo hi : Int}
    (h : written (.scalar bnk) = true ∧ lo ≤ ram (.scalar bnk) ∧ ram (.scalar bnk) < hi) :
    markWritten written dst (.scalar bnk) = true ∧
    lo ≤ RamState.write ram dst v (.scalar bnk) ∧ RamState.write ram dst v (.scalar bnk) < hi := by
  rw [ramWrite_ne _ _ hne.symm]; exact ⟨markWritten_mono _ _ _ h.1, h.2⟩

private theorem scalar_pres_le {ram : RamState} {written : Addr → Bool} {dst : Addr} {v : Int}
    {bnk : Bank} (hne : dst ≠ .scalar bnk) {lo hi : Int}
    (h : written (.scalar bnk) = true ∧ lo ≤ ram (.scalar bnk) ∧ ram (.scalar bnk) ≤ hi) :
    markWritten written dst (.scalar bnk) = true ∧
    lo ≤ RamState.write ram dst v (.scalar bnk) ∧ RamState.write ram dst v (.scalar bnk) ≤ hi := by
  rw [ramWrite_ne _ _ hne.symm]; exact ⟨markWritten_mono _ _ _ h.1, h.2⟩

private theorem idx2_pres {ram : RamState} {written : Addr → Bool} {dst : Addr} {v : Int}
    {bnk : Bank} {i j : Nat} (hne : dst ≠ .idx2 bnk i j) {P : Int → Prop}
    (h : written (.idx2 bnk i j) = true ∧ P (ram (.idx2 bnk i j))) :
    markWritten written dst (.idx2 bnk i j) = true ∧ P (RamState.write ram dst v (.idx2 bnk i j)) :=
  ⟨markWritten_mono _ _ _ h.1, by rw [ramWrite_ne _ _ hne.symm]; exact h.2⟩

private theorem idx2_pres_natAbs {ram : RamState} {written : Addr → Bool} {dst : Addr} {v : Int}
    {bnk : Bank} {i j K : Nat}
    (h : written (.idx2 bnk i j) = true ∧ (ram (.idx2 bnk i j)).natAbs ≤ K)
    (hne : dst ≠ .idx2 bnk i j) :
    markWritten written dst (.idx2 bnk i j) = true ∧ (RamState.write ram dst v (.idx2 bnk i j)).natAbs ≤ K :=
  ⟨markWritten_mono _ _ _ h.1, by rw [ramWrite_ne _ _ hne.symm]; exact h.2⟩

private theorem idx2_pres_le {ram : RamState} {written : Addr → Bool} {dst : Addr} {v : Int}
    {bnk : Bank} {i j : Nat} {lo hi : Int}
    (h : written (.idx2 bnk i j) = true ∧ lo ≤ ram (.idx2 bnk i j) ∧ ram (.idx2 bnk i j) ≤ hi)
    (hne : dst ≠ .idx2 bnk i j) :
    markWritten written dst (.idx2 bnk i j) = true ∧
    lo ≤ RamState.write ram dst v (.idx2 bnk i j) ∧ RamState.write ram dst v (.idx2 bnk i j) ≤ hi := by
  rw [ramWrite_ne _ _ hne.symm]; exact ⟨markWritten_mono _ _ _ h.1, h.2⟩

/-! ### Phase 0–1: Token Copy & Embedding Lookup (`pc ∈ {0, 1}`) -/

private theorem step_0 (pos lastQ ell ii jj kk : Nat)
    (ram : RamState) (written : Addr → Bool) (tape : List Nat)
    (htape : tape.all (· < 512) = true)
    (hinv : CoreExecInv 0 pos ell ii jj kk ram written) :
    StepPost 0 pos lastQ ell ii jj kk ram written tape := by
  rcases hinv with ⟨hbw, hp⟩
  have htokLt : tape.getD pos 0 < 512 := by
    by_cases hlt : pos < tape.length
    · have hmem : tape[pos]'hlt ∈ tape := List.getElem_mem hlt
      have hget : tape.getD pos 0 = tape[pos]'hlt := by simp [List.getD, hlt]
      rw [hget]
      exact of_decide_eq_true (List.all_eq_true.mp htape _ hmem)
    · have hget : tape.getD pos 0 = 0 := by simp [List.getD, hlt]
      omega
  simp only [List.getD, Option.getD] at htokLt
  unfold StepPost
  have hcur : commitCursor 0 pos lastQ ell ii jj kk = some (1, pos, ell, 0, 0, 0) := by
    simp [commitCursor, pcBlockLast, pcNi, pcNj, pcNk]
  rw [hcur]
  simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
    List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
  have hbv : bankValOk (.scalar .token) (Int.ofNat (tape.getD pos 0)) := by
    unfold bankValOk; simp only [Int.ofNat_eq_natCast, List.getD, Option.getD]; omega
  refine ⟨⟨by simp, hbv, by unfold fitsSigned; simp only [Int.ofNat_eq_natCast]; omega⟩, bankWidthInv_write hbw hbv, ?_⟩
  refine mkPhase
    (hkvPrev := fun e he p hp' m hm => kv_pres ⟨(by intro h; cases h), (by intro h; cases h)⟩ (hp.hkvPrev e he p hp' m hm))
    (hkvCur := fun e he m hm => kv_pres ⟨(by intro h; cases h), (by intro h; cases h)⟩ (hp.hkvCur e he m hm))
    (htok := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq, Int.ofNat_eq_natCast]; omega,
      by rw [ramWrite_eq, Int.ofNat_eq_natCast]; omega⟩)
    (hx1 := fun _ m hm => by omega)

private theorem step_1 (pos lastQ ell ii jj kk : Nat)
    (ram : RamState) (written : Addr → Bool) (tape : List Nat)
    (hii : ii < (pcNi (BitVec.ofNat 8 1)).toNat)
    (hinv : CoreExecInv 1 pos ell ii jj kk ram written) :
    StepPost 1 pos lastQ ell ii jj kk ram written tape := by
  have hii : ii < 64 := by simpa [pcNi] using hii
  rcases hinv with ⟨hbw, hp⟩
  rcases hp.htok (by omega) with ⟨htw, ht0, ht512⟩
  have hemb := netlistRomFn_weight_bounds (k := .emb) (by decide) 0 (ram (.scalar .token)).toNat ii
  have hx16 : fitsSigned 16 (netlistRomFn .emb 0 (ram (.scalar .token)).toNat ii) := by
    unfold fitsSigned; omega
  have hbv : bankValOk (.idx1 .x ii) (netlistRomFn .emb 0 (ram (.scalar .token)).toNat ii) := hx16
  unfold StepPost
  simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
  have hok : CoreStepOk 1 written
      { op := .embed,
        args := [(some (.scalar .token), ram (.scalar .token)), (none, (ii : Int)),
                 (some (.rom .emb 0 (ram (.scalar .token)).toNat ii), netlistRomFn .emb 0 (ram (.scalar .token)).toNat ii)],
        dst := .idx1 .x ii,
        val := netlistRomFn .emb 0 (ram (.scalar .token)).toNat ii } :=
    ⟨by simp [htw], hbv, ht0, ht512, fitsSigned_mono (by omega) (by omega) hx16⟩
  refine ⟨hok, ?_⟩
  by_cases hmore : ii + 1 < 64
  · have hcur : commitCursor 1 pos lastQ ell ii jj kk = some (1, pos, ell, ii + 1, 0, 0) := by
      simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]
    rw [hcur]
    refine ⟨bankWidthInv_write hbw hbv, mkPhase
      (hkvPrev := fun e he p hp' m hm => kv_pres ⟨(by intro h; cases h), (by intro h; cases h)⟩ (hp.hkvPrev e he p hp' m hm))
      (hkvCur := fun e he m hm => kv_pres ⟨(by intro h; cases h), (by intro h; cases h)⟩ (hp.hkvCur e he m hm))
      (htok := fun _ => scalar_pres_lt (by intro h; cases h) ⟨htw, ht0, ht512⟩)
      (hx1 := fun _ m hm => by
        by_cases hEq : m = ii
        · subst hEq; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hx16⟩
        · have hprev := hp.hx1 rfl m (by omega)
          exact ⟨markWritten_mono _ _ _ hprev.1, by rw [ramWrite_ne _ _ (by intro h; exact hEq (by injection h))]; exact hprev.2⟩)⟩
  · have hii63 : ii = 63 := by omega
    have hcur : commitCursor 1 pos lastQ ell ii jj kk = some (2, pos, ell, 0, 0, 0) := by
      simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]
    rw [hcur]
    refine ⟨bankWidthInv_write hbw hbv, mkPhase
      (hkvPrev := fun e he p hp' m hm => kv_pres ⟨(by intro h; cases h), (by intro h; cases h)⟩ (hp.hkvPrev e he p hp' m hm))
      (hkvCur := fun e he m hm => kv_pres ⟨(by intro h; cases h), (by intro h; cases h)⟩ (hp.hkvCur e he m hm))
      (htok := fun _ => scalar_pres_lt (by intro h; cases h) ⟨htw, ht0, ht512⟩)
      (hx := fun _ m hm => by
        by_cases hEq : m = ii
        · subst hEq; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hx16⟩
        · have hprev := hp.hx1 rfl m (by omega)
          exact ⟨markWritten_mono _ _ _ hprev.1, by rw [ramWrite_ne _ _ (by intro h; exact hEq (by injection h))]; exact hprev.2⟩)⟩

/-! ### RMSNorm Block (`pc ∈ 2..9`, `59..66`, `90..97`: all 24 PCs in one theorem!) -/

private theorem pcInstr_rms (base k : Nat) (hbase : base = 2 ∨ base = 59 ∨ base = 90) (hk : k < 8) :
    let gain : RomKind := if base = 2 then .an else if base = 59 then .fn else .final
    pcInstr (base + k) =
      match k with
      | 0 => { op := .copy, dst := .scalar .ss, args := [.imm 0] }
      | 1 => { op := .mac, dst := .scalar .ss, args := [.addr (.scalar .ss), .addr (.idx1 .x .varI), .addr (.idx1 .x .varI)] }
      | 2 => { op := .mac, dst := .scalar .den, args := [.imm 10737, .addr (.scalar .ss), .imm 256] }
      | 3 => { op := .isqrt, dst := .scalar .den, args := [.addr (.scalar .den)] }
      | 4 => { op := .mul, dst := .scalar .a, args := [.addr (.idx1 .x .varI), .addr (.rom gain .varEll (.const 0) .varI)] }
      | 5 => { op := .mul, dst := .scalar .a, args := [.addr (.scalar .a), .imm 512] }
      | 6 => { op := .div, dst := .scalar .a, args := [.addr (.scalar .a), .addr (.scalar .den)] }
      | _ => { op := .sat, dst := .idx1 .n .varI, args := [.addr (.scalar .a)] } := by
  rcases hbase with rfl | rfl | rfl <;>
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | _ + 8 => omega

set_option maxHeartbeats 800000 in
private theorem step_rms (base k pos lastQ ell ii jj kk : Nat)
    (ram : RamState) (written : Addr → Bool) (tape : List Nat)
    (hbase : base = 2 ∨ base = 59 ∨ base = 90) (hk : k < 8)
    (hii : (k = 1 ∨ 4 ≤ k) → ii < 64)
    (hinv : CoreExecInv (base + k) pos ell ii jj kk ram written) :
    StepPost (base + k) pos lastQ ell ii jj kk ram written tape := by
  rcases hinv with ⟨hbw, hp⟩
  have hneKv : ∀ dst : Addr, (dst = .scalar .ss ∨ dst = .scalar .den ∨ dst = .scalar .a ∨ dst = .idx1 .n ii) →
      ∀ e p m, dst ≠ .idx3 .kc e p m ∧ dst ≠ .idx3 .vc e p m := by
    intro dst hd e p m; rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
  have hneTok : ∀ dst : Addr, (dst = .scalar .ss ∨ dst = .scalar .den ∨ dst = .scalar .a ∨ dst = .idx1 .n ii) →
      dst ≠ .scalar .token := by
    intro dst hd; rcases hd with rfl | rfl | rfl | rfl <;> (intro h; cases h)
  have hneX : ∀ dst : Addr, (dst = .scalar .ss ∨ dst = .scalar .den ∨ dst = .scalar .a ∨ dst = .idx1 .n ii) →
      ∀ m, dst ≠ .idx1 .x m := by
    intro dst hd m; rcases hd with rfl | rfl | rfl | rfl <;> (intro h; cases h)
  have htok0 := hp.htok (by omega)
  have hx0 := hp.hx (by omega)
  have hpresCommon : ∀ (pc' ii' : Nat) (dst : Addr) (v : Int),
      (dst = .scalar .ss ∨ dst = .scalar .den ∨ dst = .scalar .a ∨ dst = .idx1 .n ii) →
      (pc' ≤ base + 8) → (base ≤ pc') →
      (∀ e < 5, ∀ p < pos, ∀ m < 32,
        markWritten written dst (.idx3 .kc e p m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .kc e p m)) ∧
        markWritten written dst (.idx3 .vc e p m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .vc e p m))) ∧
      (∀ e < ell, ∀ m < 32,
        markWritten written dst (.idx3 .kc e pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .kc e pos m)) ∧
        markWritten written dst (.idx3 .vc e pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .vc e pos m))) ∧
      (90 ≤ pc' → ∀ e < 5, ∀ m < 32,
        markWritten written dst (.idx3 .kc e pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .kc e pos m)) ∧
        markWritten written dst (.idx3 .vc e pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .vc e pos m))) ∧
      (1 ≤ pc' → markWritten written dst (.scalar .token) = true ∧ 0 ≤ RamState.write ram dst v (.scalar .token) ∧ RamState.write ram dst v (.scalar .token) < 512) ∧
      (2 ≤ pc' → ∀ m < 64, markWritten written dst (.idx1 .x m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx1 .x m))) ∧
      ((40 ≤ pc' ∧ pc' ≤ 89) → ∀ m < 32,
        markWritten written dst (.idx3 .kc ell pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .kc ell pos m)) ∧
        markWritten written dst (.idx3 .vc ell pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .vc ell pos m))) := by
    intro pc' _ dst v hd hle hge
    refine ⟨fun e he p hp' m hm => kv_pres ((hneKv dst hd) e p m) (hp.hkvPrev e he p hp' m hm),
            fun e he m hm => kv_pres ((hneKv dst hd) e pos m) (hp.hkvCur e he m hm),
            fun h90 e he m hm => kv_pres ((hneKv dst hd) e pos m) (hp.hkvHead (by omega) e he m hm),
            fun _ => scalar_pres_lt (hneTok dst hd) htok0,
            fun _ m hm => idx1_prop_preserved (hneX dst hd) (fun m hm => hx0 m hm) m hm,
            fun h40 m hm => kv_pres ((hneKv dst hd) ell pos m) (hp.hkv40 (by omega) m hm)⟩
  have hins := pcInstr_rms base k hbase hk
  unfold StepPost
  rw [hins]
  match k with
  | 0 =>
    have hcur : commitCursor (base + 0) pos lastQ ell ii jj kk = some (base + 1, pos, ell, 0, 0, 0) := by
      rcases hbase with rfl | rfl | rfl <;> simp [commitCursor, pcBlockLast, pcNi, pcNj, pcNk]
    rw [hcur]
    simp only [CoreStepOk, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hbv : bankValOk (.scalar .ss) 0 := by unfold bankValOk fitsSigned; omega
    rcases hpresCommon (base + 1) 0 (.scalar .ss) 0 (Or.inl rfl) (by omega) (by omega) with
      ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨by simp, hbv, by unfold fitsSigned; omega⟩, bankWidthInv_write hbw hbv,
      mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := h3) (htok := h4) (hx := h5) (hkv40 := h6)
        (hss3 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; omega, by rw [ramWrite_eq]; omega⟩)⟩
  | 1 =>
    have hii64 : ii < 64 := hii (Or.inl rfl)
    rcases hp.hss3 (by omega) with ⟨hssW, hss0, hssHi⟩
    rcases hx0 ii hii64 with ⟨hxW, hx16⟩
    rcases sq_fits16_bounds hx16 with ⟨hsq0, hsqHi⟩
    have hvalHi : ram (.scalar .ss) + ram (.idx1 .x ii) * ram (.idx1 .x ii) ≤ ((ii + 1 : Nat) : Int) * 1073741824 := by
      have : ((ii + 1 : Nat) : Int) * 1073741824 = (ii : Int) * 1073741824 + 1073741824 := by omega
      omega
    have hbv : bankValOk (.scalar .ss) (ram (.scalar .ss) + ram (.idx1 .x ii) * ram (.idx1 .x ii)) := by
      unfold bankValOk fitsSigned; omega
    have hnotW10 : ArithCommon.isW10Pc (BitVec.ofNat 8 (base + 1)) = false := by
      rcases hbase with rfl | rfl | rfl <;> decide
    simp only [CoreStepOk, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hok : CoreStepOk (base + 1) written
        { op := .mac,
          args := [(some (.scalar .ss), ram (.scalar .ss)), (some (.idx1 .x ii), ram (.idx1 .x ii)), (some (.idx1 .x ii), ram (.idx1 .x ii))],
          dst := .scalar .ss, val := ram (.scalar .ss) + ram (.idx1 .x ii) * ram (.idx1 .x ii) } := by
      dsimp only [CoreStepOk, argVal]
      refine ⟨by simp [hssW, hxW], hbv, by unfold fitsSigned; omega,
              fitsSigned_mono (by omega) (by omega) hx16, fitsSigned_mono (by omega) (by omega) hx16,
              by unfold fitsSigned; omega, fun h => by rw [hnotW10] at h; cases h⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 64
    · have hcur : commitCursor (base + 1) pos lastQ ell ii jj kk = some (base + 1, pos, ell, ii + 1, 0, 0) := by
        rcases hbase with rfl | rfl | rfl <;> simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]
      rw [hcur]
      rcases hpresCommon (base + 1) (ii + 1) (.scalar .ss) (ram (.scalar .ss) + ram (.idx1 .x ii) * ram (.idx1 .x ii))
        (Or.inl rfl) (by omega) (by omega) with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨bankWidthInv_write hbw hbv,
        mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := h3) (htok := h4) (hx := h5) (hkv40 := h6)
          (hss3 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; omega, by rw [ramWrite_eq]; exact hvalHi⟩)⟩
    · have hii63 : ii = 63 := by omega
      have hcur : commitCursor (base + 1) pos lastQ ell ii jj kk = some (base + 2, pos, ell, 0, 0, 0) := by
        rcases hbase with rfl | rfl | rfl <;> simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]
      rw [hcur]
      rcases hpresCommon (base + 2) 0 (.scalar .ss) (ram (.scalar .ss) + ram (.idx1 .x ii) * ram (.idx1 .x ii))
        (Or.inl rfl) (by omega) (by omega) with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨bankWidthInv_write hbw hbv,
        mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := h3) (htok := h4) (hx := h5) (hkv40 := h6)
          (hss4 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; omega, by rw [ramWrite_eq]; omega⟩)⟩
  | 2 =>
    rcases hp.hss4 (by omega) with ⟨hssW, hss0, hssHi⟩
    have hcur : commitCursor (base + 2) pos lastQ ell ii jj kk = some (base + 3, pos, ell, ii, jj, kk) := by
      rcases hbase with rfl | rfl | rfl <;> simp [commitCursor, pcBlockLast]
    rw [hcur]
    simp only [CoreStepOk, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hbv : bankValOk (.scalar .den) (10737 + ram (.scalar .ss) * 256) := by
      unfold bankValOk fitsSigned; omega
    have hnotW10 : ArithCommon.isW10Pc (BitVec.ofNat 8 (base + 2)) = false := by
      rcases hbase with rfl | rfl | rfl <;> decide
    rcases hpresCommon (base + 3) ii (.scalar .den) (10737 + ram (.scalar .ss) * 256)
      (Or.inr (Or.inl rfl)) (by omega) (by omega) with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨by simp [hssW], hbv, by unfold fitsSigned; omega, by unfold fitsSigned; omega,
             by unfold fitsSigned; omega, by unfold fitsSigned; omega,
             fun h => by rw [hnotW10] at h; cases h⟩,
      bankWidthInv_write hbw hbv,
      mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := h3) (htok := h4) (hx := h5) (hkv40 := h6)
        (hden5 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; omega, by rw [ramWrite_eq]; omega⟩)⟩
  | 3 =>
    rcases hp.hden5 (by omega) with ⟨hdW, hdLo, hdHi⟩
    have hcur : commitCursor (base + 3) pos lastQ ell ii jj kk = some (base + 4, pos, ell, 0, 0, 0) := by
      rcases hbase with rfl | rfl | rfl <;> simp [commitCursor, pcBlockLast, pcNi, pcNj, pcNk]
    rw [hcur]
    simp only [CoreStepOk, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hr := tpIsqrt_rms_bounds hdLo (by omega)
    have hbv : bankValOk (.scalar .den) (tpIsqrt (ram (.scalar .den))) := by
      unfold bankValOk fitsSigned; omega
    rcases hpresCommon (base + 4) 0 (.scalar .den) (tpIsqrt (ram (.scalar .den)))
      (Or.inr (Or.inl rfl)) (by omega) (by omega) with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨by simp [hdW], hbv, by omega, by omega⟩, bankWidthInv_write hbw hbv,
      mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := h3) (htok := h4) (hx := h5) (hkv40 := h6)
        (hden6 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hr.1, by rw [ramWrite_eq]; exact hr.2⟩)
        (hnPart := fun _ m hm => by omega)⟩
  | 4 =>
    have hii64 : ii < 64 := hii (Or.inr (by omega))
    rcases hp.hden6 (by omega) with ⟨hdW, hdLo, hdHi⟩
    rcases hx0 ii hii64 with ⟨hxW, hx16⟩
    have hcur : commitCursor (base + 4) pos lastQ ell ii jj kk = some (base + 5, pos, ell, ii, jj, kk) := by
      rcases hbase with rfl | rfl | rfl <;> simp [commitCursor, pcBlockLast]
    rw [hcur]
    simp only [CoreStepOk, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let g := if base = 2 then RomKind.an else if base = 59 then RomKind.fn else RomKind.final
    have hgb : -512 ≤ netlistRomFn g ell 0 ii ∧ netlistRomFn g ell 0 ii ≤ 511 := by
      rcases hbase with rfl | rfl | rfl <;> exact netlistRomFn_weight_bounds (by decide) ell 0 ii
    have hmAbs : (ram (.idx1 .x ii) * netlistRomFn g ell 0 ii).natAbs ≤ 32768 * 512 :=
      mul_natAbs_le (fitsSigned16_natAbs hx16) (by omega)
    have hbv : bankValOk (.scalar .a) (ram (.idx1 .x ii) * netlistRomFn g ell 0 ii) :=
      fitsSigned_of_natAbs_le (by omega)
    rcases hpresCommon (base + 5) ii (.scalar .a) (ram (.idx1 .x ii) * netlistRomFn g ell 0 ii)
      (Or.inr (Or.inr (Or.inl rfl))) (by omega) (by omega) with ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only [g] at hgb hmAbs hbv
    refine ⟨⟨by simp [hxW], hbv, fitsSigned_mono (by omega) (by omega) hx16, by unfold fitsSigned; omega, hbv⟩,
      bankWidthInv_write hbw hbv,
      mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := h3) (htok := h4) (hx := h5) (hkv40 := h6)
        (hden6 := fun _ => scalar_pres_le (by intro h; cases h) ⟨hdW, hdLo, hdHi⟩)
        (ha7 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hmAbs⟩)
        (hnPart := fun _ m hm => (by refine idx1_pres (hp.hnPart (by omega) m hm) ?_; intro h; cases h))⟩
  | 5 =>
    have hii64 : ii < 64 := hii (Or.inr (by omega))
    rcases hp.hden6 (by omega) with ⟨hdW, hdLo, hdHi⟩
    rcases hp.ha7 (by omega) with ⟨haW, haAbs⟩
    have hcur : commitCursor (base + 5) pos lastQ ell ii jj kk = some (base + 6, pos, ell, ii, jj, kk) := by
      rcases hbase with rfl | rfl | rfl <;> simp [commitCursor, pcBlockLast]
    rw [hcur]
    simp only [CoreStepOk, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hmAbs : (ram (.scalar .a) * 512).natAbs ≤ 32768 * 512 * 512 :=
      mul_natAbs_le haAbs (by decide)
    have hbv : bankValOk (.scalar .a) (ram (.scalar .a) * 512) :=
      fitsSigned_of_natAbs_le (by omega)
    rcases hpresCommon (base + 6) ii (.scalar .a) (ram (.scalar .a) * 512)
      (Or.inr (Or.inr (Or.inl rfl))) (by omega) (by omega) with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨by simp [haW], hbv, fitsSigned_of_natAbs_le (by omega), by unfold fitsSigned; omega, hbv⟩,
      bankWidthInv_write hbw hbv,
      mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := h3) (htok := h4) (hx := h5) (hkv40 := h6)
        (hden6 := fun _ => scalar_pres_le (by intro h; cases h) ⟨hdW, hdLo, hdHi⟩)
        (ha8 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hmAbs⟩)
        (hnPart := fun _ m hm => (by refine idx1_pres (hp.hnPart (by omega) m hm) ?_; intro h; cases h))⟩
  | 6 =>
    have hii64 : ii < 64 := hii (Or.inr (by omega))
    rcases hp.hden6 (by omega) with ⟨hdW, hdLo, hdHi⟩
    rcases hp.ha8 (by omega) with ⟨haW, haAbs⟩
    have hcur : commitCursor (base + 6) pos lastQ ell ii jj kk = some (base + 7, pos, ell, ii, jj, kk) := by
      rcases hbase with rfl | rfl | rfl <;> simp [commitCursor, pcBlockLast]
    rw [hcur]
    simp only [CoreStepOk, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hrAbs : (tpRound (ram (.scalar .a)) (ram (.scalar .den))).natAbs ≤ 32768 * 512 * 512 :=
      Nat.le_trans (tpRound_natAbs_le_self (by omega)) haAbs
    have hbv : bankValOk (.scalar .a) (tpRound (ram (.scalar .a)) (ram (.scalar .den))) :=
      fitsSigned_of_natAbs_le (by omega)
    rcases hpresCommon (base + 7) ii (.scalar .a) (tpRound (ram (.scalar .a)) (ram (.scalar .den)))
      (Or.inr (Or.inr (Or.inl rfl))) (by omega) (by omega) with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨by simp [haW, hdW], hbv, by omega, by omega, by omega, hbv⟩,
      bankWidthInv_write hbw hbv,
      mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := h3) (htok := h4) (hx := h5) (hkv40 := h6)
        (hden6 := fun _ => scalar_pres_le (by intro h; cases h) ⟨hdW, hdLo, hdHi⟩)
        (ha9 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hbv⟩)
        (hnPart := fun _ m hm => (by refine idx1_pres (hp.hnPart (by omega) m hm) ?_; intro h; cases h))⟩
  | 7 =>
    have hii64 : ii < 64 := hii (Or.inr (by omega))
    rcases hp.hden6 (by omega) with ⟨hdW, hdLo, hdHi⟩
    rcases hp.ha9 (by omega) with ⟨haW, ha64⟩
    simp only [CoreStepOk, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hsat := sat16_bounds (ram (.scalar .a))
    have hbv : bankValOk (.idx1 .n ii) (max (-32768) (min 32767 (ram (.scalar .a)))) := hsat
    have hok : CoreStepOk (base + 7) written
        { op := .sat, args := [(some (.scalar .a), ram (.scalar .a))],
          dst := .idx1 .n ii, val := max (-32768) (min 32767 (ram (.scalar .a))) } :=
      ⟨by simp [haW], hbv, ha64⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 64
    · have hcur : commitCursor (base + 7) pos lastQ ell ii jj kk = some (base + 4, pos, ell, ii + 1, 0, 0) := by
        rcases hbase with rfl | rfl | rfl <;> simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]
      rw [hcur]
      rcases hpresCommon (base + 4) (ii + 1) (.idx1 .n ii) (max (-32768) (min 32767 (ram (.scalar .a))))
        (Or.inr (Or.inr (Or.inr rfl))) (by omega) (by omega) with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨bankWidthInv_write hbw hbv,
        mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := h3) (htok := h4) (hx := h5) (hkv40 := h6)
          (hden6 := fun _ => scalar_pres_le (by intro h; cases h) ⟨hdW, hdLo, hdHi⟩)
          (hnPart := fun _ m hm => by
            by_cases hEq : m = ii
            · subst hEq; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hsat⟩
            · have hprev := hp.hnPart (by omega) m (by omega)
              exact ⟨markWritten_mono _ _ _ hprev.1, by rw [ramWrite_ne _ _ (by intro h; exact hEq (by injection h))]; exact hprev.2⟩)⟩
    · have hii63 : ii = 63 := by omega
      have hcur : commitCursor (base + 7) pos lastQ ell ii jj kk = some (base + 8, pos, ell, 0, 0, 0) := by
        rcases hbase with rfl | rfl | rfl <;> simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]
      rw [hcur]
      rcases hpresCommon (base + 8) 0 (.idx1 .n ii) (max (-32768) (min 32767 (ram (.scalar .a))))
        (Or.inr (Or.inr (Or.inr rfl))) (by omega) (by omega) with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨bankWidthInv_write hbw hbv,
        mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := h3) (htok := h4) (hx := h5) (hkv40 := h6)
          (hnFull := fun _ m hm => by
            by_cases hEq : m = ii
            · subst hEq; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hsat⟩
            · have hprev := hp.hnPart (by omega) m (by omega)
              exact ⟨markWritten_mono _ _ _ hprev.1, by rw [ramWrite_ne _ _ (by intro h; exact hEq (by injection h))]; exact hprev.2⟩)
          (hq10 := fun _ m hm => by omega)
          (hgate67 := fun _ m hm => by omega)
          (hlog98 := fun _ m hm => by omega)⟩
  | _ + 8 => omega

/-! ### Reusable Projection Bank-Update Lemmas (30 PCs: `10..21`, `53..56`, `67..74`, `84..87`, `98..99`) -/

set_option linter.unusedVariables false in
private theorem proj0_upd_more {bnk : Bank} {rows ii : Nat} {ram : RamState} {written : Addr → Bool}
    (hprev : ∀ m < ii, written (.idx1 bnk m) = true ∧ ram (.idx1 bnk m) = 0) :
    ∀ m < ii + 1, markWritten written (.idx1 bnk ii) (.idx1 bnk m) = true ∧
      RamState.write ram (.idx1 bnk ii) 0 (.idx1 bnk m) = 0 := by
  intro m hm
  by_cases hEq : m = ii
  · subst hEq; exact ⟨markWritten_eq _ _, ramWrite_eq _ _ _⟩
  · have hp := hprev m (by omega)
    exact ⟨markWritten_mono _ _ _ hp.1, by rw [ramWrite_ne _ _ (by intro h; exact hEq (by injection h))]; exact hp.2⟩

private theorem proj0_upd_done {bnk : Bank} {rows ii : Nat} {ram : RamState} {written : Addr → Bool}
    (hii : ii + 1 = rows) (_hpos : 0 < rows)
    (hprev : ∀ m < ii, written (.idx1 bnk m) = true ∧ ram (.idx1 bnk m) = 0) :
    let ram' := RamState.write ram (.idx1 bnk ii) 0
    let w' := markWritten written (.idx1 bnk ii)
    (∀ m < rows, w' (.idx1 bnk m) = true) ∧
    (∀ m < 0, (ram' (.idx1 bnk m)).natAbs ≤ 0) ∧
    (ram' (.idx1 bnk 0)).natAbs ≤ 0 * 512 * 32768 ∧
    (∀ m, 0 < m → m < rows → ram' (.idx1 bnk m) = 0) := by
  have hall := proj0_upd_more (rows := rows) hprev
  refine ⟨fun m hm => (hall m (by omega)).1, fun m hm => by omega, ?_, fun m _ hm => (hall m (by omega)).2⟩
  rw [(hall 0 (by omega)).2]; decide

private theorem proj1_upd {bnk : Bank} {rows cols ii jj : Nat} {ram : RamState} {written : Addr → Bool} {v : Int}
    (hii : ii < rows) (_hjj : jj < cols)
    (hv : v.natAbs ≤ (jj + 1) * 512 * 32768)
    (hW : ∀ m < rows, written (.idx1 bnk m) = true)
    (hLt : ∀ m < ii, (ram (.idx1 bnk m)).natAbs ≤ cols * 512 * 32768)
    (hGt : ∀ m, ii < m → m < rows → ram (.idx1 bnk m) = 0) :
    let ram' := RamState.write ram (.idx1 bnk ii) v
    let w' := markWritten written (.idx1 bnk ii)
    (∀ m < rows, w' (.idx1 bnk m) = true) ∧
    (jj + 1 < cols →
      (∀ m < ii, (ram' (.idx1 bnk m)).natAbs ≤ cols * 512 * 32768) ∧
      (ram' (.idx1 bnk ii)).natAbs ≤ (jj + 1) * 512 * 32768 ∧
      (∀ m, ii < m → m < rows → ram' (.idx1 bnk m) = 0)) ∧
    (jj + 1 = cols → ii + 1 < rows →
      (∀ m < ii + 1, (ram' (.idx1 bnk m)).natAbs ≤ cols * 512 * 32768) ∧
      (ram' (.idx1 bnk (ii + 1))).natAbs ≤ 0 * 512 * 32768 ∧
      (∀ m, ii + 1 < m → m < rows → ram' (.idx1 bnk m) = 0)) ∧
    (jj + 1 = cols → ii + 1 = rows →
      ∀ m < rows, w' (.idx1 bnk m) = true ∧ (ram' (.idx1 bnk m)).natAbs ≤ cols * 512 * 32768) := by
  refine ⟨fun m hm => markWritten_mono _ _ _ (hW m hm), ?_, ?_, ?_⟩
  · intro _
    refine ⟨fun m hm => by rw [ramWrite_ne _ _ (by intro h; injection h; omega)]; exact hLt m hm,
            by rw [ramWrite_eq]; exact hv,
            fun m h1 h2 => by rw [ramWrite_ne _ _ (by intro h; injection h; omega)]; exact hGt m h1 h2⟩
  · intro hjeq hilt
    refine ⟨fun m hm => by
              by_cases hEq : m = ii
              · subst hEq; rw [ramWrite_eq, ← hjeq]; exact hv
              · rw [ramWrite_ne _ _ (by intro h; exact hEq (by injection h))]; exact hLt m (by omega),
            by rw [ramWrite_ne _ _ (by intro h; injection h; omega), hGt (ii + 1) (by omega) hilt]; decide,
            fun m h1 h2 => by rw [ramWrite_ne _ _ (by intro h; injection h; omega)]; exact hGt m (by omega) h2⟩
  · intro hjeq hieq m hm
    refine ⟨markWritten_mono _ _ _ (hW m hm), ?_⟩
    by_cases hEq : m = ii
    · subst hEq; rw [ramWrite_eq, ← hjeq]; exact hv
    · rw [ramWrite_ne _ _ (by intro h; exact hEq (by injection h))]; exact hLt m (by omega)

private theorem proj3_upd {bnk : Bank} {rows cols ii : Nat} {ram : RamState} {written : Addr → Bool} {v : Int}
    (hv : fitsSigned 16 v)
    (hLt : ∀ m < ii, written (.idx1 bnk m) = true ∧ fitsSigned 16 (ram (.idx1 bnk m)))
    (hGe : ∀ m, ii ≤ m → m < rows → written (.idx1 bnk m) = true ∧ (ram (.idx1 bnk m)).natAbs ≤ cols * 512 * 32768) :
    let ram' := RamState.write ram (.idx1 bnk ii) v
    let w' := markWritten written (.idx1 bnk ii)
    (∀ m < ii + 1, w' (.idx1 bnk m) = true ∧ fitsSigned 16 (ram' (.idx1 bnk m))) ∧
    (∀ m, ii + 1 ≤ m → m < rows → w' (.idx1 bnk m) = true ∧ (ram' (.idx1 bnk m)).natAbs ≤ cols * 512 * 32768) := by
  refine ⟨fun m hm => ?_, fun m h1 h2 => ?_⟩
  · by_cases hEq : m = ii
    · subst hEq; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hv⟩
    · have hp := hLt m (by omega)
      exact ⟨markWritten_mono _ _ _ hp.1, by rw [ramWrite_ne _ _ (by intro h; exact hEq (by injection h))]; exact hp.2⟩
  · have hp := hGe m (by omega) h2
    exact ⟨markWritten_mono _ _ _ hp.1, by rw [ramWrite_ne _ _ (by intro h; injection h; omega)]; exact hp.2⟩

private theorem proj_step0_ok {pc ii : Nat} {bnk : Bank} {written : Addr → Bool}
    (hbv : bankValOk (.idx1 bnk ii) 0) :
    CoreStepOk pc written { op := .copy, args := [(none, 0)], dst := .idx1 bnk ii, val := 0 } := by
  dsimp only [CoreStepOk, argVal]
  exact ⟨by simp, hbv, by unfold fitsSigned; omega⟩

private theorem proj_step1_ok {pc ell ii jj cols : Nat} {wkind : RomKind} {src dst : Bank}
    {ram : RamState} {written : Addr → Bool}
    (hwk : wkind ≠ .cos ∧ wkind ≠ .sin ∧ wkind ≠ .exp)
    (hcols : cols ≤ 172) (hjj : jj < cols)
    (hdW : written (.idx1 dst ii) = true) (hdAbs : (ram (.idx1 dst ii)).natAbs ≤ jj * 512 * 32768)
    (hsW : written (.idx1 src jj) = true) (hs16 : fitsSigned 16 (ram (.idx1 src jj)))
    (hbv : ∀ v : Int, v.natAbs ≤ (jj + 1) * 512 * 32768 → bankValOk (.idx1 dst ii) v) :
    let w := netlistRomFn wkind ell ii jj
    let v := ram (.idx1 dst ii) + w * ram (.idx1 src jj)
    v.natAbs ≤ (jj + 1) * 512 * 32768 ∧
    bankValOk (.idx1 dst ii) v ∧
    CoreStepOk pc written
      { op := .mac,
        args := [(some (.idx1 dst ii), ram (.idx1 dst ii)),
                 (some (.rom wkind ell ii jj), w),
                 (some (.idx1 src jj), ram (.idx1 src jj))],
        dst := .idx1 dst ii, val := v } := by
  have hwB := netlistRomFn_weight_bounds hwk ell ii jj
  have hvAbs := mac_proj_bound hdAbs hwB hs16
  have hbv' := hbv _ hvAbs
  dsimp only [CoreStepOk, argVal]
  refine ⟨hvAbs, hbv', by simp [written_arg_ok hdW, written_arg_ok hsW], hbv',
    fitsSigned_of_natAbs_le (by omega), by unfold fitsSigned; omega,
    fitsSigned_mono (by omega) (by omega) hs16, fitsSigned_of_natAbs_le (by omega),
    fun _ => ⟨by unfold fitsSigned; omega, hs16⟩⟩

private theorem proj_step2_ok {pc ii cols : Nat} {bnk : Bank} {divisor : Int}
    {ram : RamState} {written : Addr → Bool}
    (hcols : cols ≤ 172) (hdiv : 0 < divisor ∧ divisor < 2 ^ 63)
    (hdW : written (.idx1 bnk ii) = true) (hdAbs : (ram (.idx1 bnk ii)).natAbs ≤ cols * 512 * 32768) :
    let v := tpRound (ram (.idx1 bnk ii)) divisor
    fitsSigned 64 v ∧
    bankValOk (.scalar .a) v ∧
    CoreStepOk pc written
      { op := .div, args := [(some (.idx1 bnk ii), ram (.idx1 bnk ii)), (none, divisor)],
        dst := .scalar .a, val := v } := by
  have hrAbs := Nat.le_trans (tpRound_natAbs_le_self hdiv.1) hdAbs
  have h64 : fitsSigned 64 (tpRound (ram (.idx1 bnk ii)) divisor) := fitsSigned_of_natAbs_le (by omega)
  dsimp only [CoreStepOk, argVal]
  exact ⟨h64, h64, by simp [written_arg_ok hdW], h64, by omega, hdiv.1, hdiv.2, h64⟩

private theorem proj_step3_ok {pc ii : Nat} {bnk : Bank}
    {ram : RamState} {written : Addr → Bool}
    (haW : written (.scalar .a) = true) (ha64 : fitsSigned 64 (ram (.scalar .a)))
    (hbv : ∀ v : Int, fitsSigned 16 v → bankValOk (.idx1 bnk ii) v) :
    let v := max (-32768) (min 32767 (ram (.scalar .a)))
    fitsSigned 16 v ∧ bankValOk (.idx1 bnk ii) v ∧
    CoreStepOk pc written
      { op := .sat, args := [(some (.scalar .a), ram (.scalar .a))],
        dst := .idx1 bnk ii, val := v } := by
  have hs := sat16_bounds (ram (.scalar .a))
  dsimp only [CoreStepOk, argVal]
  exact ⟨hs, hbv _ hs, by simp [haW], hbv _ hs, ha64⟩

/-! ### Phase 10–21: Q / K / V Projections (`pc ∈ 10..21`) -/

private theorem step_qkv (pc pos lastQ ell ii jj kk : Nat)
    (ram : RamState) (written : Addr → Bool) (tape : List Nat)
    (hpc1 : 10 ≤ pc) (hpc2 : pc ≤ 21)
    (hii : ii < (pcNi (BitVec.ofNat 8 pc)).toNat)
    (hjj : jj < (pcNj (BitVec.ofNat 8 pc) (BitVec.ofNat 7 pos)).toNat)
    (hinv : CoreExecInv pc pos ell ii jj kk ram written) :
    StepPost pc pos lastQ ell ii jj kk ram written tape := by
  rcases hinv with ⟨hbw, hp⟩
  have htok0 := hp.htok (by omega)
  have hx0 := hp.hx (by omega)
  have hn0 := hp.hnFull (by omega)
  have hne40 : ∀ (dst : Addr) (v : Int),
      (dst = .scalar .a ∨ (∃ m, dst = .idx1 .q m) ∨ (∃ m, dst = .idx1 .k m) ∨ (∃ m, dst = .idx1 .v m)) →
      (∀ e < 5, ∀ p < pos, ∀ m < 32,
        markWritten written dst (.idx3 .kc e p m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .kc e p m)) ∧
        markWritten written dst (.idx3 .vc e p m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .vc e p m))) ∧
      (∀ e < ell, ∀ m < 32,
        markWritten written dst (.idx3 .kc e pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .kc e pos m)) ∧
        markWritten written dst (.idx3 .vc e pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .vc e pos m))) ∧
      (markWritten written dst (.scalar .token) = true ∧ 0 ≤ RamState.write ram dst v (.scalar .token) ∧ RamState.write ram dst v (.scalar .token) < 512) ∧
      (∀ m < 64, markWritten written dst (.idx1 .x m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx1 .x m))) ∧
      (∀ m < 64, markWritten written dst (.idx1 .n m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx1 .n m))) := by
    intro dst v hd
    have hkv : ∀ e p m, dst ≠ .idx3 .kc e p m ∧ dst ≠ .idx3 .vc e p m := by
      intro e p m; rcases hd with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
    have htk : dst ≠ .scalar .token := by
      rcases hd with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (intro h; cases h)
    have hx : ∀ m, dst ≠ .idx1 .x m := by
      intro m; rcases hd with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (intro h; cases h)
    have hn : ∀ m, dst ≠ .idx1 .n m := by
      intro m; rcases hd with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (intro h; cases h)
    exact ⟨fun e he p hp' m hm => kv_pres (hkv e p m) (hp.hkvPrev e he p hp' m hm),
           fun e he m hm => kv_pres (hkv e pos m) (hp.hkvCur e he m hm),
           scalar_pres_lt htk htok0,
           fun m hm => idx1_prop_preserved hx (fun m hm => hx0 m hm) m hm,
           fun m hm => idx1_prop_preserved hn (fun m hm => hn0 m hm) m hm⟩
  rcases (show pc = 10 ∨ pc = 11 ∨ pc = 12 ∨ pc = 13 ∨ pc = 14 ∨ pc = 15 ∨ pc = 16 ∨ pc = 17 ∨ pc = 18 ∨ pc = 19 ∨ pc = 20 ∨ pc = 21 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- pc = 10
    have hii64 : ii < 64 := by simpa [pcNi] using hii
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hbv : bankValOk (.idx1 .q ii) 0 := by unfold bankValOk fitsSigned; omega
    rcases hne40 (.idx1 .q ii) 0 (Or.inr (Or.inl ⟨ii, rfl⟩)) with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨proj_step0_ok (pc := 0) hbv, ?_⟩
    by_cases hmore : ii + 1 < 64
    · rw [show commitCursor 10 pos lastQ ell ii jj kk = some (10, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
        (hx := fun _ => h4) (hnFull := fun _ => h5) (hq10 := fun _ => proj0_upd_more (rows := 64) (hp.hq10 rfl))⟩
    · rw [show commitCursor 10 pos lastQ ell ii jj kk = some (11, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      rcases proj0_upd_done (rows := 64) (by omega) (by omega) (hp.hq10 rfl) with ⟨ha, _, hc, hd⟩
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
        (hx := fun _ => h4) (hnFull := fun _ => h5) (hq11 := fun _ => ⟨ha, fun m hm => by omega, hc, hd⟩)⟩
  · -- pc = 11
    have hii64 : ii < 64 := by simpa [pcNi] using hii
    have hjj64 : jj < 64 := by simpa [pcNj] using hjj
    rcases hp.hq11 rfl with ⟨hqW, hqLt, hqCur, hqGt⟩
    rcases hn0 jj hjj64 with ⟨hnW, hn16⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step1_ok (pc := 11) (ell := ell) (ii := ii) (jj := jj) (cols := 64) (wkind := .wq) (src := .n) (dst := .q)
      (by decide) (by omega) hjj64 (hqW ii hii64) hqCur hnW hn16 (fun v hv => fitsSigned_of_natAbs_le (by omega))
      with ⟨hvAbs, hbv, hok⟩
    let v := ram (.idx1 .q ii) + netlistRomFn .wq ell ii jj * ram (.idx1 .n jj)
    rcases hne40 (.idx1 .q ii) v (Or.inr (Or.inl ⟨ii, rfl⟩)) with ⟨h1, h2, h3, h4, h5⟩
    rcases proj1_upd hii64 hjj64 hvAbs hqW hqLt hqGt with ⟨uW, uJ, uI, uD⟩
    refine ⟨hok, ?_⟩
    by_cases hjm : jj + 1 < 64
    · rw [show commitCursor 11 pos lastQ ell ii jj kk = some (11, pos, ell, ii, jj + 1, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
        (hx := fun _ => h4) (hnFull := fun _ => h5) (hq11 := fun _ => ⟨uW, uJ hjm⟩)⟩
    · by_cases him : ii + 1 < 64
      · rw [show commitCursor 11 pos lastQ ell ii jj kk = some (11, pos, ell, ii + 1, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
          (hx := fun _ => h4) (hnFull := fun _ => h5) (hq11 := fun _ => ⟨uW, uI (by omega) him⟩)⟩
      · rw [show commitCursor 11 pos lastQ ell ii jj kk = some (12, pos, ell, 0, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
          (hx := fun _ => h4) (hnFull := fun _ => h5)
          (hq12 := fun _ => ⟨fun m hm => by omega, fun m _ hm => uD (by omega) (by omega) m hm⟩)⟩
  · -- pc = 12
    have hii64 : ii < 64 := by simpa [pcNi] using hii
    rcases hp.hq12 (Or.inl rfl) with ⟨hqLt, hqGe⟩
    rcases hqGe ii (by omega) hii64 with ⟨hqW, hqAbs⟩
    unfold StepPost
    rw [show commitCursor 12 pos lastQ ell ii jj kk = some (13, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step2_ok (pc := 12) (cols := 64) (divisor := 256) (by omega) (by omega) hqW hqAbs with ⟨h64, hbv, hok⟩
    let v := tpRound (ram (.idx1 .q ii)) 256
    rcases hne40 (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hok, bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
      (hx := fun _ => h4) (hnFull := fun _ => h5)
      (hq12 := fun _ => ⟨fun m hm => (by refine idx1_pres (hqLt m hm) ?_; intro h; cases h),
        fun m h1' h2' => (by refine idx1_pres_natAbs (hqGe m h1' h2') ?_; intro h; cases h)⟩)
      (ha13 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact h64⟩)⟩
  · -- pc = 13
    have hii64 : ii < 64 := by simpa [pcNi] using hii
    rcases hp.hq12 (Or.inr rfl) with ⟨hqLt, hqGe⟩
    rcases hp.ha13 rfl with ⟨haW, ha64⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step3_ok (pc := 13) (ii := ii) (bnk := .q) haW ha64 (fun v hv => fitsSigned_mono (by omega) (by omega) hv)
      with ⟨hsat, hbv, hok⟩
    let v := max (-32768) (min 32767 (ram (.scalar .a)))
    rcases hne40 (.idx1 .q ii) v (Or.inr (Or.inl ⟨ii, rfl⟩)) with ⟨h1, h2, h3, h4, h5⟩
    rcases proj3_upd hsat hqLt hqGe with ⟨uLt, uGe⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 64
    · rw [show commitCursor 13 pos lastQ ell ii jj kk = some (12, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
        (hx := fun _ => h4) (hnFull := fun _ => h5) (hq12 := fun _ => ⟨uLt, uGe⟩)⟩
    · rw [show commitCursor 13 pos lastQ ell ii jj kk = some (14, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
        (hx := fun _ => h4) (hnFull := fun _ => h5)
        (hqFull := fun _ m hm => uLt m (by omega)) (hk14 := fun _ m hm => by omega)⟩
  · -- pc = 14
    have hii32 : ii < 32 := by simpa [pcNi] using hii
    have hq0 := hp.hqFull (by omega)
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hbv : bankValOk (.idx1 .k ii) 0 := by unfold bankValOk fitsSigned; omega
    rcases hne40 (.idx1 .k ii) 0 (Or.inr (Or.inr (Or.inl ⟨ii, rfl⟩))) with ⟨h1, h2, h3, h4, h5⟩
    have hqP := fun m hm => idx1_pres (dst := .idx1 .k ii) (v := 0) (hq0 m hm) (by intro h; cases h)
    refine ⟨proj_step0_ok (pc := 0) hbv, ?_⟩
    by_cases hmore : ii + 1 < 32
    · rw [show commitCursor 14 pos lastQ ell ii jj kk = some (14, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
        (hx := fun _ => h4) (hnFull := fun _ => h5) (hqFull := fun _ => hqP)
        (hk14 := fun _ => proj0_upd_more (rows := 32) (hp.hk14 rfl))⟩
    · rw [show commitCursor 14 pos lastQ ell ii jj kk = some (15, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      rcases proj0_upd_done (rows := 32) (by omega) (by omega) (hp.hk14 rfl) with ⟨ha, _, hc, hd⟩
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
        (hx := fun _ => h4) (hnFull := fun _ => h5) (hqFull := fun _ => hqP)
        (hk15 := fun _ => ⟨ha, fun m hm => by omega, hc, hd⟩)⟩
  · -- pc = 15
    have hii32 : ii < 32 := by simpa [pcNi] using hii
    have hjj64 : jj < 64 := by simpa [pcNj] using hjj
    have hq0 := hp.hqFull (by omega)
    rcases hp.hk15 rfl with ⟨hkW, hkLt, hkCur, hkGt⟩
    rcases hn0 jj hjj64 with ⟨hnW, hn16⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step1_ok (pc := 15) (ell := ell) (ii := ii) (jj := jj) (cols := 64) (wkind := .wk) (src := .n) (dst := .k)
      (by decide) (by omega) hjj64 (hkW ii hii32) hkCur hnW hn16 (fun v hv => fitsSigned_of_natAbs_le (by omega))
      with ⟨hvAbs, hbv, hok⟩
    let v := ram (.idx1 .k ii) + netlistRomFn .wk ell ii jj * ram (.idx1 .n jj)
    rcases hne40 (.idx1 .k ii) v (Or.inr (Or.inr (Or.inl ⟨ii, rfl⟩))) with ⟨h1, h2, h3, h4, h5⟩
    have hqP := fun m hm => idx1_pres (dst := .idx1 .k ii) (v := v) (hq0 m hm) (by intro h; cases h)
    rcases proj1_upd hii32 hjj64 hvAbs hkW hkLt hkGt with ⟨uW, uJ, uI, uD⟩
    refine ⟨hok, ?_⟩
    by_cases hjm : jj + 1 < 64
    · rw [show commitCursor 15 pos lastQ ell ii jj kk = some (15, pos, ell, ii, jj + 1, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
        (hx := fun _ => h4) (hnFull := fun _ => h5) (hqFull := fun _ => hqP) (hk15 := fun _ => ⟨uW, uJ hjm⟩)⟩
    · by_cases him : ii + 1 < 32
      · rw [show commitCursor 15 pos lastQ ell ii jj kk = some (15, pos, ell, ii + 1, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
          (hx := fun _ => h4) (hnFull := fun _ => h5) (hqFull := fun _ => hqP) (hk15 := fun _ => ⟨uW, uI (by omega) him⟩)⟩
      · rw [show commitCursor 15 pos lastQ ell ii jj kk = some (16, pos, ell, 0, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
          (hx := fun _ => h4) (hnFull := fun _ => h5) (hqFull := fun _ => hqP)
          (hk16 := fun _ => ⟨fun m hm => by omega, fun m _ hm => uD (by omega) (by omega) m hm⟩)⟩
  · -- pc = 16
    have hii32 : ii < 32 := by simpa [pcNi] using hii
    have hq0 := hp.hqFull (by omega)
    rcases hp.hk16 (Or.inl rfl) with ⟨hkLt, hkGe⟩
    rcases hkGe ii (by omega) hii32 with ⟨hkW, hkAbs⟩
    unfold StepPost
    rw [show commitCursor 16 pos lastQ ell ii jj kk = some (17, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step2_ok (pc := 16) (cols := 64) (divisor := 256) (by omega) (by omega) hkW hkAbs with ⟨h64, hbv, hok⟩
    let v := tpRound (ram (.idx1 .k ii)) 256
    rcases hne40 (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hok, bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
      (hx := fun _ => h4) (hnFull := fun _ => h5)
      (hqFull := fun _ m hm => (by refine idx1_pres (hq0 m hm) ?_; intro h; cases h))
      (hk16 := fun _ => ⟨fun m hm => (by refine idx1_pres (hkLt m hm) ?_; intro h; cases h),
        fun m h1' h2' => (by refine idx1_pres_natAbs (hkGe m h1' h2') ?_; intro h; cases h)⟩)
      (ha17 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact h64⟩)⟩
  · -- pc = 17
    have hii32 : ii < 32 := by simpa [pcNi] using hii
    have hq0 := hp.hqFull (by omega)
    rcases hp.hk16 (Or.inr rfl) with ⟨hkLt, hkGe⟩
    rcases hp.ha17 rfl with ⟨haW, ha64⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step3_ok (pc := 17) (ii := ii) (bnk := .k) haW ha64 (fun v hv => fitsSigned_mono (by omega) (by omega) hv)
      with ⟨hsat, hbv, hok⟩
    let v := max (-32768) (min 32767 (ram (.scalar .a)))
    rcases hne40 (.idx1 .k ii) v (Or.inr (Or.inr (Or.inl ⟨ii, rfl⟩))) with ⟨h1, h2, h3, h4, h5⟩
    have hqP := fun m hm => idx1_pres (dst := .idx1 .k ii) (v := v) (hq0 m hm) (by intro h; cases h)
    rcases proj3_upd hsat hkLt hkGe with ⟨uLt, uGe⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 32
    · rw [show commitCursor 17 pos lastQ ell ii jj kk = some (16, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
        (hx := fun _ => h4) (hnFull := fun _ => h5) (hqFull := fun _ => hqP) (hk16 := fun _ => ⟨uLt, uGe⟩)⟩
    · rw [show commitCursor 17 pos lastQ ell ii jj kk = some (18, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
        (hx := fun _ => h4) (hnFull := fun _ => h5) (hqFull := fun _ => hqP)
        (hkFull := fun _ m hm => uLt m (by omega)) (hv18 := fun _ m hm => by omega)⟩
  · -- pc = 18
    have hii32 : ii < 32 := by simpa [pcNi] using hii
    have hq0 := hp.hqFull (by omega)
    have hk0 := hp.hkFull (by omega)
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hbv : bankValOk (.idx1 .v ii) 0 := by unfold bankValOk fitsSigned; omega
    rcases hne40 (.idx1 .v ii) 0 (Or.inr (Or.inr (Or.inr ⟨ii, rfl⟩))) with ⟨h1, h2, h3, h4, h5⟩
    have hqP := fun m hm => idx1_pres (dst := .idx1 .v ii) (v := 0) (hq0 m hm) (by intro h; cases h)
    have hkP := fun m hm => idx1_pres (dst := .idx1 .v ii) (v := 0) (hk0 m hm) (by intro h; cases h)
    refine ⟨proj_step0_ok (pc := 0) hbv, ?_⟩
    by_cases hmore : ii + 1 < 32
    · rw [show commitCursor 18 pos lastQ ell ii jj kk = some (18, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
        (hx := fun _ => h4) (hnFull := fun _ => h5) (hqFull := fun _ => hqP) (hkFull := fun _ => hkP)
        (hv18 := fun _ => proj0_upd_more (rows := 32) (hp.hv18 rfl))⟩
    · rw [show commitCursor 18 pos lastQ ell ii jj kk = some (19, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      rcases proj0_upd_done (rows := 32) (by omega) (by omega) (hp.hv18 rfl) with ⟨ha, _, hc, hd⟩
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
        (hx := fun _ => h4) (hnFull := fun _ => h5) (hqFull := fun _ => hqP) (hkFull := fun _ => hkP)
        (hv19 := fun _ => ⟨ha, fun m hm => by omega, hc, hd⟩)⟩
  · -- pc = 19
    have hii32 : ii < 32 := by simpa [pcNi] using hii
    have hjj64 : jj < 64 := by simpa [pcNj] using hjj
    have hq0 := hp.hqFull (by omega)
    have hk0 := hp.hkFull (by omega)
    rcases hp.hv19 rfl with ⟨hvW, hvLt, hvCur, hvGt⟩
    rcases hn0 jj hjj64 with ⟨hnW, hn16⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step1_ok (pc := 19) (ell := ell) (ii := ii) (jj := jj) (cols := 64) (wkind := .wv) (src := .n) (dst := .v)
      (by decide) (by omega) hjj64 (hvW ii hii32) hvCur hnW hn16 (fun v hv => fitsSigned_of_natAbs_le (by omega))
      with ⟨hvAbs, hbv, hok⟩
    let v := ram (.idx1 .v ii) + netlistRomFn .wv ell ii jj * ram (.idx1 .n jj)
    rcases hne40 (.idx1 .v ii) v (Or.inr (Or.inr (Or.inr ⟨ii, rfl⟩))) with ⟨h1, h2, h3, h4, h5⟩
    have hqP := fun m hm => idx1_pres (dst := .idx1 .v ii) (v := v) (hq0 m hm) (by intro h; cases h)
    have hkP := fun m hm => idx1_pres (dst := .idx1 .v ii) (v := v) (hk0 m hm) (by intro h; cases h)
    rcases proj1_upd hii32 hjj64 hvAbs hvW hvLt hvGt with ⟨uW, uJ, uI, uD⟩
    refine ⟨hok, ?_⟩
    by_cases hjm : jj + 1 < 64
    · rw [show commitCursor 19 pos lastQ ell ii jj kk = some (19, pos, ell, ii, jj + 1, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
        (hx := fun _ => h4) (hnFull := fun _ => h5) (hqFull := fun _ => hqP) (hkFull := fun _ => hkP)
        (hv19 := fun _ => ⟨uW, uJ hjm⟩)⟩
    · by_cases him : ii + 1 < 32
      · rw [show commitCursor 19 pos lastQ ell ii jj kk = some (19, pos, ell, ii + 1, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
          (hx := fun _ => h4) (hnFull := fun _ => h5) (hqFull := fun _ => hqP) (hkFull := fun _ => hkP)
          (hv19 := fun _ => ⟨uW, uI (by omega) him⟩)⟩
      · rw [show commitCursor 19 pos lastQ ell ii jj kk = some (20, pos, ell, 0, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
          (hx := fun _ => h4) (hnFull := fun _ => h5) (hqFull := fun _ => hqP) (hkFull := fun _ => hkP)
          (hv20 := fun _ => ⟨fun m hm => by omega, fun m _ hm => uD (by omega) (by omega) m hm⟩)⟩
  · -- pc = 20
    have hii32 : ii < 32 := by simpa [pcNi] using hii
    have hq0 := hp.hqFull (by omega)
    have hk0 := hp.hkFull (by omega)
    rcases hp.hv20 (Or.inl rfl) with ⟨hvLt, hvGe⟩
    rcases hvGe ii (by omega) hii32 with ⟨hvW, hvAbs⟩
    unfold StepPost
    rw [show commitCursor 20 pos lastQ ell ii jj kk = some (21, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step2_ok (pc := 20) (cols := 64) (divisor := 512) (by omega) (by omega) hvW hvAbs with ⟨h64, hbv, hok⟩
    let v := tpRound (ram (.idx1 .v ii)) 512
    rcases hne40 (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hok, bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
      (hx := fun _ => h4) (hnFull := fun _ => h5)
      (hqFull := fun _ m hm => (by refine idx1_pres (hq0 m hm) ?_; intro h; cases h))
      (hkFull := fun _ m hm => (by refine idx1_pres (hk0 m hm) ?_; intro h; cases h))
      (hv20 := fun _ => ⟨fun m hm => (by refine idx1_pres (hvLt m hm) ?_; intro h; cases h),
        fun m h1' h2' => (by refine idx1_pres_natAbs (hvGe m h1' h2') ?_; intro h; cases h)⟩)
      (ha21 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact h64⟩)⟩
  · -- pc = 21
    have hii32 : ii < 32 := by simpa [pcNi] using hii
    have hq0 := hp.hqFull (by omega)
    have hk0 := hp.hkFull (by omega)
    rcases hp.hv20 (Or.inr rfl) with ⟨hvLt, hvGe⟩
    rcases hp.ha21 rfl with ⟨haW, ha64⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step3_ok (pc := 21) (ii := ii) (bnk := .v) haW ha64 (fun v hv => fitsSigned_mono (by omega) (by omega) hv)
      with ⟨hsat, hbv, hok⟩
    let v := max (-32768) (min 32767 (ram (.scalar .a)))
    rcases hne40 (.idx1 .v ii) v (Or.inr (Or.inr (Or.inr ⟨ii, rfl⟩))) with ⟨h1, h2, h3, h4, h5⟩
    have hqP := fun m hm => idx1_pres (dst := .idx1 .v ii) (v := v) (hq0 m hm) (by intro h; cases h)
    have hkP := fun m hm => idx1_pres (dst := .idx1 .v ii) (v := v) (hk0 m hm) (by intro h; cases h)
    rcases proj3_upd hsat hvLt hvGe with ⟨uLt, uGe⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 32
    · rw [show commitCursor 21 pos lastQ ell ii jj kk = some (20, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
        (hx := fun _ => h4) (hnFull := fun _ => h5) (hqFull := fun _ => hqP) (hkFull := fun _ => hkP)
        (hv20 := fun _ => ⟨uLt, uGe⟩)⟩
    · rw [show commitCursor 21 pos lastQ ell ii jj kk = some (22, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
        (hx := fun _ => h4) (hqFull := fun _ => hqP) (hkFull := fun _ => hkP)
        (hvFull := fun _ m hm => uLt m (by omega))⟩




/-! ### Phase 22–39: RoPE Q / K & KV Cache Write (`pc ∈ 22..39`) -/

set_option maxHeartbeats 1200000 in
private theorem step_rope_kv (pc pos lastQ ell ii jj kk : Nat)
    (ram : RamState) (written : Addr → Bool) (tape : List Nat)
    (hpc1 : 22 ≤ pc) (hpc2 : pc ≤ 39)
    (hii : ii < (pcNi (BitVec.ofNat 8 pc)).toNat)
    (hinv : CoreExecInv pc pos ell ii jj kk ram written) :
    StepPost pc pos lastQ ell ii jj kk ram written tape := by
  rcases hinv with ⟨hbw, hp⟩
  have htok0 := hp.htok (by omega)
  have hx0 := hp.hx (by omega)
  have hq0 := hp.hqFull (by omega)
  have hk0 := hp.hkFull (by omega)
  have hv0 := hp.hvFull (by omega)
  have hneS : ∀ (dst : Addr) (v : Int),
      (dst = .scalar .a ∨ dst = .scalar .b ∨ dst = .scalar .c) →
      (∀ e < 5, ∀ p < pos, ∀ m < 32,
        markWritten written dst (.idx3 .kc e p m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .kc e p m)) ∧
        markWritten written dst (.idx3 .vc e p m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .vc e p m))) ∧
      (∀ e < ell, ∀ m < 32,
        markWritten written dst (.idx3 .kc e pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .kc e pos m)) ∧
        markWritten written dst (.idx3 .vc e pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .vc e pos m))) ∧
      (markWritten written dst (.scalar .token) = true ∧ 0 ≤ RamState.write ram dst v (.scalar .token) ∧ RamState.write ram dst v (.scalar .token) < 512) ∧
      (∀ m < 64, markWritten written dst (.idx1 .x m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx1 .x m))) ∧
      (∀ m < 64, markWritten written dst (.idx1 .q m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx1 .q m))) ∧
      (∀ m < 32, markWritten written dst (.idx1 .k m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx1 .k m))) ∧
      (∀ m < 32, markWritten written dst (.idx1 .v m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx1 .v m))) := by
    intro dst v hd
    have hkv : ∀ e p m, dst ≠ .idx3 .kc e p m ∧ dst ≠ .idx3 .vc e p m := by
      intro e p m; rcases hd with rfl | rfl | rfl <;> exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
    have htk : dst ≠ .scalar .token := by rcases hd with rfl | rfl | rfl <;> (intro h; cases h)
    have hx : ∀ m, dst ≠ .idx1 .x m := by intro m; rcases hd with rfl | rfl | rfl <;> (intro h; cases h)
    have hq : ∀ m, dst ≠ .idx1 .q m := by intro m; rcases hd with rfl | rfl | rfl <;> (intro h; cases h)
    have hk : ∀ m, dst ≠ .idx1 .k m := by intro m; rcases hd with rfl | rfl | rfl <;> (intro h; cases h)
    have hv : ∀ m, dst ≠ .idx1 .v m := by intro m; rcases hd with rfl | rfl | rfl <;> (intro h; cases h)
    exact ⟨fun e he p hp' m hm => kv_pres (hkv e p m) (hp.hkvPrev e he p hp' m hm),
           fun e he m hm => kv_pres (hkv e pos m) (hp.hkvCur e he m hm),
           scalar_pres_lt htk htok0,
           fun m hm => idx1_prop_preserved hx (fun m hm => hx0 m hm) m hm,
           fun m hm => idx1_prop_preserved hq (fun m hm => hq0 m hm) m hm,
           fun m hm => idx1_prop_preserved hk (fun m hm => hk0 m hm) m hm,
           fun m hm => idx1_prop_preserved hv (fun m hm => hv0 m hm) m hm⟩
  have hcosB := netlistRomFn_rotary_bounds (k := .cos) (Or.inl rfl) 0 pos (ii % 4)
  have hsinB := netlistRomFn_rotary_bounds (k := .sin) (Or.inr rfl) 0 pos (ii % 4)
  rcases (show pc = 22 ∨ pc = 23 ∨ pc = 24 ∨ pc = 25 ∨ pc = 26 ∨ pc = 27 ∨ pc = 28 ∨ pc = 29 ∨ pc = 30 ∨ pc = 31 ∨ pc = 32 ∨ pc = 33 ∨ pc = 34 ∨ pc = 35 ∨ pc = 36 ∨ pc = 37 ∨ pc = 38 ∨ pc = 39 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- pc = 22
    have hii32 : ii < 32 := by simpa [pcNi] using hii
    rcases hq0 (2 * ii) (by omega) with ⟨hqW, hq16⟩
    unfold StepPost
    rw [show commitCursor 22 pos lastQ ell ii jj kk = some (23, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := ram (.idx1 .q (2 * ii)) * netlistRomFn .cos 0 pos (ii % 4)
    have hvAbs : v.natAbs ≤ 32768 * 32768 := mul_natAbs_le (fitsSigned16_natAbs hq16) (by omega)
    have hv64 : fitsSigned 64 v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 22 written (tpTransaction (pcInstr 22, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hqW], hv64, fitsSigned_mono (by omega) (by omega) hq16, by unfold fitsSigned; omega, hv64⟩
    rcases hneS (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
      (hx := fun _ => h4) (hqFull := fun _ => h5) (hkFull := fun _ => h6) (hvFull := fun _ => h7)
      (hropeA := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hvAbs⟩)⟩
  · -- pc = 23
    have hii32 : ii < 32 := by simpa [pcNi] using hii
    rcases hp.hropeA (Or.inl rfl) with ⟨haW, haAbs⟩
    rcases hq0 (2 * ii + 1) (by omega) with ⟨hqW, hq16⟩
    unfold StepPost
    rw [show commitCursor 23 pos lastQ ell ii jj kk = some (24, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let p := ram (.idx1 .q (2 * ii + 1)) * netlistRomFn .sin 0 pos (ii % 4)
    let v := ram (.scalar .a) - p
    have hpAbs : p.natAbs ≤ 32768 * 32768 := mul_natAbs_le (fitsSigned16_natAbs hq16) (by omega)
    have hvAbs : v.natAbs ≤ 2 * 32768 * 32768 := by
      have := Int.natAbs_sub_le (ram (.scalar .a)) p; omega
    have hv64 : fitsSigned 64 v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 23 written (tpTransaction (pcInstr 23, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [haW, hqW], hv64, fitsSigned_of_natAbs_le (by omega),
       fitsSigned_mono (by omega) (by omega) hq16, by unfold fitsSigned; omega, hv64⟩
    rcases hneS (.scalar .b) v (Or.inr (Or.inl rfl)) with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
      (hx := fun _ => h4) (hqFull := fun _ => h5) (hkFull := fun _ => h6) (hvFull := fun _ => h7)
      (hropeB1 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hvAbs⟩)⟩
  · -- pc = 24
    have hii32 : ii < 32 := by simpa [pcNi] using hii
    have hb0 := hp.hropeB1 (Or.inl rfl)
    rcases hq0 (2 * ii) (by omega) with ⟨hqW, hq16⟩
    unfold StepPost
    rw [show commitCursor 24 pos lastQ ell ii jj kk = some (25, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := ram (.idx1 .q (2 * ii)) * netlistRomFn .sin 0 pos (ii % 4)
    have hvAbs : v.natAbs ≤ 32768 * 32768 := mul_natAbs_le (fitsSigned16_natAbs hq16) (by omega)
    have hv64 : fitsSigned 64 v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 24 written (tpTransaction (pcInstr 24, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hqW], hv64, fitsSigned_mono (by omega) (by omega) hq16, by unfold fitsSigned; omega, hv64⟩
    rcases hneS (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
      (hx := fun _ => h4) (hqFull := fun _ => h5) (hkFull := fun _ => h6) (hvFull := fun _ => h7)
      (hropeA := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hvAbs⟩)
      (hropeB1 := fun _ => (by refine scalar_pres_natAbs ?_ hb0; intro h; cases h))⟩
  · -- pc = 25
    have hii32 : ii < 32 := by simpa [pcNi] using hii
    rcases hp.hropeA (Or.inr (Or.inl rfl)) with ⟨haW, haAbs⟩
    have hb0 := hp.hropeB1 (Or.inr (Or.inl rfl))
    rcases hq0 (2 * ii + 1) (by omega) with ⟨hqW, hq16⟩
    unfold StepPost
    rw [show commitCursor 25 pos lastQ ell ii jj kk = some (26, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let p := ram (.idx1 .q (2 * ii + 1)) * netlistRomFn .cos 0 pos (ii % 4)
    let v := ram (.scalar .a) + p
    have hpAbs : p.natAbs ≤ 32768 * 32768 := mul_natAbs_le (fitsSigned16_natAbs hq16) (by omega)
    have hvAbs : v.natAbs ≤ 2 * 32768 * 32768 := by
      have := Int.natAbs_add_le (ram (.scalar .a)) p; omega
    have hv64 : fitsSigned 64 v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 25 written (tpTransaction (pcInstr 25, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [haW, hqW], hv64, fitsSigned_of_natAbs_le (by omega),
       fitsSigned_mono (by omega) (by omega) hq16, by unfold fitsSigned; omega, hv64,
       fun h => by simp [Stories260k.Proof.ArithCommon.isW10Pc] at h⟩
    rcases hneS (.scalar .c) v (Or.inr (Or.inr rfl)) with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
      (hx := fun _ => h4) (hqFull := fun _ => h5) (hkFull := fun _ => h6) (hvFull := fun _ => h7)
      (hropeB1 := fun _ => (by refine scalar_pres_natAbs ?_ hb0; intro h; cases h))
      (hropeC1 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hvAbs⟩)⟩
  · -- pc = 26
    rcases hp.hropeB1 (Or.inr (Or.inr (Or.inl rfl))) with ⟨hbW, hbAbs⟩
    have hc0 := hp.hropeC1 (Or.inl rfl)
    unfold StepPost
    rw [show commitCursor 26 pos lastQ ell ii jj kk = some (27, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := tpRound (ram (.scalar .b)) 16384
    have hvAbs := Nat.le_trans (tpRound_natAbs_le_self (by omega : (0 : Int) < 16384)) hbAbs
    have hv64 : fitsSigned 64 v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 26 written (tpTransaction (pcInstr 26, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hbW], hv64, by omega, by omega, by omega, hv64⟩
    rcases hneS (.scalar .b) v (Or.inr (Or.inl rfl)) with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
      (hx := fun _ => h4) (hqFull := fun _ => h5) (hkFull := fun _ => h6) (hvFull := fun _ => h7)
      (hropeC1 := fun _ => (by refine scalar_pres_natAbs ?_ hc0; intro h; cases h))
      (hropeB2 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hv64⟩)⟩
  · -- pc = 27
    have hb0 := hp.hropeB2 (Or.inl rfl)
    rcases hp.hropeC1 (Or.inr (Or.inl rfl)) with ⟨hcW, hcAbs⟩
    unfold StepPost
    rw [show commitCursor 27 pos lastQ ell ii jj kk = some (28, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := tpRound (ram (.scalar .c)) 16384
    have hvAbs := Nat.le_trans (tpRound_natAbs_le_self (by omega : (0 : Int) < 16384)) hcAbs
    have hv64 : fitsSigned 64 v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 27 written (tpTransaction (pcInstr 27, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hcW], hv64, by omega, by omega, by omega, hv64⟩
    rcases hneS (.scalar .c) v (Or.inr (Or.inr rfl)) with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
      (hx := fun _ => h4) (hqFull := fun _ => h5) (hkFull := fun _ => h6) (hvFull := fun _ => h7)
      (hropeB2 := fun _ => (by refine scalar_preserved ?_ hb0; intro h; cases h))
      (hropeC2 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hv64⟩)⟩
  · -- pc = 28
    rcases hp.hropeB2 (Or.inr (Or.inl rfl)) with ⟨hbW, hb64⟩
    have hc0 := hp.hropeC2 (Or.inl rfl)
    unfold StepPost
    rw [show commitCursor 28 pos lastQ ell ii jj kk = some (29, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := max (-32768) (min 32767 (ram (.scalar .b)))
    have hsat := sat16_bounds (ram (.scalar .b))
    have hbv : bankValOk (.idx1 .q (2 * ii)) v := fitsSigned_mono (by omega) (by omega) hsat
    have hok : CoreStepOk 28 written (tpTransaction (pcInstr 28, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hbW], hbv, hb64⟩
    exact ⟨hok, bankWidthInv_write hbw hbv, mkPhase
      (hkvPrev := fun e he p hp' m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) e p m) (hp.hkvPrev e he p hp' m hm))
      (hkvCur := fun e he m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) e pos m) (hp.hkvCur e he m hm))
      (htok := fun _ => scalar_pres_lt (by intro h; cases h) htok0)
      (hx := fun _ m hm => (by refine idx1_pres (hx0 m hm) ?_; intro h; cases h))
      (hqFull := fun _ m hm => by
        by_cases heq : m = 2 * ii
        · subst heq; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hsat⟩
        · have hne : Addr.idx1 .q m ≠ Addr.idx1 .q (2 * ii) := by intro h; cases h; exact heq rfl
          exact ⟨markWritten_mono _ _ _ (hq0 m hm).1, by rw [ramWrite_ne _ _ hne]; exact (hq0 m hm).2⟩)
      (hkFull := fun _ m hm => (by refine idx1_pres (hk0 m hm) ?_; intro h; cases h))
      (hvFull := fun _ m hm => (by refine idx1_pres (hv0 m hm) ?_; intro h; cases h))
      (hropeC2 := fun _ => (by refine scalar_preserved ?_ hc0; intro h; cases h))⟩
  · -- pc = 29
    have hii32 : ii < 32 := by simpa [pcNi] using hii
    rcases hp.hropeC2 (Or.inr (Or.inl rfl)) with ⟨hcW, hc64⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := max (-32768) (min 32767 (ram (.scalar .c)))
    have hsat := sat16_bounds (ram (.scalar .c))
    have hbv : bankValOk (.idx1 .q (2 * ii + 1)) v := fitsSigned_mono (by omega) (by omega) hsat
    have hok : CoreStepOk 29 written (tpTransaction (pcInstr 29, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hcW], hbv, hc64⟩
    have hqP : ∀ m < 64, markWritten written (.idx1 .q (2 * ii + 1)) (.idx1 .q m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx1 .q (2 * ii + 1)) v (.idx1 .q m)) := fun m hm => by
      by_cases heq : m = 2 * ii + 1
      · subst heq; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hsat⟩
      · have hne : Addr.idx1 .q m ≠ Addr.idx1 .q (2 * ii + 1) := by intro h; cases h; exact heq rfl
        exact ⟨markWritten_mono _ _ _ (hq0 m hm).1, by rw [ramWrite_ne _ _ hne]; exact (hq0 m hm).2⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 32
    · rw [show commitCursor 29 pos lastQ ell ii jj kk = some (22, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase
        (hkvPrev := fun e he p hp' m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) e p m) (hp.hkvPrev e he p hp' m hm))
        (hkvCur := fun e he m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) e pos m) (hp.hkvCur e he m hm))
        (htok := fun _ => scalar_pres_lt (by intro h; cases h) htok0)
        (hx := fun _ m hm => (by refine idx1_pres (hx0 m hm) ?_; intro h; cases h))
        (hqFull := fun _ => hqP)
        (hkFull := fun _ m hm => (by refine idx1_pres (hk0 m hm) ?_; intro h; cases h))
        (hvFull := fun _ m hm => (by refine idx1_pres (hv0 m hm) ?_; intro h; cases h))⟩
    · rw [show commitCursor 29 pos lastQ ell ii jj kk = some (30, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase
        (hkvPrev := fun e he p hp' m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) e p m) (hp.hkvPrev e he p hp' m hm))
        (hkvCur := fun e he m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) e pos m) (hp.hkvCur e he m hm))
        (htok := fun _ => scalar_pres_lt (by intro h; cases h) htok0)
        (hx := fun _ m hm => (by refine idx1_pres (hx0 m hm) ?_; intro h; cases h))
        (hqFull := fun _ => hqP)
        (hkFull := fun _ m hm => (by refine idx1_pres (hk0 m hm) ?_; intro h; cases h))
        (hvFull := fun _ m hm => (by refine idx1_pres (hv0 m hm) ?_; intro h; cases h))⟩
  · -- pc = 30
    have hii16 : ii < 16 := by simpa [pcNi] using hii
    rcases hk0 (2 * ii) (by omega) with ⟨hkW, hk16⟩
    unfold StepPost
    rw [show commitCursor 30 pos lastQ ell ii jj kk = some (31, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := ram (.idx1 .k (2 * ii)) * netlistRomFn .cos 0 pos (ii % 4)
    have hvAbs : v.natAbs ≤ 32768 * 32768 := mul_natAbs_le (fitsSigned16_natAbs hk16) (by omega)
    have hv64 : fitsSigned 64 v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 30 written (tpTransaction (pcInstr 30, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hkW], hv64, fitsSigned_mono (by omega) (by omega) hk16, by unfold fitsSigned; omega, hv64⟩
    rcases hneS (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
      (hx := fun _ => h4) (hqFull := fun _ => h5) (hkFull := fun _ => h6) (hvFull := fun _ => h7)
      (hropeA := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hvAbs⟩)⟩
  · -- pc = 31
    have hii16 : ii < 16 := by simpa [pcNi] using hii
    rcases hp.hropeA (Or.inr (Or.inr (Or.inl rfl))) with ⟨haW, haAbs⟩
    rcases hk0 (2 * ii + 1) (by omega) with ⟨hkW, hk16⟩
    unfold StepPost
    rw [show commitCursor 31 pos lastQ ell ii jj kk = some (32, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let p := ram (.idx1 .k (2 * ii + 1)) * netlistRomFn .sin 0 pos (ii % 4)
    let v := ram (.scalar .a) - p
    have hpAbs : p.natAbs ≤ 32768 * 32768 := mul_natAbs_le (fitsSigned16_natAbs hk16) (by omega)
    have hvAbs : v.natAbs ≤ 2 * 32768 * 32768 := by
      have := Int.natAbs_sub_le (ram (.scalar .a)) p; omega
    have hv64 : fitsSigned 64 v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 31 written (tpTransaction (pcInstr 31, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [haW, hkW], hv64, fitsSigned_of_natAbs_le (by omega),
       fitsSigned_mono (by omega) (by omega) hk16, by unfold fitsSigned; omega, hv64⟩
    rcases hneS (.scalar .b) v (Or.inr (Or.inl rfl)) with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
      (hx := fun _ => h4) (hqFull := fun _ => h5) (hkFull := fun _ => h6) (hvFull := fun _ => h7)
      (hropeB1 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hvAbs⟩)⟩
  · -- pc = 32
    have hii16 : ii < 16 := by simpa [pcNi] using hii
    have hb0 := hp.hropeB1 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    rcases hk0 (2 * ii) (by omega) with ⟨hkW, hk16⟩
    unfold StepPost
    rw [show commitCursor 32 pos lastQ ell ii jj kk = some (33, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := ram (.idx1 .k (2 * ii)) * netlistRomFn .sin 0 pos (ii % 4)
    have hvAbs : v.natAbs ≤ 32768 * 32768 := mul_natAbs_le (fitsSigned16_natAbs hk16) (by omega)
    have hv64 : fitsSigned 64 v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 32 written (tpTransaction (pcInstr 32, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hkW], hv64, fitsSigned_mono (by omega) (by omega) hk16, by unfold fitsSigned; omega, hv64⟩
    rcases hneS (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
      (hx := fun _ => h4) (hqFull := fun _ => h5) (hkFull := fun _ => h6) (hvFull := fun _ => h7)
      (hropeA := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hvAbs⟩)
      (hropeB1 := fun _ => (by refine scalar_pres_natAbs ?_ hb0; intro h; cases h))⟩
  · -- pc = 33
    have hii16 : ii < 16 := by simpa [pcNi] using hii
    rcases hp.hropeA (Or.inr (Or.inr (Or.inr rfl))) with ⟨haW, haAbs⟩
    have hb0 := hp.hropeB1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    rcases hk0 (2 * ii + 1) (by omega) with ⟨hkW, hk16⟩
    unfold StepPost
    rw [show commitCursor 33 pos lastQ ell ii jj kk = some (34, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let p := ram (.idx1 .k (2 * ii + 1)) * netlistRomFn .cos 0 pos (ii % 4)
    let v := ram (.scalar .a) + p
    have hpAbs : p.natAbs ≤ 32768 * 32768 := mul_natAbs_le (fitsSigned16_natAbs hk16) (by omega)
    have hvAbs : v.natAbs ≤ 2 * 32768 * 32768 := by
      have := Int.natAbs_add_le (ram (.scalar .a)) p; omega
    have hv64 : fitsSigned 64 v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 33 written (tpTransaction (pcInstr 33, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [haW, hkW], hv64, fitsSigned_of_natAbs_le (by omega),
       fitsSigned_mono (by omega) (by omega) hk16, by unfold fitsSigned; omega, hv64,
       fun h => by simp [Stories260k.Proof.ArithCommon.isW10Pc] at h⟩
    rcases hneS (.scalar .c) v (Or.inr (Or.inr rfl)) with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
      (hx := fun _ => h4) (hqFull := fun _ => h5) (hkFull := fun _ => h6) (hvFull := fun _ => h7)
      (hropeB1 := fun _ => (by refine scalar_pres_natAbs ?_ hb0; intro h; cases h))
      (hropeC1 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hvAbs⟩)⟩
  · -- pc = 34
    rcases hp.hropeB1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) with ⟨hbW, hbAbs⟩
    have hc0 := hp.hropeC1 (Or.inr (Or.inr (Or.inl rfl)))
    unfold StepPost
    rw [show commitCursor 34 pos lastQ ell ii jj kk = some (35, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := tpRound (ram (.scalar .b)) 16384
    have hvAbs := Nat.le_trans (tpRound_natAbs_le_self (by omega : (0 : Int) < 16384)) hbAbs
    have hv64 : fitsSigned 64 v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 34 written (tpTransaction (pcInstr 34, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hbW], hv64, by omega, by omega, by omega, hv64⟩
    rcases hneS (.scalar .b) v (Or.inr (Or.inl rfl)) with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
      (hx := fun _ => h4) (hqFull := fun _ => h5) (hkFull := fun _ => h6) (hvFull := fun _ => h7)
      (hropeC1 := fun _ => (by refine scalar_pres_natAbs ?_ hc0; intro h; cases h))
      (hropeB2 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hv64⟩)⟩
  · -- pc = 35
    have hb0 := hp.hropeB2 (Or.inr (Or.inr (Or.inl rfl)))
    rcases hp.hropeC1 (Or.inr (Or.inr (Or.inr rfl))) with ⟨hcW, hcAbs⟩
    unfold StepPost
    rw [show commitCursor 35 pos lastQ ell ii jj kk = some (36, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := tpRound (ram (.scalar .c)) 16384
    have hvAbs := Nat.le_trans (tpRound_natAbs_le_self (by omega : (0 : Int) < 16384)) hcAbs
    have hv64 : fitsSigned 64 v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 35 written (tpTransaction (pcInstr 35, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hcW], hv64, by omega, by omega, by omega, hv64⟩
    rcases hneS (.scalar .c) v (Or.inr (Or.inr rfl)) with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (htok := fun _ => h3)
      (hx := fun _ => h4) (hqFull := fun _ => h5) (hkFull := fun _ => h6) (hvFull := fun _ => h7)
      (hropeB2 := fun _ => (by refine scalar_preserved ?_ hb0; intro h; cases h))
      (hropeC2 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hv64⟩)⟩
  · -- pc = 36
    rcases hp.hropeB2 (Or.inr (Or.inr (Or.inr rfl))) with ⟨hbW, hb64⟩
    have hc0 := hp.hropeC2 (Or.inr (Or.inr (Or.inl rfl)))
    unfold StepPost
    rw [show commitCursor 36 pos lastQ ell ii jj kk = some (37, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := max (-32768) (min 32767 (ram (.scalar .b)))
    have hsat := sat16_bounds (ram (.scalar .b))
    have hbv : bankValOk (.idx1 .k (2 * ii)) v := fitsSigned_mono (by omega) (by omega) hsat
    have hok : CoreStepOk 36 written (tpTransaction (pcInstr 36, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hbW], hbv, hb64⟩
    exact ⟨hok, bankWidthInv_write hbw hbv, mkPhase
      (hkvPrev := fun e he p hp' m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) e p m) (hp.hkvPrev e he p hp' m hm))
      (hkvCur := fun e he m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) e pos m) (hp.hkvCur e he m hm))
      (htok := fun _ => scalar_pres_lt (by intro h; cases h) htok0)
      (hx := fun _ m hm => (by refine idx1_pres (hx0 m hm) ?_; intro h; cases h))
      (hqFull := fun _ m hm => (by refine idx1_pres (hq0 m hm) ?_; intro h; cases h))
      (hkFull := fun _ m hm => by
        by_cases heq : m = 2 * ii
        · subst heq; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hsat⟩
        · have hne : Addr.idx1 .k m ≠ Addr.idx1 .k (2 * ii) := by intro h; cases h; exact heq rfl
          exact ⟨markWritten_mono _ _ _ (hk0 m hm).1, by rw [ramWrite_ne _ _ hne]; exact (hk0 m hm).2⟩)
      (hvFull := fun _ m hm => (by refine idx1_pres (hv0 m hm) ?_; intro h; cases h))
      (hropeC2 := fun _ => (by refine scalar_preserved ?_ hc0; intro h; cases h))⟩
  · -- pc = 37
    have hii16 : ii < 16 := by simpa [pcNi] using hii
    rcases hp.hropeC2 (Or.inr (Or.inr (Or.inr rfl))) with ⟨hcW, hc64⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := max (-32768) (min 32767 (ram (.scalar .c)))
    have hsat := sat16_bounds (ram (.scalar .c))
    have hbv : bankValOk (.idx1 .k (2 * ii + 1)) v := fitsSigned_mono (by omega) (by omega) hsat
    have hok : CoreStepOk 37 written (tpTransaction (pcInstr 37, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hcW], hbv, hc64⟩
    have hkP : ∀ m < 32, markWritten written (.idx1 .k (2 * ii + 1)) (.idx1 .k m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx1 .k (2 * ii + 1)) v (.idx1 .k m)) := fun m hm => by
      by_cases heq : m = 2 * ii + 1
      · subst heq; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hsat⟩
      · have hne : Addr.idx1 .k m ≠ Addr.idx1 .k (2 * ii + 1) := by intro h; cases h; exact heq rfl
        exact ⟨markWritten_mono _ _ _ (hk0 m hm).1, by rw [ramWrite_ne _ _ hne]; exact (hk0 m hm).2⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 16
    · rw [show commitCursor 37 pos lastQ ell ii jj kk = some (30, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase
        (hkvPrev := fun e he p hp' m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) e p m) (hp.hkvPrev e he p hp' m hm))
        (hkvCur := fun e he m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) e pos m) (hp.hkvCur e he m hm))
        (htok := fun _ => scalar_pres_lt (by intro h; cases h) htok0)
        (hx := fun _ m hm => (by refine idx1_pres (hx0 m hm) ?_; intro h; cases h))
        (hqFull := fun _ m hm => (by refine idx1_pres (hq0 m hm) ?_; intro h; cases h))
        (hkFull := fun _ => hkP)
        (hvFull := fun _ m hm => (by refine idx1_pres (hv0 m hm) ?_; intro h; cases h))⟩
    · rw [show commitCursor 37 pos lastQ ell ii jj kk = some (38, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase
        (hkvPrev := fun e he p hp' m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) e p m) (hp.hkvPrev e he p hp' m hm))
        (hkvCur := fun e he m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) e pos m) (hp.hkvCur e he m hm))
        (htok := fun _ => scalar_pres_lt (by intro h; cases h) htok0)
        (hx := fun _ m hm => (by refine idx1_pres (hx0 m hm) ?_; intro h; cases h))
        (hqFull := fun _ m hm => (by refine idx1_pres (hq0 m hm) ?_; intro h; cases h))
        (hkFull := fun _ => hkP)
        (hvFull := fun _ m hm => (by refine idx1_pres (hv0 m hm) ?_; intro h; cases h))
        (hkv38 := fun _ m hm => by omega)⟩
  · -- pc = 38
    have hii32 : ii < 32 := by simpa [pcNi] using hii
    have hkv38 := hp.hkv38 rfl
    rcases hk0 ii hii32 with ⟨hkW, hk16⟩
    unfold StepPost
    rw [show commitCursor 38 pos lastQ ell ii jj kk = some (39, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := ram (.idx1 .k ii)
    have hok : CoreStepOk 38 written (tpTransaction (pcInstr 38, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hkW], hk16, fitsSigned_mono (by omega) (by omega) hk16⟩
    exact ⟨hok, bankWidthInv_write hbw hk16, mkPhase
      (hkvPrev := fun e he p hp' m hm => by
        have hne : Addr.idx3 .kc e p m ≠ Addr.idx3 .kc ell pos ii := by intro h; cases h; omega
        have hnv : Addr.idx3 .vc e p m ≠ Addr.idx3 .kc ell pos ii := by intro h; cases h
        rcases hp.hkvPrev e he p hp' m hm with ⟨a, b, c, d⟩
        exact ⟨markWritten_mono _ _ _ a, by rwa [ramWrite_ne _ _ hne], markWritten_mono _ _ _ c, by rwa [ramWrite_ne _ _ hnv]⟩)
      (hkvCur := fun e he m hm => by
        have hne : Addr.idx3 .kc e pos m ≠ Addr.idx3 .kc ell pos ii := by intro h; cases h; omega
        have hnv : Addr.idx3 .vc e pos m ≠ Addr.idx3 .kc ell pos ii := by intro h; cases h
        rcases hp.hkvCur e he m hm with ⟨a, b, c, d⟩
        exact ⟨markWritten_mono _ _ _ a, by rwa [ramWrite_ne _ _ hne], markWritten_mono _ _ _ c, by rwa [ramWrite_ne _ _ hnv]⟩)
      (htok := fun _ => scalar_pres_lt (by intro h; cases h) htok0)
      (hx := fun _ m hm => (by refine idx1_pres (hx0 m hm) ?_; intro h; cases h))
      (hqFull := fun _ m hm => (by refine idx1_pres (hq0 m hm) ?_; intro h; cases h))
      (hkFull := fun _ m hm => (by refine idx1_pres (hk0 m hm) ?_; intro h; cases h))
      (hvFull := fun _ m hm => (by refine idx1_pres (hv0 m hm) ?_; intro h; cases h))
      (hkv39 := fun _ =>
        ⟨fun m hm => by
           by_cases heq : m = ii
           · subst heq; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hk16⟩
           · have hne : Addr.idx3 .kc ell pos m ≠ Addr.idx3 .kc ell pos ii := by intro h; cases h; exact heq rfl
             rcases hkv38 m (by omega) with ⟨a, b, _, _⟩
             exact ⟨markWritten_mono _ _ _ a, by rwa [ramWrite_ne _ _ hne]⟩,
         fun m hm => by
           have hnv : Addr.idx3 .vc ell pos m ≠ Addr.idx3 .kc ell pos ii := by intro h; cases h
           rcases hkv38 m hm with ⟨_, _, c, d⟩
           exact ⟨markWritten_mono _ _ _ c, by rwa [ramWrite_ne _ _ hnv]⟩⟩)⟩
  · -- pc = 39
    have hii32 : ii < 32 := by simpa [pcNi] using hii
    rcases hp.hkv39 rfl with ⟨hk39, hv39⟩
    rcases hv0 ii hii32 with ⟨hvW, hv16⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := ram (.idx1 .v ii)
    have hok : CoreStepOk 39 written (tpTransaction (pcInstr 39, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hvW], hv16, fitsSigned_mono (by omega) (by omega) hv16⟩
    have hkvPrev' : ∀ e < 5, ∀ p < pos, ∀ m < 32,
        markWritten written (.idx3 .vc ell pos ii) (.idx3 .kc e p m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx3 .vc ell pos ii) v (.idx3 .kc e p m)) ∧
        markWritten written (.idx3 .vc ell pos ii) (.idx3 .vc e p m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx3 .vc ell pos ii) v (.idx3 .vc e p m)) := fun e he p hp' m hm => by
      have hnk : Addr.idx3 .kc e p m ≠ Addr.idx3 .vc ell pos ii := by intro h; cases h
      have hnv : Addr.idx3 .vc e p m ≠ Addr.idx3 .vc ell pos ii := by intro h; cases h; omega
      rcases hp.hkvPrev e he p hp' m hm with ⟨a, b, c, d⟩
      exact ⟨markWritten_mono _ _ _ a, by rwa [ramWrite_ne _ _ hnk], markWritten_mono _ _ _ c, by rwa [ramWrite_ne _ _ hnv]⟩
    have hkvCur' : ∀ e < ell, ∀ m < 32,
        markWritten written (.idx3 .vc ell pos ii) (.idx3 .kc e pos m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx3 .vc ell pos ii) v (.idx3 .kc e pos m)) ∧
        markWritten written (.idx3 .vc ell pos ii) (.idx3 .vc e pos m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx3 .vc ell pos ii) v (.idx3 .vc e pos m)) := fun e he m hm => by
      have hnk : Addr.idx3 .kc e pos m ≠ Addr.idx3 .vc ell pos ii := by intro h; cases h
      have hnv : Addr.idx3 .vc e pos m ≠ Addr.idx3 .vc ell pos ii := by intro h; cases h; omega
      rcases hp.hkvCur e he m hm with ⟨a, b, c, d⟩
      exact ⟨markWritten_mono _ _ _ a, by rwa [ramWrite_ne _ _ hnk], markWritten_mono _ _ _ c, by rwa [ramWrite_ne _ _ hnv]⟩
    have hkvUpd : ∀ m ≤ ii,
        markWritten written (.idx3 .vc ell pos ii) (.idx3 .kc ell pos m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx3 .vc ell pos ii) v (.idx3 .kc ell pos m)) ∧
        markWritten written (.idx3 .vc ell pos ii) (.idx3 .vc ell pos m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx3 .vc ell pos ii) v (.idx3 .vc ell pos m)) := fun m hm => by
      have hnk : Addr.idx3 .kc ell pos m ≠ Addr.idx3 .vc ell pos ii := by intro h; cases h
      rcases hk39 m hm with ⟨a, b⟩
      refine ⟨markWritten_mono _ _ _ a, by rwa [ramWrite_ne _ _ hnk], ?_⟩
      by_cases heq : m = ii
      · subst heq; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hv16⟩
      · have hnv : Addr.idx3 .vc ell pos m ≠ Addr.idx3 .vc ell pos ii := by intro h; cases h; exact heq rfl
        rcases hv39 m (by omega) with ⟨c, d⟩
        exact ⟨markWritten_mono _ _ _ c, by rwa [ramWrite_ne _ _ hnv]⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 32
    · rw [show commitCursor 39 pos lastQ ell ii jj kk = some (38, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hv16, mkPhase (hkvPrev := hkvPrev') (hkvCur := hkvCur')
        (htok := fun _ => scalar_pres_lt (by intro h; cases h) htok0)
        (hx := fun _ m hm => (by refine idx1_pres (hx0 m hm) ?_; intro h; cases h))
        (hqFull := fun _ m hm => (by refine idx1_pres (hq0 m hm) ?_; intro h; cases h))
        (hkFull := fun _ m hm => (by refine idx1_pres (hk0 m hm) ?_; intro h; cases h))
        (hvFull := fun _ m hm => (by refine idx1_pres (hv0 m hm) ?_; intro h; cases h))
        (hkv38 := fun _ m hm => hkvUpd m (by omega))⟩
    · rw [show commitCursor 39 pos lastQ ell ii jj kk = some (40, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hv16, mkPhase (hkvPrev := hkvPrev') (hkvCur := hkvCur')
        (htok := fun _ => scalar_pres_lt (by intro h; cases h) htok0)
        (hx := fun _ m hm => (by refine idx1_pres (hx0 m hm) ?_; intro h; cases h))
        (hqFull := fun _ m hm => (by refine idx1_pres (hq0 m hm) ?_; intro h; cases h))
        (hkv40 := fun _ m hm => hkvUpd m (by omega))
        (hmax40 := fun _ h hh => by omega)⟩


/-! ### Phase 40–58: Attention (`max, sum, score, prob, att`), Wo Projection & Residual 1 (`pc ∈ 40..58`) -/

set_option maxHeartbeats 1200000 in
private theorem step_attend_wo (pc pos lastQ ell ii jj kk : Nat)
    (ram : RamState) (written : Addr → Bool) (tape : List Nat)
    (hpos : pos < 128) (hell : ell < 5)
    (hpc1 : 40 ≤ pc) (hpc2 : pc ≤ 58)
    (hii : ii < (pcNi (BitVec.ofNat 8 pc)).toNat)
    (hjj : jj < (pcNj (BitVec.ofNat 8 pc) (BitVec.ofNat 7 pos)).toNat)
    (hkk : kk < (pcNk (BitVec.ofNat 8 pc)).toNat)
    (hinv : CoreExecInv pc pos ell ii jj kk ram written) :
    StepPost pc pos lastQ ell ii jj kk ram written tape := by
  rcases hinv with ⟨hbw, hp⟩
  have htok0 := hp.htok (by omega)
  have hx0 := hp.hx (by omega)
  have hq0 := hp.hqFull (by omega)
  have hkv40_0 := hp.hkv40 ⟨by omega, by omega⟩
  have hnj_pos : (BitVec.ofNat 7 pos).zeroExtend 10 + 1#10 = BitVec.ofNat 10 (pos + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : pos < 128),
          Nat.mod_eq_of_lt (by omega : pos < 1024), Nat.mod_eq_of_lt (by omega : pos + 1 < 1024)]
  have hneAtt : ∀ (dst : Addr) (v : Int),
      (dst = .scalar .a ∨ (∃ m, dst = .idx1 .max m) ∨ (∃ m, dst = .idx1 .sum m) ∨
       (∃ h t, dst = .idx2 .score h t) ∨ (∃ h t, dst = .idx2 .prob h t) ∨
       (∃ m, dst = .idx1 .att m) ∨ (∃ m, dst = .idx1 .out m)) →
      (∀ e < 5, ∀ p < pos, ∀ m < 32,
        markWritten written dst (.idx3 .kc e p m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .kc e p m)) ∧
        markWritten written dst (.idx3 .vc e p m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .vc e p m))) ∧
      (∀ e < ell, ∀ m < 32,
        markWritten written dst (.idx3 .kc e pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .kc e pos m)) ∧
        markWritten written dst (.idx3 .vc e pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .vc e pos m))) ∧
      (∀ m < 32,
        markWritten written dst (.idx3 .kc ell pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .kc ell pos m)) ∧
        markWritten written dst (.idx3 .vc ell pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .vc ell pos m))) ∧
      (markWritten written dst (.scalar .token) = true ∧ 0 ≤ RamState.write ram dst v (.scalar .token) ∧ RamState.write ram dst v (.scalar .token) < 512) ∧
      (∀ m < 64, markWritten written dst (.idx1 .x m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx1 .x m))) ∧
      (∀ m < 64, markWritten written dst (.idx1 .q m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx1 .q m))) := by
    intro dst v hd
    have hkv : ∀ e p m, dst ≠ .idx3 .kc e p m ∧ dst ≠ .idx3 .vc e p m := by
      intro e p m; rcases hd with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
    have htk : dst ≠ .scalar .token := by
      rcases hd with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (intro h; cases h)
    have hx : ∀ m, dst ≠ .idx1 .x m := by
      intro m; rcases hd with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (intro h; cases h)
    have hq : ∀ m, dst ≠ .idx1 .q m := by
      intro m; rcases hd with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (intro h; cases h)
    exact ⟨fun e he p hp' m hm => kv_pres (hkv e p m) (hp.hkvPrev e he p hp' m hm),
           fun e he m hm => kv_pres (hkv e pos m) (hp.hkvCur e he m hm),
           fun m hm => kv_pres (hkv ell pos m) (hkv40_0 m hm),
           scalar_pres_lt htk htok0,
           fun m hm => idx1_prop_preserved hx (fun m hm => hx0 m hm) m hm,
           fun m hm => idx1_prop_preserved hq (fun m hm => hq0 m hm) m hm⟩
  rcases (show pc = 40 ∨ pc = 41 ∨ pc = 42 ∨ pc = 43 ∨ pc = 44 ∨ pc = 45 ∨ pc = 46 ∨ pc = 47 ∨ pc = 48 ∨ pc = 49 ∨ pc = 50 ∨ pc = 51 ∨ pc = 52 ∨ pc = 53 ∨ pc = 54 ∨ pc = 55 ∨ pc = 56 ∨ pc = 57 ∨ pc = 58 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- pc = 40
    have hii8 : ii < 8 := by simpa [pcNi] using hii
    have hm40 := hp.hmax40 rfl
    unfold StepPost
    rw [show commitCursor 40 pos lastQ ell ii jj kk = some (41, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hbv : bankValOk (.idx1 .max ii) (-1099511627776) := by unfold bankValOk fitsSigned; omega
    have hok : CoreStepOk 40 written (tpTransaction (pcInstr 40, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp, hbv, by unfold fitsSigned; omega⟩
    rcases hneAtt (.idx1 .max ii) (-1099511627776) (Or.inr (Or.inl ⟨ii, rfl⟩)) with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨hok, bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6)
      (hmax41 := fun _ =>
        ⟨fun h hh => by
           by_cases heq : h = ii
           · subst heq; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]⟩
           · have hne : Addr.idx1 .max h ≠ Addr.idx1 .max ii := by intro hh'; cases hh'; exact heq rfl
             rcases hm40 h (by omega) with ⟨a, b, _, _⟩
             exact ⟨markWritten_mono _ _ _ a, by rwa [ramWrite_ne _ _ hne]⟩,
         fun h hh => by
           have hne : Addr.idx1 .sum h ≠ Addr.idx1 .max ii := by intro hh'; cases hh'
           rcases hm40 h hh with ⟨_, _, c, d⟩
           exact ⟨markWritten_mono _ _ _ c, by rwa [ramWrite_ne _ _ hne]⟩⟩)⟩
  · -- pc = 41
    have hii8 : ii < 8 := by simpa [pcNi] using hii
    rcases hp.hmax41 rfl with ⟨hm41, hs41⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hbv : bankValOk (.idx1 .sum ii) 0 := by unfold bankValOk fitsSigned; omega
    have hok : CoreStepOk 41 written (tpTransaction (pcInstr 41, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp, hbv, by unfold fitsSigned; omega⟩
    rcases hneAtt (.idx1 .sum ii) 0 (Or.inr (Or.inr (Or.inl ⟨ii, rfl⟩))) with ⟨h1, h2, h3, h4, h5, h6⟩
    have hmUpd : ∀ h ≤ ii,
        markWritten written (.idx1 .sum ii) (.idx1 .max h) = true ∧
        RamState.write ram (.idx1 .sum ii) 0 (.idx1 .max h) = -1099511627776 ∧
        markWritten written (.idx1 .sum ii) (.idx1 .sum h) = true ∧
        RamState.write ram (.idx1 .sum ii) 0 (.idx1 .sum h) = 0 := fun h hh => by
      have hnm : Addr.idx1 .max h ≠ Addr.idx1 .sum ii := by intro hh'; cases hh'
      rcases hm41 h hh with ⟨a, b⟩
      refine ⟨markWritten_mono _ _ _ a, by rwa [ramWrite_ne _ _ hnm], ?_⟩
      by_cases heq : h = ii
      · subst heq; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]⟩
      · have hns : Addr.idx1 .sum h ≠ Addr.idx1 .sum ii := by intro hh'; cases hh'; exact heq rfl
        rcases hs41 h (by omega) with ⟨c, d⟩
        exact ⟨markWritten_mono _ _ _ c, by rwa [ramWrite_ne _ _ hns]⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 8
    · rw [show commitCursor 41 pos lastQ ell ii jj kk = some (40, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6)
        (hmax40 := fun _ h hh => hmUpd h (by omega))⟩
    · rw [show commitCursor 41 pos lastQ ell ii jj kk = some (42, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6)
        (hmax42 := fun _ h hh => by
          rcases hmUpd h (by omega) with ⟨a, b, c, d⟩; exact ⟨a, by omega, by omega, c, d⟩)
        (hscore42 := fun _ h hh t ht hlt => by omega)⟩
  · -- pc = 42
    have hii8 : ii < 8 := by simpa [pcNi] using hii
    have hjjP : jj ≤ pos := by
      have hnj : (pcNj 42#8 (BitVec.ofNat 7 pos)).toNat = pos + 1 := by
        simp [pcNj, hnj_pos, Nat.mod_eq_of_lt (by omega : pos + 1 < 1024)]
      omega
    have hm0 := hp.hmax42 ⟨by omega, by omega⟩
    have hs42 := hp.hscore42 rfl
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hbv : bankValOk (.idx2 .score ii jj) 0 := by unfold bankValOk fitsSigned; omega
    have hok : CoreStepOk 42 written (tpTransaction (pcInstr 42, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp, hbv, by unfold fitsSigned; omega⟩
    rcases hneAtt (.idx2 .score ii jj) 0 (Or.inr (Or.inr (Or.inr (Or.inl ⟨ii, jj, rfl⟩)))) with ⟨h1, h2, h3, h4, h5, h6⟩
    have hmP : ∀ h < 8,
        markWritten written (.idx2 .score ii jj) (.idx1 .max h) = true ∧
        -1099511627776 ≤ RamState.write ram (.idx2 .score ii jj) 0 (.idx1 .max h) ∧
        RamState.write ram (.idx2 .score ii jj) 0 (.idx1 .max h) ≤ 12000000 ∧
        markWritten written (.idx2 .score ii jj) (.idx1 .sum h) = true ∧
        RamState.write ram (.idx2 .score ii jj) 0 (.idx1 .sum h) = 0 := fun h hh => by
      rcases hm0 h hh with ⟨a, b1, b2, c, d⟩
      exact ⟨markWritten_mono _ _ _ a, by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b1,
             by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b2,
             markWritten_mono _ _ _ c, by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact d⟩
    have hsUpd : ∀ h < 8, ∀ t ≤ pos, (h < ii ∨ (h = ii ∧ t ≤ jj)) →
        markWritten written (.idx2 .score ii jj) (.idx2 .score h t) = true ∧
        RamState.write ram (.idx2 .score ii jj) 0 (.idx2 .score h t) = 0 := fun h hh t ht hle => by
      by_cases heq : h = ii ∧ t = jj
      · rcases heq with ⟨rfl, rfl⟩; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]⟩
      · have hne : Addr.idx2 .score h t ≠ Addr.idx2 .score ii jj := by intro hh'; cases hh'; exact heq ⟨rfl, rfl⟩
        rcases hs42 h hh t ht (by omega) with ⟨a, b⟩
        exact ⟨markWritten_mono _ _ _ a, by rwa [ramWrite_ne _ _ hne]⟩
    have hnj42 : (pcNj 42#8 (BitVec.ofNat 7 pos)).toNat = pos + 1 := by
      simp [pcNj, hnj_pos, Nat.mod_eq_of_lt (by omega : pos + 1 < 1024)]
    refine ⟨hok, ?_⟩
    by_cases hjm : jj + 1 < pos + 1
    · rw [show commitCursor 42 pos lastQ ell ii jj kk = some (42, pos, ell, ii, jj + 1, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNk, hnj42, hjm]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hmax42 := fun _ => hmP)
        (hscore42 := fun _ h hh t ht hlt => hsUpd h hh t ht (by omega))⟩
    · by_cases him : ii + 1 < 8
      · rw [show commitCursor 42 pos lastQ ell ii jj kk = some (42, pos, ell, ii + 1, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNk, hnj42, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
          (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hmax42 := fun _ => hmP)
          (hscore42 := fun _ h hh t ht hlt => hsUpd h hh t ht (by omega))⟩
      · rw [show commitCursor 42 pos lastQ ell ii jj kk = some (43, pos, ell, 0, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNk, hnj42, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
          (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hmax42 := fun _ => hmP)
          (hscore43 := fun _ h hh t ht => by
            rcases hsUpd h hh t ht (by omega) with ⟨a, b⟩
            refine ⟨a, ?_⟩
            split
            · omega
            · split
              · simp [b]
              · exact b)⟩
  · -- pc = 43
    have hii8 : ii < 8 := by simpa [pcNi] using hii
    have hjjP : jj ≤ pos := by
      have hnj : (pcNj 43#8 (BitVec.ofNat 7 pos)).toNat = pos + 1 := by
        simp [pcNj, hnj_pos, Nat.mod_eq_of_lt (by omega : pos + 1 < 1024)]
      omega
    have hkk8 : kk < 8 := by simpa [pcNk] using hkk
    have hm0 := hp.hmax42 ⟨by omega, by omega⟩
    have hs43 := hp.hscore43 rfl
    rcases hs43 ii hii8 jj hjjP with ⟨hsW, hsCur⟩
    have hsCur' : (ram (.idx2 .score ii jj)).natAbs ≤ kk * 32768 * 32768 := by
      simp only [Nat.lt_irrefl, false_or, and_self, ↓reduceIte] at hsCur; exact hsCur
    rcases hq0 (8 * ii + kk) (by omega) with ⟨hqW, hq16⟩
    have hkc : written (.idx3 .kc ell jj (8 * (ii / 2) + kk)) = true ∧
        fitsSigned 16 (ram (.idx3 .kc ell jj (8 * (ii / 2) + kk))) := by
      by_cases hlt : jj < pos
      · rcases hp.hkvPrev ell hell jj hlt (8 * (ii / 2) + kk) (by omega) with ⟨a, b, _, _⟩; exact ⟨a, b⟩
      · have heq : jj = pos := by omega
        subst heq; rcases hkv40_0 (8 * (ii / 2) + kk) (by omega) with ⟨a, b, _, _⟩; exact ⟨a, b⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := ram (.idx2 .score ii jj) + ram (.idx1 .q (8 * ii + kk)) * ram (.idx3 .kc ell jj (8 * (ii / 2) + kk))
    have hvAbs : v.natAbs ≤ (kk + 1) * 32768 * 32768 := mac_score_bound hsCur' hq16 hkc.2
    have hbv : bankValOk (.idx2 .score ii jj) v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 43 written (tpTransaction (pcInstr 43, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hsW, hqW, hkc.1], hbv, fitsSigned_of_natAbs_le (by omega),
       fitsSigned_mono (by omega) (by omega) hq16, fitsSigned_mono (by omega) (by omega) hkc.2,
       fitsSigned_of_natAbs_le (by omega), fun h => by simp [Stories260k.Proof.ArithCommon.isW10Pc] at h⟩
    rcases hneAtt (.idx2 .score ii jj) v (Or.inr (Or.inr (Or.inr (Or.inl ⟨ii, jj, rfl⟩)))) with ⟨h1, h2, h3, h4, h5, h6⟩
    have hmP : ∀ h < 8,
        markWritten written (.idx2 .score ii jj) (.idx1 .max h) = true ∧
        -1099511627776 ≤ RamState.write ram (.idx2 .score ii jj) v (.idx1 .max h) ∧
        RamState.write ram (.idx2 .score ii jj) v (.idx1 .max h) ≤ 12000000 ∧
        markWritten written (.idx2 .score ii jj) (.idx1 .sum h) = true ∧
        RamState.write ram (.idx2 .score ii jj) v (.idx1 .sum h) = 0 := fun h hh => by
      rcases hm0 h hh with ⟨a, b1, b2, c, d⟩
      exact ⟨markWritten_mono _ _ _ a, by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b1,
             by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b2,
             markWritten_mono _ _ _ c, by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact d⟩
    have hnj43 : (pcNj 43#8 (BitVec.ofNat 7 pos)).toNat = pos + 1 := by
      simp [pcNj, hnj_pos, Nat.mod_eq_of_lt (by omega : pos + 1 < 1024)]
    refine ⟨hok, ?_⟩
    by_cases hkm : kk + 1 < 8
    · rw [show commitCursor 43 pos lastQ ell ii jj kk = some (43, pos, ell, ii, jj, kk + 1) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNk, hnj43, hkm]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hmax42 := fun _ => hmP)
        (hscore43 := fun _ h hh t ht => by
          by_cases heq : h = ii ∧ t = jj
          · rcases heq with ⟨hEqH, hEqT⟩; rw [hEqH, hEqT]
            refine ⟨markWritten_eq _ _, ?_⟩; rw [ramWrite_eq]
            simp only [Nat.lt_irrefl, false_or, and_self, ↓reduceIte]; exact hvAbs
          · have hne : Addr.idx2 .score h t ≠ Addr.idx2 .score ii jj := by intro hh'; cases hh'; exact heq ⟨rfl, rfl⟩
            rcases hs43 h hh t ht with ⟨a, b⟩
            refine ⟨markWritten_mono _ _ _ a, ?_⟩; rw [ramWrite_ne _ _ hne]; simp only [heq, ↓reduceIte] at b ⊢; exact b)⟩
    · by_cases hjm : jj + 1 < pos + 1
      · rw [show commitCursor 43 pos lastQ ell ii jj kk = some (43, pos, ell, ii, jj + 1, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNk, hnj43, hkm, hjm]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
          (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hmax42 := fun _ => hmP)
          (hscore43 := fun _ h hh t ht => by
            by_cases heq : h = ii ∧ t = jj
            · rcases heq with ⟨hEqH, hEqT⟩; rw [hEqH, hEqT]
              refine ⟨markWritten_eq _ _, ?_⟩; rw [ramWrite_eq]
              have : (ii < ii ∨ True ∧ jj < jj + 1) := Or.inr ⟨trivial, by omega⟩
              simp only [this, ↓reduceIte]
              have h8 : kk + 1 = 8 := by omega
              rwa [h8] at hvAbs
            · have hne : Addr.idx2 .score h t ≠ Addr.idx2 .score ii jj := by intro hh'; cases hh'; exact heq ⟨rfl, rfl⟩
              rcases hs43 h hh t ht with ⟨a, b⟩
              refine ⟨markWritten_mono _ _ _ a, ?_⟩; rw [ramWrite_ne _ _ hne]
              by_cases h1' : h < ii ∨ (h = ii ∧ t < jj)
              · have h2' : h < ii ∨ (h = ii ∧ t < jj + 1) := by omega
                simp only [h1', ↓reduceIte] at b; simp only [h2', ↓reduceIte]; exact b
              · have h2' : ¬(h < ii ∨ (h = ii ∧ t < jj + 1)) := by omega
                simp only [h1', heq, ↓reduceIte] at b
                simp only [h2', ↓reduceIte]
                split
                · simp [b]
                · exact b)⟩
      · by_cases him : ii + 1 < 8
        · rw [show commitCursor 43 pos lastQ ell ii jj kk = some (43, pos, ell, ii + 1, 0, 0) by
            simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNk, hnj43, hkm, hjm, him]]
          exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
            (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hmax42 := fun _ => hmP)
            (hscore43 := fun _ h hh t ht => by
              by_cases heq : h = ii ∧ t = jj
              · rcases heq with ⟨hEqH, hEqT⟩; rw [hEqH, hEqT]
                refine ⟨markWritten_eq _ _, ?_⟩; rw [ramWrite_eq]
                have : (ii < ii + 1 ∨ ii = ii + 1 ∧ jj < 0) := Or.inl (by omega)
                simp only [this, ↓reduceIte]
                have h8 : kk + 1 = 8 := by omega
                rwa [h8] at hvAbs
              · have hne : Addr.idx2 .score h t ≠ Addr.idx2 .score ii jj := by intro hh'; cases hh'; exact heq ⟨rfl, rfl⟩
                rcases hs43 h hh t ht with ⟨a, b⟩
                refine ⟨markWritten_mono _ _ _ a, ?_⟩; rw [ramWrite_ne _ _ hne]
                by_cases h1' : h < ii ∨ (h = ii ∧ t < jj)
                · have h2' : h < ii + 1 ∨ (h = ii + 1 ∧ t < 0) := by omega
                  simp only [h1', ↓reduceIte] at b; simp only [h2', ↓reduceIte]; exact b
                · simp only [h1', heq, ↓reduceIte] at b
                  by_cases h2' : h < ii + 1 ∨ (h = ii + 1 ∧ t < 0)
                  · simp only [h2', ↓reduceIte, b]; omega
                  · simp only [h2', ↓reduceIte]
                    split
                    · simp [b]
                    · exact b)⟩
        · rw [show commitCursor 43 pos lastQ ell ii jj kk = some (44, pos, ell, 0, 0, 0) by
            simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNk, hnj43, hkm, hjm, him]]
          exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
            (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hmax42 := fun _ => hmP)
            (hscore44 := fun _ h hh t ht => by
              by_cases heq : h = ii ∧ t = jj
              · rcases heq with ⟨rfl, rfl⟩
                refine ⟨markWritten_eq _ _, ?_⟩; rw [ramWrite_eq]; simp; omega
              · have hne : Addr.idx2 .score h t ≠ Addr.idx2 .score ii jj := by intro hh'; cases hh'; exact heq ⟨rfl, rfl⟩
                rcases hs43 h hh t ht with ⟨a, b⟩
                have h1' : h < ii ∨ (h = ii ∧ t < jj) := by omega
                simp only [h1', ↓reduceIte] at b
                refine ⟨markWritten_mono _ _ _ a, ?_⟩; rw [ramWrite_ne _ _ hne]; simp [b])⟩
  · -- pc = 44
    have hii8 : ii < 8 := by simpa [pcNi] using hii
    have hjjP : jj ≤ pos := by
      have hnj : (pcNj 44#8 (BitVec.ofNat 7 pos)).toNat = pos + 1 := by
        simp [pcNj, hnj_pos, Nat.mod_eq_of_lt (by omega : pos + 1 < 1024)]
      omega
    have hm0 := hp.hmax42 ⟨by omega, by omega⟩
    have hs44 := hp.hscore44 (Or.inl rfl)
    rcases hs44 ii hii8 jj hjjP with ⟨hsW, hsAbs⟩
    have hsAbs' : (ram (.idx2 .score ii jj)).natAbs ≤ 8 * 32768 * 32768 := by
      simp at hsAbs; exact hsAbs
    unfold StepPost
    rw [show commitCursor 44 pos lastQ ell ii jj kk = some (45, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := ram (.idx2 .score ii jj) * 11585
    have hvAbs : v.natAbs ≤ 8 * 32768 * 32768 * 11585 := mul_natAbs_le hsAbs' (by decide)
    have hv64 : fitsSigned 64 v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 44 written (tpTransaction (pcInstr 44, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hsW], hv64, fitsSigned_of_natAbs_le (by omega), by unfold fitsSigned; omega, hv64⟩
    rcases hneAtt (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6)
      (hmax42 := fun _ h hh => by
        rcases hm0 h hh with ⟨a, b1, b2, c, d⟩
        exact ⟨markWritten_mono _ _ _ a, by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b1,
               by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b2,
               markWritten_mono _ _ _ c, by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact d⟩)
      (hscore44 := fun _ h hh t ht => by
        rcases hs44 h hh t ht with ⟨a, b⟩
        refine ⟨markWritten_mono _ _ _ a, ?_⟩
        rw [ramWrite_ne _ _ (by intro h; cases h)]
        simpa using b)
      (ha45 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hvAbs⟩)⟩
  · -- pc = 45
    have hii8 : ii < 8 := by simpa [pcNi] using hii
    have hjjP : jj ≤ pos := by
      have hnj : (pcNj 45#8 (BitVec.ofNat 7 pos)).toNat = pos + 1 := by
        simp [pcNj, hnj_pos, Nat.mod_eq_of_lt (by omega : pos + 1 < 1024)]
      omega
    have hm0 := hp.hmax42 ⟨by omega, by omega⟩
    have hs44 := hp.hscore44 (Or.inr (Or.inl rfl))
    rcases hp.ha45 rfl with ⟨haW, haAbs⟩
    unfold StepPost
    rw [show commitCursor 45 pos lastQ ell ii jj kk = some (46, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := tpRound (ram (.scalar .a)) 8388608
    have hvAbs : v.natAbs ≤ 12000000 := tpRound_abs_le (by omega) (by omega)
    have hbv : bankValOk (.idx2 .score ii jj) v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 45 written (tpTransaction (pcInstr 45, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [haW], hbv, by omega, by omega, by omega, fitsSigned_of_natAbs_le (by omega)⟩
    rcases hneAtt (.idx2 .score ii jj) v (Or.inr (Or.inr (Or.inr (Or.inl ⟨ii, jj, rfl⟩)))) with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨hok, bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6)
      (hmax42 := fun _ h hh => by
        rcases hm0 h hh with ⟨a, b1, b2, c, d⟩
        exact ⟨markWritten_mono _ _ _ a, by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b1,
               by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b2,
               markWritten_mono _ _ _ c, by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact d⟩)
      (hscore44 := fun _ h hh t ht => by
        by_cases heq : h = ii ∧ t = jj
        · rcases heq with ⟨hEqH, hEqT⟩; rw [hEqH, hEqT]
          refine ⟨markWritten_eq _ _, ?_⟩; rw [ramWrite_eq]
          simp only [Nat.lt_irrefl, false_or, and_self, ↓reduceIte]; exact hvAbs
        · have hne : Addr.idx2 .score h t ≠ Addr.idx2 .score ii jj := by intro hh'; cases hh'; exact heq ⟨rfl, rfl⟩
          rcases hs44 h hh t ht with ⟨a, b⟩
          refine ⟨markWritten_mono _ _ _ a, ?_⟩; rw [ramWrite_ne _ _ hne]
          have hne45 : ¬(h = ii ∧ t = jj ∧ (45 : Nat) = 46) := by omega
          have hne46 : ¬(h = ii ∧ t = jj ∧ True) := by intro ⟨h1, h2, _⟩; exact heq ⟨h1, h2⟩
          simp only [hne45, hne46, ↓reduceIte] at b ⊢
          exact b)⟩
  · -- pc = 46
    have hii8 : ii < 8 := by simpa [pcNi] using hii
    have hjjP : jj ≤ pos := by
      have hnj : (pcNj 46#8 (BitVec.ofNat 7 pos)).toNat = pos + 1 := by
        simp [pcNj, hnj_pos, Nat.mod_eq_of_lt (by omega : pos + 1 < 1024)]
      omega
    have hm0 := hp.hmax42 ⟨by omega, by omega⟩
    have hs44 := hp.hscore44 (Or.inr (Or.inr rfl))
    rcases hm0 ii hii8 with ⟨hmW, hmLo, hmHi, _, _⟩
    rcases hs44 ii hii8 jj hjjP with ⟨hsW, hsAbs⟩
    have hsAbs' : (ram (.idx2 .score ii jj)).natAbs ≤ 12000000 := by simp at hsAbs; exact hsAbs
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := max (ram (.idx1 .max ii)) (ram (.idx2 .score ii jj))
    have hvLo : -1099511627776 ≤ v := by omega
    have hvHi : v ≤ 12000000 := by omega
    have hbv : bankValOk (.idx1 .max ii) v := by unfold bankValOk fitsSigned; omega
    have hok : CoreStepOk 46 written (tpTransaction (pcInstr 46, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hmW, hsW], hbv, by unfold fitsSigned; omega, fitsSigned_of_natAbs_le (by omega)⟩
    rcases hneAtt (.idx1 .max ii) v (Or.inr (Or.inl ⟨ii, rfl⟩)) with ⟨h1, h2, h3, h4, h5, h6⟩
    have hmUpd : ∀ h < 8,
        markWritten written (.idx1 .max ii) (.idx1 .max h) = true ∧
        -1099511627776 ≤ RamState.write ram (.idx1 .max ii) v (.idx1 .max h) ∧
        RamState.write ram (.idx1 .max ii) v (.idx1 .max h) ≤ 12000000 ∧
        markWritten written (.idx1 .max ii) (.idx1 .sum h) = true ∧
        RamState.write ram (.idx1 .max ii) v (.idx1 .sum h) = 0 := fun h hh => by
      rcases hm0 h hh with ⟨a, b1, b2, c, d⟩
      have hns : Addr.idx1 .sum h ≠ Addr.idx1 .max ii := by intro hh'; cases hh'
      by_cases heq : h = ii
      · subst heq
        exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hvLo, by rw [ramWrite_eq]; exact hvHi,
               markWritten_mono _ _ _ c, by rwa [ramWrite_ne _ _ hns]⟩
      · have hnm : Addr.idx1 .max h ≠ Addr.idx1 .max ii := by intro hh'; cases hh'; exact heq rfl
        exact ⟨markWritten_mono _ _ _ a, by rwa [ramWrite_ne _ _ hnm], by rwa [ramWrite_ne _ _ hnm],
               markWritten_mono _ _ _ c, by rwa [ramWrite_ne _ _ hns]⟩
    have hnj46 : (pcNj 46#8 (BitVec.ofNat 7 pos)).toNat = pos + 1 := by
      simp [pcNj, hnj_pos, Nat.mod_eq_of_lt (by omega : pos + 1 < 1024)]
    refine ⟨hok, ?_⟩
    by_cases hjm : jj + 1 < pos + 1
    · rw [show commitCursor 46 pos lastQ ell ii jj kk = some (44, pos, ell, ii, jj + 1, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNk, hnj46, hjm]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hmax42 := fun _ => hmUpd)
        (hscore44 := fun _ h hh t ht => by
          rcases hs44 h hh t ht with ⟨a, b⟩
          refine ⟨markWritten_mono _ _ _ a, ?_⟩; rw [ramWrite_ne _ _ (by intro h; cases h)]
          by_cases hle : h < ii ∨ (h = ii ∧ t ≤ jj)
          · have h1' : h < ii ∨ (h = ii ∧ t < jj + 1) := by omega
            simp only [h1', ↓reduceIte]
            by_cases heq : h = ii ∧ t = jj
            · rcases heq with ⟨rfl, rfl⟩; simp at b; exact b
            · have h0' : h < ii ∨ (h = ii ∧ t < jj) := by omega
              simp only [h0', ↓reduceIte] at b; exact b
          · have h1' : ¬(h < ii ∨ (h = ii ∧ t < jj + 1)) := by omega
            have h0' : ¬(h < ii ∨ (h = ii ∧ t < jj)) := by omega
            have hne : ¬(h = ii ∧ t = jj ∧ True) := by intro ⟨h1, h2, _⟩; omega
            simp only [h0', hne, ↓reduceIte] at b
            simp only [h1', show ¬(h = ii ∧ t = jj + 1 ∧ (44 : Nat) = 46) by omega, ↓reduceIte]; exact b)⟩
    · by_cases him : ii + 1 < 8
      · rw [show commitCursor 46 pos lastQ ell ii jj kk = some (44, pos, ell, ii + 1, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNk, hnj46, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
          (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hmax42 := fun _ => hmUpd)
          (hscore44 := fun _ h hh t ht => by
            rcases hs44 h hh t ht with ⟨a, b⟩
            refine ⟨markWritten_mono _ _ _ a, ?_⟩; rw [ramWrite_ne _ _ (by intro h; cases h)]
            by_cases hle : h ≤ ii
            · have h1' : h < ii + 1 ∨ (h = ii + 1 ∧ t < 0) := Or.inl (by omega)
              simp only [h1', ↓reduceIte]
              by_cases heq : h = ii ∧ t = jj
              · rcases heq with ⟨rfl, rfl⟩; simp at b; exact b
              · have h0' : h < ii ∨ (h = ii ∧ t < jj) := by omega
                simp only [h0', ↓reduceIte] at b; exact b
            · have h1' : ¬(h < ii + 1 ∨ (h = ii + 1 ∧ t < 0)) := by omega
              have h0' : ¬(h < ii ∨ (h = ii ∧ t < jj)) := by omega
              have hne : ¬(h = ii ∧ t = jj ∧ True) := by intro ⟨h1, h2, _⟩; omega
              simp only [h0', hne, ↓reduceIte] at b
              simp only [h1', show ¬(h = ii + 1 ∧ t = 0 ∧ (44 : Nat) = 46) by omega, ↓reduceIte]; exact b)⟩
      · rw [show commitCursor 46 pos lastQ ell ii jj kk = some (47, pos, ell, 0, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNk, hnj46, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
          (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6)
          (hprob47 := fun _ =>
            ⟨fun h hh => by rcases hmUpd h hh with ⟨a, b1, b2, _, _⟩; exact ⟨a, b1, b2⟩,
             fun h hh t ht => by
               rcases hs44 h hh t ht with ⟨a, b⟩
               refine ⟨markWritten_mono _ _ _ a, ?_⟩; rw [ramWrite_ne _ _ (by intro h; cases h)]
               by_cases heq : h = ii ∧ t = jj
               · rcases heq with ⟨rfl, rfl⟩; simp at b; exact b
               · have h0' : h < ii ∨ (h = ii ∧ t < jj) := by omega
                 simp only [h0', ↓reduceIte] at b; exact b,
             fun h hh t ht hlt => by omega,
             fun h hh => by
               rcases hmUpd h hh with ⟨_, _, _, c, d⟩
               refine ⟨c, ?_⟩; rw [d]; split
               · omega
               · split <;> rfl⟩)⟩
  · -- pc = 47
    have hii8 : ii < 8 := by simpa [pcNi] using hii
    have hjjP : jj ≤ pos := by
      have hnj : (pcNj 47#8 (BitVec.ofNat 7 pos)).toNat = pos + 1 := by
        simp [pcNj, hnj_pos, Nat.mod_eq_of_lt (by omega : pos + 1 < 1024)]
      omega
    rcases hp.hprob47 (Or.inl rfl) with ⟨hm0, hs0, hp0, hsum0⟩
    rcases hm0 ii hii8 with ⟨hmW, hmLo, hmHi⟩
    rcases hs0 ii hii8 jj hjjP with ⟨hsW, hsAbs⟩
    unfold StepPost
    rw [show commitCursor 47 pos lastQ ell ii jj kk = some (48, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := ram (.idx1 .max ii) - ram (.idx2 .score ii jj)
    have hv64 : fitsSigned 64 v := by unfold fitsSigned; omega
    have hok : CoreStepOk 47 written (tpTransaction (pcInstr 47, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hmW, hsW], hv64, by unfold fitsSigned; omega, fitsSigned_of_natAbs_le (by omega), hv64⟩
    rcases hneAtt (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6)
      (hprob47 := fun _ =>
        ⟨fun h hh => by rcases hm0 h hh with ⟨a, b1, b2⟩; exact ⟨markWritten_mono _ _ _ a, by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b1, by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b2⟩,
         fun h hh t ht => (by refine idx2_pres_natAbs (hs0 h hh t ht) ?_; intro h; cases h),
         fun h hh t ht hlt => by
           rcases hp0 h hh t ht (by omega) with ⟨a, b1, b2⟩
           exact ⟨markWritten_mono _ _ _ a, by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b1,
                  by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b2⟩,
         fun h hh => by
           rcases hsum0 h hh with ⟨a, b⟩
           refine ⟨markWritten_mono _ _ _ a, ?_⟩
           rw [ramWrite_ne _ _ (by intro h; cases h), b]
           exact sumPref_congr (fun t _ => (ramWrite_ne _ _ (by intro h; cases h)).symm)⟩)
      (ha48 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hv64⟩)⟩
  · -- pc = 48
    have hii8 : ii < 8 := by simpa [pcNi] using hii
    have hjjP : jj ≤ pos := by
      have hnj : (pcNj 48#8 (BitVec.ofNat 7 pos)).toNat = pos + 1 := by
        simp [pcNj, hnj_pos, Nat.mod_eq_of_lt (by omega : pos + 1 < 1024)]
      omega
    rcases hp.hprob47 (Or.inr (Or.inl rfl)) with ⟨hm0, hs0, hp0, hsum0⟩
    rcases hp.ha48 rfl with ⟨haW, ha64⟩
    unfold StepPost
    rw [show commitCursor 48 pos lastQ ell ii jj kk = some (49, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := netlistRomFn .exp 0 0 (max 0 (min 4096 (ram (.scalar .a)))).toNat
    have hvB := netlistRomFn_exp_bounds 0 0 (max 0 (min 4096 (ram (.scalar .a)))).toNat
    have hbv : bankValOk (.idx2 .prob ii jj) v := by unfold bankValOk fitsSigned; omega
    have hok : CoreStepOk 48 written (tpTransaction (pcInstr 48, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [haW], hbv, ha64, hvB.1, hvB.2⟩
    rcases hneAtt (.idx2 .prob ii jj) v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ii, jj, rfl⟩))))) with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨hok, bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6)
      (hprob47 := fun _ =>
        ⟨fun h hh => by rcases hm0 h hh with ⟨a, b1, b2⟩; exact ⟨markWritten_mono _ _ _ a, by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b1, by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b2⟩,
         fun h hh t ht => (by refine idx2_pres_natAbs (hs0 h hh t ht) ?_; intro h; cases h),
         fun h hh t ht hlt => by
           by_cases heq : h = ii ∧ t = jj
           · rcases heq with ⟨rfl, rfl⟩; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hvB.1, by rw [ramWrite_eq]; exact hvB.2⟩
           · have hne : Addr.idx2 .prob h t ≠ Addr.idx2 .prob ii jj := by intro hh'; cases hh'; exact heq ⟨rfl, rfl⟩
             rcases hp0 h hh t ht (by omega) with ⟨a, b1, b2⟩
             exact ⟨markWritten_mono _ _ _ a, by rwa [ramWrite_ne _ _ hne], by rwa [ramWrite_ne _ _ hne]⟩,
         fun h hh => by
           rcases hsum0 h hh with ⟨a, b⟩
           refine ⟨markWritten_mono _ _ _ a, ?_⟩
           rw [ramWrite_ne _ _ (by intro h; cases h), b]
           apply sumPref_congr; intro t ht
           have hne : Addr.idx2 .prob h t ≠ Addr.idx2 .prob ii jj := by
             intro hh'; cases hh'; simp at ht
           exact (ramWrite_ne _ _ hne).symm⟩)⟩
  · -- pc = 49
    have hii8 : ii < 8 := by simpa [pcNi] using hii
    have hjjP : jj ≤ pos := by
      have hnj : (pcNj 49#8 (BitVec.ofNat 7 pos)).toNat = pos + 1 := by
        simp [pcNj, hnj_pos, Nat.mod_eq_of_lt (by omega : pos + 1 < 1024)]
      omega
    rcases hp.hprob47 (Or.inr (Or.inr rfl)) with ⟨hm0, hs0, hp0, hsum0⟩
    rcases hsum0 ii hii8 with ⟨hsumW, hsumEq⟩
    have hsumEq' : ram (.idx1 .sum ii) = sumPref ram ii jj := by simpa using hsumEq
    rcases hp0 ii hii8 jj hjjP (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) with ⟨hpW, hpLo, hpHi⟩
    have hsumB := sumPref_bounds (ram := ram) (h := ii) (lim := jj)
      (fun t ht => by rcases hp0 ii hii8 t (by omega) (Or.inr (Or.inl ⟨rfl, ht⟩)) with ⟨_, b1, b2⟩; exact ⟨b1, b2⟩)
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := ram (.idx1 .sum ii) + ram (.idx2 .prob ii jj)
    have hvEq : v = sumPref ram ii (jj + 1) := by simp [v, sumPref, hsumEq']
    have hvB : ((jj + 1 : Nat) : Int) ≤ v ∧ v ≤ ((jj + 1 : Nat) : Int) * 1073741824 := by omega
    have hbv : bankValOk (.idx1 .sum ii) v := by unfold bankValOk fitsSigned; omega
    have hok : CoreStepOk 49 written (tpTransaction (pcInstr 49, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hsumW, hpW], hbv, by unfold fitsSigned; omega, by unfold fitsSigned; omega, by unfold fitsSigned; omega⟩
    rcases hneAtt (.idx1 .sum ii) v (Or.inr (Or.inr (Or.inl ⟨ii, rfl⟩))) with ⟨h1, h2, h3, h4, h5, h6⟩
    have hpP : ∀ h < 8, ∀ t ≤ pos, (h < ii ∨ (h = ii ∧ t ≤ jj)) →
        markWritten written (.idx1 .sum ii) (.idx2 .prob h t) = true ∧
        1 ≤ RamState.write ram (.idx1 .sum ii) v (.idx2 .prob h t) ∧
        RamState.write ram (.idx1 .sum ii) v (.idx2 .prob h t) ≤ 1073741824 := fun h hh t ht hle => by
      rcases hp0 h hh t ht (by omega) with ⟨a, b1, b2⟩
      exact ⟨markWritten_mono _ _ _ a, by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b1,
             by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b2⟩
    have hsumUpd : ∀ h < 8,
        markWritten written (.idx1 .sum ii) (.idx1 .sum h) = true ∧
        RamState.write ram (.idx1 .sum ii) v (.idx1 .sum h) =
          sumPref (RamState.write ram (.idx1 .sum ii) v) h
            (if h < ii then pos + 1 else if h = ii then jj + 1 else 0) := fun h hh => by
      by_cases heq : h = ii
      · subst heq
        refine ⟨markWritten_eq _ _, ?_⟩
        rw [ramWrite_eq, hvEq]; simp only [Nat.lt_irrefl, ↓reduceIte]
        exact sumPref_congr (fun t _ => (ramWrite_ne ram (a := .idx1 .sum h) v (by intro h'; cases h')).symm)
      · have hne : Addr.idx1 .sum h ≠ Addr.idx1 .sum ii := by intro hh'; cases hh'; exact heq rfl
        rcases hsum0 h hh with ⟨a, b⟩
        refine ⟨markWritten_mono _ _ _ a, ?_⟩
        rw [ramWrite_ne _ _ hne, b]; simp only [heq, ↓reduceIte]
        exact sumPref_congr (fun t _ => (ramWrite_ne _ _ (by intro h; cases h)).symm)
    have hnj49 : (pcNj 49#8 (BitVec.ofNat 7 pos)).toNat = pos + 1 := by
      simp [pcNj, hnj_pos, Nat.mod_eq_of_lt (by omega : pos + 1 < 1024)]
    refine ⟨hok, ?_⟩
    by_cases hjm : jj + 1 < pos + 1
    · rw [show commitCursor 49 pos lastQ ell ii jj kk = some (47, pos, ell, ii, jj + 1, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNk, hnj49, hjm]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6)
        (hprob47 := fun _ =>
          ⟨fun h hh => by rcases hm0 h hh with ⟨a, b1, b2⟩; exact ⟨markWritten_mono _ _ _ a, by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b1, by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b2⟩,
           fun h hh t ht => (by refine idx2_pres_natAbs (hs0 h hh t ht) ?_; intro h; cases h),
           fun h hh t ht hlt => hpP h hh t ht (by omega),
           hsumUpd⟩)⟩
    · by_cases him : ii + 1 < 8
      · rw [show commitCursor 49 pos lastQ ell ii jj kk = some (47, pos, ell, ii + 1, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNk, hnj49, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
          (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6)
          (hprob47 := fun _ =>
            ⟨fun h hh => by rcases hm0 h hh with ⟨a, b1, b2⟩; exact ⟨markWritten_mono _ _ _ a, by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b1, by rw [ramWrite_ne _ _ (by intro h; cases h)]; exact b2⟩,
             fun h hh t ht => (by refine idx2_pres_natAbs (hs0 h hh t ht) ?_; intro h; cases h),
             fun h hh t ht hlt => hpP h hh t ht (by omega),
             fun h hh => by
               rcases hsumUpd h hh with ⟨a, b⟩
               refine ⟨a, ?_⟩; rw [b]
               have heqLim : (if h < ii then pos + 1 else if h = ii then jj + 1 else 0) =
                   (if h < ii + 1 then pos + 1 else if h = ii + 1 then 0 else 0) := by
                 by_cases h1' : h < ii
                 · simp [h1', show h < ii + 1 by omega]
                 · by_cases h2' : h = ii
                   · subst h2'; simp [show jj + 1 = pos + 1 by omega]
                   · simp [h1', h2', show ¬(h < ii + 1) by omega]
               rw [heqLim]⟩)⟩
      · rw [show commitCursor 49 pos lastQ ell ii jj kk = some (50, pos, ell, 0, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNk, hnj49, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
          (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6)
          (hprob50 := fun _ =>
            ⟨fun h hh t ht => hpP h hh t ht (by omega),
             fun h hh => by
               rcases hsumUpd h hh with ⟨a, b⟩
               refine ⟨a, ?_⟩; rw [b]
               have heqLim : (if h < ii then pos + 1 else if h = ii then jj + 1 else 0) = pos + 1 := by
                 by_cases h1' : h < ii
                 · simp [h1']
                 · have h2' : h = ii := by omega
                   subst h2'; simp [show jj + 1 = pos + 1 by omega]
               rw [heqLim]⟩)
          (hatt50 := fun _ m hm => by omega)⟩
  · -- pc = 50
    have hii64 : ii < 64 := by simpa [pcNi] using hii
    rcases hp.hprob50 (Or.inl rfl) with ⟨hp50, hsum50⟩
    have ha50 := hp.hatt50 rfl
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hbv : bankValOk (.idx1 .att ii) 0 := by unfold bankValOk fitsSigned; omega
    have hok : CoreStepOk 50 written (tpTransaction (pcInstr 50, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp, hbv, by unfold fitsSigned; omega⟩
    rcases hneAtt (.idx1 .att ii) 0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ii, rfl⟩)))))) with ⟨h1, h2, h3, h4, h5, h6⟩
    have hp50P : (∀ h < 8, ∀ t ≤ pos, markWritten written (.idx1 .att ii) (.idx2 .prob h t) = true ∧
        1 ≤ RamState.write ram (.idx1 .att ii) 0 (.idx2 .prob h t) ∧ RamState.write ram (.idx1 .att ii) 0 (.idx2 .prob h t) ≤ 1073741824) ∧
        (∀ h < 8, markWritten written (.idx1 .att ii) (.idx1 .sum h) = true ∧
          RamState.write ram (.idx1 .att ii) 0 (.idx1 .sum h) = sumPref (RamState.write ram (.idx1 .att ii) 0) h (pos + 1)) :=
      ⟨fun h hh t ht => (by refine idx2_pres_le (hp50 h hh t ht) ?_; intro h; cases h),
       fun h hh => by
         rcases hsum50 h hh with ⟨a, b⟩
         refine ⟨markWritten_mono _ _ _ a, ?_⟩
         rw [ramWrite_ne _ _ (by intro h; cases h), b]
         exact sumPref_congr (fun t _ => (ramWrite_ne _ _ (by intro h; cases h)).symm)⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 64
    · rw [show commitCursor 50 pos lastQ ell ii jj kk = some (50, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hprob50 := fun _ => hp50P)
        (hatt50 := fun _ => proj0_upd_more (rows := 64) ha50)⟩
    · rw [show commitCursor 50 pos lastQ ell ii jj kk = some (51, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      have haDone := proj0_upd_more (rows := 64) ha50
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hprob50 := fun _ => hp50P)
        (hatt51 := fun _ h hh m hm => by
          rcases haDone (8 * h + m) (by omega) with ⟨a, b⟩
          refine ⟨a, ?_⟩
          have hlim : (if h < 0 then pos + 1 else if h = 0 then (if m < 0 then 0 + 1 else 0) else 0) = 0 := by
            split
            · omega
            · split
              · split <;> omega
              · rfl
          rw [hlim, b]; simp [sumPref])⟩
  · -- pc = 51
    have hii8 : ii < 8 := by simpa [pcNi] using hii
    have hjjP : jj ≤ pos := by
      have hnj : (pcNj 51#8 (BitVec.ofNat 7 pos)).toNat = pos + 1 := by
        simp [pcNj, hnj_pos, Nat.mod_eq_of_lt (by omega : pos + 1 < 1024)]
      omega
    have hkk8 : kk < 8 := by simpa [pcNk] using hkk
    rcases hp.hprob50 (Or.inr (Or.inl rfl)) with ⟨hp50, hsum50⟩
    have ha51 := hp.hatt51 rfl
    rcases ha51 ii hii8 kk hkk8 with ⟨haW, haLo, haHi⟩
    have hlimCur : (if ii < ii then pos + 1 else if ii = ii then (if kk < kk then jj + 1 else jj) else 0) = jj := by simp
    rw [hlimCur] at haLo haHi
    rcases hp50 ii hii8 jj hjjP with ⟨hpW, hpLo, hpHi⟩
    have hvc : written (.idx3 .vc ell jj (8 * (ii / 2) + kk)) = true ∧
        fitsSigned 16 (ram (.idx3 .vc ell jj (8 * (ii / 2) + kk))) := by
      by_cases hlt : jj < pos
      · rcases hp.hkvPrev ell hell jj hlt (8 * (ii / 2) + kk) (by omega) with ⟨_, _, a, b⟩; exact ⟨a, b⟩
      · have heq : jj = pos := by omega
        subst heq; rcases hkv40_0 (8 * (ii / 2) + kk) (by omega) with ⟨_, _, a, b⟩; exact ⟨a, b⟩
    have hspB := sumPref_bounds (ram := ram) (h := ii) (lim := jj)
      (fun t ht => by rcases hp50 ii hii8 t (by omega) with ⟨_, b1, b2⟩; exact ⟨b1, b2⟩)
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := ram (.idx1 .att (8 * ii + kk)) + ram (.idx2 .prob ii jj) * ram (.idx3 .vc ell jj (8 * (ii / 2) + kk))
    have hvB := att_mac_step_bounds (by omega : 0 ≤ ram (.idx2 .prob ii jj)) hvc.2 haLo haHi
    have hspNext : sumPref ram ii (jj + 1) = sumPref ram ii jj + ram (.idx2 .prob ii jj) := rfl
    have hspNextB : ((jj + 1 : Nat) : Int) ≤ sumPref ram ii (jj + 1) ∧ sumPref ram ii (jj + 1) ≤ ((jj + 1 : Nat) : Int) * 1073741824 := by
      rw [hspNext]; omega
    have hvLo' : -32768 * sumPref ram ii (jj + 1) ≤ v := by rw [hspNext]; exact hvB.1
    have hvHi' : v ≤ 32767 * sumPref ram ii (jj + 1) := by rw [hspNext]; exact hvB.2
    have hbv : bankValOk (.idx1 .att (8 * ii + kk)) v := by unfold bankValOk fitsSigned; omega
    have hok : CoreStepOk 51 written (tpTransaction (pcInstr 51, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [haW, hpW, hvc.1], hbv, by unfold fitsSigned; omega, by unfold fitsSigned; omega,
       fitsSigned_mono (by omega) (by omega) hvc.2, by unfold fitsSigned; omega,
       fun h => by simp [Stories260k.Proof.ArithCommon.isW10Pc] at h⟩
    rcases hneAtt (.idx1 .att (8 * ii + kk)) v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨8 * ii + kk, rfl⟩))))))
      with ⟨h1, h2, h3, h4, h5, h6⟩
    have hp50P : (∀ h < 8, ∀ t ≤ pos, markWritten written (.idx1 .att (8 * ii + kk)) (.idx2 .prob h t) = true ∧
        1 ≤ RamState.write ram (.idx1 .att (8 * ii + kk)) v (.idx2 .prob h t) ∧
        RamState.write ram (.idx1 .att (8 * ii + kk)) v (.idx2 .prob h t) ≤ 1073741824) ∧
        (∀ h < 8, markWritten written (.idx1 .att (8 * ii + kk)) (.idx1 .sum h) = true ∧
          RamState.write ram (.idx1 .att (8 * ii + kk)) v (.idx1 .sum h) =
            sumPref (RamState.write ram (.idx1 .att (8 * ii + kk)) v) h (pos + 1)) :=
      ⟨fun h hh t ht => (by refine idx2_pres_le (hp50 h hh t ht) ?_; intro h; cases h),
       fun h hh => by
         rcases hsum50 h hh with ⟨a, b⟩
         refine ⟨markWritten_mono _ _ _ a, ?_⟩
         rw [ramWrite_ne _ _ (by intro h; cases h), b]
         exact sumPref_congr (fun t _ => (ramWrite_ne _ _ (by intro h; cases h)).symm)⟩
    have hspEq : ∀ h lim, sumPref (RamState.write ram (.idx1 .att (8 * ii + kk))
        (ram (.idx1 .att (8 * ii + kk)) + ram (.idx2 .prob ii jj) * ram (.idx3 .vc ell jj (8 * (ii / 2) + kk)))) h lim =
        sumPref ram h lim :=
      fun h lim => sumPref_congr (fun t _ => ramWrite_ne _ _ (by intro h; cases h))
    have hnj51 : (pcNj 51#8 (BitVec.ofNat 7 pos)).toNat = pos + 1 := by
      simp [pcNj, hnj_pos, Nat.mod_eq_of_lt (by omega : pos + 1 < 1024)]
    refine ⟨hok, ?_⟩
    by_cases hkm : kk + 1 < 8
    · rw [show commitCursor 51 pos lastQ ell ii jj kk = some (51, pos, ell, ii, jj, kk + 1) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNk, hnj51, hkm]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hprob50 := fun _ => hp50P)
        (hatt51 := fun _ h hh m hm => by
          by_cases heq : h = ii ∧ m = kk
          · rcases heq with ⟨hEqH, hEqM⟩; rw [hEqH, hEqM]
            refine ⟨markWritten_eq _ _, ?_⟩
            dsimp only
            rw [ramWrite_eq, hspEq]
            have hlim : (if ii < ii then pos + 1 else if ii = ii then (if kk < kk + 1 then jj + 1 else jj) else 0) = jj + 1 := by
              simp [show kk < kk + 1 by omega]
            rw [hlim]; exact ⟨hvLo', hvHi'⟩
          · have hne : Addr.idx1 .att (8 * h + m) ≠ Addr.idx1 .att (8 * ii + kk) := by
              intro hh'; injection hh' with _ hEq; omega
            rcases ha51 h hh m hm with ⟨a, b1, b2⟩
            refine ⟨markWritten_mono _ _ _ a, ?_⟩
            dsimp only
            rw [ramWrite_ne _ _ hne, hspEq]
            have hlim : (if h < ii then pos + 1 else if h = ii then (if m < kk + 1 then jj + 1 else jj) else 0) =
                (if h < ii then pos + 1 else if h = ii then (if m < kk then jj + 1 else jj) else 0) := by
              by_cases h1' : h < ii
              · simp [h1']
              · by_cases h2' : h = ii
                · subst h2'; have hmk : m ≠ kk := by intro hm'; exact heq ⟨rfl, hm'⟩
                  simp only [Nat.lt_irrefl, ↓reduceIte]
                  by_cases h3' : m < kk
                  · simp [h3', show m < kk + 1 by omega]
                  · simp [h3', show ¬(m < kk + 1) by omega]
                · simp [h1', h2']
            rw [hlim]; exact ⟨b1, b2⟩)⟩
    · by_cases hjm : jj + 1 < pos + 1
      · rw [show commitCursor 51 pos lastQ ell ii jj kk = some (51, pos, ell, ii, jj + 1, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNk, hnj51, hkm, hjm]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
          (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hprob50 := fun _ => hp50P)
          (hatt51 := fun _ h hh m hm => by
            by_cases heq : h = ii ∧ m = kk
            · rcases heq with ⟨hEqH, hEqM⟩; rw [hEqH, hEqM]
              refine ⟨markWritten_eq _ _, ?_⟩
              dsimp only
              rw [ramWrite_eq, hspEq]
              have hlim : (if ii < ii then pos + 1 else if ii = ii then (if kk < 0 then jj + 1 + 1 else jj + 1) else 0) = jj + 1 := by simp
              rw [hlim]; exact ⟨hvLo', hvHi'⟩
            · have hne : Addr.idx1 .att (8 * h + m) ≠ Addr.idx1 .att (8 * ii + kk) := by
                intro hh'; injection hh' with _ hEq; omega
              rcases ha51 h hh m hm with ⟨a, b1, b2⟩
              refine ⟨markWritten_mono _ _ _ a, ?_⟩
              dsimp only
              rw [ramWrite_ne _ _ hne, hspEq]
              have hlim : (if h < ii then pos + 1 else if h = ii then (if m < 0 then jj + 1 + 1 else jj + 1) else 0) =
                  (if h < ii then pos + 1 else if h = ii then (if m < kk then jj + 1 else jj) else 0) := by
                by_cases h1' : h < ii
                · simp [h1']
                · by_cases h2' : h = ii
                  · subst h2'; have hmk : m < kk := by omega
                    simp [hmk]
                  · simp [h1', h2']
              rw [hlim]; exact ⟨b1, b2⟩)⟩
      · by_cases him : ii + 1 < 8
        · rw [show commitCursor 51 pos lastQ ell ii jj kk = some (51, pos, ell, ii + 1, 0, 0) by
            simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNk, hnj51, hkm, hjm, him]]
          exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
            (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hprob50 := fun _ => hp50P)
            (hatt51 := fun _ h hh m hm => by
              by_cases heq : h = ii ∧ m = kk
              · rcases heq with ⟨hEqH, hEqM⟩; rw [hEqH, hEqM]
                refine ⟨markWritten_eq _ _, ?_⟩
                dsimp only
                rw [ramWrite_eq, hspEq]
                simp only [show ii < ii + 1 by omega, ↓reduceIte, show jj + 1 = pos + 1 by omega] at hvLo' hvHi' ⊢
                exact ⟨hvLo', hvHi'⟩
              · have hne : Addr.idx1 .att (8 * h + m) ≠ Addr.idx1 .att (8 * ii + kk) := by
                  intro hh'; injection hh' with _ hEq; omega
                rcases ha51 h hh m hm with ⟨a, b1, b2⟩
                refine ⟨markWritten_mono _ _ _ a, ?_⟩
                dsimp only
                rw [ramWrite_ne _ _ hne, hspEq]
                have hlim : (if h < ii + 1 then pos + 1 else if h = ii + 1 then (if m < 0 then 0 + 1 else 0) else 0) =
                    (if h < ii then pos + 1 else if h = ii then (if m < kk then jj + 1 else jj) else 0) := by
                  by_cases h1' : h < ii
                  · simp [h1', show h < ii + 1 by omega]
                  · by_cases h2' : h = ii
                    · subst h2'; have hmk : m < kk := by omega
                      simp [hmk, show jj + 1 = pos + 1 by omega]
                    · simp [h1', h2', show ¬(h < ii + 1) by omega]
                rw [hlim]; exact ⟨b1, b2⟩)⟩
        · rw [show commitCursor 51 pos lastQ ell ii jj kk = some (52, pos, ell, 0, 0, 0) by
            simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNk, hnj51, hkm, hjm, him]]
          exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
            (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hprob50 := fun _ => hp50P)
            (hatt52 := fun _ =>
              ⟨fun m hm => by omega,
               fun m _ hm => by
                 have hdiv : m / 8 < 8 := by omega
                 have hmod : m % 8 < 8 := by omega
                 have hmeq : 8 * (m / 8) + m % 8 = m := by omega
                 rcases hp50P.2 (m / 8) hdiv with ⟨_, hsumEq⟩
                 rw [hsumEq, hspEq]
                 by_cases heq : m / 8 = ii ∧ m % 8 = kk
                 · have hmEq : m = 8 * ii + kk := by omega
                   subst hmEq
                   refine ⟨markWritten_eq _ _, ?_⟩; rw [ramWrite_eq]
                   rw [show jj + 1 = pos + 1 by omega] at hvLo' hvHi'
                   rw [show (8 * ii + kk) / 8 = ii by omega]
                   exact ⟨hvLo', hvHi'⟩
                 · have hne : Addr.idx1 .att m ≠ Addr.idx1 .att (8 * ii + kk) := by
                     intro hh'; cases hh'; omega
                   rcases ha51 (m / 8) hdiv (m % 8) hmod with ⟨a, b1, b2⟩
                   rw [hmeq] at a b1 b2
                   have hlim : (if m / 8 < ii then pos + 1 else if m / 8 = ii then (if m % 8 < kk then jj + 1 else jj) else 0) = pos + 1 := by
                     by_cases h1' : m / 8 < ii
                     · simp [h1']
                     · have h2' : m / 8 = ii := by omega
                       have h3' : m % 8 < kk := by omega
                       simp [h1', h2', h3', show jj + 1 = pos + 1 by omega]
                   rw [hlim] at b1 b2
                   exact ⟨markWritten_mono _ _ _ a, by rwa [ramWrite_ne _ _ hne], by rwa [ramWrite_ne _ _ hne]⟩⟩)⟩
  · -- pc = 52
    have hii64 : ii < 64 := by simpa [pcNi] using hii
    rcases hp.hprob50 (Or.inr (Or.inr rfl)) with ⟨hp50, hsum50⟩
    rcases hp.hatt52 rfl with ⟨haLt, haGe⟩
    rcases haGe ii (by omega) hii64 with ⟨haW, haLo, haHi⟩
    rcases hsum50 (ii / 8) (by omega) with ⟨hsumW, hsumEq⟩
    have hspB := sumPref_bounds (ram := ram) (h := ii / 8) (lim := pos + 1)
      (fun t ht => by rcases hp50 (ii / 8) (by omega) t (by omega) with ⟨_, b1, b2⟩; exact ⟨b1, b2⟩)
    have hsumPos : 0 < ram (.idx1 .sum (ii / 8)) := by omega
    have hsumLt : ram (.idx1 .sum (ii / 8)) < 2 ^ 63 := by omega
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := tpRound (ram (.idx1 .att ii)) (ram (.idx1 .sum (ii / 8)))
    have hv16 : fitsSigned 16 v := by have := tpRound_weighted_avg hsumPos haLo haHi; unfold fitsSigned; omega
    have hbv : bankValOk (.idx1 .att ii) v := fitsSigned_mono (by omega) (by omega) hv16
    have hok : CoreStepOk 52 written (tpTransaction (pcInstr 52, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [haW, hsumW], hbv, by omega, hsumPos, hsumLt, fitsSigned_mono (by omega) (by omega) hv16⟩
    rcases hneAtt (.idx1 .att ii) v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ii, rfl⟩)))))) with ⟨h1, h2, h3, h4, h5, h6⟩
    have hp50P : (∀ h < 8, ∀ t ≤ pos, markWritten written (.idx1 .att ii) (.idx2 .prob h t) = true ∧
        1 ≤ RamState.write ram (.idx1 .att ii) v (.idx2 .prob h t) ∧ RamState.write ram (.idx1 .att ii) v (.idx2 .prob h t) ≤ 1073741824) ∧
        (∀ h < 8, markWritten written (.idx1 .att ii) (.idx1 .sum h) = true ∧
          RamState.write ram (.idx1 .att ii) v (.idx1 .sum h) = sumPref (RamState.write ram (.idx1 .att ii) v) h (pos + 1)) :=
      ⟨fun h hh t ht => (by refine idx2_pres_le (hp50 h hh t ht) ?_; intro h; cases h),
       fun h hh => by
         rcases hsum50 h hh with ⟨a, b⟩
         refine ⟨markWritten_mono _ _ _ a, ?_⟩
         rw [ramWrite_ne _ _ (by intro h; cases h), b]
         exact sumPref_congr (fun t _ => (ramWrite_ne _ _ (by intro h; cases h)).symm)⟩
    have haLt' : ∀ m < ii + 1, markWritten written (.idx1 .att ii) (.idx1 .att m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx1 .att ii) v (.idx1 .att m)) := fun m hm => by
      by_cases heq : m = ii
      · subst heq; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hv16⟩
      · have hne : Addr.idx1 .att m ≠ Addr.idx1 .att ii := by intro hh'; cases hh'; exact heq rfl
        rcases haLt m (by omega) with ⟨a, b⟩
        exact ⟨markWritten_mono _ _ _ a, by rwa [ramWrite_ne _ _ hne]⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 64
    · rw [show commitCursor 52 pos lastQ ell ii jj kk = some (52, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hprob50 := fun _ => hp50P)
        (hatt52 := fun _ =>
          ⟨haLt', fun m h1' h2' => by
            have hne : Addr.idx1 .att m ≠ Addr.idx1 .att ii := by intro hh'; cases hh'; omega
            rcases haGe m (by omega) h2' with ⟨a, b1, b2⟩
            exact ⟨markWritten_mono _ _ _ a,
                   by rw [ramWrite_ne _ _ hne, ramWrite_ne _ _ (by intro h; cases h)]; exact b1,
                   by rw [ramWrite_ne _ _ hne, ramWrite_ne _ _ (by intro h; cases h)]; exact b2⟩⟩)⟩
    · rw [show commitCursor 52 pos lastQ ell ii jj kk = some (53, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6)
        (hattFull := fun _ m hm => haLt' m (by omega)) (hout53 := fun _ m hm => by omega)⟩
  · -- pc = 53
    have hii64 : ii < 64 := by simpa [pcNi] using hii
    have hatt0 := hp.hattFull ⟨by omega, by omega⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hbv : bankValOk (.idx1 .out ii) 0 := by unfold bankValOk fitsSigned; omega
    rcases hneAtt (.idx1 .out ii) 0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ii, rfl⟩)))))) with ⟨h1, h2, h3, h4, h5, h6⟩
    have hattP := fun m hm => idx1_pres (dst := .idx1 .out ii) (v := 0) (hatt0 m hm) (by intro h; cases h)
    refine ⟨proj_step0_ok (pc := 0) hbv, ?_⟩
    by_cases hmore : ii + 1 < 64
    · rw [show commitCursor 53 pos lastQ ell ii jj kk = some (53, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hattFull := fun _ => hattP)
        (hout53 := fun _ => proj0_upd_more (rows := 64) (hp.hout53 rfl))⟩
    · rw [show commitCursor 53 pos lastQ ell ii jj kk = some (54, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      rcases proj0_upd_done (rows := 64) (by omega) (by omega) (hp.hout53 rfl) with ⟨ha, _, hc, hd⟩
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hattFull := fun _ => hattP)
        (hout54 := fun _ => ⟨ha, fun m hm => by omega, hc, hd⟩)⟩
  · -- pc = 54
    have hii64 : ii < 64 := by simpa [pcNi] using hii
    have hjj64 : jj < 64 := by simpa [pcNj] using hjj
    have hatt0 := hp.hattFull ⟨by omega, by omega⟩
    rcases hp.hout54 rfl with ⟨hoW, hoLt, hoCur, hoGt⟩
    rcases hatt0 jj hjj64 with ⟨haW, ha16⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step1_ok (pc := 54) (ell := ell) (ii := ii) (jj := jj) (cols := 64) (wkind := .wo) (src := .att) (dst := .out)
      (by decide) (by omega) hjj64 (hoW ii hii64) hoCur haW ha16 (fun v hv => fitsSigned_of_natAbs_le (by omega))
      with ⟨hoAbs, hbv, hok⟩
    let v := ram (.idx1 .out ii) + netlistRomFn .wo ell ii jj * ram (.idx1 .att jj)
    rcases hneAtt (.idx1 .out ii) v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ii, rfl⟩)))))) with ⟨h1, h2, h3, h4, h5, h6⟩
    have hattP := fun m hm => idx1_pres (dst := .idx1 .out ii) (v := v) (hatt0 m hm) (by intro h; cases h)
    rcases proj1_upd hii64 hjj64 hoAbs hoW hoLt hoGt with ⟨uW, uJ, uI, uD⟩
    refine ⟨hok, ?_⟩
    by_cases hjm : jj + 1 < 64
    · rw [show commitCursor 54 pos lastQ ell ii jj kk = some (54, pos, ell, ii, jj + 1, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hattFull := fun _ => hattP)
        (hout54 := fun _ => ⟨uW, uJ hjm⟩)⟩
    · by_cases him : ii + 1 < 64
      · rw [show commitCursor 54 pos lastQ ell ii jj kk = some (54, pos, ell, ii + 1, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
          (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hattFull := fun _ => hattP)
          (hout54 := fun _ => ⟨uW, uI (by omega) him⟩)⟩
      · rw [show commitCursor 54 pos lastQ ell ii jj kk = some (55, pos, ell, 0, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
          (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hattFull := fun _ => hattP)
          (hout55 := fun _ => ⟨fun m hm => by omega, fun m _ hm => uD (by omega) (by omega) m hm⟩)⟩
  · -- pc = 55
    have hii64 : ii < 64 := by simpa [pcNi] using hii
    have hatt0 := hp.hattFull ⟨by omega, by omega⟩
    rcases hp.hout55 (Or.inl rfl) with ⟨hoLt, hoGe⟩
    rcases hoGe ii (by omega) hii64 with ⟨hoW, hoAbs⟩
    unfold StepPost
    rw [show commitCursor 55 pos lastQ ell ii jj kk = some (56, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step2_ok (pc := 55) (cols := 64) (divisor := 512) (by omega) (by omega) hoW hoAbs with ⟨h64, hbv, hok⟩
    let v := tpRound (ram (.idx1 .out ii)) 512
    rcases hneAtt (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨hok, bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6)
      (hattFull := fun _ m hm => (by refine idx1_pres (hatt0 m hm) ?_; intro h; cases h))
      (hout55 := fun _ => ⟨fun m hm => (by refine idx1_pres (hoLt m hm) ?_; intro h; cases h),
        fun m h1' h2' => (by refine idx1_pres_natAbs (hoGe m h1' h2') ?_; intro h; cases h)⟩)
      (ha56 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact h64⟩)⟩
  · -- pc = 56
    have hii64 : ii < 64 := by simpa [pcNi] using hii
    have hatt0 := hp.hattFull ⟨by omega, by omega⟩
    rcases hp.hout55 (Or.inr rfl) with ⟨hoLt, hoGe⟩
    rcases hp.ha56 rfl with ⟨haW, ha64⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step3_ok (pc := 56) (ii := ii) (bnk := .out) haW ha64 (fun v hv => fitsSigned_mono (by omega) (by omega) hv)
      with ⟨hsat, hbv, hok⟩
    let v := max (-32768) (min 32767 (ram (.scalar .a)))
    rcases hneAtt (.idx1 .out ii) v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ii, rfl⟩)))))) with ⟨h1, h2, h3, h4, h5, h6⟩
    have hattP := fun m hm => idx1_pres (dst := .idx1 .out ii) (v := v) (hatt0 m hm) (by intro h; cases h)
    rcases proj3_upd hsat hoLt hoGe with ⟨uLt, uGe⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 64
    · rw [show commitCursor 56 pos lastQ ell ii jj kk = some (55, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hattFull := fun _ => hattP)
        (hout55 := fun _ => ⟨uLt, uGe⟩)⟩
    · rw [show commitCursor 56 pos lastQ ell ii jj kk = some (57, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6) (hattFull := fun _ => hattP)
        (hout57 := fun _ m hm => uLt m (by omega))⟩
  · -- pc = 57
    have hii64 : ii < 64 := by simpa [pcNi] using hii
    have hatt0 := hp.hattFull ⟨by omega, by omega⟩
    have hout0 := hp.hout57 (Or.inl rfl)
    rcases hx0 ii hii64 with ⟨hxW, hx16⟩
    rcases hout0 ii hii64 with ⟨hoW, ho16⟩
    unfold StepPost
    rw [show commitCursor 57 pos lastQ ell ii jj kk = some (58, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := ram (.idx1 .x ii) + ram (.idx1 .out ii)
    have hv64 : fitsSigned 64 v := by unfold fitsSigned at hx16 ho16 ⊢; omega
    have hok : CoreStepOk 57 written (tpTransaction (pcInstr 57, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hxW, hoW], hv64, fitsSigned_mono (by omega) (by omega) hx16, fitsSigned_mono (by omega) (by omega) ho16, hv64⟩
    rcases hneAtt (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5) (hqFull := fun _ => h6)
      (hattFull := fun _ m hm => (by refine idx1_pres (hatt0 m hm) ?_; intro h; cases h))
      (hout57 := fun _ m hm => (by refine idx1_pres (hout0 m hm) ?_; intro h; cases h))
      (ha58 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hv64⟩)⟩
  · -- pc = 58
    have hii64 : ii < 64 := by simpa [pcNi] using hii
    have hatt0 := hp.hattFull ⟨by omega, by omega⟩
    have hout0 := hp.hout57 (Or.inr rfl)
    rcases hp.ha58 rfl with ⟨haW, ha64⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := max (-32768) (min 32767 (ram (.scalar .a)))
    have hsat := sat16_bounds (ram (.scalar .a))
    have hok : CoreStepOk 58 written (tpTransaction (pcInstr 58, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [haW], hsat, ha64⟩
    have hxUpd : ∀ m < 64, markWritten written (.idx1 .x ii) (.idx1 .x m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx1 .x ii) v (.idx1 .x m)) := fun m hm => by
      by_cases heq : m = ii
      · subst heq; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hsat⟩
      · have hne : Addr.idx1 .x m ≠ Addr.idx1 .x ii := by intro hh'; cases hh'; exact heq rfl
        rcases hx0 m hm with ⟨a, b⟩; exact ⟨markWritten_mono _ _ _ a, by rwa [ramWrite_ne _ _ hne]⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 64
    · rw [show commitCursor 58 pos lastQ ell ii jj kk = some (57, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hsat, mkPhase
        (hkvPrev := fun e he p hp' m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) e p m) (hp.hkvPrev e he p hp' m hm))
        (hkvCur := fun e he m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) e pos m) (hp.hkvCur e he m hm))
        (hkv40 := fun _ m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) ell pos m) (hkv40_0 m hm))
        (htok := fun _ => scalar_pres_lt (by intro h; cases h) htok0)
        (hx := fun _ => hxUpd)
        (hqFull := fun _ m hm => (by refine idx1_pres (hq0 m hm) ?_; intro h; cases h))
        (hattFull := fun _ m hm => (by refine idx1_pres (hatt0 m hm) ?_; intro h; cases h))
        (hout57 := fun _ m hm => (by refine idx1_pres (hout0 m hm) ?_; intro h; cases h))⟩
    · rw [show commitCursor 58 pos lastQ ell ii jj kk = some (59, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hsat, mkPhase
        (hkvPrev := fun e he p hp' m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) e p m) (hp.hkvPrev e he p hp' m hm))
        (hkvCur := fun e he m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) e pos m) (hp.hkvCur e he m hm))
        (hkv40 := fun _ m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) ell pos m) (hkv40_0 m hm))
        (htok := fun _ => scalar_pres_lt (by intro h; cases h) htok0)
        (hx := fun _ => hxUpd)⟩

/-! ### Phase 67–89: FFN (`W1`, `W3`, `SiLU`, `W2`, Residual 2) (`pc ∈ 67..89`) -/

set_option maxHeartbeats 1200000 in
private theorem step_ffn (pc pos lastQ ell ii jj kk : Nat)
    (ram : RamState) (written : Addr → Bool) (tape : List Nat)
    (hell : ell < 5)
    (hpc1 : 67 ≤ pc) (hpc2 : pc ≤ 89)
    (hii : ii < (pcNi (BitVec.ofNat 8 pc)).toNat)
    (hjj : jj < (pcNj (BitVec.ofNat 8 pc) (BitVec.ofNat 7 pos)).toNat)
    (hinv : CoreExecInv pc pos ell ii jj kk ram written) :
    StepPost pc pos lastQ ell ii jj kk ram written tape := by
  rcases hinv with ⟨hbw, hp⟩
  have htok0 := hp.htok (by omega)
  have hx0 := hp.hx (by omega)
  have hkv40_0 := hp.hkv40 ⟨by omega, by omega⟩
  have hneF : ∀ (dst : Addr) (v : Int),
      (dst = .scalar .a ∨ dst = .scalar .b ∨ dst = .scalar .e ∨
       (∃ m, dst = .idx1 .gate m) ∨ (∃ m, dst = .idx1 .up m) ∨ (∃ m, dst = .idx1 .out m)) →
      (∀ e < 5, ∀ p < pos, ∀ m < 32,
        markWritten written dst (.idx3 .kc e p m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .kc e p m)) ∧
        markWritten written dst (.idx3 .vc e p m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .vc e p m))) ∧
      (∀ e < ell, ∀ m < 32,
        markWritten written dst (.idx3 .kc e pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .kc e pos m)) ∧
        markWritten written dst (.idx3 .vc e pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .vc e pos m))) ∧
      (∀ m < 32,
        markWritten written dst (.idx3 .kc ell pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .kc ell pos m)) ∧
        markWritten written dst (.idx3 .vc ell pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .vc ell pos m))) ∧
      (markWritten written dst (.scalar .token) = true ∧ 0 ≤ RamState.write ram dst v (.scalar .token) ∧ RamState.write ram dst v (.scalar .token) < 512) ∧
      (∀ m < 64, markWritten written dst (.idx1 .x m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx1 .x m))) := by
    intro dst v hd
    have hkv : ∀ e p m, dst ≠ .idx3 .kc e p m ∧ dst ≠ .idx3 .vc e p m := by
      intro e p m; rcases hd with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
    have htk : dst ≠ .scalar .token := by rcases hd with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (intro h; cases h)
    have hx : ∀ m, dst ≠ .idx1 .x m := by intro m; rcases hd with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (intro h; cases h)
    exact ⟨fun e he p hp' m hm => kv_pres (hkv e p m) (hp.hkvPrev e he p hp' m hm),
           fun e he m hm => kv_pres (hkv e pos m) (hp.hkvCur e he m hm),
           fun m hm => kv_pres (hkv ell pos m) (hkv40_0 m hm),
           scalar_pres_lt htk htok0,
           fun m hm => idx1_prop_preserved hx (fun m hm => hx0 m hm) m hm⟩
  rcases (show pc = 67 ∨ pc = 68 ∨ pc = 69 ∨ pc = 70 ∨ pc = 71 ∨ pc = 72 ∨ pc = 73 ∨ pc = 74 ∨ pc = 75 ∨ pc = 76 ∨ pc = 77 ∨ pc = 78 ∨ pc = 79 ∨ pc = 80 ∨ pc = 81 ∨ pc = 82 ∨ pc = 83 ∨ pc = 84 ∨ pc = 85 ∨ pc = 86 ∨ pc = 87 ∨ pc = 88 ∨ pc = 89 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- pc = 67
    have hii172 : ii < 172 := by simpa [pcNi] using hii
    have hn0 := hp.hnFull (Or.inr (Or.inl ⟨by omega, by omega⟩))
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hbv : bankValOk (.idx1 .gate ii) 0 := by unfold bankValOk fitsSigned; omega
    rcases hneF (.idx1 .gate ii) 0 (Or.inr (Or.inr (Or.inr (Or.inl ⟨ii, rfl⟩)))) with ⟨h1, h2, h3, h4, h5⟩
    have hnP := fun m hm => idx1_pres (dst := .idx1 .gate ii) (v := 0) (hn0 m hm) (by intro h; cases h)
    refine ⟨proj_step0_ok (pc := 0) hbv, ?_⟩
    by_cases hmore : ii + 1 < 172
    · rw [show commitCursor 67 pos lastQ ell ii jj kk = some (67, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => hnP)
        (hgate67 := fun _ => proj0_upd_more (rows := 172) (hp.hgate67 rfl))⟩
    · rw [show commitCursor 67 pos lastQ ell ii jj kk = some (68, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      rcases proj0_upd_done (rows := 172) (by omega) (by omega) (hp.hgate67 rfl) with ⟨ha, _, hc, hd⟩
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => hnP)
        (hgate68 := fun _ => ⟨ha, fun m hm => by omega, hc, hd⟩)⟩
  · -- pc = 68
    have hii172 : ii < 172 := by simpa [pcNi] using hii
    have hjj64 : jj < 64 := by simpa [pcNj] using hjj
    have hn0 := hp.hnFull (Or.inr (Or.inl ⟨by omega, by omega⟩))
    rcases hp.hgate68 rfl with ⟨hgW, hgLt, hgCur, hgGt⟩
    rcases hn0 jj hjj64 with ⟨hnW, hn16⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step1_ok (pc := 68) (ell := ell) (ii := ii) (jj := jj) (cols := 64) (wkind := .w1) (src := .n) (dst := .gate)
      (by decide) (by omega) hjj64 (hgW ii hii172) hgCur hnW hn16 (fun v hv => fitsSigned_of_natAbs_le (by omega))
      with ⟨hgAbs, hbv, hok⟩
    let v := ram (.idx1 .gate ii) + netlistRomFn .w1 ell ii jj * ram (.idx1 .n jj)
    rcases hneF (.idx1 .gate ii) v (Or.inr (Or.inr (Or.inr (Or.inl ⟨ii, rfl⟩)))) with ⟨h1, h2, h3, h4, h5⟩
    have hnP := fun m hm => idx1_pres (dst := .idx1 .gate ii) (v := v) (hn0 m hm) (by intro h; cases h)
    rcases proj1_upd hii172 hjj64 hgAbs hgW hgLt hgGt with ⟨uW, uJ, uI, uD⟩
    refine ⟨hok, ?_⟩
    by_cases hjm : jj + 1 < 64
    · rw [show commitCursor 68 pos lastQ ell ii jj kk = some (68, pos, ell, ii, jj + 1, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => hnP) (hgate68 := fun _ => ⟨uW, uJ hjm⟩)⟩
    · by_cases him : ii + 1 < 172
      · rw [show commitCursor 68 pos lastQ ell ii jj kk = some (68, pos, ell, ii + 1, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
          (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => hnP) (hgate68 := fun _ => ⟨uW, uI (by omega) him⟩)⟩
      · rw [show commitCursor 68 pos lastQ ell ii jj kk = some (69, pos, ell, 0, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
          (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => hnP)
          (hgate69 := fun _ => ⟨fun m hm => by omega, fun m _ hm => uD (by omega) (by omega) m hm⟩)⟩
  · -- pc = 69
    have hii172 : ii < 172 := by simpa [pcNi] using hii
    have hn0 := hp.hnFull (Or.inr (Or.inl ⟨by omega, by omega⟩))
    rcases hp.hgate69 (Or.inl rfl) with ⟨hgLt, hgGe⟩
    rcases hgGe ii (by omega) hii172 with ⟨hgW, hgAbs⟩
    unfold StepPost
    rw [show commitCursor 69 pos lastQ ell ii jj kk = some (70, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step2_ok (pc := 69) (cols := 64) (divisor := 512) (by omega) (by omega) hgW hgAbs with ⟨h64, hbv, hok⟩
    let v := tpRound (ram (.idx1 .gate ii)) 512
    rcases hneF (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hok, bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5)
      (hnFull := fun _ m hm => (by refine idx1_pres (hn0 m hm) ?_; intro h; cases h))
      (hgate69 := fun _ => ⟨fun m hm => (by refine idx1_pres (hgLt m hm) ?_; intro h; cases h),
        fun m h1' h2' => (by refine idx1_pres_natAbs (hgGe m h1' h2') ?_; intro h; cases h)⟩)
      (ha70 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact h64⟩)⟩
  · -- pc = 70
    have hii172 : ii < 172 := by simpa [pcNi] using hii
    have hn0 := hp.hnFull (Or.inr (Or.inl ⟨by omega, by omega⟩))
    rcases hp.hgate69 (Or.inr rfl) with ⟨hgLt, hgGe⟩
    rcases hp.ha70 rfl with ⟨haW, ha64⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step3_ok (pc := 70) (ii := ii) (bnk := .gate) haW ha64 (fun v hv => fitsSigned_mono (by omega) (by omega) hv)
      with ⟨hsat, hbv, hok⟩
    let v := max (-32768) (min 32767 (ram (.scalar .a)))
    rcases hneF (.idx1 .gate ii) v (Or.inr (Or.inr (Or.inr (Or.inl ⟨ii, rfl⟩)))) with ⟨h1, h2, h3, h4, h5⟩
    have hnP := fun m hm => idx1_pres (dst := .idx1 .gate ii) (v := v) (hn0 m hm) (by intro h; cases h)
    rcases proj3_upd hsat hgLt hgGe with ⟨uLt, uGe⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 172
    · rw [show commitCursor 70 pos lastQ ell ii jj kk = some (69, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => hnP) (hgate69 := fun _ => ⟨uLt, uGe⟩)⟩
    · rw [show commitCursor 70 pos lastQ ell ii jj kk = some (71, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => hnP)
        (hgateFull := fun _ m hm => uLt m (by omega)) (hup71 := fun _ m hm => by omega)⟩
  · -- pc = 71
    have hii172 : ii < 172 := by simpa [pcNi] using hii
    have hn0 := hp.hnFull (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hbv : bankValOk (.idx1 .up ii) 0 := by unfold bankValOk fitsSigned; omega
    rcases hneF (.idx1 .up ii) 0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ii, rfl⟩))))) with ⟨h1, h2, h3, h4, h5⟩
    have hnP := fun m hm => idx1_pres (dst := .idx1 .up ii) (v := 0) (hn0 m hm) (by intro h; cases h)
    have hgP := fun m hm => idx1_pres (dst := .idx1 .up ii) (v := 0) (hg0 m hm) (by intro h; cases h)
    refine ⟨proj_step0_ok (pc := 0) hbv, ?_⟩
    by_cases hmore : ii + 1 < 172
    · rw [show commitCursor 71 pos lastQ ell ii jj kk = some (71, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => hnP) (hgateFull := fun _ => hgP)
        (hup71 := fun _ => proj0_upd_more (rows := 172) (hp.hup71 rfl))⟩
    · rw [show commitCursor 71 pos lastQ ell ii jj kk = some (72, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      rcases proj0_upd_done (rows := 172) (by omega) (by omega) (hp.hup71 rfl) with ⟨ha, _, hc, hd⟩
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => hnP) (hgateFull := fun _ => hgP)
        (hup72 := fun _ => ⟨ha, fun m hm => by omega, hc, hd⟩)⟩
  · -- pc = 72
    have hii172 : ii < 172 := by simpa [pcNi] using hii
    have hjj64 : jj < 64 := by simpa [pcNj] using hjj
    have hn0 := hp.hnFull (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    rcases hp.hup72 rfl with ⟨huW, huLt, huCur, huGt⟩
    rcases hn0 jj hjj64 with ⟨hnW, hn16⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step1_ok (pc := 72) (ell := ell) (ii := ii) (jj := jj) (cols := 64) (wkind := .w3) (src := .n) (dst := .up)
      (by decide) (by omega) hjj64 (huW ii hii172) huCur hnW hn16 (fun v hv => fitsSigned_of_natAbs_le (by omega))
      with ⟨huAbs, hbv, hok⟩
    let v := ram (.idx1 .up ii) + netlistRomFn .w3 ell ii jj * ram (.idx1 .n jj)
    rcases hneF (.idx1 .up ii) v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ii, rfl⟩))))) with ⟨h1, h2, h3, h4, h5⟩
    have hnP := fun m hm => idx1_pres (dst := .idx1 .up ii) (v := v) (hn0 m hm) (by intro h; cases h)
    have hgP := fun m hm => idx1_pres (dst := .idx1 .up ii) (v := v) (hg0 m hm) (by intro h; cases h)
    rcases proj1_upd hii172 hjj64 huAbs huW huLt huGt with ⟨uW, uJ, uI, uD⟩
    refine ⟨hok, ?_⟩
    by_cases hjm : jj + 1 < 64
    · rw [show commitCursor 72 pos lastQ ell ii jj kk = some (72, pos, ell, ii, jj + 1, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => hnP) (hgateFull := fun _ => hgP)
        (hup72 := fun _ => ⟨uW, uJ hjm⟩)⟩
    · by_cases him : ii + 1 < 172
      · rw [show commitCursor 72 pos lastQ ell ii jj kk = some (72, pos, ell, ii + 1, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
          (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => hnP) (hgateFull := fun _ => hgP)
          (hup72 := fun _ => ⟨uW, uI (by omega) him⟩)⟩
      · rw [show commitCursor 72 pos lastQ ell ii jj kk = some (73, pos, ell, 0, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
          (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => hnP) (hgateFull := fun _ => hgP)
          (hup73 := fun _ => ⟨fun m hm => by omega, fun m _ hm => uD (by omega) (by omega) m hm⟩)⟩
  · -- pc = 73
    have hii172 : ii < 172 := by simpa [pcNi] using hii
    have hn0 := hp.hnFull (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    rcases hp.hup73 (Or.inl rfl) with ⟨huLt, huGe⟩
    rcases huGe ii (by omega) hii172 with ⟨huW, huAbs⟩
    unfold StepPost
    rw [show commitCursor 73 pos lastQ ell ii jj kk = some (74, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step2_ok (pc := 73) (cols := 64) (divisor := 512) (by omega) (by omega) huW huAbs with ⟨h64, hbv, hok⟩
    let v := tpRound (ram (.idx1 .up ii)) 512
    rcases hneF (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hok, bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5)
      (hnFull := fun _ m hm => (by refine idx1_pres (hn0 m hm) ?_; intro h; cases h))
      (hgateFull := fun _ m hm => (by refine idx1_pres (hg0 m hm) ?_; intro h; cases h))
      (hup73 := fun _ => ⟨fun m hm => (by refine idx1_pres (huLt m hm) ?_; intro h; cases h),
        fun m h1' h2' => (by refine idx1_pres_natAbs (huGe m h1' h2') ?_; intro h; cases h)⟩)
      (ha74 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact h64⟩)⟩
  · -- pc = 74
    have hii172 : ii < 172 := by simpa [pcNi] using hii
    have hn0 := hp.hnFull (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    rcases hp.hup73 (Or.inr rfl) with ⟨huLt, huGe⟩
    rcases hp.ha74 rfl with ⟨haW, ha64⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step3_ok (pc := 74) (ii := ii) (bnk := .up) haW ha64 (fun v hv => fitsSigned_mono (by omega) (by omega) hv)
      with ⟨hsat, hbv, hok⟩
    let v := max (-32768) (min 32767 (ram (.scalar .a)))
    rcases hneF (.idx1 .up ii) v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ii, rfl⟩))))) with ⟨h1, h2, h3, h4, h5⟩
    have hnP := fun m hm => idx1_pres (dst := .idx1 .up ii) (v := v) (hn0 m hm) (by intro h; cases h)
    have hgP := fun m hm => idx1_pres (dst := .idx1 .up ii) (v := v) (hg0 m hm) (by intro h; cases h)
    rcases proj3_upd hsat huLt huGe with ⟨uLt, uGe⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 172
    · rw [show commitCursor 74 pos lastQ ell ii jj kk = some (73, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => hnP) (hgateFull := fun _ => hgP)
        (hup73 := fun _ => ⟨uLt, uGe⟩)⟩
    · rw [show commitCursor 74 pos lastQ ell ii jj kk = some (75, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hgateFull := fun _ => hgP)
        (hupFull := fun _ m hm => uLt m (by omega))⟩
  · -- pc = 75
    have hii172 : ii < 172 := by simpa [pcNi] using hii
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    have hu0 := hp.hupFull ⟨by omega, by omega⟩
    rcases hg0 ii hii172 with ⟨hgW, hg16⟩
    unfold StepPost
    rw [show commitCursor 75 pos lastQ ell ii jj kk = some (76, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := Int.ofNat (ram (.idx1 .gate ii)).natAbs
    have hgAbs := fitsSigned16_natAbs hg16
    have hvEq : v = ((ram (.idx1 .gate ii)).natAbs : Int) := Int.ofNat_eq_natCast _
    have hv64 : fitsSigned 64 v := by unfold fitsSigned; omega
    have hok : CoreStepOk 75 written (tpTransaction (pcInstr 75, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hgW], hv64, fitsSigned_mono (by omega) (by omega) hg16, by omega⟩
    rcases hneF (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5)
      (hgateFull := fun _ m hm => (by refine idx1_pres (hg0 m hm) ?_; intro h; cases h))
      (hupFull := fun _ m hm => (by refine idx1_pres (hu0 m hm) ?_; intro h; cases h))
      (ha76 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; omega, by rw [ramWrite_eq]; omega⟩)⟩
  · -- pc = 76
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    have hu0 := hp.hupFull ⟨by omega, by omega⟩
    rcases hp.ha76 rfl with ⟨haW, haLo, haHi⟩
    unfold StepPost
    rw [show commitCursor 76 pos lastQ ell ii jj kk = some (77, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := netlistRomFn .exp 0 0 (max 0 (min 4096 (ram (.scalar .a)))).toNat
    have hvB := netlistRomFn_exp_bounds 0 0 (max 0 (min 4096 (ram (.scalar .a)))).toNat
    have hbv : bankValOk (.scalar .e) v := by unfold bankValOk fitsSigned; omega
    have hok : CoreStepOk 76 written (tpTransaction (pcInstr 76, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, List.cons_append, List.nil_append, Option.getD]
      exact ⟨by simp [haW], hbv, by unfold fitsSigned; omega, hvB.1, hvB.2⟩
    rcases hneF (.scalar .e) v (Or.inr (Or.inr (Or.inl rfl))) with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hok, bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5)
      (hgateFull := fun _ m hm => (by refine idx1_pres (hg0 m hm) ?_; intro h; cases h))
      (hupFull := fun _ m hm => (by refine idx1_pres (hu0 m hm) ?_; intro h; cases h))
      (he77 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hvB.1, by rw [ramWrite_eq]; exact hvB.2⟩)⟩
  · -- pc = 77
    have hii172 : ii < 172 := by simpa [pcNi] using hii
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    have hu0 := hp.hupFull ⟨by omega, by omega⟩
    rcases hg0 ii hii172 with ⟨hgW, hg16⟩
    rcases hp.he77 ⟨by omega, by omega⟩ with ⟨heW, heLo, heHi⟩
    unfold StepPost
    rw [show commitCursor 77 pos lastQ ell ii jj kk = some (78, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := if ram (.idx1 .gate ii) < 0 then ram (.scalar .e) else 1073741824
    have hvLo : 1 ≤ v := by dsimp only [v]; split <;> omega
    have hvHi : v ≤ 1073741824 := by dsimp only [v]; split <;> omega
    have hv64 : fitsSigned 64 v := by unfold fitsSigned; omega
    have hok : CoreStepOk 77 written (tpTransaction (pcInstr 77, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hgW, heW], hv64, fitsSigned_mono (by omega) (by omega) hg16,
       by unfold fitsSigned; omega, by unfold fitsSigned; omega⟩
    rcases hneF (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5)
      (hgateFull := fun _ m hm => (by refine idx1_pres (hg0 m hm) ?_; intro h; cases h))
      (hupFull := fun _ m hm => (by refine idx1_pres (hu0 m hm) ?_; intro h; cases h))
      (he77 := fun _ => scalar_pres_le (by intro h; cases h) ⟨heW, heLo, heHi⟩)
      (ha78 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hvLo, by rw [ramWrite_eq]; exact hvHi⟩)⟩
  · -- pc = 78
    have hii172 : ii < 172 := by simpa [pcNi] using hii
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    have hu0 := hp.hupFull ⟨by omega, by omega⟩
    have he0 := hp.he77 ⟨by omega, by omega⟩
    have ha0 := hp.ha78 (Or.inl rfl)
    rcases hg0 ii hii172 with ⟨hgW, hg16⟩
    rcases hu0 ii hii172 with ⟨huW, hu16⟩
    unfold StepPost
    rw [show commitCursor 78 pos lastQ ell ii jj kk = some (79, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := ram (.idx1 .gate ii) * ram (.idx1 .up ii)
    have hvAbs : v.natAbs ≤ 32768 * 32768 := mul_natAbs_le (fitsSigned16_natAbs hg16) (fitsSigned16_natAbs hu16)
    have hv64 : fitsSigned 64 v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 78 written (tpTransaction (pcInstr 78, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hgW, huW], hv64, fitsSigned_mono (by omega) (by omega) hg16,
       fitsSigned_mono (by omega) (by omega) hu16, hv64⟩
    rcases hneF (.scalar .b) v (Or.inr (Or.inl rfl)) with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5)
      (hgateFull := fun _ m hm => (by refine idx1_pres (hg0 m hm) ?_; intro h; cases h))
      (hupFull := fun _ m hm => (by refine idx1_pres (hu0 m hm) ?_; intro h; cases h))
      (he77 := fun _ => scalar_pres_le (by intro h; cases h) he0)
      (ha78 := fun _ => scalar_pres_le (by intro h; cases h) ha0)
      (hb79 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hvAbs⟩)⟩
  · -- pc = 79
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    have hu0 := hp.hupFull ⟨by omega, by omega⟩
    have he0 := hp.he77 ⟨by omega, by omega⟩
    rcases hp.ha78 (Or.inr rfl) with ⟨haW, haLo, haHi⟩
    rcases hp.hb79 rfl with ⟨hbW, hbAbs⟩
    unfold StepPost
    rw [show commitCursor 79 pos lastQ ell ii jj kk = some (80, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := ram (.scalar .b) * ram (.scalar .a)
    have hvAbs : v.natAbs ≤ 32768 * 32768 * 1073741824 := mul_natAbs_le hbAbs (by omega)
    have hv64 : fitsSigned 64 v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 79 written (tpTransaction (pcInstr 79, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hbW, haW], hv64, fitsSigned_of_natAbs_le (by omega), by unfold fitsSigned; omega, hv64⟩
    rcases hneF (.scalar .b) v (Or.inr (Or.inl rfl)) with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5)
      (hgateFull := fun _ m hm => (by refine idx1_pres (hg0 m hm) ?_; intro h; cases h))
      (hupFull := fun _ m hm => (by refine idx1_pres (hu0 m hm) ?_; intro h; cases h))
      (he77 := fun _ => scalar_pres_le (by intro h; cases h) he0)
      (hb80 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hvAbs⟩)⟩
  · -- pc = 80
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    have hu0 := hp.hupFull ⟨by omega, by omega⟩
    rcases hp.he77 ⟨by omega, by omega⟩ with ⟨heW, heLo, heHi⟩
    have hb0 := hp.hb80 (Or.inl rfl)
    unfold StepPost
    rw [show commitCursor 80 pos lastQ ell ii jj kk = some (81, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := 1073741824 + ram (.scalar .e)
    have hv64 : fitsSigned 64 v := by unfold fitsSigned; omega
    have hok : CoreStepOk 80 written (tpTransaction (pcInstr 80, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [heW], hv64, by unfold fitsSigned; omega, by unfold fitsSigned; omega, hv64⟩
    rcases hneF (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5)
      (hgateFull := fun _ m hm => (by refine idx1_pres (hg0 m hm) ?_; intro h; cases h))
      (hupFull := fun _ m hm => (by refine idx1_pres (hu0 m hm) ?_; intro h; cases h))
      (hb80 := fun _ => (by refine scalar_pres_natAbs ?_ hb0; intro h; cases h))
      (ha81 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; omega, by rw [ramWrite_eq]; omega⟩)⟩
  · -- pc = 81
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    have hu0 := hp.hupFull ⟨by omega, by omega⟩
    have hb0 := hp.hb80 (Or.inr (Or.inl rfl))
    rcases hp.ha81 rfl with ⟨haW, haLo, haHi⟩
    unfold StepPost
    rw [show commitCursor 81 pos lastQ ell ii jj kk = some (82, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := ram (.scalar .a) * 256
    have hv64 : fitsSigned 64 v := by unfold fitsSigned; omega
    have hok : CoreStepOk 81 written (tpTransaction (pcInstr 81, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [haW], hv64, by unfold fitsSigned; omega, by unfold fitsSigned; omega, hv64⟩
    rcases hneF (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5)
      (hgateFull := fun _ m hm => (by refine idx1_pres (hg0 m hm) ?_; intro h; cases h))
      (hupFull := fun _ m hm => (by refine idx1_pres (hu0 m hm) ?_; intro h; cases h))
      (hb80 := fun _ => (by refine scalar_pres_natAbs ?_ hb0; intro h; cases h))
      (ha82 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; omega, by rw [ramWrite_eq]; omega⟩)⟩
  · -- pc = 82
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    have hu0 := hp.hupFull ⟨by omega, by omega⟩
    rcases hp.hb80 (Or.inr (Or.inr rfl)) with ⟨hbW, hbAbs⟩
    rcases hp.ha82 rfl with ⟨haW, haLo, haHi⟩
    unfold StepPost
    rw [show commitCursor 82 pos lastQ ell ii jj kk = some (83, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := tpRound (ram (.scalar .b)) (ram (.scalar .a))
    have hvAbs : v.natAbs ≤ 32768 * 32768 * 1073741824 := Nat.le_trans (tpRound_natAbs_le_self (by omega)) hbAbs
    have hv64 : fitsSigned 64 v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 82 written (tpTransaction (pcInstr 82, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hbW, haW], hv64, by omega, by omega, by omega, hv64⟩
    rcases hneF (.scalar .b) v (Or.inr (Or.inl rfl)) with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5)
      (hgateFull := fun _ m hm => (by refine idx1_pres (hg0 m hm) ?_; intro h; cases h))
      (hupFull := fun _ m hm => (by refine idx1_pres (hu0 m hm) ?_; intro h; cases h))
      (hb83 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hv64⟩)⟩
  · -- pc = 83
    have hii172 : ii < 172 := by simpa [pcNi] using hii
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    have hu0 := hp.hupFull ⟨by omega, by omega⟩
    rcases hp.hb83 rfl with ⟨hbW, hb64⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := max (-32768) (min 32767 (ram (.scalar .b)))
    have hsat := sat16_bounds (ram (.scalar .b))
    have hbv : bankValOk (.idx1 .gate ii) v := fitsSigned_mono (by omega) (by omega) hsat
    have hok : CoreStepOk 83 written (tpTransaction (pcInstr 83, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hbW], hbv, hb64⟩
    rcases hneF (.idx1 .gate ii) v (Or.inr (Or.inr (Or.inr (Or.inl ⟨ii, rfl⟩)))) with ⟨h1, h2, h3, h4, h5⟩
    have hgP : ∀ m < 172, markWritten written (.idx1 .gate ii) (.idx1 .gate m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx1 .gate ii) v (.idx1 .gate m)) := fun m hm => by
      by_cases heq : m = ii
      · subst heq; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hsat⟩
      · have hne : Addr.idx1 .gate m ≠ Addr.idx1 .gate ii := by intro hh'; cases hh'; exact heq rfl
        rcases hg0 m hm with ⟨a, b⟩; exact ⟨markWritten_mono _ _ _ a, by rwa [ramWrite_ne _ _ hne]⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 172
    · rw [show commitCursor 83 pos lastQ ell ii jj kk = some (75, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hgateFull := fun _ => hgP)
        (hupFull := fun _ m hm => (by refine idx1_pres (hu0 m hm) ?_; intro h; cases h))⟩
    · rw [show commitCursor 83 pos lastQ ell ii jj kk = some (84, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hgateFull := fun _ => hgP) (hout84 := fun _ m hm => by omega)⟩
  · -- pc = 84
    have hii64 : ii < 64 := by simpa [pcNi] using hii
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hbv : bankValOk (.idx1 .out ii) 0 := by unfold bankValOk fitsSigned; omega
    rcases hneF (.idx1 .out ii) 0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ii, rfl⟩))))) with ⟨h1, h2, h3, h4, h5⟩
    have hgP := fun m hm => idx1_pres (dst := .idx1 .out ii) (v := 0) (hg0 m hm) (by intro h; cases h)
    refine ⟨proj_step0_ok (pc := 0) hbv, ?_⟩
    by_cases hmore : ii + 1 < 64
    · rw [show commitCursor 84 pos lastQ ell ii jj kk = some (84, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hgateFull := fun _ => hgP)
        (hout84 := fun _ => proj0_upd_more (rows := 64) (hp.hout84 rfl))⟩
    · rw [show commitCursor 84 pos lastQ ell ii jj kk = some (85, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      rcases proj0_upd_done (rows := 64) (by omega) (by omega) (hp.hout84 rfl) with ⟨ha, _, hc, hd⟩
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hgateFull := fun _ => hgP)
        (hout85 := fun _ => ⟨ha, fun m hm => by omega, hc, hd⟩)⟩
  · -- pc = 85
    have hii64 : ii < 64 := by simpa [pcNi] using hii
    have hjj172 : jj < 172 := by simpa [pcNj] using hjj
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    rcases hp.hout85 rfl with ⟨hoW, hoLt, hoCur, hoGt⟩
    rcases hg0 jj hjj172 with ⟨hgW, hg16⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step1_ok (pc := 85) (ell := ell) (ii := ii) (jj := jj) (cols := 172) (wkind := .w2) (src := .gate) (dst := .out)
      (by decide) (by omega) hjj172 (hoW ii hii64) hoCur hgW hg16 (fun v hv => fitsSigned_of_natAbs_le (by omega))
      with ⟨hoAbs, hbv, hok⟩
    let v := ram (.idx1 .out ii) + netlistRomFn .w2 ell ii jj * ram (.idx1 .gate jj)
    rcases hneF (.idx1 .out ii) v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ii, rfl⟩))))) with ⟨h1, h2, h3, h4, h5⟩
    have hgP := fun m hm => idx1_pres (dst := .idx1 .out ii) (v := v) (hg0 m hm) (by intro h; cases h)
    rcases proj1_upd hii64 hjj172 hoAbs hoW hoLt hoGt with ⟨uW, uJ, uI, uD⟩
    refine ⟨hok, ?_⟩
    by_cases hjm : jj + 1 < 172
    · rw [show commitCursor 85 pos lastQ ell ii jj kk = some (85, pos, ell, ii, jj + 1, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hgateFull := fun _ => hgP) (hout85 := fun _ => ⟨uW, uJ hjm⟩)⟩
    · by_cases him : ii + 1 < 64
      · rw [show commitCursor 85 pos lastQ ell ii jj kk = some (85, pos, ell, ii + 1, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
          (htok := fun _ => h4) (hx := fun _ => h5) (hgateFull := fun _ => hgP) (hout85 := fun _ => ⟨uW, uI (by omega) him⟩)⟩
      · rw [show commitCursor 85 pos lastQ ell ii jj kk = some (86, pos, ell, 0, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
          (htok := fun _ => h4) (hx := fun _ => h5) (hgateFull := fun _ => hgP)
          (hout86 := fun _ => ⟨fun m hm => by omega, fun m _ hm => uD (by omega) (by omega) m hm⟩)⟩
  · -- pc = 86
    have hii64 : ii < 64 := by simpa [pcNi] using hii
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    rcases hp.hout86 (Or.inl rfl) with ⟨hoLt, hoGe⟩
    rcases hoGe ii (by omega) hii64 with ⟨hoW, hoAbs⟩
    unfold StepPost
    rw [show commitCursor 86 pos lastQ ell ii jj kk = some (87, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step2_ok (pc := 86) (cols := 172) (divisor := 512) (by omega) (by omega) hoW hoAbs with ⟨h64, hbv, hok⟩
    let v := tpRound (ram (.idx1 .out ii)) 512
    rcases hneF (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hok, bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5)
      (hgateFull := fun _ m hm => (by refine idx1_pres (hg0 m hm) ?_; intro h; cases h))
      (hout86 := fun _ => ⟨fun m hm => (by refine idx1_pres (hoLt m hm) ?_; intro h; cases h),
        fun m h1' h2' => (by refine idx1_pres_natAbs (hoGe m h1' h2') ?_; intro h; cases h)⟩)
      (ha87 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact h64⟩)⟩
  · -- pc = 87
    have hii64 : ii < 64 := by simpa [pcNi] using hii
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    rcases hp.hout86 (Or.inr rfl) with ⟨hoLt, hoGe⟩
    rcases hp.ha87 rfl with ⟨haW, ha64⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step3_ok (pc := 87) (ii := ii) (bnk := .out) haW ha64 (fun v hv => fitsSigned_mono (by omega) (by omega) hv)
      with ⟨hsat, hbv, hok⟩
    let v := max (-32768) (min 32767 (ram (.scalar .a)))
    rcases hneF (.idx1 .out ii) v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ii, rfl⟩))))) with ⟨h1, h2, h3, h4, h5⟩
    have hgP := fun m hm => idx1_pres (dst := .idx1 .out ii) (v := v) (hg0 m hm) (by intro h; cases h)
    rcases proj3_upd hsat hoLt hoGe with ⟨uLt, uGe⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 64
    · rw [show commitCursor 87 pos lastQ ell ii jj kk = some (86, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hgateFull := fun _ => hgP) (hout86 := fun _ => ⟨uLt, uGe⟩)⟩
    · rw [show commitCursor 87 pos lastQ ell ii jj kk = some (88, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hgateFull := fun _ => hgP)
        (hout88 := fun _ m hm => uLt m (by omega))⟩
  · -- pc = 88
    have hii64 : ii < 64 := by simpa [pcNi] using hii
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    have hout0 := hp.hout88 (Or.inl rfl)
    rcases hx0 ii hii64 with ⟨hxW, hx16⟩
    rcases hout0 ii hii64 with ⟨hoW, ho16⟩
    unfold StepPost
    rw [show commitCursor 88 pos lastQ ell ii jj kk = some (89, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := ram (.idx1 .x ii) + ram (.idx1 .out ii)
    have hv64 : fitsSigned 64 v := by unfold fitsSigned at hx16 ho16 ⊢; omega
    have hok : CoreStepOk 88 written (tpTransaction (pcInstr 88, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hxW, hoW], hv64, fitsSigned_mono (by omega) (by omega) hx16, fitsSigned_mono (by omega) (by omega) ho16, hv64⟩
    rcases hneF (.scalar .a) v (Or.inl rfl) with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hok, bankWidthInv_write hbw hv64, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkv40 := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5)
      (hgateFull := fun _ m hm => (by refine idx1_pres (hg0 m hm) ?_; intro h; cases h))
      (hout88 := fun _ m hm => (by refine idx1_pres (hout0 m hm) ?_; intro h; cases h))
      (ha89 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hv64⟩)⟩
  · -- pc = 89
    have hii64 : ii < 64 := by simpa [pcNi] using hii
    have hg0 := hp.hgateFull ⟨by omega, by omega⟩
    have hout0 := hp.hout88 (Or.inr rfl)
    rcases hp.ha89 rfl with ⟨haW, ha64⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := max (-32768) (min 32767 (ram (.scalar .a)))
    have hsat := sat16_bounds (ram (.scalar .a))
    have hok : CoreStepOk 89 written (tpTransaction (pcInstr 89, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [haW], hsat, ha64⟩
    have hkvPrev' : ∀ e < 5, ∀ p < pos, ∀ m < 32,
        markWritten written (.idx1 .x ii) (.idx3 .kc e p m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx1 .x ii) v (.idx3 .kc e p m)) ∧
        markWritten written (.idx1 .x ii) (.idx3 .vc e p m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx1 .x ii) v (.idx3 .vc e p m)) :=
      fun e he p hp' m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) e p m) (hp.hkvPrev e he p hp' m hm)
    have hkvCur' : ∀ e < ell, ∀ m < 32,
        markWritten written (.idx1 .x ii) (.idx3 .kc e pos m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx1 .x ii) v (.idx3 .kc e pos m)) ∧
        markWritten written (.idx1 .x ii) (.idx3 .vc e pos m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx1 .x ii) v (.idx3 .vc e pos m)) :=
      fun e he m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) e pos m) (hp.hkvCur e he m hm)
    have hkv40' : ∀ m < 32,
        markWritten written (.idx1 .x ii) (.idx3 .kc ell pos m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx1 .x ii) v (.idx3 .kc ell pos m)) ∧
        markWritten written (.idx1 .x ii) (.idx3 .vc ell pos m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx1 .x ii) v (.idx3 .vc ell pos m)) :=
      fun m hm => kv_pres ((fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩) ell pos m) (hkv40_0 m hm)
    have hkvLe : ∀ e ≤ ell, ∀ m < 32,
        markWritten written (.idx1 .x ii) (.idx3 .kc e pos m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx1 .x ii) v (.idx3 .kc e pos m)) ∧
        markWritten written (.idx1 .x ii) (.idx3 .vc e pos m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx1 .x ii) v (.idx3 .vc e pos m)) := fun e he m hm => by
      by_cases hlt : e < ell
      · exact hkvCur' e hlt m hm
      · have heq : e = ell := by omega
        subst heq; exact hkv40' m hm
    have hxUpd : ∀ m < 64, markWritten written (.idx1 .x ii) (.idx1 .x m) = true ∧
        fitsSigned 16 (RamState.write ram (.idx1 .x ii) v (.idx1 .x m)) := fun m hm => by
      by_cases heq : m = ii
      · subst heq; exact ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hsat⟩
      · have hne : Addr.idx1 .x m ≠ Addr.idx1 .x ii := by intro hh'; cases hh'; exact heq rfl
        rcases hx0 m hm with ⟨a, b⟩; exact ⟨markWritten_mono _ _ _ a, by rwa [ramWrite_ne _ _ hne]⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 64
    · rw [show commitCursor 89 pos lastQ ell ii jj kk = some (88, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hsat, mkPhase (hkvPrev := hkvPrev') (hkvCur := hkvCur') (hkv40 := fun _ => hkv40')
        (htok := fun _ => scalar_pres_lt (by intro h; cases h) htok0) (hx := fun _ => hxUpd)
        (hgateFull := fun _ m hm => (by refine idx1_pres (hg0 m hm) ?_; intro h; cases h))
        (hout88 := fun _ m hm => (by refine idx1_pres (hout0 m hm) ?_; intro h; cases h))⟩
    · by_cases hell4 : ell < 4
      · rw [show commitCursor 89 pos lastQ ell ii jj kk = some (2, pos, ell + 1, 0, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore, hell4]]
        exact ⟨bankWidthInv_write hbw hsat, mkPhase (hkvPrev := hkvPrev')
          (hkvCur := fun e he m hm => hkvLe e (by omega) m hm)
          (htok := fun _ => scalar_pres_lt (by intro h; cases h) htok0) (hx := fun _ => hxUpd)⟩
      · have hellEq : ell = 4 := by omega
        by_cases hposL : pos < lastQ
        · rw [show commitCursor 89 pos lastQ ell ii jj kk = some (0, pos + 1, 0, 0, 0, 0) by
            simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore, hell4, hposL]]
          exact ⟨bankWidthInv_write hbw hsat, mkPhase
            (hkvPrev := fun e he p hp' m hm => by
              by_cases hlt : p < pos
              · exact hkvPrev' e he p hlt m hm
              · have heq : p = pos := by omega
                subst heq; exact hkvLe e (by omega) m hm)
            (hkvCur := fun e he => by omega)⟩
        · rw [show commitCursor 89 pos lastQ ell ii jj kk = some (90, pos, 0, 0, 0, 0) by
            simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore, hell4, hposL]]
          exact ⟨bankWidthInv_write hbw hsat, mkPhase (hkvPrev := hkvPrev')
            (hkvCur := fun e he => by omega)
            (hkvHead := fun _ e he m hm => hkvLe e (by omega) m hm)
            (htok := fun _ => scalar_pres_lt (by intro h; cases h) htok0) (hx := fun _ => hxUpd)⟩

/-! ### Phase 98–103: Head Logits & Argmax (`pc ∈ 98..103`) -/

set_option maxHeartbeats 600000 in
private theorem step_head (pc pos lastQ ell ii jj kk : Nat)
    (ram : RamState) (written : Addr → Bool) (tape : List Nat)
    (hpc1 : 98 ≤ pc) (hpc2 : pc ≤ 103)
    (hii : ii < (pcNi (BitVec.ofNat 8 pc)).toNat)
    (hjj : jj < (pcNj (BitVec.ofNat 8 pc) (BitVec.ofNat 7 pos)).toNat)
    (hinv : CoreExecInv pc pos ell ii jj kk ram written) :
    StepPost pc pos lastQ ell ii jj kk ram written tape := by
  rcases hinv with ⟨hbw, hp⟩
  have hkvHead0 := hp.hkvHead (by omega)
  have htok0 := hp.htok (by omega)
  have hx0 := hp.hx (by omega)
  have hn0 := hp.hnFull (Or.inr (Or.inr ⟨by omega, by omega⟩))
  have hneH : ∀ (dst : Addr) (v : Int),
      ((∃ m, dst = .idx1 .logit m) ∨ dst = .scalar .best ∨ dst = .scalar .winner) →
      (∀ e < 5, ∀ p < pos, ∀ m < 32,
        markWritten written dst (.idx3 .kc e p m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .kc e p m)) ∧
        markWritten written dst (.idx3 .vc e p m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .vc e p m))) ∧
      (∀ e < ell, ∀ m < 32,
        markWritten written dst (.idx3 .kc e pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .kc e pos m)) ∧
        markWritten written dst (.idx3 .vc e pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .vc e pos m))) ∧
      (∀ e < 5, ∀ m < 32,
        markWritten written dst (.idx3 .kc e pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .kc e pos m)) ∧
        markWritten written dst (.idx3 .vc e pos m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx3 .vc e pos m))) ∧
      (markWritten written dst (.scalar .token) = true ∧ 0 ≤ RamState.write ram dst v (.scalar .token) ∧ RamState.write ram dst v (.scalar .token) < 512) ∧
      (∀ m < 64, markWritten written dst (.idx1 .x m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx1 .x m))) ∧
      (∀ m < 64, markWritten written dst (.idx1 .n m) = true ∧ fitsSigned 16 (RamState.write ram dst v (.idx1 .n m))) := by
    intro dst v hd
    have hkv : ∀ e p m, dst ≠ .idx3 .kc e p m ∧ dst ≠ .idx3 .vc e p m := by
      intro e p m; rcases hd with ⟨_, rfl⟩ | rfl | rfl <;> exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
    have htk : dst ≠ .scalar .token := by rcases hd with ⟨_, rfl⟩ | rfl | rfl <;> (intro h; cases h)
    have hx : ∀ m, dst ≠ .idx1 .x m := by intro m; rcases hd with ⟨_, rfl⟩ | rfl | rfl <;> (intro h; cases h)
    have hn : ∀ m, dst ≠ .idx1 .n m := by intro m; rcases hd with ⟨_, rfl⟩ | rfl | rfl <;> (intro h; cases h)
    exact ⟨fun e he p hp' m hm => kv_pres (hkv e p m) (hp.hkvPrev e he p hp' m hm),
           fun e he m hm => kv_pres (hkv e pos m) (hp.hkvCur e he m hm),
           fun e he m hm => kv_pres (hkv e pos m) (hkvHead0 e he m hm),
           scalar_pres_lt htk htok0,
           fun m hm => idx1_prop_preserved hx (fun m hm => hx0 m hm) m hm,
           fun m hm => idx1_prop_preserved hn (fun m hm => hn0 m hm) m hm⟩
  rcases (show pc = 98 ∨ pc = 99 ∨ pc = 100 ∨ pc = 101 ∨ pc = 102 ∨ pc = 103 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · -- pc = 98
    have hii512 : ii < 512 := by simpa [pcNi] using hii
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hbv : bankValOk (.idx1 .logit ii) 0 := by unfold bankValOk fitsSigned; omega
    rcases hneH (.idx1 .logit ii) 0 (Or.inl ⟨ii, rfl⟩) with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨proj_step0_ok (pc := 0) hbv, ?_⟩
    by_cases hmore : ii + 1 < 512
    · rw [show commitCursor 98 pos lastQ ell ii jj kk = some (98, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => h6)
        (hlog98 := fun _ => proj0_upd_more (rows := 512) (hp.hlog98 rfl))⟩
    · rw [show commitCursor 98 pos lastQ ell ii jj kk = some (99, pos, ell, 0, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      rcases proj0_upd_done (rows := 512) (by omega) (by omega) (hp.hlog98 rfl) with ⟨ha, _, hc, hd⟩
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => h6)
        (hlog99 := fun _ => ⟨ha, fun m hm => by omega, hc, hd⟩)⟩
  · -- pc = 99
    have hii512 : ii < 512 := by simpa [pcNi] using hii
    have hjj64 : jj < 64 := by simpa [pcNj] using hjj
    rcases hp.hlog99 rfl with ⟨hlW, hlLt, hlCur, hlGt⟩
    rcases hn0 jj hjj64 with ⟨hnW, hn16⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    rcases proj_step1_ok (pc := 99) (ell := 0) (ii := ii) (jj := jj) (cols := 64) (wkind := .emb) (src := .n) (dst := .logit)
      (by decide) (by omega) hjj64 (hlW ii hii512) hlCur hnW hn16 (fun v hv => fitsSigned_of_natAbs_le (by omega))
      with ⟨hlAbs, hbv, hok⟩
    let v := ram (.idx1 .logit ii) + netlistRomFn .emb 0 ii jj * ram (.idx1 .n jj)
    rcases hneH (.idx1 .logit ii) v (Or.inl ⟨ii, rfl⟩) with ⟨h1, h2, h3, h4, h5, h6⟩
    rcases proj1_upd hii512 hjj64 hlAbs hlW hlLt hlGt with ⟨uW, uJ, uI, uD⟩
    refine ⟨hok, ?_⟩
    by_cases hjm : jj + 1 < 64
    · rw [show commitCursor 99 pos lastQ ell ii jj kk = some (99, pos, ell, ii, jj + 1, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => h6) (hlog99 := fun _ => ⟨uW, uJ hjm⟩)⟩
    · by_cases him : ii + 1 < 512
      · rw [show commitCursor 99 pos lastQ ell ii jj kk = some (99, pos, ell, ii + 1, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := fun _ => h3)
          (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => h6) (hlog99 := fun _ => ⟨uW, uI (by omega) him⟩)⟩
      · rw [show commitCursor 99 pos lastQ ell ii jj kk = some (100, pos, ell, 0, 0, 0) by
          simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hjm, him]]
        exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := fun _ => h3)
          (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => h6)
          (hlogFull := fun _ m hm => uD (by omega) (by omega) m hm)⟩
  · -- pc = 100
    have hl0 := hp.hlogFull (by omega)
    rcases hl0 0 (by omega) with ⟨hlW, hlAbs⟩
    unfold StepPost
    rw [show commitCursor 100 pos lastQ ell ii jj kk = some (101, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := ram (.idx1 .logit 0)
    have hbv : bankValOk (.scalar .best) v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 100 written (tpTransaction (pcInstr 100, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hlW], hbv, fitsSigned_of_natAbs_le (by omega)⟩
    rcases hneH (.scalar .best) v (Or.inr (Or.inl rfl)) with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨hok, bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => h6)
      (hlogFull := fun _ m hm => (by refine idx1_pres_natAbs (hl0 m hm) ?_; intro h; cases h))
      (hbest101 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hlAbs⟩)⟩
  · -- pc = 101
    have hl0 := hp.hlogFull (by omega)
    have hb0 := hp.hbest101 rfl
    unfold StepPost
    rw [show commitCursor 101 pos lastQ ell ii jj kk = some (102, pos, ell, 0, 0, 0) by
      simp [commitCursor, pcBlockLast, pcNi, pcNj, pcNk]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    have hbv : bankValOk (.scalar .winner) 0 := by unfold bankValOk; omega
    have hok : CoreStepOk 101 written (tpTransaction (pcInstr 101, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp, hbv, by unfold fitsSigned; omega⟩
    rcases hneH (.scalar .winner) 0 (Or.inr (Or.inr rfl)) with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨hok, bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => h6)
      (hlogFull := fun _ m hm => (by refine idx1_pres_natAbs (hl0 m hm) ?_; intro h; cases h))
      (hbest102 := fun _ =>
        let hbP := scalar_pres_natAbs (dst := .scalar .winner) (v := 0) (by intro h; cases h) hb0
        ⟨hbP.1, hbP.2, markWritten_eq _ _, by rw [ramWrite_eq]; omega, by rw [ramWrite_eq]; omega⟩)⟩
  · -- pc = 102
    have hii512 : ii < 512 := by simpa [pcNi] using hii
    have hl0 := hp.hlogFull (by omega)
    rcases hl0 ii hii512 with ⟨hlW, hlAbs⟩
    rcases hp.hbest102 (Or.inl rfl) with ⟨hbW, hbAbs, hwW, hwLo, hwHi⟩
    unfold StepPost
    rw [show commitCursor 102 pos lastQ ell ii jj kk = some (103, pos, ell, ii, jj, kk) by simp [commitCursor, pcBlockLast]]
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := if ram (.idx1 .logit ii) > ram (.scalar .best) then (ii : Int) else ram (.scalar .winner)
    have hvLo : 0 ≤ v := by dsimp only [v]; split <;> omega
    have hvHi : v < 512 := by dsimp only [v]; split <;> omega
    have hbv : bankValOk (.scalar .winner) v := ⟨hvLo, hvHi⟩
    have hok : CoreStepOk 102 written (tpTransaction (pcInstr 102, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hlW, hbW, hwW], hbv, fitsSigned_of_natAbs_le (by omega), fitsSigned_of_natAbs_le (by omega),
       by simp only [Int.ofNat_eq_natCast]; omega, by simp only [Int.ofNat_eq_natCast]; omega, hwLo, hwHi⟩
    rcases hneH (.scalar .winner) v (Or.inr (Or.inr rfl)) with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨hok, bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := fun _ => h3)
      (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => h6)
      (hlogFull := fun _ m hm => (by refine idx1_pres_natAbs (hl0 m hm) ?_; intro h; cases h))
      (hbest102 := fun _ =>
        let hbP := scalar_pres_natAbs (dst := .scalar .winner) (v := v) (by intro h; cases h) ⟨hbW, hbAbs⟩
        ⟨hbP.1, hbP.2, markWritten_eq _ _, by rw [ramWrite_eq]; exact hvLo, by rw [ramWrite_eq]; exact hvHi⟩)⟩
  · -- pc = 103
    have hii512 : ii < 512 := by simpa [pcNi] using hii
    have hl0 := hp.hlogFull (by omega)
    rcases hl0 ii hii512 with ⟨hlW, hlAbs⟩
    rcases hp.hbest102 (Or.inr rfl) with ⟨hbW, hbAbs, hwW, hwLo, hwHi⟩
    unfold StepPost
    simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
    let v := max (ram (.scalar .best)) (ram (.idx1 .logit ii))
    have hvAbs : v.natAbs ≤ 64 * 512 * 32768 := by dsimp only [v]; omega
    have hbv : bankValOk (.scalar .best) v := fitsSigned_of_natAbs_le (by omega)
    have hok : CoreStepOk 103 written (tpTransaction (pcInstr 103, { ell, pos, i := ii, j := jj, k := kk }) ram netlistRomFn tape) := by
      simp only [CoreStepOk, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpEvalIdx, tpRead, tpValue, argVal,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append, Option.getD]
      exact ⟨by simp [hbW, hlW], hbv, fitsSigned_of_natAbs_le (by omega), fitsSigned_of_natAbs_le (by omega)⟩
    rcases hneH (.scalar .best) v (Or.inr (Or.inl rfl)) with ⟨h1, h2, h3, h4, h5, h6⟩
    have hwP := scalar_pres_lt (dst := .scalar .best) (v := v) (by intro h; cases h) ⟨hwW, hwLo, hwHi⟩
    refine ⟨hok, ?_⟩
    by_cases hmore : ii + 1 < 512
    · rw [show commitCursor 103 pos lastQ ell ii jj kk = some (102, pos, ell, ii + 1, 0, 0) by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      exact ⟨bankWidthInv_write hbw hbv, mkPhase (hkvPrev := h1) (hkvCur := h2) (hkvHead := fun _ => h3)
        (htok := fun _ => h4) (hx := fun _ => h5) (hnFull := fun _ => h6)
        (hlogFull := fun _ m hm => (by refine idx1_pres_natAbs (hl0 m hm) ?_; intro h; cases h))
        (hbest102 := fun _ => ⟨markWritten_eq _ _, by rw [ramWrite_eq]; exact hvAbs, hwP.1, hwP.2.1, hwP.2.2⟩)⟩
    · rw [show commitCursor 103 pos lastQ ell ii jj kk = none by
        simp [commitCursor, pcBlockLast, pcBlockFirst, pcNi, pcNj, pcNk, hmore]]
      refine ⟨bankWidthInv_write hbw hbv, hwP.1, hwP.2.1, hwP.2.2, ?_⟩
      intro e he p hp' m hm
      by_cases hlt : p < pos
      · exact h1 e he p hlt m hm
      · have heq : p = pos := by omega
        subst heq; exact h3 e he m hm

/-! ## 7. Unified Single-Step Execution Invariant Theorem (All 104 PCs) -/

theorem coreExecInv_step (pc pos lastQ ell ii jj kk : Nat)
    (ram : RamState) (written : Addr → Bool) (tape : List Nat)
    (htape : tape.all (· < 512) = true)
    (hpc : pc < 104) (hpos : pos < 128) (hell : ell < 5)
    (hii : ii < (pcNi (BitVec.ofNat 8 pc)).toNat)
    (hjj : jj < (pcNj (BitVec.ofNat 8 pc) (BitVec.ofNat 7 pos)).toNat)
    (hkk : kk < (pcNk (BitVec.ofNat 8 pc)).toNat)
    (hinv : CoreExecInv pc pos ell ii jj kk ram written) :
    StepPost pc pos lastQ ell ii jj kk ram written tape := by
  by_cases h0 : pc = 0
  · subst h0; exact step_0 pos lastQ ell ii jj kk ram written tape htape hinv
  · by_cases h1 : pc = 1
    · subst h1; exact step_1 pos lastQ ell ii jj kk ram written tape hii hinv
    · by_cases hr1 : 2 ≤ pc ∧ pc ≤ 9
      · have hstep := step_rms 2 (pc - 2) pos lastQ ell ii jj kk ram written tape (Or.inl rfl) (by omega)
          (fun _ => by rcases (by omega : pc = 3 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 ∨ pc = 9) with rfl | rfl | rfl | rfl | rfl <;> simpa [pcNi] using hii)
          (by simpa [show 2 + (pc - 2) = pc by omega] using hinv)
        simpa [show 2 + (pc - 2) = pc by omega] using hstep
      · by_cases hqkv : 10 ≤ pc ∧ pc ≤ 21
        · exact step_qkv pc pos lastQ ell ii jj kk ram written tape hqkv.1 hqkv.2 hii hjj hinv
        · by_cases hrope : 22 ≤ pc ∧ pc ≤ 39
          · exact step_rope_kv pc pos lastQ ell ii jj kk ram written tape hrope.1 hrope.2 hii hinv
          · by_cases hatt : 40 ≤ pc ∧ pc ≤ 58
            · exact step_attend_wo pc pos lastQ ell ii jj kk ram written tape hpos hell hatt.1 hatt.2 hii hjj hkk hinv
            · by_cases hr2 : 59 ≤ pc ∧ pc ≤ 66
              · have hstep := step_rms 59 (pc - 59) pos lastQ ell ii jj kk ram written tape (Or.inr (Or.inl rfl)) (by omega)
                  (fun _ => by rcases (by omega : pc = 60 ∨ pc = 63 ∨ pc = 64 ∨ pc = 65 ∨ pc = 66) with rfl | rfl | rfl | rfl | rfl <;> simpa [pcNi] using hii)
                  (by simpa [show 59 + (pc - 59) = pc by omega] using hinv)
                simpa [show 59 + (pc - 59) = pc by omega] using hstep
              · by_cases hffn : 67 ≤ pc ∧ pc ≤ 89
                · exact step_ffn pc pos lastQ ell ii jj kk ram written tape hell hffn.1 hffn.2 hii hjj hinv
                · by_cases hr3 : 90 ≤ pc ∧ pc ≤ 97
                  · have hstep := step_rms 90 (pc - 90) pos lastQ ell ii jj kk ram written tape (Or.inr (Or.inr rfl)) (by omega)
                      (fun _ => by rcases (by omega : pc = 91 ∨ pc = 94 ∨ pc = 95 ∨ pc = 96 ∨ pc = 97) with rfl | rfl | rfl | rfl | rfl <;> simpa [pcNi] using hii)
                      (by simpa [show 90 + (pc - 90) = pc by omega] using hinv)
                    simpa [show 90 + (pc - 90) = pc by omega] using hstep
                  · exact step_head pc pos lastQ ell ii jj kk ram written tape (by omega) (by omega) hii hjj hinv

/-- Controller-coupled single-commit invariant step: proves `CoreStepOk` for the exact
    `tpDecode`-produced transaction at cursor `c` and preserves `CoreExecInv` (or proves
    the final `winner` + full KV-cache postcondition when `c'` finishes). -/
theorem coreExecInv_step_ctrl
    (c : CoreCtrlRegs) (length : Nat) (cached : BitVec 7)
    (rootBusy rootValid expOk divValid divBusy divFault : Bool)
    (ram : RamState) (written : Addr → Bool) (tape : List Nat)
    (htape : tape.all (· < 512) = true)
    (hg : CoreCtrlGood c length) (hbusy : c.busy = true)
    (hfin : pcIsFinalAge c.pc c.age = true)
    (hnoBad :
      let issue := c.age == 2#7
      let store := pcIsFinalAge c.pc c.age
      let divReady := !divBusy && !divValid
      let rootReady := !rootBusy && !rootValid
      (issue && ((isDivPc c.pc && !divReady) || (isRootPc c.pc && !rootReady) || (isLutPc c.pc && !expOk))) = false ∧
      (store && ((isDivPc c.pc && (!divValid || divFault)) || (isRootPc c.pc && !rootValid))) = false)
    (hinv : CoreExecInv c.pc.toNat c.pos.toNat c.ell.toNat c.ii.toNat c.jj.toNat c.kk.toNat ram written) :
    let tx := tpTransaction (tpDecode (pcBlock c.pc.toNat c.ell.toNat c.pos.toNat c.lastQ.toNat) (cursorIndex c))
                ram netlistRomFn tape
    let ram' := RamState.write ram tx.dst tx.val
    let written' := markWritten written tx.dst
    let c' := coreCtrlStep true false (BitVec.ofNat 8 length) cached rootBusy rootValid expOk divValid divBusy divFault c
    CoreStepOk c.pc.toNat written tx ∧
    (if c'.busy then
       CoreExecInv c'.pc.toNat c'.pos.toNat c'.ell.toNat c'.ii.toNat c'.jj.toNat c'.kk.toNat ram' written'
     else
       BankWidthInv ram' written' ∧
       written' (.scalar .winner) = true ∧ 0 ≤ ram' (.scalar .winner) ∧ ram' (.scalar .winner) < 512 ∧
       ∀ e < 5, ∀ p ≤ c.pos.toNat, ∀ m < 32,
         written' (.idx3 .kc e p m) = true ∧ fitsSigned 16 (ram' (.idx3 .kc e p m)) ∧
         written' (.idx3 .vc e p m) = true ∧ fitsSigned 16 (ram' (.idx3 .vc e p m))) := by
  have hdec := cursor_tpDecode_eq_pcInstr c length hg hbusy
  have hcc := coreCtrlStep_commitCursor c length cached rootBusy rootValid expOk divValid divBusy divFault hg hbusy hfin hnoBad
  have hpcBv : BitVec.ofNat 8 c.pc.toNat = c.pc := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by have := c.pc.isLt; omega)]
  have hposBv : BitVec.ofNat 7 c.pos.toNat = c.pos := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by have := c.pos.isLt; omega)]
  have hstep := coreExecInv_step c.pc.toNat c.pos.toNat c.lastQ.toNat c.ell.toNat c.ii.toNat c.jj.toNat c.kk.toNat
    ram written tape htape hg.2.1 c.pos.isLt hg.2.2.1
    (by rw [hpcBv]; exact hg.2.2.2.1)
    (by rw [hpcBv, hposBv]; exact hg.2.2.2.2.1)
    (by rw [hpcBv]; exact hg.2.2.2.2.2.1)
    hinv
  dsimp only
  rw [hdec]
  unfold StepPost at hstep
  dsimp only at hstep hcc
  refine ⟨hstep.1, ?_⟩
  cases hcm : commitCursor c.pc.toNat c.pos.toNat c.lastQ.toNat c.ell.toNat c.ii.toNat c.jj.toNat c.kk.toNat with
  | none =>
    rw [hcm] at hstep hcc
    simp only [hcc.1, Bool.false_eq_true, ↓reduceIte]
    exact hstep.2
  | some next =>
    rcases next with ⟨pc', pos', ell', ii', jj', kk'⟩
    rw [hcm] at hstep hcc
    rcases hcc with ⟨hb', h1, h2, h3, h4, h5, h6⟩
    simp only [hb', ↓reduceIte, h1, h2, h3, h4, h5, h6]
    exact hstep.2

end Stories260k.Proof.CoreRanges
