/-
  Pure-kernel probe-evaluation helpers, signed/unsigned bit-conversion lemmas,
  control contact extraction, strobe terminal alias checks, destination recovery,
  and all 47-lane write observation for `Observer.observeBoardEdge`.
-/

import Std.Tactic.BVDecide
import Stories260k.Observer
import Stories260k.Proof.ServiceCones
import Stories260k.Proof.CoreControl
import Stories260k.Proof.CoreRanges
import Stories260k.Proof.CoreDatapathMem
import Stories260k.Proof.ServiceWrapper

namespace Stories260k.Proof.CoreObserverCommon

open Stories260k Stories260k.Primitives Stories260k.Netlist Stories260k.Spec
open Stories260k.Generated.Service Stories260k.Generated.ObserverContacts Stories260k.Generated.RomData
open Stories260k.Observer
open Stories260k.Proof.ConeEngine Stories260k.Proof.ArithCommon
open Stories260k.Proof.ServiceCones Stories260k.Proof.RomBinding
open Stories260k.Proof.CoreControl Stories260k.Proof.CoreRanges
open Stories260k.Proof.CoreDatapathCones Stories260k.Proof.CoreDatapathMem
open Stories260k.Proof.ServiceWrapper

/-! ## 1. Pure-Kernel `evalProbeWord` & Signed/Unsigned Bit-Math Helpers -/

private theorem bitsToOptionNatAux_of_bits (arr : Array Bit4) (v : Nat)
    (hv : v < 2 ^ arr.size)
    (h : ∀ k (hk : k < arr.size), arr[k] = Bit4.ofBool (v.testBit k)) :
    ∀ (rem i acc : Nat), i + rem = arr.size →
      (∀ k, k < i → acc.testBit k = v.testBit k) →
      (∀ k, i ≤ k → acc.testBit k = false) →
      Bit4.bitsToOptionNatAux arr i acc = some v := by
  intro rem
  induction rem with
  | zero =>
    intro i acc hsum hlo hhi
    unfold Bit4.bitsToOptionNatAux
    have hge : ¬ (i < arr.size) := by omega
    simp only [hge, ↓reduceDIte, Option.some.injEq]
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < i
    · exact hlo k hk
    · rw [hhi k (by omega)]
      have hlt : v < 2 ^ k := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega))
      exact (Nat.testBit_lt_two_pow hlt).symm
  | succ rem ih =>
    intro i acc hsum hlo hhi
    unfold Bit4.bitsToOptionNatAux
    have hilt : i < arr.size := by omega
    simp only [hilt, ↓reduceDIte]
    rw [h i hilt]
    cases hb : v.testBit i
    · simp only [Bit4.ofBool]
      apply ih (i + 1) acc (by omega)
      · intro k hk
        by_cases hki : k < i
        · exact hlo k hki
        · have keq : k = i := by omega
          subst keq; rw [hhi k (Nat.le_refl _), hb]
      · intro k hk; exact hhi k (by omega)
    · simp only [Bit4.ofBool]
      apply ih (i + 1) (acc ||| (1 <<< i)) (by omega)
      · intro k hk
        rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        by_cases hki : k < i
        · have hne : decide (i = k) = false := decide_eq_false (by omega)
          rw [hne, Bool.or_false]; exact hlo k hki
        · have keq : k = i := by omega
          subst keq; simp [hb]
      · intro k hk
        rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        have hne : decide (i = k) = false := decide_eq_false (by omega)
        rw [hhi k (by omega), hne]; rfl

theorem bitsToOptionNat_of_bits (arr : Array Bit4) (v : Nat)
    (hv : v < 2 ^ arr.size)
    (h : ∀ k (hk : k < arr.size), arr[k] = Bit4.ofBool (v.testBit k)) :
    Bit4.bitsToOptionNat arr = some v :=
  bitsToOptionNatAux_of_bits arr v hv h arr.size 0 0 (Nat.zero_add _)
    (fun _ hk => by omega) (fun _ _ => Nat.zero_testBit _)

theorem evalProbeWord_of_bits (W : Array Bit4) (bits : Array ProbeBit) (v : Nat)
    (hv : v < 2 ^ bits.size)
    (h : ∀ k (hk : k < bits.size), evalProbeBit W bits[k] = Bit4.ofBool (v.testBit k)) :
    evalProbeWord W bits = some v := by
  unfold evalProbeWord
  apply bitsToOptionNat_of_bits
  · simpa using hv
  · intro k hk
    have hk' : k < bits.size := by simpa using hk
    simpa [Array.getElem_map] using h k hk'

theorem evalProbeWord_of_wireBitsEq {n : Nat} (W : Array Bit4) (wids : Array Nat)
    (bits : Array ProbeBit) (bv : BitVec n)
    (hsz : wids.size = n) (hmap : bits = wids.map .wire)
    (hw : wireBitsEq W wids bv) :
    evalProbeWord W bits = some bv.toNat := by
  subst hmap
  apply evalProbeWord_of_bits
  · simp only [Array.size_map, hsz]; exact bv.isLt
  · intro k hk
    have hkn : k < n := by simp only [Array.size_map, hsz] at hk; exact hk
    have hkw : k < wids.size := by omega
    simp only [Array.getElem_map, evalProbeBit]
    have hget : wids.getD k 0 = wids[k]'hkw := by simp [Array.getD, hkw]
    rw [← hget, hw k hkn, BitVec.getLsbD]

theorem evalProbeWord_single_wire (W : Array Bit4) (wid : Nat) (b : Bool)
    (h : W.getD wid .x = Bit4.ofBool b) :
    evalProbeWord W #[.wire wid] = some (if b then 1 else 0) := by
  apply evalProbeWord_of_bits
  · have hsz : (#[ProbeBit.wire wid]).size = 1 := rfl
    rw [hsz]; cases b <;> decide
  · intro k hk
    have hk0 : k = 0 := by
      have hsz : (#[ProbeBit.wire wid]).size = 1 := rfl
      omega
    subst hk0
    change evalProbeBit W (.wire wid) = Bit4.ofBool ((if b = true then 1 else 0).testBit 0)
    rw [evalProbeBit, h]
    cases b <;> rfl

theorem evalProbeWord_empty (W : Array Bit4) : evalProbeWord W #[] = some 0 := by
  apply evalProbeWord_of_bits
  · decide
  · intro k hk; simp at hk

theorem evalProbeWord_rep_wire (W : Array Bit4) (n wid : Nat) (b : Bool)
    (h : W.getD wid .x = Bit4.ofBool b) :
    evalProbeWord W (Array.replicate n (.wire wid)) = some (if b then (1 <<< n) - 1 else 0) := by
  apply evalProbeWord_of_bits
  · simp only [Array.size_replicate, Nat.shiftLeft_eq, Nat.one_mul]
    have hpos := Nat.two_pow_pos n
    cases b <;> simp <;> omega
  · intro k hk
    have hkn : k < n := by simpa using hk
    simp only [Array.getElem_replicate, evalProbeBit, h]
    cases b
    · simp
    · simp only [↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, hkn, decide_true]

theorem evalProbeWord_of_const_or_wire (W : Array Bit4) (bits : Array ProbeBit)
    (v : Nat) (hv : v < 2 ^ bits.size)
    (h : ∀ k (hk : k < bits.size),
      match bits[k] with
      | .const b => b = v.testBit k
      | .wire wid => W.getD wid .x = Bit4.ofBool (v.testBit k)
      | .and _ _ => False) :
    evalProbeWord W bits = some v := by
  apply evalProbeWord_of_bits W bits v hv
  intro k hk
  have hk' := h k hk
  cases hb : bits[k] with
  | const b => rw [hb] at hk'; simp only [evalProbeBit, hk']
  | wire wid => rw [hb] at hk'; simp only [evalProbeBit, hk']
  | and a b => rw [hb] at hk'; exact False.elim hk'

/-! ### Signed / Unsigned Bit-Conversion Lemmas (`logheadNat`, `logextInt`, `logtailInt`) -/

theorem logheadNat_eq_bv_toNat (w : Nat) (v : Int) :
    logheadNat w v = (BitVec.ofInt w v).toNat := by
  unfold logheadNat
  have hm : Int.ofNat (1 <<< w) = ((2 ^ w : Nat) : Int) := by
    simp [Nat.shiftLeft_eq]
  dsimp only
  rw [hm, BitVec.toNat_ofInt]
  have h1 : (v % ((2 ^ w : Nat) : Int) + ((2 ^ w : Nat) : Int)) % ((2 ^ w : Nat) : Int) =
      v % ((2 ^ w : Nat) : Int) := by
    rw [Int.add_emod_right, Int.emod_emod]
  rw [h1]

theorem bitVec_toInt_ofInt_of_fitsSigned (w : Nat) (hw : 0 < w) (v : Int) (hf : fitsSigned w v) :
    (BitVec.ofInt w v).toInt = v := by
  unfold fitsSigned at hf
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    cases w with
    | zero => omega
    | succ n => simp [Nat.pow_succ]; omega
  have hpowI : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by exact_mod_cast hpow
  have hhalf : (((2 ^ w : Nat) : Int) + 1) / 2 = ((2 ^ (w - 1) : Nat) : Int) := by omega
  rw [BitVec.toInt_ofInt, Int.bmod_def, hhalf]
  by_cases hv : 0 ≤ v
  · rw [Int.emod_eq_of_lt hv (by omega)]
    simp only [show v < ((2 ^ (w - 1) : Nat) : Int) by omega, ↓reduceIte]
  · have he : v % ((2 ^ w : Nat) : Int) = v + ((2 ^ w : Nat) : Int) := by
      have h := Int.emod_eq_of_lt (a := v + ((2 ^ w : Nat) : Int)) (b := ((2 ^ w : Nat) : Int)) (by omega) (by omega)
      rwa [Int.add_emod_right] at h
    rw [he]
    simp only [show ¬ (v + ((2 ^ w : Nat) : Int) < ((2 ^ (w - 1) : Nat) : Int)) by omega, ↓reduceIte]
    omega

theorem logextInt_of_fitsSigned (w : Nat) (hw : 0 < w) (v : Int) (hf : fitsSigned w v) :
    logextInt w (BitVec.ofInt w v).toNat = v := by
  have hwn0 : (w == 0) = false := by simp [Nat.ne_of_gt hw]
  unfold logextInt
  simp only [hwn0, Bool.false_eq_true, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
  have hlt : (BitVec.ofInt w v).toNat < 2 ^ w := (BitVec.ofInt w v).isLt
  have hmask : (BitVec.ofInt w v).toNat &&& (2 ^ w - 1) = (BitVec.ofInt w v).toNat := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  rw [hmask]
  have htoInt : (BitVec.ofInt w v).toInt = v := bitVec_toInt_ofInt_of_fitsSigned w hw v hf
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    cases w with
    | zero => omega
    | succ n => simp [Nat.pow_succ]; omega
  have hsign : ∀ (x : Nat), x < 2 ^ w → (x &&& 2 ^ (w - 1) != 0) = decide (2 ^ (w - 1) ≤ x) := by
    intro x hx
    by_cases hge : 2 ^ (w - 1) ≤ x
    · have hq1 : x / 2 ^ (w - 1) = 1 := by
        have h1 : 1 ≤ x / 2 ^ (w - 1) := by
          have := Nat.div_le_div_right (c := 2 ^ (w - 1)) hge
          rwa [Nat.div_self (Nat.two_pow_pos (w - 1))] at this
        have h2 : x / 2 ^ (w - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      have hnz : x &&& 2 ^ (w - 1) ≠ 0 := by
        intro hz
        have := congrArg (fun z => z.testBit (w - 1)) hz
        simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at this
        rw [Nat.testBit_eq_decide_div_mod_eq, hq1] at this
        cases this
      simp [hge, hnz]
    · have hq0 : x / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt (by omega)
      have hz : x &&& 2 ^ (w - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hk : w - 1 = k
        · subst hk; simp [Nat.testBit_eq_decide_div_mod_eq, hq0]
        · simp [hk]
      simp [hge, hz]
  rw [hsign _ hlt]
  unfold BitVec.toInt at htoInt
  by_cases hge : 2 ^ (w - 1) ≤ (BitVec.ofInt w v).toNat
  · simp only [hge, decide_true, ↓reduceIte]
    have hnot : ¬ (2 * (BitVec.ofInt w v).toNat < 2 ^ w) := by omega
    simp only [hnot, ↓reduceIte] at htoInt
    exact htoInt
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlt2 : 2 * (BitVec.ofInt w v).toNat < 2 ^ w := by omega
    simp only [hlt2, ↓reduceIte] at htoInt
    exact htoInt

theorem logextInt_logheadNat (w : Nat) (hw : 0 < w) (v : Int) (hf : fitsSigned w v) :
    logextInt w (logheadNat w v) = v := by
  rw [logheadNat_eq_bv_toNat]
  exact logextInt_of_fitsSigned w hw v hf

theorem bitVec_signExtend_ofInt {w m : Nat} (hw : 0 < w) (hle : w ≤ m) (v : Int) (hf : fitsSigned w v) :
    (BitVec.ofInt w v).signExtend m = BitVec.ofInt m v := by
  have h1 := bitVec_toInt_ofInt_of_fitsSigned w hw v hf
  have h2 := bitVec_toInt_ofInt_of_fitsSigned m (by omega) v (fitsSigned_mono hle (by omega) hf)
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend, Nat.min_eq_right hle, h1, h2]
  have h3 := BitVec.toInt_ofInt (n := w) (i := v)
  rw [h1] at h3
  exact h3.symm

theorem logtailInt_eq_extractLsb' (v : Int) (hf : fitsSigned 47 v) :
    logheadNat 26 v + (1 <<< 26) * logheadNat 21 (logtailInt 26 v) = logheadNat 47 v ∧
    logheadNat 27 (logextInt 21 (logheadNat 21 (logtailInt 26 v))) =
      (((BitVec.ofInt 64 v).extractLsb' 26 21).signExtend 27).toNat := by
  have hlt47 : -(2 ^ 46 : Int) ≤ v ∧ v < (2 ^ 46 : Int) := hf
  have hltEq : logtailInt 26 v = v / (67108864 : Int) := rfl
  have hqtFits : fitsSigned 21 (logtailInt 26 v) := by
    unfold fitsSigned; rw [hltEq]
    change -(1048576 : Int) ≤ v / 67108864 ∧ v / 67108864 < (1048576 : Int)
    omega
  have hqEq : BitVec.ofInt 21 (logtailInt 26 v) = (BitVec.ofInt 64 v).extractLsb' 26 21 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt, hltEq]
    change ((v / (67108864 : Int)) % (2097152 : Int)).toNat =
      ((v % (18446744073709551616 : Int)).toNat >>> 26) % 2097152
    rw [Nat.shiftRight_eq_div_pow]
    change ((v / (67108864 : Int)) % (2097152 : Int)).toNat =
      ((v % (18446744073709551616 : Int)).toNat / 67108864) % 2097152
    omega
  constructor
  · rw [logheadNat_eq_bv_toNat, logheadNat_eq_bv_toNat, logheadNat_eq_bv_toNat,
        BitVec.toNat_ofInt, BitVec.toNat_ofInt, BitVec.toNat_ofInt, hltEq]
    change (v % (67108864 : Int)).toNat + 67108864 * ((v / (67108864 : Int)) % (2097152 : Int)).toNat =
      (v % (140737488355328 : Int)).toNat
    omega
  · rw [logextInt_logheadNat 21 (by decide) _ hqtFits, logheadNat_eq_bv_toNat, ← hqEq,
        bitVec_signExtend_ofInt (by decide) (by decide) _ hqtFits]

theorem evalProbeWord_signExt {w m : Nat} (W : Array Bit4) (wids : Array Nat)
    (bits : Array ProbeBit) (bv : BitVec w)
    (hw0 : 0 < w) (_hle : w ≤ m)
    (hsz : bits.size = m)
    (hbits : ∀ k (hk : k < m),
      bits[k]'(by omega) = .wire (wids.getD (if k < w then k else w - 1) 0))
    (hwire : wireBitsEq W wids bv) :
    evalProbeWord W bits = some (bv.signExtend m).toNat := by
  apply evalProbeWord_of_bits
  · rw [hsz]; exact (bv.signExtend m).isLt
  · intro k hk
    have hkm : k < m := by omega
    rw [hbits k hkm]
    simp only [evalProbeBit]
    have hidx : (if k < w then k else w - 1) < w := by split <;> omega
    rw [hwire _ hidx, ← BitVec.getLsbD, BitVec.getLsbD_signExtend]
    simp only [hkm, decide_true, Bool.true_and]
    by_cases hkw : k < w
    · simp [hkw]
    · simp [hkw, BitVec.msb_eq_getLsbD_last]

/-! ## 2. Spec-Side Role Helpers & Hardware-Derived Decoder Equivalence (`hwDecodePc_eq_pcInstr`) -/

def bankNameOfBank : Bank → String
  | .token => ":token" | .ss => ":ss" | .den => ":den" | .a => ":a" | .b => ":b"
  | .c => ":c" | .e => ":e" | .best => ":best" | .winner => ":winner"
  | .x => ":x" | .n => ":n" | .q => ":q" | .k => ":k" | .v => ":v" | .out => ":out"
  | .gate => ":gate" | .up => ":up" | .att => ":att" | .max => ":max" | .sum => ":sum"
  | .logit => ":logit" | .score => ":score" | .prob => ":prob"
  | .kc => ":kc" | .vc => ":vc" | .tape => ":tape"

def addrExprBankName : AddrExpr → String
  | .rom .cos _ _ _ | .rom .sin _ _ _ => ":rotary"
  | .rom .exp _ _ _ => ":exp"
  | .rom _ _ _ _    => ":weights"
  | .scalar bnk | .idx1 bnk _ | .idx2 bnk _ _ | .idx3 bnk _ _ _ => bankNameOfBank bnk

def rolesOfInstr (ins : Instr) : List ObserverRole :=
  let base := ins.args.map fun
    | .addr ae => .bank (addrExprBankName ae)
    | .imm v   => .imm v
    | .idx .varI => .idxI
    | .idx _   => .imm 0
  match ins.op with
  | .embed => base ++ [.bank ":weights"]
  | .lut   => base ++ [.bank ":exp"]
  | _      => base

/-- Exhaustive verification that the pure hardware netlist decoder `Observer.hwDecodePc`
    (probing `serviceNetlist` combinational gates directly with zero spec template)
    recovers the exact `(op, roles)` of every one of the 104 instructions in `pcInstr`. -/
theorem hwDecodePc_eq_pcInstr (pc : Nat) (hpc : pc < 104) :
    hwDecodePc pc = some ((pcInstr pc).op, rolesOfInstr (pcInstr pc)) := by
  have hall : ∀ k : Fin 104, hwDecodePc k.val = some ((pcInstr k.val).op, rolesOfInstr (pcInstr k.val)) := by
    native_decide
  exact hall ⟨pc, hpc⟩

private theorem probeTrainedAddressAux_cons_lt (flat : Nat) (k : RomKind) (l r c : Nat)
    (rest : List (RomKind × Nat × Nat × Nat)) (hlt : flat < l * r * c) :
    probeTrainedAddressAux flat ((k, l, r, c) :: rest) =
      some (.rom k (flat / (r * c)) ((flat / c) % r) (flat % c)) := by
  rw [probeTrainedAddressAux]; simp only [hlt, ↓reduceIte]

private theorem probeTrainedAddressAux_cons_ge (flat flat' : Nat) (k : RomKind) (l r c : Nat)
    (rest : List (RomKind × Nat × Nat × Nat)) (hge : l * r * c ≤ flat) (hsub : flat - l * r * c = flat') :
    probeTrainedAddressAux flat ((k, l, r, c) :: rest) =
      probeTrainedAddressAux flat' rest := by
  rw [probeTrainedAddressAux]; simp only [show ¬ (flat < l * r * c) by omega, ↓reduceIte, hsub]

theorem probeTrainedAddressAux_weightFlatAddr (k : RomKind) (ell row col : Nat)
    (h : match k with
      | .emb   => ell = 0 ∧ row < 512 ∧ col < 64
      | .an    => ell < 5 ∧ row = 0 ∧ col < 64
      | .wq    => ell < 5 ∧ row < 64 ∧ col < 64
      | .wk    => ell < 5 ∧ row < 32 ∧ col < 64
      | .wv    => ell < 5 ∧ row < 32 ∧ col < 64
      | .wo    => ell < 5 ∧ row < 64 ∧ col < 64
      | .fn    => ell < 5 ∧ row = 0 ∧ col < 64
      | .w1    => ell < 5 ∧ row < 172 ∧ col < 64
      | .w2    => ell < 5 ∧ row < 64 ∧ col < 172
      | .w3    => ell < 5 ∧ row < 172 ∧ col < 64
      | .final => ell = 0 ∧ row = 0 ∧ col < 64
      | _      => False) :
    probeTrainedAddressAux (weightFlatAddr k ell row col) trainedTableGeometry =
      some (.rom k ell row col) := by
  cases k <;> dsimp only at h
  all_goals try exact False.elim h
  all_goals rcases h with ⟨h1, h2, h3⟩
  all_goals dsimp only [weightFlatAddr, trainedTableGeometry]
  · subst h1
    rw [probeTrainedAddressAux_cons_lt _ _ _ _ _ _ (by omega)]; congr 2 <;> omega
  · subst h2
    rw [probeTrainedAddressAux_cons_ge _ (ell * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_lt _ _ _ _ _ _ (by omega)]; congr 2 <;> omega
  · rw [probeTrainedAddressAux_cons_ge _ (320 + (ell * 64 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ ((ell * 64 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_lt _ _ _ _ _ _ (by omega)]; congr 2 <;> omega
  · rw [probeTrainedAddressAux_cons_ge _ (20800 + (ell * 32 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (20480 + (ell * 32 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ ((ell * 32 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_lt _ _ _ _ _ _ (by omega)]; congr 2 <;> omega
  · rw [probeTrainedAddressAux_cons_ge _ (31040 + (ell * 32 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (30720 + (ell * 32 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (10240 + (ell * 32 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ ((ell * 32 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_lt _ _ _ _ _ _ (by omega)]; congr 2 <;> omega
  · rw [probeTrainedAddressAux_cons_ge _ (41280 + (ell * 64 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (40960 + (ell * 64 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (20480 + (ell * 64 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (10240 + (ell * 64 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ ((ell * 64 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_lt _ _ _ _ _ _ (by omega)]; congr 2 <;> omega
  · subst h2
    rw [probeTrainedAddressAux_cons_ge _ (61760 + ell * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (61440 + ell * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (40960 + ell * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (30720 + ell * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (20480 + ell * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (ell * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_lt _ _ _ _ _ _ (by omega)]; congr 2 <;> omega
  · rw [probeTrainedAddressAux_cons_ge _ (62080 + (ell * 172 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (61760 + (ell * 172 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (41280 + (ell * 172 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (31040 + (ell * 172 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (20800 + (ell * 172 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (320 + (ell * 172 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ ((ell * 172 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_lt _ _ _ _ _ _ (by omega)]; congr 2 <;> omega
  · rw [probeTrainedAddressAux_cons_ge _ (117120 + (ell * 64 + row) * 172 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (116800 + (ell * 64 + row) * 172 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (96320 + (ell * 64 + row) * 172 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (86080 + (ell * 64 + row) * 172 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (75840 + (ell * 64 + row) * 172 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (55360 + (ell * 64 + row) * 172 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (55040 + (ell * 64 + row) * 172 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ ((ell * 64 + row) * 172 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_lt _ _ _ _ _ _ (by omega)]; congr 2 <;> omega
  · rw [probeTrainedAddressAux_cons_ge _ (172160 + (ell * 172 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (171840 + (ell * 172 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (151360 + (ell * 172 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (141120 + (ell * 172 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (130880 + (ell * 172 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (110400 + (ell * 172 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (110080 + (ell * 172 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (55040 + (ell * 172 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ ((ell * 172 + row) * 64 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_lt _ _ _ _ _ _ (by omega)]; congr 2 <;> omega
  · subst h1; subst h2
    rw [probeTrainedAddressAux_cons_ge _ (227200 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (226880 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (206400 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (196160 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (185920 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (165440 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (165120 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (110080 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ (55040 + col) _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_ge _ col _ _ _ _ _ (by omega) (by omega),
        probeTrainedAddressAux_cons_lt _ _ _ _ _ _ (by omega)]; congr 2 <;> omega

/-! ## 3. Control Contacts, Strobe Terminal Aliases, & `observedIssueClasses` -/

theorem controlSample_bit (W : Array Bit4) (name : String) (wid : Nat) (b : Bool)
    (hfind : findContact controlContacts name = some #[.wire wid])
    (hw : W.getD wid .x = Bit4.ofBool b) :
    controlSample name W = some (if b then 1 else 0) := by
  unfold controlSample; rw [hfind]
  exact evalProbeWord_single_wire W wid b hw

theorem controlSample_word {n : Nat} (W : Array Bit4) (name : String) (wids : Array Nat)
    (bv : BitVec n) (hsz : wids.size = n)
    (hfind : findContact controlContacts name = some (wids.map .wire))
    (hw : wireBitsEq W wids bv) :
    controlSample name W = some bv.toNat := by
  unfold controlSample; rw [hfind]
  exact evalProbeWord_of_wireBitsEq W wids (wids.map .wire) bv hsz rfl hw

theorem physicalStrobeFields_ok (preW postW : Array Bit4) (bFast bGen bTrn : Bool)
    (h5439 : preW.getD 5439 .x = Bit4.ofBool bFast)
    (h1187 : preW.getD 1187 .x = Bit4.ofBool bGen)
    (h764  : preW.getD 764  .x = Bit4.ofBool bTrn) :
    checkTerminalAliases physicalStrobeFields preW postW = true := by
  have hf0 : findContact physicalIssuePins "simple-issue-enable" = some (Array.replicate 64 (.wire 5439)) := by native_decide
  have hf0' : findContact physicalIssuePins ("formal/" ++ "simple-issue-enable") = some (Array.replicate 64 (.wire 5439)) := by native_decide
  have hf1 : findContact physicalIssuePins "mult_89052_0_s/issue-enable" = some #[.wire 1187] := by native_decide
  have hf1' : findContact physicalIssuePins ("formal/" ++ "mult_89052_0_s/issue-enable") = some #[.wire 1187] := by native_decide
  have hf2 : findContact physicalIssuePins "mult_89053_0_s/issue-enable" = some #[.wire 1187] := by native_decide
  have hf2' : findContact physicalIssuePins ("formal/" ++ "mult_89053_0_s/issue-enable") = some #[.wire 1187] := by native_decide
  have hf3 : findContact physicalIssuePins "w10/u_direct_signed/w10_product_0_s/issue-enable" = some #[.wire 764] := by native_decide
  have hf3' : findContact physicalIssuePins ("formal/" ++ "w10/u_direct_signed/w10_product_0_s/issue-enable") = some #[.wire 764] := by native_decide
  unfold checkTerminalAliases physicalStrobeFields
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
    issuedPinWord, issuedConnectedWord, hf0, hf0', hf1, hf1', hf2, hf2', hf3, hf3']
  rw [evalProbeWord_rep_wire preW 64 5439 bFast h5439,
      evalProbeWord_single_wire preW 1187 bGen h1187,
      evalProbeWord_single_wire preW 764 bTrn h764]
  simp

/-- Expected issue class of each of the 104 PCs. -/
def pcIssueClass (pc : BitVec 8) : IssueClass :=
  if isFastPc pc then .fast
  else if isMultiplyPc pc && !isW10Pc pc then .general
  else if isMultiplyPc pc && isW10Pc pc then .trained
  else if isDivPc pc then .divider
  else .root

theorem pcIssueClass_partition (pc : BitVec 8) (hpc : pc < 104#8) :
    classRecognizesOp (pcIssueClass pc) (pcInstr pc.toNat).op = true ∧
    (isFastPc pc = true ↔ pcIssueClass pc = .fast) ∧
    ((isMultiplyPc pc && !isW10Pc pc) = true ↔ pcIssueClass pc = .general) ∧
    ((isMultiplyPc pc && isW10Pc pc) = true ↔ pcIssueClass pc = .trained) ∧
    (isDivPc pc = true ↔ pcIssueClass pc = .divider) ∧
    (isRootPc pc = true ↔ pcIssueClass pc = .root) := by
  have hall : ∀ k : Fin 104,
      let p := BitVec.ofNat 8 k.val
      classRecognizesOp (pcIssueClass p) (pcInstr k.val).op = true ∧
      (isFastPc p = true ↔ pcIssueClass p = .fast) ∧
      ((isMultiplyPc p && !isW10Pc p) = true ↔ pcIssueClass p = .general) ∧
      ((isMultiplyPc p && isW10Pc p) = true ↔ pcIssueClass p = .trained) ∧
      (isDivPc p = true ↔ pcIssueClass p = .divider) ∧
      (isRootPc p = true ↔ pcIssueClass p = .root) := by decide
  have hlt : pc.toNat < 104 := hpc
  have hbv : BitVec.ofNat 8 pc.toNat = pc := BitVec.eq_of_toNat_eq (by simp)
  simpa [hbv] using hall ⟨pc.toNat, hlt⟩

theorem observedIssueClasses_eq (preW postW : Array Bit4)
    (issue : Bool) (pc : BitVec 8) (hpc : pc < 104#8)
    (divPreBusy divPostBusy rootPreBusy rootPostBusy : Bool)
    (h5439 : preW.getD 5439 .x = Bit4.ofBool (issue && isFastPc pc))
    (h1187 : preW.getD 1187 .x = Bit4.ofBool (issue && isMultiplyPc pc && !isW10Pc pc))
    (h764  : preW.getD 764  .x = Bit4.ofBool (issue && isMultiplyPc pc && isW10Pc pc))
    (h3866Pre  : preW.getD 3866 .x = Bit4.ofBool divPreBusy)
    (h3866Post : postW.getD 3866 .x = Bit4.ofBool divPostBusy)
    (h2532Pre  : preW.getD 2532 .x = Bit4.ofBool rootPreBusy)
    (h2532Post : postW.getD 2532 .x = Bit4.ofBool rootPostBusy)
    (hDivLaunch  : (!divPreBusy && divPostBusy) = (issue && isDivPc pc))
    (hRootLaunch : (!rootPreBusy && rootPostBusy) = (issue && isRootPc pc)) :
    observedIssueClasses preW postW = if issue then [pcIssueClass pc] else [] := by
  have hcf := controlSample_bit preW ":fast" 5439 _ (by decide) h5439
  have hcg := controlSample_bit preW ":general" 1187 _ (by decide) h1187
  have hct := controlSample_bit preW ":trained" 764 _ (by decide) h764
  have hcd0 := controlSample_bit preW ":divider" 3866 _ (by decide) h3866Pre
  have hcd1 := controlSample_bit postW ":divider" 3866 _ (by decide) h3866Post
  have hcr0 := controlSample_bit preW ":root" 2532 _ (by decide) h2532Pre
  have hcr1 := controlSample_bit postW ":root" 2532 _ (by decide) h2532Post
  have hSlow : ∀ (cls : IssueClass) (name : String) (b0 b1 : Bool),
      controlSample name preW = some (if b0 then 1 else 0) →
      controlSample name postW = some (if b1 then 1 else 0) →
      slowLaunchStrobe cls name preW postW = if (!b0 && b1) then [cls] else [] := by
    intro cls name b0 b1 h0 h1
    unfold slowLaunchStrobe; rw [h0, h1]
    cases b0 <;> cases b1 <;> rfl
  have hSamp : ∀ (cls : IssueClass) (name : String) (b : Bool),
      controlSample name preW = some (if b then 1 else 0) →
      sampledStrobe cls name preW = if b then [cls] else [] := by
    intro cls name b hb
    unfold sampledStrobe; rw [hb]
    cases b <;> rfl
  unfold observedIssueClasses
  rw [hSamp .fast ":fast" _ hcf, hSamp .general ":general" _ hcg,
      hSamp .trained ":trained" _ hct,
      hSlow .divider ":divider" _ _ hcd0 hcd1, hDivLaunch,
      hSlow .root ":root" _ _ hcr0 hcr1, hRootLaunch]
  cases issue
  · simp
  · simp only [Bool.true_and, ↓reduceIte]
    have hp := pcIssueClass_partition pc hpc
    rcases hp with ⟨_, hf, hg, ht, hd, hr⟩
    have hmul : ∀ b1 b2 b3 b4 b5 : Bool,
        (b1 = true ↔ pcIssueClass pc = .fast) →
        (b2 = true ↔ pcIssueClass pc = .general) →
        (b3 = true ↔ pcIssueClass pc = .trained) →
        (b4 = true ↔ pcIssueClass pc = .divider) →
        (b5 = true ↔ pcIssueClass pc = .root) →
        (if b1 = true then [IssueClass.fast] else []) ++
        (if b2 = true then [IssueClass.general] else []) ++
        (if b3 = true then [IssueClass.trained] else []) ++
        (if b4 = true then [IssueClass.divider] else []) ++
        (if b5 = true then [IssueClass.root] else []) = [pcIssueClass pc] := by
      intro b1 b2 b3 b4 b5 h1 h2 h3 h4 h5
      cases hcls : pcIssueClass pc with
      | fast =>
        rw [hcls] at h1 h2 h3 h4 h5
        have e1 : b1 = true := h1.mpr rfl
        have e2 : b2 = false := by cases b2; rfl; cases (h2.mp rfl)
        have e3 : b3 = false := by cases b3; rfl; cases (h3.mp rfl)
        have e4 : b4 = false := by cases b4; rfl; cases (h4.mp rfl)
        have e5 : b5 = false := by cases b5; rfl; cases (h5.mp rfl)
        simp [e1, e2, e3, e4, e5]
      | general =>
        rw [hcls] at h1 h2 h3 h4 h5
        have e1 : b1 = false := by cases b1; rfl; cases (h1.mp rfl)
        have e2 : b2 = true := h2.mpr rfl
        have e3 : b3 = false := by cases b3; rfl; cases (h3.mp rfl)
        have e4 : b4 = false := by cases b4; rfl; cases (h4.mp rfl)
        have e5 : b5 = false := by cases b5; rfl; cases (h5.mp rfl)
        simp [e1, e2, e3, e4, e5]
      | trained =>
        rw [hcls] at h1 h2 h3 h4 h5
        have e1 : b1 = false := by cases b1; rfl; cases (h1.mp rfl)
        have e2 : b2 = false := by cases b2; rfl; cases (h2.mp rfl)
        have e3 : b3 = true := h3.mpr rfl
        have e4 : b4 = false := by cases b4; rfl; cases (h4.mp rfl)
        have e5 : b5 = false := by cases b5; rfl; cases (h5.mp rfl)
        simp [e1, e2, e3, e4, e5]
      | divider =>
        rw [hcls] at h1 h2 h3 h4 h5
        have e1 : b1 = false := by cases b1; rfl; cases (h1.mp rfl)
        have e2 : b2 = false := by cases b2; rfl; cases (h2.mp rfl)
        have e3 : b3 = false := by cases b3; rfl; cases (h3.mp rfl)
        have e4 : b4 = true := h4.mpr rfl
        have e5 : b5 = false := by cases b5; rfl; cases (h5.mp rfl)
        simp [e1, e2, e3, e4, e5]
      | root =>
        rw [hcls] at h1 h2 h3 h4 h5
        have e1 : b1 = false := by cases b1; rfl; cases (h1.mp rfl)
        have e2 : b2 = false := by cases b2; rfl; cases (h2.mp rfl)
        have e3 : b3 = false := by cases b3; rfl; cases (h3.mp rfl)
        have e4 : b4 = false := by cases b4; rfl; cases (h4.mp rfl)
        have e5 : b5 = true := h5.mpr rfl
        simp [e1, e2, e3, e4, e5]
      | unobserved _ =>
        unfold pcIssueClass at hcls
        repeat' (split at hcls <;> try cases hcls)
    simpa [Bool.and_assoc] using hmul _ _ _ _ _ hf hg ht hd hr

/-! ## 4. Generic `activePhysicalRowsAux` Filter-Map Theorem -/

theorem activePhysicalRowsAux_of_spec (writep : Bool) (pre post : Array Bit4)
    (lanes : List LaneContact) (idx : Nat) (spec : Nat → Option ActiveRow)
    (h : ∀ k (hk : k < lanes.length),
      match spec (idx + k) with
      | none => evalProbeBit pre (if writep then lanes[k].we else lanes[k].re) = .zero
      | some r =>
        evalProbeBit pre (if writep then lanes[k].we else lanes[k].re) = .one ∧
        ({ bank := lanes[k].bank, laneIdx := idx + k,
           addr := laneAddress lanes[k] writep pre,
           val := laneWord lanes[k] writep (if writep then pre else post) } : ActiveRow) = r) :
    activePhysicalRowsAux writep pre post idx lanes =
      (List.range lanes.length).filterMap fun k => spec (idx + k) := by
  induction lanes generalizing idx with
  | nil => rfl
  | cons lane rest ih =>
    unfold activePhysicalRowsAux
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    have h0 := h 0 (by simp)
    have hrest := ih (idx + 1) fun k hk => by
      have hk' := h (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hk'
    have htail : ((List.range rest.length).filterMap fun k => spec (idx + 1 + k)) =
        ((List.range rest.length).filterMap ((fun k => spec (idx + k)) ∘ Nat.succ)) := by
      congr 1; funext k; simp [Nat.add_assoc, Nat.add_comm 1 k]
    rw [hrest, htail]
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0 ⊢
    cases hs0 : spec idx with
    | none =>
      rw [hs0] at h0
      simp only [h0]
    | some r =>
      rw [hs0] at h0
      simp only [h0.1, h0.2]

theorem activePhysicalRows_of_spec (writep : Bool) (pre post : Array Bit4)
    (spec : Nat → Option ActiveRow)
    (h : ∀ k (hk : k < 47),
      let lane := observerLanes[k]'(by simpa [observerLanes] using hk)
      match spec k with
      | none => evalProbeBit pre (if writep then lane.we else lane.re) = .zero
      | some r =>
        evalProbeBit pre (if writep then lane.we else lane.re) = .one ∧
        ({ bank := lane.bank, laneIdx := k,
           addr := laneAddress lane writep pre,
           val := laneWord lane writep (if writep then pre else post) } : ActiveRow) = r) :
    activePhysicalRows writep pre post = (List.range 47).filterMap spec := by
  unfold activePhysicalRows
  have hlen : observerLanes.toList.length = 47 := by decide
  have h1 := activePhysicalRowsAux_of_spec writep pre post observerLanes.toList 0 spec fun k hk => by
    have hk47 : k < 47 := by omega
    simpa [Nat.zero_add] using h k hk47
  simpa [hlen, Nat.zero_add] using h1

private theorem list_filterMap_congr {α : Type u} {β : Type v} {f g : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filterMap_cons, h x (by simp)]
    rw [list_filterMap_congr xs (fun y hy => h y (by simp [hy]))]

theorem filterMap_range_none (n : Nat) :
    (List.range n).filterMap (fun _ => (none : Option α)) = [] := by
  rw [List.filterMap_eq_nil_iff]; intro _ _; rfl

theorem filterMap_range_single (n target : Nat) (ht : target < n) (r : α) :
    (List.range n).filterMap (fun k => if k == target then some r else none) = [r] := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    by_cases heq : target = n
    · subst heq
      have hnone : (List.range target).filterMap (fun k => if k == target then some r else none) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro k hk; simp only [List.mem_range] at hk
        simp [Nat.ne_of_lt hk]
      rw [hnone]; simp
    · have hlt : target < n := by omega
      rw [ih hlt]
      simp [Ne.symm heq]

theorem filterMap_range_pair (n t1 t2 : Nat) (h1 : t1 < t2) (h2 : t2 < n)
    (o1 o2 : Option α) :
    (List.range n).filterMap (fun k => if k == t1 then o1 else if k == t2 then o2 else none) =
      (match o1 with | some a => [a] | none => []) ++ (match o2 with | some b => [b] | none => []) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    by_cases h2eq : t2 = n
    · subst h2eq
      have hne : (t2 == t1) = false := beq_false_of_ne (by omega)
      have hpre : (List.range t2).filterMap (fun k => if k == t1 then o1 else if k == t2 then o2 else none) =
          (List.range t2).filterMap (fun k => if k == t1 then o1 else none) := by
        apply list_filterMap_congr; intro k hk
        simp only [List.mem_range] at hk
        simp [Nat.ne_of_lt hk]
      rw [hpre]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      cases o1 with
      | none =>
        rw [show (fun k => if k == t1 then (none : Option α) else none) = fun _ => none by funext k; split <;> rfl]
        rw [filterMap_range_none]; cases o2 <;> rfl
      | some a =>
        rw [filterMap_range_single t2 t1 h1 a]; cases o2 <;> rfl
    · have h2lt : t2 < n := by omega
      have h1ne : (n == t1) = false := beq_false_of_ne (by omega)
      have h2ne : (n == t2) = false := beq_false_of_ne (by omega)
      rw [ih h2lt, h1ne, h2ne]
      simp

/-! ## 5. Destination Lane, `recoverPhysicalDestination`, & Active Write Rows (All 47 Lanes) -/

/-- Exact signed hardware bitwidth of every core bank. -/
def bankBitWidth : Bank → Nat
  | .token | .winner => 10
  | .x | .n | .kc | .vc => 16
  | .e | .prob => 32
  | .q | .k | .v | .out | .gate | .up | .sum | .logit | .score => 40
  | .ss | .den | .best | .max => 48
  | .att => 56
  | .a | .b | .c | .tape => 64

private theorem addrBits_ite {P : Prop} [Decidable P] (v1 v2 : Addr) :
    addrBits (if P then v1 else v2) = if P then addrBits v1 else addrBits v2 := by split <;> rfl

private theorem bankBitWidth_ite {P : Prop} [Decidable P] (v1 v2 : Bank) :
    bankBitWidth (if P then v1 else v2) = if P then bankBitWidth v1 else bankBitWidth v2 := by split <;> rfl

theorem addrBits_corePcDst_eq (c : CoreCtrlRegs) :
    addrBits (corePcDst c) = bankBitWidth (corePcDstBank c.pc) := by
  unfold corePcDst corePcDstBank
  simp only [addrBits_ite, bankBitWidth_ite]
  simp only [addrBits, bankBitWidth]

theorem observerLanes_size : observerLanes.size = 47 := rfl

/-- Unique write lane index `0..26` for each `(pc, ellHi)`. -/
def coreDstLaneIdx (pc : BitVec 8) (ellHi : Bool) : Nat :=
  match corePcDstBank pc with
  | .token  => 0  | .ss   => 1  | .den   => 2  | .a     => 3  | .b     => 4
  | .c      => 5  | .e    => 6  | .best  => 7  | .winner => 8
  | .x      => 9  | .n    => 10 | .q     => 11 | .k     => 12 | .v     => 13
  | .out    => 14 | .score => 15 | .prob => 16 | .max   => 17 | .sum   => 18
  | .att    => 19 | .gate => 20 | .up    => 21 | .logit => 22
  | .kc     => if ellHi then 24 else 23
  | .vc     => if ellHi then 26 else 25
  | .tape   => 0

theorem coreDstLaneIdx_lt27 (pc : BitVec 8) (ellHi : Bool) : coreDstLaneIdx pc ellHi < 27 := by
  unfold coreDstLaneIdx
  cases corePcDstBank pc <;> try decide
  all_goals cases ellHi <;> decide

theorem coreDstLaneIdx_spec (pc : BitVec 8) (hpc : pc < 104#8) (ell : BitVec 3) (hell : ell < 5#3) :
    let laneIdx := coreDstLaneIdx pc (ell.getLsbD 2)
    let ins := pcInstr pc.toNat
    let dstBank := addrExprBankName ins.dst
    (eventDestIndices.toList.filter fun idx =>
      match observerLanes[idx]? with
      | none => false
      | some lane =>
        lane.bank == dstBank &&
        (if lane.bank == ":kc" || lane.bank == ":vc" then
           lane.offset == (if ell.toNat < 4 then 0 else 16384)
         else true)) = [laneIdx] ∧
    (observerLanes[laneIdx]'(by have := coreDstLaneIdx_lt27 pc (ell.getLsbD 2); simp [observerLanes]; omega)).bank = dstBank := by
  have hall : ∀ (k : Fin 104) (e : Fin 5),
      let pc := BitVec.ofNat 8 k.val
      let ell := BitVec.ofNat 3 e.val
      let laneIdx := coreDstLaneIdx pc (ell.getLsbD 2)
      let ins := pcInstr k.val
      let dstBank := addrExprBankName ins.dst
      (eventDestIndices.toList.filter fun idx =>
        match observerLanes[idx]? with
        | none => false
        | some lane =>
          lane.bank == dstBank &&
          (if lane.bank == ":kc" || lane.bank == ":vc" then
             lane.offset == (if e.val < 4 then 0 else 16384)
           else true)) = [laneIdx] ∧
      (observerLanes[laneIdx]'(by have := coreDstLaneIdx_lt27 pc (ell.getLsbD 2); simp [observerLanes]; omega)).bank = dstBank := by
    native_decide
  have h1 : pc.toNat < 104 := hpc
  have h2 : ell.toNat < 5 := hell
  have hb1 : BitVec.ofNat 8 pc.toNat = pc := BitVec.eq_of_toNat_eq (by simp)
  have hb2 : BitVec.ofNat 3 ell.toNat = ell := BitVec.eq_of_toNat_eq (by simp)
  simpa [hb1, hb2] using hall ⟨pc.toNat, h1⟩ ⟨ell.toNat, h2⟩

private theorem scoreProb_append_div_mod (i : BitVec 3) (j : BitVec 7) :
    (i ++ j).toNat / 128 = i.toNat ∧ (i ++ j).toNat % 128 = j.toNat := by
  have hall : ∀ (a : BitVec 3) (b : BitVec 7), (a ++ b).toNat / 128 = a.toNat ∧ (a ++ b).toNat % 128 = b.toNat := by
    native_decide
  exact hall i j

theorem kv_append_div_mod_lo (ell : BitVec 3) (pos : BitVec 7) (m : BitVec 5)
    (hlo : ell.getLsbD 2 = false) :
    ((ell.truncate 2) ++ pos ++ m).toNat / 4096 = ell.toNat ∧
    (((ell.truncate 2) ++ pos ++ m).toNat / 32) % 128 = pos.toNat ∧
    ((ell.truncate 2) ++ pos ++ m).toNat % 32 = m.toNat := by
  have h1 : ∀ (a : BitVec 2) (b : BitVec 7) (c : BitVec 5),
      ((a ++ b) ++ c).toNat = a.toNat * 4096 + b.toNat * 32 + c.toNat := by
    intro a b c
    have hbv : ((a ++ b) ++ c).zeroExtend 15 =
        a.zeroExtend 15 * 4096#15 + b.zeroExtend 15 * 32#15 + c.zeroExtend 15 := by bv_decide
    have hnat := congrArg BitVec.toNat hbv
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at hnat
    rw [Nat.mod_eq_of_lt (by omega : ((a ++ b) ++ c).toNat < 2 ^ 15),
        Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 15),
        Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 15),
        Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 15)] at hnat
    omega
  have hell : (ell.truncate 2).toNat = ell.toNat := by
    have h3 := ell.isLt
    have hlt4 : ell.toNat < 4 := by
      have : ell.toNat / 4 = 0 := by
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] at hlo
        simp only [decide_eq_false_iff_not] at hlo
        have : ell.toNat / 4 < 2 := by omega
        omega
      omega
    simp [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt4]
  have hpos := pos.isLt; have hm := m.isLt
  have htot := h1 (ell.truncate 2) pos m
  rw [hell] at htot
  omega

theorem kv_append_div_mod_hi (ell : BitVec 3) (pos : BitVec 7) (m : BitVec 5)
    (hellLt : ell < 5#3) (hhi : ell.getLsbD 2 = true) :
    ell.toNat = 4 ∧
    (((ell.truncate 2) ++ pos ++ m).toNat + 16384) / 4096 = 4 ∧
    ((((ell.truncate 2) ++ pos ++ m).toNat + 16384) / 32) % 128 = pos.toNat ∧
    (((ell.truncate 2) ++ pos ++ m).toNat + 16384) % 32 = m.toNat := by
  have hell4 : ell.toNat = 4 := by
    have hlt5 : ell.toNat < 5 := hellLt
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] at hhi
    simp only [decide_eq_true_eq] at hhi
    omega
  have htr0 : ell.truncate 2 = 0#2 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.toNat_setWidth, hell4]
  have h1 : ∀ (b : BitVec 7) (c : BitVec 5),
      ((0#2 ++ b) ++ c).toNat = b.toNat * 32 + c.toNat := by
    intro b c
    have hbv : ((0#2 ++ b) ++ c).zeroExtend 15 = b.zeroExtend 15 * 32#15 + c.zeroExtend 15 := by bv_decide
    have hnat := congrArg BitVec.toNat hbv
    have hb := b.isLt; have hc := c.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at hnat
    rw [Nat.mod_eq_of_lt (by omega : ((0#2 ++ b) ++ c).toNat < 2 ^ 15),
        Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 15),
        Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 15)] at hnat
    omega
  have htot := h1 pos m
  have hpos := pos.isLt; have hm := m.isLt
  rw [htr0, htot]; omega

theorem evalProbeBit_wire (W : Array Bit4) (wid : Nat) :
    evalProbeBit W (.wire wid) = W.getD wid .x := rfl

private theorem lane15_wa_eq : (observerLanes[15]'(by decide)).wa = scoreWaWires.map .wire := by native_decide
private theorem lane16_wa_eq : (observerLanes[16]'(by decide)).wa = probWaWires.map .wire := by native_decide
private theorem lane23_wa_eq : (observerLanes[23]'(by decide)).wa = kcWaWires.map .wire := by native_decide
private theorem lane24_wa_eq : (observerLanes[24]'(by decide)).wa = kcWaWires.map .wire := by native_decide
private theorem lane25_wa_eq : (observerLanes[25]'(by decide)).wa = vcWaWires.map .wire := by native_decide
private theorem lane26_wa_eq : (observerLanes[26]'(by decide)).wa = vcWaWires.map .wire := by native_decide
private theorem lane46_we_eq : (observerLanes[46]'(by decide)).we = .wire 35 := rfl
private theorem lane46_wa_eq : (observerLanes[46]'(by decide)).wa = #[180, 179, 185, 188, 191, 194, 197, 98].map .wire := by native_decide
private theorem lane46_wd_eq : (observerLanes[46]'(by decide)).wd = #[32, 29, 26, 23, 20, 17, 14, 11, 8].map .wire := by native_decide

private def coreWriteLaneWe : Array Nat := #[
  5327, 1167, 5335, 1172, 1176, 1180, 5336, 1184, 5334,
  5328, 5195, 5331, 5329, 5187, 5330, 5224, 5326, 5175,
  2121, 5170, 5332, 5214, 5333, 5294, 5293, 5261, 5259
]

private theorem core_write_lane_we_eq : ∀ k : Fin 27,
    (observerLanes[k.val]'(by rw [observerLanes_size]; omega)).we = .wire (coreWriteLaneWe[k.val]'(by show k.val < 27; omega)) := by
  native_decide

/-- Helper: `laneAddress` of the destination lane equals `some (corePcDst c)` on EVERY cycle! -/
theorem core_dst_laneAddress_eq (st : CircuitState) (hsh : StateShape serviceNetlist st) (rx : Bool)
    (c : CoreCtrlRegs) (hctrl : CoreCtrlHwState st c)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hkkLt : c.kk.zeroExtend 10 < pcNk c.pc) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let laneIdx := coreDstLaneIdx c.pc (c.ell.getLsbD 2)
    let lane := observerLanes[laneIdx]'(by have := coreDstLaneIdx_lt27 c.pc (c.ell.getLsbD 2); simp [observerLanes]; omega)
    laneAddress lane true preW = some (corePcDst c) := by
  intro preW laneIdx lane
  have hAddr := core_lane_addr_equiv st hsh rx c hctrl hpcLt hellLt hiiLt hjjLt hkkLt
  dsimp only at hAddr
  rcases hAddr with ⟨_, aXW, _, aNW, _, aQW, _, aKW, _, aVW, _, aOutW, _, aScW, _, aPrW,
    _, aMaxW, _, aSumW, _, aAttW, _, aGateW, _, aUpW, _, aLogW, _, aKcW, _, aVcW, _⟩
  have eqOfDual : ∀ {n : Nat} {wids : Array Nat} {v : BitVec n} {k : Bool},
      wireBitsDual preW wids v k → k = true → wireBitsEq preW wids v := by
    intro n wids v k hd hk i hi; have h := hd i hi; rw [hk] at h; exact eq_of_ofDual_le h
  have hScalar : ∀ (idx : Nat) (hidx : idx < 47) (bnk : Bank),
      let l := observerLanes[idx]'(by rw [observerLanes_size]; omega)
      l.wa = #[] → probeAddress l.bank (some (0 + l.offset)) = some (.scalar bnk) →
      laneAddress l true preW = some (.scalar bnk) := by
    intro idx hidx bnk l hwa hp
    dsimp only [laneAddress]; simp only [↓reduceIte]; rw [hwa, evalProbeWord_empty]; exact hp
  have hIdx1 : ∀ {w : Nat} (idx : Nat) (hidx : idx < 47) (bnk : Bank) (wids : Array Nat) (bv : BitVec w),
      let l := observerLanes[idx]'(by rw [observerLanes_size]; omega)
      wids.size = w → l.wa = wids.map .wire → l.offset = 0 →
      (∀ n, probeAddress l.bank (some n) = some (.idx1 bnk n)) →
      wireBitsEq preW wids bv →
      laneAddress l true preW = some (.idx1 bnk bv.toNat) := by
    intro w idx hidx bnk wids bv l hsz hwa hoff hp hw
    dsimp only [laneAddress]; simp only [↓reduceIte]
    rw [evalProbeWord_of_wireBitsEq preW wids l.wa bv hsz hwa hw, Option.map_some, hoff, Nat.add_zero, hp]
  have hbankPred : ∀ (bk : Bank) (P : BitVec 8 → Bool),
      (∀ p : BitVec 8, p < 104#8 → corePcDstBank p = bk → P p = true) →
      corePcDstBank c.pc = bk → P c.pc = true :=
    fun bk P h hbk => h c.pc hpcLt hbk
  cases hbk : corePcDstBank c.pc with
  | token =>
    have hpc0 : c.pc = 0#8 := beq_iff_eq.mp (hbankPred .token (· == 0#8) (by decide) hbk)
    have hli : laneIdx = 0 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .scalar .token := by unfold corePcDst; rw [hpc0]; rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]; exact hScalar 0 (by decide) .token rfl rfl
  | ss =>
    have hP := hbankPred .ss (fun p => p == 2#8 || p == 3#8 || p == 59#8 || p == 60#8 || p == 90#8 || p == 91#8) (by decide) hbk
    have hli : laneIdx = 1 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .scalar .ss := by
      unfold corePcDst
      rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 2#8 ∨ c.pc = 3#8 ∨ c.pc = 59#8 ∨ c.pc = 60#8 ∨ c.pc = 90#8 ∨ c.pc = 91#8) with h | h | h | h | h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]; exact hScalar 1 (by decide) .ss rfl rfl
  | den =>
    have hP := hbankPred .den (fun p => p == 4#8 || p == 5#8 || p == 61#8 || p == 62#8 || p == 92#8 || p == 93#8) (by decide) hbk
    have hli : laneIdx = 2 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .scalar .den := by
      unfold corePcDst
      rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 4#8 ∨ c.pc = 5#8 ∨ c.pc = 61#8 ∨ c.pc = 62#8 ∨ c.pc = 92#8 ∨ c.pc = 93#8) with h | h | h | h | h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]; exact hScalar 2 (by decide) .den rfl rfl
  | a =>
    have hdst : corePcDst c = .scalar .a := by
      have hall : ∀ p : BitVec 8, p < 104#8 → corePcDstBank p = .a →
          corePcDst { c with pc := p } = .scalar .a := by
        intro p hp hpb; unfold corePcDst
        have hc : p = 6#8 ∨ p = 7#8 ∨ p = 8#8 ∨ p = 12#8 ∨ p = 16#8 ∨ p = 20#8 ∨ p = 22#8 ∨ p = 24#8 ∨
          p = 30#8 ∨ p = 32#8 ∨ p = 44#8 ∨ p = 47#8 ∨ p = 55#8 ∨ p = 57#8 ∨ p = 63#8 ∨ p = 64#8 ∨
          p = 65#8 ∨ p = 69#8 ∨ p = 73#8 ∨ p = 75#8 ∨ p = 77#8 ∨ p = 80#8 ∨ p = 81#8 ∨ p = 86#8 ∨
          p = 88#8 ∨ p = 94#8 ∨ p = 95#8 ∨ p = 96#8 := by revert p hp hpb; decide
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      exact hall c.pc hpcLt hbk
    have hli : laneIdx = 3 := by simp [laneIdx, coreDstLaneIdx, hbk]
    rw [hdst]; dsimp only [lane]; simp only [hli]; exact hScalar 3 (by decide) .a rfl rfl
  | b =>
    have hP := hbankPred .b (fun p => p == 23#8 || p == 26#8 || p == 31#8 || p == 34#8 || p == 78#8 || p == 79#8 || p == 82#8) (by decide) hbk
    have hli : laneIdx = 4 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .scalar .b := by
      unfold corePcDst
      rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 23#8 ∨ c.pc = 26#8 ∨ c.pc = 31#8 ∨ c.pc = 34#8 ∨ c.pc = 78#8 ∨ c.pc = 79#8 ∨ c.pc = 82#8) with h | h | h | h | h | h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]; exact hScalar 4 (by decide) .b rfl rfl
  | c =>
    have hP := hbankPred .c (fun p => p == 25#8 || p == 27#8 || p == 33#8 || p == 35#8) (by decide) hbk
    have hli : laneIdx = 5 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .scalar .c := by
      unfold corePcDst
      rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 25#8 ∨ c.pc = 27#8 ∨ c.pc = 33#8 ∨ c.pc = 35#8) with h | h | h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]; exact hScalar 5 (by decide) .c rfl rfl
  | e =>
    have hpc76 : c.pc = 76#8 := beq_iff_eq.mp (hbankPred .e (· == 76#8) (by decide) hbk)
    have hli : laneIdx = 6 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .scalar .e := by unfold corePcDst; rw [hpc76]; rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]; exact hScalar 6 (by decide) .e rfl rfl
  | best =>
    have hP := hbankPred .best (fun p => p == 100#8 || p == 103#8) (by decide) hbk
    have hli : laneIdx = 7 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .scalar .best := by
      unfold corePcDst
      rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 100#8 ∨ c.pc = 103#8) with h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]; exact hScalar 7 (by decide) .best rfl rfl
  | winner =>
    have hP := hbankPred .winner (fun p => p == 101#8 || p == 102#8) (by decide) hbk
    have hli : laneIdx = 8 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .scalar .winner := by
      unfold corePcDst
      rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 101#8 ∨ c.pc = 102#8) with h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]; exact hScalar 8 (by decide) .winner rfl rfl
  | x =>
    have hP := hbankPred .x (fun p => p == 1#8 || p == 58#8 || p == 89#8) (by decide) hbk
    have hli : laneIdx = 9 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .idx1 .x (xWaSpec c).toNat := by
      unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 1#8 ∨ c.pc = 58#8 ∨ c.pc = 89#8) with h | h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]
    exact hIdx1 9 (by decide) .x xWaWires (xWaSpec c) rfl (by native_decide) rfl (fun _ => rfl) (eqOfDual aXW hP)
  | n =>
    have hP := hbankPred .n (fun p => p == 9#8 || p == 66#8 || p == 97#8) (by decide) hbk
    have hli : laneIdx = 10 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .idx1 .n (nWaSpec c).toNat := by
      unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 9#8 ∨ c.pc = 66#8 ∨ c.pc = 97#8) with h | h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]
    exact hIdx1 10 (by decide) .n nWaWires (nWaSpec c) rfl (by native_decide) rfl (fun _ => rfl) (eqOfDual aNW hP)
  | q =>
    have hP := hbankPred .q (fun p => p == 10#8 || p == 11#8 || p == 13#8 || p == 28#8 || p == 29#8) (by decide) hbk
    have hli : laneIdx = 11 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .idx1 .q (qWaSpec c).toNat := by
      unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 10#8 ∨ c.pc = 11#8 ∨ c.pc = 13#8 ∨ c.pc = 28#8 ∨ c.pc = 29#8) with h | h | h | h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]
    exact hIdx1 11 (by decide) .q qWaWires (qWaSpec c) rfl (by native_decide) rfl (fun _ => rfl) (eqOfDual aQW hP)
  | k =>
    have hP := hbankPred .k (fun p => p == 14#8 || p == 15#8 || p == 17#8 || p == 36#8 || p == 37#8) (by decide) hbk
    have hli : laneIdx = 12 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .idx1 .k (kWaSpec c).toNat := by
      unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 14#8 ∨ c.pc = 15#8 ∨ c.pc = 17#8 ∨ c.pc = 36#8 ∨ c.pc = 37#8) with h | h | h | h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]
    exact hIdx1 12 (by decide) .k kWaWires (kWaSpec c) rfl (by native_decide) rfl (fun _ => rfl) (eqOfDual aKW hP)
  | v =>
    have hP := hbankPred .v (fun p => p == 18#8 || p == 19#8 || p == 21#8) (by decide) hbk
    have hli : laneIdx = 13 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .idx1 .v (vWaSpec c).toNat := by
      unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 18#8 ∨ c.pc = 19#8 ∨ c.pc = 21#8) with h | h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]
    exact hIdx1 13 (by decide) .v vWaWires (vWaSpec c) rfl (by native_decide) rfl (fun _ => rfl) (eqOfDual aVW hP)
  | out =>
    have hP := hbankPred .out (fun p => p == 53#8 || p == 54#8 || p == 56#8 || p == 84#8 || p == 85#8 || p == 87#8) (by decide) hbk
    have hli : laneIdx = 14 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .idx1 .out (outWaSpec c).toNat := by
      unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 53#8 ∨ c.pc = 54#8 ∨ c.pc = 56#8 ∨ c.pc = 84#8 ∨ c.pc = 85#8 ∨ c.pc = 87#8) with h | h | h | h | h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]
    exact hIdx1 14 (by decide) .out outWaWires (outWaSpec c) rfl (by native_decide) rfl (fun _ => rfl) (eqOfDual aOutW hP)
  | score =>
    have hP := hbankPred .score (fun p => p == 42#8 || p == 43#8 || p == 45#8) (by decide) hbk
    have hli : laneIdx = 15 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .idx2 .score (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat := by
      unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 42#8 ∨ c.pc = 43#8 ∨ c.pc = 45#8) with h | h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]
    dsimp only [laneAddress]; simp only [↓reduceIte]
    rw [evalProbeWord_of_wireBitsEq preW scoreWaWires _ (scoreWaSpec c) rfl lane15_wa_eq (eqOfDual aScW hP)]
    rcases scoreProb_append_div_mod (c.ii.truncate 3) (c.jj.truncate 7) with ⟨hdiv, hmod⟩
    simp only [Option.map_some, probeAddress]
    change some (Addr.idx2 .score ((c.ii.truncate 3 ++ c.jj.truncate 7).toNat / 128) ((c.ii.truncate 3 ++ c.jj.truncate 7).toNat % 128)) =
      some (Addr.idx2 .score (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat)
    rw [hdiv, hmod]
  | prob =>
    have hP := hbankPred .prob (· == 48#8) (by decide) hbk
    have hli : laneIdx = 16 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .idx2 .prob (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat := by
      unfold corePcDst; rw [beq_iff_eq.mp hP]; rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]
    dsimp only [laneAddress]; simp only [↓reduceIte]
    rw [evalProbeWord_of_wireBitsEq preW probWaWires _ (probWaSpec c) rfl lane16_wa_eq (eqOfDual aPrW hP)]
    rcases scoreProb_append_div_mod (c.ii.truncate 3) (c.jj.truncate 7) with ⟨hdiv, hmod⟩
    simp only [Option.map_some, probeAddress]
    change some (Addr.idx2 .prob ((c.ii.truncate 3 ++ c.jj.truncate 7).toNat / 128) ((c.ii.truncate 3 ++ c.jj.truncate 7).toNat % 128)) =
      some (Addr.idx2 .prob (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat)
    rw [hdiv, hmod]
  | max =>
    have hP := hbankPred .max (fun p => p == 40#8 || p == 46#8) (by decide) hbk
    have hli : laneIdx = 17 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .idx1 .max (maxWaSpec c).toNat := by
      unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 40#8 ∨ c.pc = 46#8) with h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]
    exact hIdx1 17 (by decide) .max maxWaWires (maxWaSpec c) rfl (by native_decide) rfl (fun _ => rfl) (eqOfDual aMaxW hP)
  | sum =>
    have hP := hbankPred .sum (fun p => p == 41#8 || p == 49#8) (by decide) hbk
    have hli : laneIdx = 18 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .idx1 .sum (sumWaSpec c).toNat := by
      unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 41#8 ∨ c.pc = 49#8) with h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]
    exact hIdx1 18 (by decide) .sum sumWaWires (sumWaSpec c) rfl (by native_decide) rfl (fun _ => rfl) (eqOfDual aSumW hP)
  | att =>
    have hP := hbankPred .att (fun p => p == 50#8 || p == 51#8 || p == 52#8) (by decide) hbk
    have hli : laneIdx = 19 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .idx1 .att (attWaSpec c).toNat := by
      unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 50#8 ∨ c.pc = 51#8 ∨ c.pc = 52#8) with h | h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]
    exact hIdx1 19 (by decide) .att attWaWires (attWaSpec c) rfl (by native_decide) rfl (fun _ => rfl) (eqOfDual aAttW hP)
  | gate =>
    have hP := hbankPred .gate (fun p => p == 67#8 || p == 68#8 || p == 70#8 || p == 83#8) (by decide) hbk
    have hli : laneIdx = 20 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .idx1 .gate (gateWaSpec c).toNat := by
      unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 67#8 ∨ c.pc = 68#8 ∨ c.pc = 70#8 ∨ c.pc = 83#8) with h | h | h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]
    exact hIdx1 20 (by decide) .gate gateWaWires (gateWaSpec c) rfl (by native_decide) rfl (fun _ => rfl) (eqOfDual aGateW hP)
  | up =>
    have hP := hbankPred .up (fun p => p == 71#8 || p == 72#8 || p == 74#8) (by decide) hbk
    have hli : laneIdx = 21 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .idx1 .up (upWaSpec c).toNat := by
      unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 71#8 ∨ c.pc = 72#8 ∨ c.pc = 74#8) with h | h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]
    exact hIdx1 21 (by decide) .up upWaWires (upWaSpec c) rfl (by native_decide) rfl (fun _ => rfl) (eqOfDual aUpW hP)
  | logit =>
    have hP := hbankPred .logit (fun p => p == 98#8 || p == 99#8) (by decide) hbk
    have hli : laneIdx = 22 := by simp [laneIdx, coreDstLaneIdx, hbk]
    have hdst : corePcDst c = .idx1 .logit (logitWaSpec c).toNat := by
      unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 98#8 ∨ c.pc = 99#8) with h | h <;> rw [h] <;> rfl
    rw [hdst]; dsimp only [lane]; simp only [hli]
    exact hIdx1 22 (by decide) .logit logitWaWires (logitWaSpec c) rfl (by native_decide) rfl (fun _ => rfl) (eqOfDual aLogW hP)
  | kc =>
    have hP := hbankPred .kc (· == 38#8) (by decide) hbk
    have hdst : corePcDst c = .idx3 .kc c.ell.toNat c.pos.toNat (c.ii.truncate 5).toNat := by
      unfold corePcDst; rw [beq_iff_eq.mp hP]; rfl
    rw [hdst]
    cases hhi : c.ell.getLsbD 2
    · have hli : laneIdx = 23 := by simp only [laneIdx, coreDstLaneIdx, hbk, hhi]; rfl
      dsimp only [lane]; simp only [hli]
      dsimp only [laneAddress]; simp only [↓reduceIte]
      rw [evalProbeWord_of_wireBitsEq preW kcWaWires _ (kvWa14Spec c) rfl lane23_wa_eq (eqOfDual aKcW hP)]
      rcases kv_append_div_mod_lo c.ell c.pos (c.ii.truncate 5) hhi with ⟨h1, h2, h3⟩
      simp only [Option.map_some, probeAddress]
      change some (Addr.idx3 .kc ((kvWa14Spec c).toNat / 4096) (((kvWa14Spec c).toNat / 32) % 128) ((kvWa14Spec c).toNat % 32)) =
        some (Addr.idx3 .kc c.ell.toNat c.pos.toNat (c.ii.truncate 5).toNat)
      unfold kvWa14Spec; rw [h1, h2, h3]
    · have hli : laneIdx = 24 := by simp only [laneIdx, coreDstLaneIdx, hbk, hhi]; rfl
      dsimp only [lane]; simp only [hli]
      dsimp only [laneAddress]; simp only [↓reduceIte]
      rw [evalProbeWord_of_wireBitsEq preW kcWaWires _ (kvWa14Spec c) rfl lane24_wa_eq (eqOfDual aKcW hP)]
      rcases kv_append_div_mod_hi c.ell c.pos (c.ii.truncate 5) hellLt hhi with ⟨h4, h1, h2, h3⟩
      simp only [Option.map_some, probeAddress]
      change some (Addr.idx3 .kc (((kvWa14Spec c).toNat + 16384) / 4096) ((((kvWa14Spec c).toNat + 16384) / 32) % 128) (((kvWa14Spec c).toNat + 16384) % 32)) =
        some (Addr.idx3 .kc c.ell.toNat c.pos.toNat (c.ii.truncate 5).toNat)
      unfold kvWa14Spec; rw [h4, h1, h2, h3]
  | vc =>
    have hP := hbankPred .vc (· == 39#8) (by decide) hbk
    have hdst : corePcDst c = .idx3 .vc c.ell.toNat c.pos.toNat (c.ii.truncate 5).toNat := by
      unfold corePcDst; rw [beq_iff_eq.mp hP]; rfl
    rw [hdst]
    cases hhi : c.ell.getLsbD 2
    · have hli : laneIdx = 25 := by simp only [laneIdx, coreDstLaneIdx, hbk, hhi]; rfl
      dsimp only [lane]; simp only [hli]
      dsimp only [laneAddress]; simp only [↓reduceIte]
      rw [evalProbeWord_of_wireBitsEq preW vcWaWires _ (kvWa14Spec c) rfl lane25_wa_eq (eqOfDual aVcW hP)]
      rcases kv_append_div_mod_lo c.ell c.pos (c.ii.truncate 5) hhi with ⟨h1, h2, h3⟩
      simp only [Option.map_some, probeAddress]
      change some (Addr.idx3 .vc ((kvWa14Spec c).toNat / 4096) (((kvWa14Spec c).toNat / 32) % 128) ((kvWa14Spec c).toNat % 32)) =
        some (Addr.idx3 .vc c.ell.toNat c.pos.toNat (c.ii.truncate 5).toNat)
      unfold kvWa14Spec; rw [h1, h2, h3]
    · have hli : laneIdx = 26 := by simp only [laneIdx, coreDstLaneIdx, hbk, hhi]; rfl
      dsimp only [lane]; simp only [hli]
      dsimp only [laneAddress]; simp only [↓reduceIte]
      rw [evalProbeWord_of_wireBitsEq preW vcWaWires _ (kvWa14Spec c) rfl lane26_wa_eq (eqOfDual aVcW hP)]
      rcases kv_append_div_mod_hi c.ell c.pos (c.ii.truncate 5) hellLt hhi with ⟨h4, h1, h2, h3⟩
      simp only [Option.map_some, probeAddress]
      change some (Addr.idx3 .vc (((kvWa14Spec c).toNat + 16384) / 4096) ((((kvWa14Spec c).toNat + 16384) / 32) % 128) (((kvWa14Spec c).toNat + 16384) % 32)) =
        some (Addr.idx3 .vc c.ell.toNat c.pos.toNat (c.ii.truncate 5).toNat)
      unfold kvWa14Spec; rw [h4, h1, h2, h3]
  | tape =>
    have := hbankPred .tape (fun _ => false) (by decide) hbk; cases this

private theorem setDffBitsArr_go_size (dffs : Array Bit4) (idxs : Array Nat) (val k : Nat) :
    (Observer.setDffBitsArr.go idxs val k dffs).size = dffs.size := by
  unfold Observer.setDffBitsArr.go
  split
  · rw [setDffBitsArr_go_size, Array.size_set!]
  · rfl
termination_by idxs.size - k

private theorem setDffBitsArr_size (dffs : Array Bit4) (idxs : Array Nat) (val : Nat) :
    (Observer.setDffBitsArr dffs idxs val).size = dffs.size :=
  setDffBitsArr_go_size dffs idxs val 0

private theorem getD_set!_ne (a : Array Bit4) (i j : Nat) (v : Bit4) (hne : i ≠ j) :
    (a.set! i v).getD j .x = a.getD j .x := by
  simp only [Array.getD, Array.size_set!]
  split
  · rename_i hj
    simp only [Array.set!, Array.setIfInBounds]
    split
    · rename_i hi
      exact Array.getElem_set_ne hi hj hne
    · rfl
  · rfl

private theorem getD_set!_eq (a : Array Bit4) (i : Nat) (v : Bit4) (hi : i < a.size) :
    (a.set! i v).getD i .x = v := by
  simp [Array.getD, Array.set!, Array.setIfInBounds, hi]

private theorem setDffBitsArr_go_getD_ne (dffs : Array Bit4) (idxs : Array Nat) (val k idx : Nat)
    (hne : ∀ j (hj : k ≤ j ∧ j < idxs.size), idxs[j] ≠ idx) :
    (Observer.setDffBitsArr.go idxs val k dffs).getD idx .x = dffs.getD idx .x := by
  unfold Observer.setDffBitsArr.go
  split
  · rename_i hk
    rw [setDffBitsArr_go_getD_ne _ _ _ (k + 1) idx (fun j hj => hne j ⟨by omega, hj.2⟩)]
    exact getD_set!_ne dffs idxs[k] idx _ (hne k ⟨Nat.le_refl _, hk⟩)
  · rfl
termination_by idxs.size - k

private theorem setDffBitsArr_go_getD_eq (dffs : Array Bit4) (idxs : Array Nat) (val k m : Nat)
    (hm : k ≤ m) (hmlt : m < idxs.size) (hbd : idxs[m] < dffs.size)
    (huniq : ∀ j (hj : m < j ∧ j < idxs.size), idxs[j] ≠ idxs[m]) :
    (Observer.setDffBitsArr.go idxs val k dffs).getD idxs[m] .x = Bit4.ofBool (val.testBit m) := by
  unfold Observer.setDffBitsArr.go
  have hk : k < idxs.size := by omega
  simp only [hk, ↓reduceDIte]
  by_cases hkm : k = m
  · subst hkm
    rw [setDffBitsArr_go_getD_ne _ _ _ (k + 1) idxs[k] (fun j hj => huniq j ⟨by omega, hj.2⟩)]
    exact getD_set!_eq dffs idxs[k] _ hbd
  · exact setDffBitsArr_go_getD_eq _ _ _ (k + 1) m (by omega) hmlt (by simp [hbd]) huniq
termination_by idxs.size - k

private theorem configuredState_shape (net : Netlist) : StateShape net (configuredState net) := by
  unfold configuredState
  exact ⟨by simp, by simp, fun i _ => by simp, by simp, fun i _ _ => by simp,
         by simp, fun i _ _ => ⟨by simp, by simp⟩,
         by simp, fun i _ => ⟨by simp, by simp⟩,
         by simp, fun i _ _ => ⟨by simp, by simp⟩⟩

private theorem probeCtrlState_shape (pc age ell i j k pos : Nat) :
    StateShape serviceNetlist (probeCtrlState pc age ell i j k pos) := by
  have hbase : StateShape serviceNetlist (configuredState serviceNetlist) := configuredState_shape serviceNetlist
  rcases hbase with ⟨hd, hr, hrs, hp, hps, hsb, hsbs, hx, hxs, hdsp, hdsps⟩
  refine ⟨?_, hr, hrs, hp, hps, hsb, hsbs, hx, hxs, hdsp, hdsps⟩
  unfold probeCtrlState
  simp only [setDffBitsArr_size, Array.size_set!, hd]

private theorem probeCtrlState_getD_outside (pc age ell i j k pos idx : Nat)
    (hout : idx < 1228 ∨ (1281 ≤ idx ∧ idx < 1287) ∨ 1288 ≤ idx) :
    (probeCtrlState pc age ell i j k pos).dffs.getD idx .x =
      (configuredState serviceNetlist).dffs.getD idx .x := by
  have hnot : ∀ (idxs : Array Nat),
      (∀ m : Fin idxs.size, (1228 ≤ idxs[m.val] ∧ idxs[m.val] ≤ 1280) ∨ idxs[m.val] = 1287) →
      ∀ (dffs : Array Bit4) (v : Nat), (Observer.setDffBitsArr dffs idxs v).getD idx .x = dffs.getD idx .x := by
    intro idxs h dffs v
    exact setDffBitsArr_go_getD_ne dffs idxs v 0 idx fun j hj => by
      have hm := h ⟨j, hj.2⟩; dsimp only at hm; omega
  unfold probeCtrlState
  dsimp only
  rw [hnot _ (by decide), hnot _ (by decide), hnot _ (by decide), hnot _ (by decide),
      hnot _ (by decide), hnot _ (by decide), hnot _ (by decide), hnot _ (by decide)]
  have hne1 : (1229 : Nat) ≠ idx := by omega
  have hne2 : (1228 : Nat) ≠ idx := by omega
  rw [getD_set!_ne _ 1229 idx _ hne1, getD_set!_ne _ 1228 idx _ hne2]

private theorem probeCtrlDffs_facts :
    (∀ t : Fin 8, 1230 ≤ (#[1237, 1236, 1235, 1234, 1233, 1232, 1231, 1230] : Array Nat)[t.val]'t.isLt ∧ (#[1237, 1236, 1235, 1234, 1233, 1232, 1231, 1230] : Array Nat)[t.val]'t.isLt ≤ 1237) ∧
    (∀ t : Fin 7, (1238 ≤ (#[1287, 1243, 1242, 1241, 1240, 1239, 1238] : Array Nat)[t.val]'t.isLt ∧ (#[1287, 1243, 1242, 1241, 1240, 1239, 1238] : Array Nat)[t.val]'t.isLt ≤ 1243) ∨ (#[1287, 1243, 1242, 1241, 1240, 1239, 1238] : Array Nat)[t.val]'t.isLt = 1287) ∧
    (∀ t : Fin 7, 1244 ≤ (#[1250, 1249, 1248, 1247, 1246, 1245, 1244] : Array Nat)[t.val]'t.isLt ∧ (#[1250, 1249, 1248, 1247, 1246, 1245, 1244] : Array Nat)[t.val]'t.isLt ≤ 1250) ∧
    (∀ t : Fin 7, 1251 ≤ (#[1257, 1256, 1255, 1254, 1253, 1252, 1251] : Array Nat)[t.val]'t.isLt ∧ (#[1257, 1256, 1255, 1254, 1253, 1252, 1251] : Array Nat)[t.val]'t.isLt ≤ 1257) ∧
    (∀ t : Fin 3, 1258 ≤ (#[1260, 1259, 1258] : Array Nat)[t.val]'t.isLt ∧ (#[1260, 1259, 1258] : Array Nat)[t.val]'t.isLt ≤ 1260) ∧
    (∀ t : Fin 9, 1261 ≤ (#[1269, 1268, 1267, 1266, 1265, 1264, 1263, 1262, 1261] : Array Nat)[t.val]'t.isLt ∧ (#[1269, 1268, 1267, 1266, 1265, 1264, 1263, 1262, 1261] : Array Nat)[t.val]'t.isLt ≤ 1269) ∧
    (∀ t : Fin 8, 1270 ≤ (#[1277, 1276, 1275, 1274, 1273, 1272, 1271, 1270] : Array Nat)[t.val]'t.isLt ∧ (#[1277, 1276, 1275, 1274, 1273, 1272, 1271, 1270] : Array Nat)[t.val]'t.isLt ≤ 1277) ∧
    (∀ t : Fin 3, 1278 ≤ (#[1280, 1279, 1278] : Array Nat)[t.val]'t.isLt ∧ (#[1280, 1279, 1278] : Array Nat)[t.val]'t.isLt ≤ 1280) ∧
    (∀ (a t : Fin 8), a.val < t.val → (#[1237, 1236, 1235, 1234, 1233, 1232, 1231, 1230] : Array Nat)[t.val]'t.isLt ≠ (#[1237, 1236, 1235, 1234, 1233, 1232, 1231, 1230] : Array Nat)[a.val]'a.isLt) ∧
    (∀ (a t : Fin 7), a.val < t.val → (#[1287, 1243, 1242, 1241, 1240, 1239, 1238] : Array Nat)[t.val]'t.isLt ≠ (#[1287, 1243, 1242, 1241, 1240, 1239, 1238] : Array Nat)[a.val]'a.isLt) ∧
    (∀ (a t : Fin 7), a.val < t.val → (#[1250, 1249, 1248, 1247, 1246, 1245, 1244] : Array Nat)[t.val]'t.isLt ≠ (#[1250, 1249, 1248, 1247, 1246, 1245, 1244] : Array Nat)[a.val]'a.isLt) ∧
    (∀ (a t : Fin 7), a.val < t.val → (#[1257, 1256, 1255, 1254, 1253, 1252, 1251] : Array Nat)[t.val]'t.isLt ≠ (#[1257, 1256, 1255, 1254, 1253, 1252, 1251] : Array Nat)[a.val]'a.isLt) ∧
    (∀ (a t : Fin 3), a.val < t.val → (#[1260, 1259, 1258] : Array Nat)[t.val]'t.isLt ≠ (#[1260, 1259, 1258] : Array Nat)[a.val]'a.isLt) ∧
    (∀ (a t : Fin 9), a.val < t.val → (#[1269, 1268, 1267, 1266, 1265, 1264, 1263, 1262, 1261] : Array Nat)[t.val]'t.isLt ≠ (#[1269, 1268, 1267, 1266, 1265, 1264, 1263, 1262, 1261] : Array Nat)[a.val]'a.isLt) ∧
    (∀ (a t : Fin 8), a.val < t.val → (#[1277, 1276, 1275, 1274, 1273, 1272, 1271, 1270] : Array Nat)[t.val]'t.isLt ≠ (#[1277, 1276, 1275, 1274, 1273, 1272, 1271, 1270] : Array Nat)[a.val]'a.isLt) ∧
    (∀ (a t : Fin 3), a.val < t.val → (#[1280, 1279, 1278] : Array Nat)[t.val]'t.isLt ≠ (#[1280, 1279, 1278] : Array Nat)[a.val]'a.isLt) := by
  native_decide

private theorem probeCtrlState_coreCtrl (pc age ell i j k pos : Nat) :
    CoreCtrlHwState (probeCtrlState pc age ell i j k pos)
      { busy := true, fault := false,
        pc := BitVec.ofNat 8 pc, age := BitVec.ofNat 7 age,
        pos := BitVec.ofNat 7 pos, lastQ := BitVec.ofNat 7 pos,
        ell := BitVec.ofNat 3 ell, ii := BitVec.ofNat 9 i,
        jj := BitVec.ofNat 8 j, kk := BitVec.ofNat 3 k } := by
  have hsz : (configuredState serviceNetlist).dffs.size = 1787 := by native_decide
  have hnot_range : ∀ (idxs : Array Nat) (lo hi idx : Nat),
      (∀ t : Fin idxs.size, (lo ≤ idxs[t.val] ∧ idxs[t.val] ≤ hi) ∨ idxs[t.val] = 1287) →
      ((idx < lo ∨ hi < idx) ∧ idx ≠ 1287) →
      ∀ (dffs : Array Bit4) (v : Nat), (Observer.setDffBitsArr dffs idxs v).getD idx .x = dffs.getD idx .x := by
    intro idxs lo hi idx hrg hout dffs v
    exact setDffBitsArr_go_getD_ne dffs idxs v 0 idx fun j hj => by
      have hm := hrg ⟨j, hj.2⟩; dsimp only at hm; omega
  have hnot_range_no87 : ∀ (idxs : Array Nat) (lo hi idx : Nat),
      (∀ t : Fin idxs.size, lo ≤ idxs[t.val] ∧ idxs[t.val] ≤ hi) →
      (idx < lo ∨ hi < idx) →
      ∀ (dffs : Array Bit4) (v : Nat), (Observer.setDffBitsArr dffs idxs v).getD idx .x = dffs.getD idx .x := by
    intro idxs lo hi idx hrg hout dffs v
    exact setDffBitsArr_go_getD_ne dffs idxs v 0 idx fun j hj => by
      have hm := hrg ⟨j, hj.2⟩; dsimp only at hm; omega
  have hhit : ∀ (idxs : Array Nat) (dffs : Array Bit4) (v m : Nat) (hmlt : m < idxs.size),
      idxs[m] < dffs.size → (∀ t : Fin idxs.size, m < t.val → idxs[t.val] ≠ idxs[m]) →
      (Observer.setDffBitsArr dffs idxs v).getD idxs[m] .x = Bit4.ofBool (v.testBit m) :=
    fun idxs dffs v m hmlt hbd huniq =>
      setDffBitsArr_go_getD_eq dffs idxs v 0 m (Nat.zero_le _) hmlt hbd (fun t ht => huniq ⟨t, ht.2⟩ ht.1)
  have htest : ∀ (w v m : Nat), m < w → (BitVec.ofNat w v).getLsbD m = v.testBit m := by
    intro w v m hm; rw [BitVec.getLsbD_ofNat]; simp [hm]
  rcases probeCtrlDffs_facts with ⟨hRgPc, hRgAge, hRgPos, hRgLastQ, hRgEll, hRgIi, hRgJj, hRgKk,
                    hUPc, hUAge, hUPos, hULastQ, hUEll, hUIi, hUJj, hUKk⟩
  unfold CoreCtrlHwState probeCtrlState dffBitsEq
  dsimp only
  generalize (configuredState serviceNetlist).dffs = base at hsz ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- busy (1228)
    dsimp only [ctrl_busy_dff]
    rw [hnot_range_no87 #[1280, 1279, 1278] 1278 1280 1228 hRgKk (by omega),
        hnot_range_no87 #[1277, 1276, 1275, 1274, 1273, 1272, 1271, 1270] 1270 1277 1228 hRgJj (by omega),
        hnot_range_no87 #[1269, 1268, 1267, 1266, 1265, 1264, 1263, 1262, 1261] 1261 1269 1228 hRgIi (by omega),
        hnot_range_no87 #[1260, 1259, 1258] 1258 1260 1228 hRgEll (by omega),
        hnot_range_no87 #[1257, 1256, 1255, 1254, 1253, 1252, 1251] 1251 1257 1228 hRgLastQ (by omega),
        hnot_range_no87 #[1250, 1249, 1248, 1247, 1246, 1245, 1244] 1244 1250 1228 hRgPos (by omega),
        hnot_range #[1287, 1243, 1242, 1241, 1240, 1239, 1238] 1238 1243 1228 hRgAge (by omega),
        hnot_range_no87 #[1237, 1236, 1235, 1234, 1233, 1232, 1231, 1230] 1230 1237 1228 hRgPc (by omega)]
    rw [getD_set!_ne _ 1229 1228 _ (by decide), getD_set!_eq _ 1228 _ (by omega)]; rfl
  · -- fault (1229)
    dsimp only [ctrl_fault_dff]
    rw [hnot_range_no87 #[1280, 1279, 1278] 1278 1280 1229 hRgKk (by omega),
        hnot_range_no87 #[1277, 1276, 1275, 1274, 1273, 1272, 1271, 1270] 1270 1277 1229 hRgJj (by omega),
        hnot_range_no87 #[1269, 1268, 1267, 1266, 1265, 1264, 1263, 1262, 1261] 1261 1269 1229 hRgIi (by omega),
        hnot_range_no87 #[1260, 1259, 1258] 1258 1260 1229 hRgEll (by omega),
        hnot_range_no87 #[1257, 1256, 1255, 1254, 1253, 1252, 1251] 1251 1257 1229 hRgLastQ (by omega),
        hnot_range_no87 #[1250, 1249, 1248, 1247, 1246, 1245, 1244] 1244 1250 1229 hRgPos (by omega),
        hnot_range #[1287, 1243, 1242, 1241, 1240, 1239, 1238] 1238 1243 1229 hRgAge (by omega),
        hnot_range_no87 #[1237, 1236, 1235, 1234, 1233, 1232, 1231, 1230] 1230 1237 1229 hRgPc (by omega)]
    rw [getD_set!_eq _ 1229 _ (by simp only [Array.size_set!, hsz]; omega)]; rfl
  · -- pc (1230..1237)
    intro m hm
    have hm' : m < (#[1237, 1236, 1235, 1234, 1233, 1232, 1231, 1230] : Array Nat).size := by simpa using hm
    have hget : ctrl_pc_dffs.getD m 0 = (#[1237, 1236, 1235, 1234, 1233, 1232, 1231, 1230] : Array Nat)[m]'hm' := by
      simp only [ctrl_pc_dffs, Array.getD, hm', ↓reduceDIte]; rfl
    have hrg := hRgPc ⟨m, hm⟩; dsimp only at hrg
    rw [hget, htest 8 pc m hm]
    rw [hnot_range_no87 #[1280, 1279, 1278] 1278 1280 _ hRgKk (by omega),
        hnot_range_no87 #[1277, 1276, 1275, 1274, 1273, 1272, 1271, 1270] 1270 1277 _ hRgJj (by omega),
        hnot_range_no87 #[1269, 1268, 1267, 1266, 1265, 1264, 1263, 1262, 1261] 1261 1269 _ hRgIi (by omega),
        hnot_range_no87 #[1260, 1259, 1258] 1258 1260 _ hRgEll (by omega),
        hnot_range_no87 #[1257, 1256, 1255, 1254, 1253, 1252, 1251] 1251 1257 _ hRgLastQ (by omega),
        hnot_range_no87 #[1250, 1249, 1248, 1247, 1246, 1245, 1244] 1244 1250 _ hRgPos (by omega),
        hnot_range #[1287, 1243, 1242, 1241, 1240, 1239, 1238] 1238 1243 _ hRgAge (by omega)]
    exact hhit #[1237, 1236, 1235, 1234, 1233, 1232, 1231, 1230] _ _ m hm' (by simp only [Array.size_set!, hsz]; omega) (hUPc ⟨m, hm⟩)
  · -- age (1238..1243, 1287)
    intro m hm
    have hm' : m < (#[1287, 1243, 1242, 1241, 1240, 1239, 1238] : Array Nat).size := by simpa using hm
    have hget : ctrl_age_dffs.getD m 0 = (#[1287, 1243, 1242, 1241, 1240, 1239, 1238] : Array Nat)[m]'hm' := by
      simp only [ctrl_age_dffs, Array.getD, hm', ↓reduceDIte]; rfl
    have hrg := hRgAge ⟨m, hm⟩; dsimp only at hrg
    rw [hget, htest 7 age m hm]
    rw [hnot_range_no87 #[1280, 1279, 1278] 1278 1280 _ hRgKk (by omega),
        hnot_range_no87 #[1277, 1276, 1275, 1274, 1273, 1272, 1271, 1270] 1270 1277 _ hRgJj (by omega),
        hnot_range_no87 #[1269, 1268, 1267, 1266, 1265, 1264, 1263, 1262, 1261] 1261 1269 _ hRgIi (by omega),
        hnot_range_no87 #[1260, 1259, 1258] 1258 1260 _ hRgEll (by omega),
        hnot_range_no87 #[1257, 1256, 1255, 1254, 1253, 1252, 1251] 1251 1257 _ hRgLastQ (by omega),
        hnot_range_no87 #[1250, 1249, 1248, 1247, 1246, 1245, 1244] 1244 1250 _ hRgPos (by omega)]
    exact hhit #[1287, 1243, 1242, 1241, 1240, 1239, 1238] _ _ m hm' (by simp only [setDffBitsArr_size, Array.size_set!, hsz]; omega) (hUAge ⟨m, hm⟩)
  · -- pos (1244..1250)
    intro m hm
    have hm' : m < (#[1250, 1249, 1248, 1247, 1246, 1245, 1244] : Array Nat).size := by simpa using hm
    have hget : CoreControlCones.ctrl_pos_dffs.getD m 0 = (#[1250, 1249, 1248, 1247, 1246, 1245, 1244] : Array Nat)[m]'hm' := by
      simp only [CoreControlCones.ctrl_pos_dffs, Array.getD, hm', ↓reduceDIte]; rfl
    have hrg := hRgPos ⟨m, hm⟩; dsimp only at hrg
    rw [hget, htest 7 pos m hm]
    rw [hnot_range_no87 #[1280, 1279, 1278] 1278 1280 _ hRgKk (by omega),
        hnot_range_no87 #[1277, 1276, 1275, 1274, 1273, 1272, 1271, 1270] 1270 1277 _ hRgJj (by omega),
        hnot_range_no87 #[1269, 1268, 1267, 1266, 1265, 1264, 1263, 1262, 1261] 1261 1269 _ hRgIi (by omega),
        hnot_range_no87 #[1260, 1259, 1258] 1258 1260 _ hRgEll (by omega),
        hnot_range_no87 #[1257, 1256, 1255, 1254, 1253, 1252, 1251] 1251 1257 _ hRgLastQ (by omega)]
    exact hhit #[1250, 1249, 1248, 1247, 1246, 1245, 1244] _ _ m hm' (by simp only [setDffBitsArr_size, Array.size_set!, hsz]; omega) (hUPos ⟨m, hm⟩)
  · -- lastQ (1251..1257)
    intro m hm
    have hm' : m < (#[1257, 1256, 1255, 1254, 1253, 1252, 1251] : Array Nat).size := by simpa using hm
    have hget : CoreControlCones.ctrl_lastq_dffs.getD m 0 = (#[1257, 1256, 1255, 1254, 1253, 1252, 1251] : Array Nat)[m]'hm' := by
      simp only [CoreControlCones.ctrl_lastq_dffs, Array.getD, hm', ↓reduceDIte]; rfl
    have hrg := hRgLastQ ⟨m, hm⟩; dsimp only at hrg
    rw [hget, htest 7 pos m hm]
    rw [hnot_range_no87 #[1280, 1279, 1278] 1278 1280 _ hRgKk (by omega),
        hnot_range_no87 #[1277, 1276, 1275, 1274, 1273, 1272, 1271, 1270] 1270 1277 _ hRgJj (by omega),
        hnot_range_no87 #[1269, 1268, 1267, 1266, 1265, 1264, 1263, 1262, 1261] 1261 1269 _ hRgIi (by omega),
        hnot_range_no87 #[1260, 1259, 1258] 1258 1260 _ hRgEll (by omega)]
    exact hhit #[1257, 1256, 1255, 1254, 1253, 1252, 1251] _ _ m hm' (by simp only [setDffBitsArr_size, Array.size_set!, hsz]; omega) (hULastQ ⟨m, hm⟩)
  · -- ell (1258..1260)
    intro m hm
    have hm' : m < (#[1260, 1259, 1258] : Array Nat).size := by simpa using hm
    have hget : CoreControlCones.ctrl_ell_dffs.getD m 0 = (#[1260, 1259, 1258] : Array Nat)[m]'hm' := by
      simp only [CoreControlCones.ctrl_ell_dffs, Array.getD, hm', ↓reduceDIte]; rfl
    have hrg := hRgEll ⟨m, hm⟩; dsimp only at hrg
    rw [hget, htest 3 ell m hm]
    rw [hnot_range_no87 #[1280, 1279, 1278] 1278 1280 _ hRgKk (by omega),
        hnot_range_no87 #[1277, 1276, 1275, 1274, 1273, 1272, 1271, 1270] 1270 1277 _ hRgJj (by omega),
        hnot_range_no87 #[1269, 1268, 1267, 1266, 1265, 1264, 1263, 1262, 1261] 1261 1269 _ hRgIi (by omega)]
    exact hhit #[1260, 1259, 1258] _ _ m hm' (by simp only [setDffBitsArr_size, Array.size_set!, hsz]; omega) (hUEll ⟨m, hm⟩)
  · -- ii (1261..1269)
    intro m hm
    have hm' : m < (#[1269, 1268, 1267, 1266, 1265, 1264, 1263, 1262, 1261] : Array Nat).size := by simpa using hm
    have hget : CoreControlCones.ctrl_ii_dffs.getD m 0 = (#[1269, 1268, 1267, 1266, 1265, 1264, 1263, 1262, 1261] : Array Nat)[m]'hm' := by
      simp only [CoreControlCones.ctrl_ii_dffs, Array.getD, hm', ↓reduceDIte]; rfl
    have hrg := hRgIi ⟨m, hm⟩; dsimp only at hrg
    rw [hget, htest 9 i m hm]
    rw [hnot_range_no87 #[1280, 1279, 1278] 1278 1280 _ hRgKk (by omega),
        hnot_range_no87 #[1277, 1276, 1275, 1274, 1273, 1272, 1271, 1270] 1270 1277 _ hRgJj (by omega)]
    exact hhit #[1269, 1268, 1267, 1266, 1265, 1264, 1263, 1262, 1261] _ _ m hm' (by simp only [setDffBitsArr_size, Array.size_set!, hsz]; omega) (hUIi ⟨m, hm⟩)
  · -- jj (1270..1277)
    intro m hm
    have hm' : m < (#[1277, 1276, 1275, 1274, 1273, 1272, 1271, 1270] : Array Nat).size := by simpa using hm
    have hget : CoreControlCones.ctrl_jj_dffs.getD m 0 = (#[1277, 1276, 1275, 1274, 1273, 1272, 1271, 1270] : Array Nat)[m]'hm' := by
      simp only [CoreControlCones.ctrl_jj_dffs, Array.getD, hm', ↓reduceDIte]; rfl
    have hrg := hRgJj ⟨m, hm⟩; dsimp only at hrg
    rw [hget, htest 8 j m hm]
    rw [hnot_range_no87 #[1280, 1279, 1278] 1278 1280 _ hRgKk (by omega)]
    exact hhit #[1277, 1276, 1275, 1274, 1273, 1272, 1271, 1270] _ _ m hm' (by simp only [setDffBitsArr_size, Array.size_set!, hsz]; omega) (hUJj ⟨m, hm⟩)
  · -- kk (1278..1280)
    intro m hm
    have hm' : m < (#[1280, 1279, 1278] : Array Nat).size := by simpa using hm
    have hget : CoreControlCones.ctrl_kk_dffs.getD m 0 = (#[1280, 1279, 1278] : Array Nat)[m]'hm' := by
      simp only [CoreControlCones.ctrl_kk_dffs, Array.getD, hm', ↓reduceDIte]; rfl
    have hrg := hRgKk ⟨m, hm⟩; dsimp only at hrg
    rw [hget, htest 3 k m hm]
    exact hhit #[1280, 1279, 1278] _ _ m hm' (by simp only [setDffBitsArr_size, Array.size_set!, hsz]; omega) (hUKk ⟨m, hm⟩)

private def probeSvcReset : SvcTxRegs :=
  { rxIndex := 0#3, txIndex := 0#3, sending := false, length := 0#8, cached := 0#7,
    opcode := 0#8, lowByte := 0#8, highByte := 0#8, checksum := 0#8,
    rkind := 0#5, rlow := 0#8, rhigh := false, rcrc := 0#8,
    txBusy := false, txBit := 0#4, txCnt := 0#8, txShift := 0x1ff#9 }

private theorem probeCtrlState_permit_one (pc age ell i j k pos : Nat) :
    (evalCombAll serviceNetlist (probeCtrlState pc age ell i j k pos)
      (seedAll serviceNetlist (probeCtrlState pc age ell i j k pos) (svcInputs true true))).getD 7 .x = .one := by
  have hsh := probeCtrlState_shape pc age ell i j k pos
  have hctrl := probeCtrlState_coreCtrl pc age ell i j k pos
  have hbase_out : ∀ idx, (idx < 1228 ∨ (1281 ≤ idx ∧ idx < 1287) ∨ 1288 ≤ idx) →
      (probeCtrlState pc age ell i j k pos).dffs.getD idx .x = (configuredState serviceNetlist).dffs.getD idx .x :=
    fun idx h => probeCtrlState_getD_outside pc age ell i j k pos idx h
  have hSvc : SvcTxHwState (probeCtrlState pc age ell i j k pos) probeSvcReset := by
    have hcfg : SvcTxHwState (configuredState serviceNetlist) probeSvcReset := by
      unfold SvcTxHwState probeSvcReset dffBitsEq
      native_decide
    have hlift : ∀ (arr : Array Nat) (n : Nat) (v : BitVec n),
        (∀ m : Fin n, arr.getD m.val 0 < 1228 ∨ (1281 ≤ arr.getD m.val 0 ∧ arr.getD m.val 0 < 1287) ∨ 1288 ≤ arr.getD m.val 0) →
        dffBitsEq (configuredState serviceNetlist) arr v →
        dffBitsEq (probeCtrlState pc age ell i j k pos) arr v := by
      intro arr n v hall h m hm
      rw [hbase_out (arr.getD m 0) (hall ⟨m, hm⟩)]; exact h m hm
    rcases hcfg with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
    refine ⟨hlift svc_rxidx_dffs 3 _ (by decide) h1, hlift svc_txidx_dffs 3 _ (by decide) h2,
            by rw [hbase_out _ (by decide)]; exact h3,
            hlift svc_length_dffs 8 _ (by decide) h4, hlift svc_cached_dffs 7 _ (by decide) h5,
            hlift svc_opcode_dffs 8 _ (by decide) h6, hlift svc_low_dffs 8 _ (by decide) h7,
            hlift svc_high_dffs 8 _ (by decide) h8, hlift svc_cksum_dffs 8 _ (by decide) h9,
            hlift svc_rkind_dffs 5 _ (by decide) h10, hlift svc_rlow_dffs 8 _ (by decide) h11,
            by rw [hbase_out _ (by decide)]; exact h12,
            hlift svc_rcrc_dffs 8 _ (by decide) h13,
            by rw [hbase_out _ (by decide)]; exact h14,
            hlift tx_bit_dffs 4 _ (by decide) h15, hlift tx_cnt_dffs 8 _ (by decide) h16,
            hlift tx_shift_dffs 9 _ (by decide) h17⟩
  have hRxV : (probeCtrlState pc age ell i j k pos).dffs.getD rx_valid_dff .x = Bit4.ofBool false := by
    rw [hbase_out rx_valid_dff (by decide)]; native_decide
  have hRxB : dffBitsEq (probeCtrlState pc age ell i j k pos) rx_byte_dffs 0#8 := by
    intro m hm
    have hall : ∀ a : Fin 8, (rx_byte_dffs.getD a.val 0 < 1228 ∨ (1281 ≤ rx_byte_dffs.getD a.val 0 ∧ rx_byte_dffs.getD a.val 0 < 1287) ∨ 1288 ≤ rx_byte_dffs.getD a.val 0) ∧
        (configuredState serviceNetlist).dffs.getD (rx_byte_dffs.getD a.val 0) .x = Bit4.ofBool ((0#8).getLsbD a.val) := by
      native_decide
    rw [hbase_out _ (hall ⟨m, hm⟩).1]; exact (hall ⟨m, hm⟩).2
  have hBusy : (evalCombAll serviceNetlist (probeCtrlState pc age ell i j k pos)
      (seedAll serviceNetlist (probeCtrlState pc age ell i j k pos) (svcInputs true true))).getD 93 .x = Bit4.ofBool true :=
    (dffSpec_q_wire CoreControlCones.coreCtrlDffs CoreControlCones.coreCtrlDffs_valid 0 (by decide) _ hsh true true).trans hctrl.1
  have hPerm := (service_permit_start_equiv _ hsh true probeSvcReset hSvc false 0#8 hRxV hRxB true hBusy).2.1
  exact hPerm

private theorem hwFittedDestinationMask_go_eq (W : Array Bit4) (dstIdx : Nat) (hdst : dstIdx < 27)
    (hLane : ∀ (k : Nat) (hk : k < 27),
      evalProbeBit W (observerLanes[k]'(by rw [observerLanes_size]; omega)).we =
        Bit4.ofBool (k == dstIdx))
    (idx acc : Nat) :
    Observer.hwFittedDestinationMask.go W idx acc =
      acc ||| (if idx ≤ dstIdx then (1 <<< dstIdx) else 0) := by
  have h11 : (Bit4.one == Bit4.one) = true := rfl
  have h01 : (Bit4.zero == Bit4.one) = false := rfl
  unfold Observer.hwFittedDestinationMask.go
  by_cases hlt : idx < 27
  · simp only [hlt, ↓reduceIte]
    have hlt47 : idx < observerLanes.size := by rw [observerLanes_size]; omega
    rw [Array.getElem?_eq_getElem hlt47]
    dsimp only
    rw [hLane idx hlt]
    rw [hwFittedDestinationMask_go_eq W dstIdx hdst hLane (idx + 1)]
    by_cases heq : idx = dstIdx
    · subst heq
      simp only [beq_self_eq_true, Bit4.ofBool, h11, ↓reduceIte, Nat.le_refl,
                 show ¬ (idx + 1 ≤ idx) by omega, Nat.or_zero]
    · have hne : (idx == dstIdx) = false := beq_false_of_ne heq
      simp only [hne, Bit4.ofBool, h01, Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
      by_cases hle : idx ≤ dstIdx
      · have hle1 : idx + 1 ≤ dstIdx := by omega
        simp only [hle, hle1, ↓reduceIte]
      · have hle1 : ¬ (idx + 1 ≤ dstIdx) := by omega
        simp only [hle, hle1, ↓reduceIte]
  · simp only [hlt, ↓reduceIte, show ¬ (idx ≤ dstIdx) by omega, Nat.or_zero]
termination_by 27 - idx

private theorem selectedDestLanes_go_pow2 (dstIdx : Nat) (hdst : dstIdx < 27) (idx : Nat) :
    Observer.selectedDestLanes.go (2 ^ dstIdx) idx = if idx ≤ dstIdx then [dstIdx] else [] := by
  unfold Observer.selectedDestLanes.go
  by_cases hlt : idx < 27
  · simp only [hlt, ↓reduceIte, Nat.testBit_two_pow]
    by_cases heq : idx = dstIdx
    · subst heq
      simp only [decide_true, ↓reduceIte, Nat.le_refl]
      rw [selectedDestLanes_go_pow2 idx hdst (idx + 1)]
      simp [show ¬ (idx + 1 ≤ idx) by omega]
    · have hne : decide (dstIdx = idx) = false := decide_eq_false (Ne.symm heq)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [selectedDestLanes_go_pow2 dstIdx hdst (idx + 1)]
      by_cases hle : idx ≤ dstIdx
      · simp [hle, show idx + 1 ≤ dstIdx by omega]
      · simp [hle, show ¬ (idx + 1 ≤ dstIdx) by omega]
  · simp only [hlt, ↓reduceIte, show ¬ (idx ≤ dstIdx) by omega]
termination_by 27 - idx

theorem hwFittedDestinationMask_eq (c : CoreCtrlRegs)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hkkLt : c.kk.zeroExtend 10 < pcNk c.pc) :
    let finalAge := if (pcInstr c.pc.toNat).op == .div || (pcInstr c.pc.toNat).op == .isqrt then 127 else 7
    hwFittedDestinationMask c.pc.toNat finalAge c.ell.toNat c.ii.toNat c.jj.toNat c.kk.toNat c.pos.toNat =
      1 <<< coreDstLaneIdx c.pc (c.ell.getLsbD 2) := by
  intro finalAge
  let cP : CoreCtrlRegs :=
    { busy := true, fault := false,
      pc := BitVec.ofNat 8 c.pc.toNat, age := BitVec.ofNat 7 finalAge,
      pos := BitVec.ofNat 7 c.pos.toNat, lastQ := BitVec.ofNat 7 c.pos.toNat,
      ell := BitVec.ofNat 3 c.ell.toNat, ii := BitVec.ofNat 9 c.ii.toNat,
      jj := BitVec.ofNat 8 c.jj.toNat, kk := BitVec.ofNat 3 c.kk.toNat }
  have hpcEq  : cP.pc  = c.pc  := BitVec.eq_of_toNat_eq (by simp [cP])
  have hellEq : cP.ell = c.ell := BitVec.eq_of_toNat_eq (by simp [cP])
  have hiiEq  : cP.ii  = c.ii  := BitVec.eq_of_toNat_eq (by simp [cP])
  have hjjEq  : cP.jj  = c.jj  := BitVec.eq_of_toNat_eq (by simp [cP])
  have hkkEq  : cP.kk  = c.kk  := BitVec.eq_of_toNat_eq (by simp [cP])
  have hposEq : cP.pos = c.pos := BitVec.eq_of_toNat_eq (by simp [cP])
  have hfinal : pcIsFinalAge cP.pc cP.age = true := by
    have hall : ∀ k : Fin 104,
        let p := BitVec.ofNat 8 k.val
        let fa := if (pcInstr k.val).op == .div || (pcInstr k.val).op == .isqrt then 127 else 7
        pcIsFinalAge p (BitVec.ofNat 7 fa) = true := by native_decide
    simpa [cP, finalAge] using hall ⟨c.pc.toNat, hpcLt⟩
  have hsh := probeCtrlState_shape c.pc.toNat finalAge c.ell.toNat c.ii.toNat c.jj.toNat c.kk.toNat c.pos.toNat
  have hctrl := probeCtrlState_coreCtrl c.pc.toNat finalAge c.ell.toNat c.ii.toNat c.jj.toNat c.kk.toNat c.pos.toNat
  have hperm := probeCtrlState_permit_one c.pc.toNat finalAge c.ell.toNat c.ii.toNat c.jj.toNat c.kk.toNat c.pos.toNat
  have hEn := core_lane_en_equiv serviceRoms _ hsh true true cP hctrl hperm
    (by rwa [hpcEq]) (by rwa [hellEq]) (by rwa [hpcEq, hiiEq])
    (by rwa [hpcEq, hjjEq, hposEq]) (by rwa [hpcEq, hkkEq])
  dsimp only at hEn
  rcases hEn with ⟨_, _, _, _,
    _, _, _, _, _, _, _, _, _,
    eTokW, eSsW, eDenW, eAW, eBW, eCW, eEW, eBestW, eWinW,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    eXW, eNW, eQW, eKW, eVW, eOutW, eScW, ePrW, eMaxW, eSumW, eAttW, eGateW, eUpW, eLogW,
    _, _, _, _, eKc0W, eKc1W, _, _, eVc0W, eVc1W, _, _, _, _⟩
  have hStore : (cP.busy && true && !cP.fault && pcIsFinalAge cP.pc cP.age) = true := by
    rw [hfinal]; rfl
  have hLane : ∀ (k : Nat) (hk : k < 27),
      evalProbeBit (evalCombAll serviceNetlist
        (probeCtrlState c.pc.toNat finalAge c.ell.toNat c.ii.toNat c.jj.toNat c.kk.toNat c.pos.toNat)
        (seedAll serviceNetlist
          (probeCtrlState c.pc.toNat finalAge c.ell.toNat c.ii.toNat c.jj.toNat c.kk.toNat c.pos.toNat)
          (svcInputs true true)))
        (observerLanes[k]'(by rw [observerLanes_size]; omega)).we =
        Bit4.ofBool (k == coreDstLaneIdx c.pc (c.ell.getLsbD 2)) := by
    have hmatch : ∀ (p : Fin 104) (e : Fin 5) (k : Fin 27),
        let pc := BitVec.ofNat 8 p.val
        let ellHi := (BitVec.ofNat 3 e.val).getLsbD 2
        (match k.val with
         | 0 => pc == 0#8
         | 1 => pc == 2#8 || pc == 3#8 || pc == 59#8 || pc == 60#8 || pc == 90#8 || pc == 91#8
         | 2 => pc == 4#8 || pc == 5#8 || pc == 61#8 || pc == 62#8 || pc == 92#8 || pc == 93#8
         | 3 => pc == 6#8 || pc == 7#8 || pc == 8#8 || pc == 12#8 || pc == 16#8 || pc == 20#8 ||
           pc == 22#8 || pc == 24#8 || pc == 30#8 || pc == 32#8 || pc == 44#8 || pc == 47#8 || pc == 55#8 || pc == 57#8 ||
           pc == 63#8 || pc == 64#8 || pc == 65#8 || pc == 69#8 || pc == 73#8 || pc == 75#8 || pc == 77#8 || pc == 80#8 ||
           pc == 81#8 || pc == 86#8 || pc == 88#8 || pc == 94#8 || pc == 95#8 || pc == 96#8
         | 4 => pc == 23#8 || pc == 26#8 || pc == 31#8 || pc == 34#8 || pc == 78#8 || pc == 79#8 || pc == 82#8
         | 5 => pc == 25#8 || pc == 27#8 || pc == 33#8 || pc == 35#8
         | 6 => pc == 76#8
         | 7 => pc == 100#8 || pc == 103#8
         | 8 => pc == 101#8 || pc == 102#8
         | 9 => pc == 1#8 || pc == 58#8 || pc == 89#8
         | 10 => pc == 9#8 || pc == 66#8 || pc == 97#8
         | 11 => pc == 10#8 || pc == 11#8 || pc == 13#8 || pc == 28#8 || pc == 29#8
         | 12 => pc == 14#8 || pc == 15#8 || pc == 17#8 || pc == 36#8 || pc == 37#8
         | 13 => pc == 18#8 || pc == 19#8 || pc == 21#8
         | 14 => pc == 53#8 || pc == 54#8 || pc == 56#8 || pc == 84#8 || pc == 85#8 || pc == 87#8
         | 15 => pc == 42#8 || pc == 43#8 || pc == 45#8
         | 16 => pc == 48#8
         | 17 => pc == 40#8 || pc == 46#8
         | 18 => pc == 41#8 || pc == 49#8
         | 19 => pc == 50#8 || pc == 51#8 || pc == 52#8
         | 20 => pc == 67#8 || pc == 68#8 || pc == 70#8 || pc == 83#8
         | 21 => pc == 71#8 || pc == 72#8 || pc == 74#8
         | 22 => pc == 98#8 || pc == 99#8
         | 23 => (pc == 38#8) && !ellHi
         | 24 => (pc == 38#8) && ellHi
         | 25 => (pc == 39#8) && !ellHi
         | _  => (pc == 39#8) && ellHi) = (k.val == coreDstLaneIdx pc ellHi) := by native_decide
    intro k hk
    have hm := hmatch ⟨c.pc.toNat, hpcLt⟩ ⟨c.ell.toNat, hellLt⟩ ⟨k, hk⟩
    have hb1 : BitVec.ofNat 8 c.pc.toNat = c.pc := hpcEq
    have hb2 : BitVec.ofNat 3 c.ell.toNat = c.ell := hellEq
    simp only [hb1, hb2] at hm
    rw [← hm, core_write_lane_we_eq ⟨k, hk⟩, evalProbeBit_wire]
    match k with
    | 0  => rw [hStore, Bool.true_and, hpcEq] at eTokW; exact eTokW
    | 1  => rw [hStore, Bool.true_and, hpcEq] at eSsW; exact eSsW
    | 2  => rw [hStore, Bool.true_and, hpcEq] at eDenW; exact eDenW
    | 3  => rw [hStore, Bool.true_and, hpcEq] at eAW; exact eAW
    | 4  => rw [hStore, Bool.true_and, hpcEq] at eBW; exact eBW
    | 5  => rw [hStore, Bool.true_and, hpcEq] at eCW; exact eCW
    | 6  => rw [hStore, Bool.true_and, hpcEq] at eEW; exact eEW
    | 7  => rw [hStore, Bool.true_and, hpcEq] at eBestW; exact eBestW
    | 8  => rw [hStore, Bool.true_and, hpcEq] at eWinW; exact eWinW
    | 9  => rw [hStore, Bool.true_and, hpcEq] at eXW; exact eXW
    | 10 => rw [hStore, Bool.true_and, hpcEq] at eNW; exact eNW
    | 11 => rw [hStore, Bool.true_and, hpcEq] at eQW; exact eQW
    | 12 => rw [hStore, Bool.true_and, hpcEq] at eKW; exact eKW
    | 13 => rw [hStore, Bool.true_and, hpcEq] at eVW; exact eVW
    | 14 => rw [hStore, Bool.true_and, hpcEq] at eOutW; exact eOutW
    | 15 => rw [hStore, Bool.true_and, hpcEq] at eScW; exact eScW
    | 16 => rw [hStore, Bool.true_and, hpcEq] at ePrW; exact ePrW
    | 17 => rw [hStore, Bool.true_and, hpcEq] at eMaxW; exact eMaxW
    | 18 => rw [hStore, Bool.true_and, hpcEq] at eSumW; exact eSumW
    | 19 => rw [hStore, Bool.true_and, hpcEq] at eAttW; exact eAttW
    | 20 => rw [hStore, Bool.true_and, hpcEq] at eGateW; exact eGateW
    | 21 => rw [hStore, Bool.true_and, hpcEq] at eUpW; exact eUpW
    | 22 => rw [hStore, Bool.true_and, hpcEq] at eLogW; exact eLogW
    | 23 => rw [hStore, Bool.true_and, hpcEq, hellEq] at eKc0W; exact eKc0W
    | 24 => rw [hStore, Bool.true_and, hpcEq, hellEq] at eKc1W; exact eKc1W
    | 25 => rw [hStore, Bool.true_and, hpcEq, hellEq] at eVc0W; exact eVc0W
    | 26 => rw [hStore, Bool.true_and, hpcEq, hellEq] at eVc1W; exact eVc1W
    | _ + 27 => omega
  have hSeedEq : Observer.seedStateWires = ConeEngine.seedAll := rfl
  have hInpEq : Observer.probeInputs = svcInputs true true := rfl
  unfold hwFittedDestinationMask
  dsimp only
  rw [hSeedEq, hInpEq]
  rw [hwFittedDestinationMask_go_eq _ (coreDstLaneIdx c.pc (c.ell.getLsbD 2)) (coreDstLaneIdx_lt27 _ _) hLane 0 0]
  simp only [Nat.zero_le, ↓reduceIte, Nat.zero_or]

private theorem hwRecoverDestOfMask_pow2 (dstIdx : Nat) (hdst : dstIdx < 27) (preW : Array Bit4) :
    hwRecoverDestOfMask (1 <<< dstIdx) preW =
      laneAddress (observerLanes[dstIdx]'(by rw [observerLanes_size]; omega)) true preW := by
  have hsel : selectedDestLanes (1 <<< dstIdx) = [dstIdx] := by
    unfold selectedDestLanes
    rw [Nat.shiftLeft_eq, Nat.one_mul, selectedDestLanes_go_pow2 dstIdx hdst 0]
    simp only [Nat.zero_le, ↓reduceIte]
  unfold hwRecoverDestOfMask
  rw [hsel]
  dsimp only
  have hlt : dstIdx < observerLanes.size := by rw [observerLanes_size]; omega
  rw [Array.getElem?_eq_getElem hlt]

theorem hwRecoverPhysicalDestination_eq (st : CircuitState) (hsh : StateShape serviceNetlist st) (rx : Bool)
    (c : CoreCtrlRegs) (hctrl : CoreCtrlHwState st c)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hkkLt : c.kk.zeroExtend 10 < pcNk c.pc) :
    hwRecoverPhysicalDestination c.pc.toNat c.ell.toNat c.ii.toNat c.jj.toNat c.kk.toNat c.pos.toNat
      (pcInstr c.pc.toNat).op
      (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))) =
      some (corePcDst c) := by
  have hmask := hwFittedDestinationMask_eq c hpcLt hellLt hiiLt hjjLt hkkLt
  unfold hwRecoverPhysicalDestination
  dsimp only
  rw [hmask]
  exact (hwRecoverDestOfMask_pow2 (coreDstLaneIdx c.pc (c.ell.getLsbD 2)) (coreDstLaneIdx_lt27 _ _) _).trans
    (core_dst_laneAddress_eq st hsh rx c hctrl hpcLt hellLt hiiLt hjjLt hkkLt)

/-- Helper: every core write lane `0..26` has `wd = (resultWires.extract 0 w).map .wire` and `signed = true`,
    where `w = bankBitWidth (corePcDstBank pc)`! -/
private theorem core_write_lane_wd_spec :
    ∀ (k : Fin 104) (e : Fin 5),
      let pc := BitVec.ofNat 8 k.val
      let ell := BitVec.ofNat 3 e.val
      let laneIdx := coreDstLaneIdx pc (ell.getLsbD 2)
      let lane := observerLanes[laneIdx]'(by have := coreDstLaneIdx_lt27 pc (ell.getLsbD 2); simp [observerLanes]; omega)
      let bw := bankBitWidth (corePcDstBank pc)
      0 < bw ∧ bw ≤ 64 ∧ lane.signed = true ∧ lane.wd = (resultWires.extract 0 bw).map .wire := by
  native_decide

/-- Helper: `lane_46.wa` (`:tape`) is the exact Q wires of `svc_length_dffs`! -/
theorem tape_wa_wireBitsEq (st : CircuitState) (hsh : StateShape serviceNetlist st) (rx : Bool)
    (length : BitVec 8) (hlen : dffBitsEq st svc_length_dffs length) :
    wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      #[180, 179, 185, 188, 191, 194, 197, 98] length := by
  intro k hk
  match k with
  | 0 => exact (dffSpec_q_wire svcTxDffs svcTxDffs_valid 11 (by decide) st hsh true rx).trans (hlen 0 (by omega))
  | 1 => exact (dffSpec_q_wire svcTxDffs svcTxDffs_valid 10 (by decide) st hsh true rx).trans (hlen 1 (by omega))
  | 2 => exact (dffSpec_q_wire svcTxDffs svcTxDffs_valid 9  (by decide) st hsh true rx).trans (hlen 2 (by omega))
  | 3 => exact (dffSpec_q_wire svcTxDffs svcTxDffs_valid 8  (by decide) st hsh true rx).trans (hlen 3 (by omega))
  | 4 => exact (dffSpec_q_wire svcTxDffs svcTxDffs_valid 7  (by decide) st hsh true rx).trans (hlen 4 (by omega))
  | 5 => exact (dffSpec_q_wire svcTxDffs svcTxDffs_valid 6  (by decide) st hsh true rx).trans (hlen 5 (by omega))
  | 6 => exact (dffSpec_q_wire svcTxDffs svcTxDffs_valid 5  (by decide) st hsh true rx).trans (hlen 6 (by omega))
  | 7 => exact (dffSpec_q_wire svcTxDffs svcTxDffs_valid 4  (by decide) st hsh true rx).trans (hlen 7 (by omega))
  | _ + 8 => omega

private theorem activePhysicalRows_write_eq_aux (W postW : Array Bit4)
    (store tapeWe : Bool) (length : BitVec 8) (tapeWData : BitVec 9)
    (c : CoreCtrlRegs) (resVal : Int)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hLaneEq : ∀ (k : Nat) (hk : k < 27),
      evalProbeBit W (observerLanes[k]'(by rw [observerLanes_size]; omega)).we =
        Bit4.ofBool (store && (k == coreDstLaneIdx c.pc (c.ell.getLsbD 2))))
    (haddr : laneAddress (observerLanes[coreDstLaneIdx c.pc (c.ell.getLsbD 2)]'(by
        have := coreDstLaneIdx_lt27 c.pc (c.ell.getLsbD 2); rw [observerLanes_size]; omega)) true W =
      some (corePcDst c))
    (htapeWe : W.getD 35 .x = Bit4.ofBool tapeWe)
    (htapeWa : wireBitsEq W #[180, 179, 185, 188, 191, 194, 197, 98] length)
    (htapeWd : wireBitsEq W #[32, 29, 26, 23, 20, 17, 14, 11, 8] tapeWData)
    (hres : store = true →
      wireBitsEq W resultWires (BitVec.ofInt 64 resVal) ∧ fitsSigned (bankBitWidth (corePcDstBank c.pc)) resVal) :
    let dstIdx := coreDstLaneIdx c.pc (c.ell.getLsbD 2)
    let coreRow : ActiveRow :=
      { bank := addrExprBankName (pcInstr c.pc.toNat).dst
        laneIdx := dstIdx
        addr := some (corePcDst c)
        val := some resVal }
    let tapeRow : ActiveRow :=
      { bank := ":tape"
        laneIdx := 46
        addr := some (.idx1 .tape length.toNat)
        val := some (Int.ofNat tapeWData.toNat) }
    (activePhysicalRows true W postW).filter (fun r => r.bank != ":tape") =
      (if store then [coreRow] else []) ∧
    (activePhysicalRows true W postW).filter (fun r => r.bank == ":tape") =
      (if tapeWe then [tapeRow] else []) := by
  intro dstIdx coreRow tapeRow
  have hConstWe : ∀ (k : Nat) (hk : 27 ≤ k ∧ k < 46),
      (observerLanes[k]'(by rw [observerLanes_size]; omega)).we = .const false := by
    have hall : ∀ k : Fin 19, (observerLanes[27 + k.val]'(by rw [observerLanes_size]; omega)).we = .const false := by native_decide
    intro k ⟨h1, h2⟩
    simpa [show 27 + (k - 27) = k by omega] using hall ⟨k - 27, by omega⟩
  have hrows : activePhysicalRows true W postW =
      (if store then [coreRow] else []) ++ (if tapeWe then [tapeRow] else []) := by
    let o1 : Option ActiveRow := if store then some coreRow else none
    let o2 : Option ActiveRow := if tapeWe then some tapeRow else none
    have hact := activePhysicalRows_of_spec true W postW
      (fun k => if k == dstIdx then o1 else if k == 46 then o2 else none) fun k hk => by
      dsimp only
      by_cases hkd : k = dstIdx
      · subst hkd
        simp only [beq_self_eq_true, ↓reduceIte, o1]
        have hlt27 : dstIdx < 27 := coreDstLaneIdx_lt27 c.pc (c.ell.getLsbD 2)
        have hwe := hLaneEq dstIdx hlt27
        dsimp only [dstIdx] at hwe
        simp only [beq_self_eq_true, Bool.and_true] at hwe
        cases hst : store
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hwe, hst]; rfl
        · simp only [↓reduceIte]
          refine ⟨by rw [hwe, hst]; rfl, ?_⟩
          have hbank := (coreDstLaneIdx_spec c.pc hpcLt c.ell hellLt).2
          have hwdSp := core_write_lane_wd_spec ⟨c.pc.toNat, hpcLt⟩ ⟨c.ell.toNat, hellLt⟩
          have hb1 : BitVec.ofNat 8 c.pc.toNat = c.pc := BitVec.eq_of_toNat_eq (by simp)
          have hb2 : BitVec.ofNat 3 c.ell.toNat = c.ell := BitVec.eq_of_toNat_eq (by simp)
          simp only [hb1, hb2] at hwdSp
          rcases hwdSp with ⟨hbwPos, hbwLe, hsgn, hwdEq⟩
          rcases hres hst with ⟨hresW, hfits⟩
          have hword : laneWord (observerLanes[dstIdx]'(by rw [observerLanes_size]; omega)) true W = some resVal := by
            dsimp only [laneWord]
            simp only [↓reduceIte]
            have hslice : wireBitsEq W (resultWires.extract 0 (bankBitWidth (corePcDstBank c.pc)))
                ((BitVec.ofInt 64 resVal).truncate (bankBitWidth (corePcDstBank c.pc))) := by
              intro b hb
              have h1 := hresW b (by omega)
              have hsz64 : resultWires.size = 64 := rfl
              have hszE : (resultWires.extract 0 (bankBitWidth (corePcDstBank c.pc))).size = bankBitWidth (corePcDstBank c.pc) := by
                rw [Array.size_extract, hsz64]; omega
              have hget : (resultWires.extract 0 (bankBitWidth (corePcDstBank c.pc))).getD b 0 = resultWires.getD b 0 := by
                have hb1' : b < (resultWires.extract 0 (bankBitWidth (corePcDstBank c.pc))).size := by omega
                have hb2' : b < resultWires.size := by omega
                rw [show (resultWires.extract 0 (bankBitWidth (corePcDstBank c.pc))).getD b 0 =
                      (resultWires.extract 0 (bankBitWidth (corePcDstBank c.pc)))[b]'hb1' by
                    simp only [Array.getD, hb1', ↓reduceDIte]; rfl,
                  Array.getElem_extract,
                  show resultWires.getD b 0 = resultWires[b]'hb2' by
                    simp only [Array.getD, hb2', ↓reduceDIte]; rfl]
                simp only [Nat.zero_add]
              rw [hget, h1, BitVec.truncate, BitVec.getLsbD_setWidth]
              simp only [hb, decide_true, Bool.true_and]
            have hev := evalProbeWord_of_wireBitsEq W (resultWires.extract 0 (bankBitWidth (corePcDstBank c.pc)))
              (observerLanes[dstIdx]'(by rw [observerLanes_size]; omega)).wd
              ((BitVec.ofInt 64 resVal).truncate (bankBitWidth (corePcDstBank c.pc)))
              (by rw [Array.size_extract, show resultWires.size = 64 from rfl]; omega) hwdEq hslice
            rw [hev]
            have htr : ((BitVec.ofInt 64 resVal).truncate (bankBitWidth (corePcDstBank c.pc))).toNat =
                (BitVec.ofInt (bankBitWidth (corePcDstBank c.pc)) resVal).toNat := by
              rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
              have hdiv : ((2 ^ (bankBitWidth (corePcDstBank c.pc)) : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) := by
                exact_mod_cast Nat.pow_dvd_pow 2 hbwLe
              have h1 : 0 ≤ resVal % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg resVal (by decide)
              have h2 : 0 ≤ resVal % ((2 ^ (bankBitWidth (corePcDstBank c.pc)) : Nat) : Int) :=
                Int.emod_nonneg resVal (by exact_mod_cast Nat.ne_of_gt (Nat.two_pow_pos _))
              have h3 : (resVal % ((2 ^ 64 : Nat) : Int)) % ((2 ^ (bankBitWidth (corePcDstBank c.pc)) : Nat) : Int) =
                  resVal % ((2 ^ (bankBitWidth (corePcDstBank c.pc)) : Nat) : Int) :=
                Int.emod_emod_of_dvd resVal hdiv
              have hcast : (((resVal % ((2 ^ 64 : Nat) : Int)).toNat % 2 ^ (bankBitWidth (corePcDstBank c.pc)) : Nat) : Int) =
                  (resVal % ((2 ^ 64 : Nat) : Int)) % ((2 ^ (bankBitWidth (corePcDstBank c.pc)) : Nat) : Int) := by
                rw [Int.natCast_emod, Int.toNat_of_nonneg h1]
              omega
            dsimp only
            rw [hsgn, hwdEq, htr]
            simp only [↓reduceIte, Array.size_map, Array.size_extract,
              show resultWires.size = 64 from rfl, Nat.min_eq_left hbwLe, Nat.sub_zero]
            rw [logextInt_of_fitsSigned _ hbwPos resVal hfits]
          dsimp only [coreRow]
          congr 1
      · have hne1 : (k == dstIdx) = false := beq_false_of_ne hkd
        simp only [hne1, Bool.false_eq_true, ↓reduceIte]
        by_cases hk46 : k = 46
        · subst hk46
          simp only [beq_self_eq_true, ↓reduceIte, o2]
          cases htw : tapeWe
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [lane46_we_eq, evalProbeBit_wire, htapeWe, htw]; rfl
          · simp only [↓reduceIte]
            refine ⟨by rw [lane46_we_eq, evalProbeBit_wire, htapeWe, htw]; rfl, ?_⟩
            have haddr46 : laneAddress (observerLanes[46]'(by decide)) true W = some (.idx1 .tape length.toNat) := by
              dsimp only [laneAddress]; simp only [↓reduceIte]
              rw [evalProbeWord_of_wireBitsEq W #[180, 179, 185, 188, 191, 194, 197, 98] _ length rfl lane46_wa_eq htapeWa]
              rfl
            have hword46 : laneWord (observerLanes[46]'(by decide)) true W = some (Int.ofNat tapeWData.toNat) := by
              dsimp only [laneWord]; simp only [↓reduceIte]
              rw [evalProbeWord_of_wireBitsEq W #[32, 29, 26, 23, 20, 17, 14, 11, 8] _ tapeWData rfl lane46_wd_eq htapeWd]
              rfl
            dsimp only [tapeRow]
            rw [haddr46, hword46]; rfl
        · have hne2 : (k == 46) = false := beq_false_of_ne hk46
          simp only [hne2, Bool.false_eq_true, ↓reduceIte]
          by_cases hk27 : k < 27
          · have hwe := hLaneEq k hk27
            rw [hne1, Bool.and_false] at hwe; exact hwe
          · rw [hConstWe k ⟨by omega, by omega⟩]; rfl
    rw [hact, filterMap_range_pair 47 dstIdx 46 (by have := coreDstLaneIdx_lt27 c.pc (c.ell.getLsbD 2); omega) (by decide) o1 o2]
    dsimp only [o1, o2]; cases store <;> cases tapeWe <;> rfl
  have hcoreNotTape : (coreRow.bank != ":tape") = true := by
    have hall : ∀ k : Fin 104, (addrExprBankName (pcInstr k.val).dst != ":tape") = true := by native_decide
    exact hall ⟨c.pc.toNat, hpcLt⟩
  have hcoreEqTape : (coreRow.bank == ":tape") = false := by
    simp only [bne, Bool.not_eq_true'] at hcoreNotTape; exact hcoreNotTape
  rw [hrows]
  cases store <;> cases tapeWe <;> simp [hcoreNotTape, hcoreEqTape, tapeRow]

/-- Exact decomposition of ALL 47 write lanes (`activePhysicalRows true preW postW`) into
    `coreWrites` (at most 1 row, on `store = true`) and `tapeWrites` (at most 1 row, on `tapeWe = true`)! -/
theorem activePhysicalRows_write_eq (st : CircuitState) (hsh : StateShape serviceNetlist st)
    (rx permit tapeWe : Bool) (length : BitVec 8) (tapeWData : BitVec 9)
    (c : CoreCtrlRegs) (resVal : Int)
    (hctrl : CoreCtrlHwState st c)
    (hlen : dffBitsEq st svc_length_dffs length)
    (hpermit : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 7 .x = Bit4.ofBool permit)
    (htapeWe : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))).getD 35 .x = Bit4.ofBool tapeWe)
    (htapeWd : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
      #[32, 29, 26, 23, 20, 17, 14, 11, 8] tapeWData)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hkkLt : c.kk.zeroExtend 10 < pcNk c.pc)
    (hres : (c.busy && permit && !c.fault && pcIsFinalAge c.pc c.age) = true →
      wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx)))
        resultWires (BitVec.ofInt 64 resVal) ∧ fitsSigned (bankBitWidth (corePcDstBank c.pc)) resVal) :
    let preW := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs true rx))
    let store := c.busy && permit && !c.fault && pcIsFinalAge c.pc c.age
    let dstIdx := coreDstLaneIdx c.pc (c.ell.getLsbD 2)
    let coreRow : ActiveRow :=
      { bank := addrExprBankName (pcInstr c.pc.toNat).dst
        laneIdx := dstIdx
        addr := some (corePcDst c)
        val := some resVal }
    let tapeRow : ActiveRow :=
      { bank := ":tape"
        laneIdx := 46
        addr := some (.idx1 .tape length.toNat)
        val := some (Int.ofNat tapeWData.toNat) }
    ∀ postW,
      (activePhysicalRows true preW postW).filter (fun r => r.bank != ":tape") =
        (if store then [coreRow] else []) ∧
      (activePhysicalRows true preW postW).filter (fun r => r.bank == ":tape") =
        (if tapeWe then [tapeRow] else []) := by
  intro preW store dstIdx coreRow tapeRow postW
  have hEn := core_lane_en_equiv serviceRoms st hsh rx permit c hctrl hpermit hpcLt hellLt hiiLt hjjLt hkkLt
  dsimp only at hEn
  rcases hEn with ⟨_, _, _, _,
    _, _, _, _, _, _, _, _, _,
    eTokW, eSsW, eDenW, eAW, eBW, eCW, eEW, eBestW, eWinW,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    eXW, eNW, eQW, eKW, eVW, eOutW, eScW, ePrW, eMaxW, eSumW, eAttW, eGateW, eUpW, eLogW,
    _, _, _, _, eKc0W, eKc1W, _, _, eVc0W, eVc1W, _, _, _, _⟩
  have hLaneEq : ∀ (k : Nat) (hk : k < 27),
      evalProbeBit preW (observerLanes[k]'(by rw [observerLanes_size]; omega)).we =
        Bit4.ofBool (store && (k == dstIdx)) := by
    have hmatch : ∀ (p : Fin 104) (e : Fin 5) (k : Fin 27),
        let pc := BitVec.ofNat 8 p.val
        let ellHi := (BitVec.ofNat 3 e.val).getLsbD 2
        (match k.val with
         | 0 => pc == 0#8
         | 1 => pc == 2#8 || pc == 3#8 || pc == 59#8 || pc == 60#8 || pc == 90#8 || pc == 91#8
         | 2 => pc == 4#8 || pc == 5#8 || pc == 61#8 || pc == 62#8 || pc == 92#8 || pc == 93#8
         | 3 => pc == 6#8 || pc == 7#8 || pc == 8#8 || pc == 12#8 || pc == 16#8 || pc == 20#8 ||
           pc == 22#8 || pc == 24#8 || pc == 30#8 || pc == 32#8 || pc == 44#8 || pc == 47#8 || pc == 55#8 || pc == 57#8 ||
           pc == 63#8 || pc == 64#8 || pc == 65#8 || pc == 69#8 || pc == 73#8 || pc == 75#8 || pc == 77#8 || pc == 80#8 ||
           pc == 81#8 || pc == 86#8 || pc == 88#8 || pc == 94#8 || pc == 95#8 || pc == 96#8
         | 4 => pc == 23#8 || pc == 26#8 || pc == 31#8 || pc == 34#8 || pc == 78#8 || pc == 79#8 || pc == 82#8
         | 5 => pc == 25#8 || pc == 27#8 || pc == 33#8 || pc == 35#8
         | 6 => pc == 76#8
         | 7 => pc == 100#8 || pc == 103#8
         | 8 => pc == 101#8 || pc == 102#8
         | 9 => pc == 1#8 || pc == 58#8 || pc == 89#8
         | 10 => pc == 9#8 || pc == 66#8 || pc == 97#8
         | 11 => pc == 10#8 || pc == 11#8 || pc == 13#8 || pc == 28#8 || pc == 29#8
         | 12 => pc == 14#8 || pc == 15#8 || pc == 17#8 || pc == 36#8 || pc == 37#8
         | 13 => pc == 18#8 || pc == 19#8 || pc == 21#8
         | 14 => pc == 53#8 || pc == 54#8 || pc == 56#8 || pc == 84#8 || pc == 85#8 || pc == 87#8
         | 15 => pc == 42#8 || pc == 43#8 || pc == 45#8
         | 16 => pc == 48#8
         | 17 => pc == 40#8 || pc == 46#8
         | 18 => pc == 41#8 || pc == 49#8
         | 19 => pc == 50#8 || pc == 51#8 || pc == 52#8
         | 20 => pc == 67#8 || pc == 68#8 || pc == 70#8 || pc == 83#8
         | 21 => pc == 71#8 || pc == 72#8 || pc == 74#8
         | 22 => pc == 98#8 || pc == 99#8
         | 23 => (pc == 38#8) && !ellHi
         | 24 => (pc == 38#8) && ellHi
         | 25 => (pc == 39#8) && !ellHi
         | _  => (pc == 39#8) && ellHi) = (k.val == coreDstLaneIdx pc ellHi) := by native_decide
    intro k hk
    have hm := hmatch ⟨c.pc.toNat, hpcLt⟩ ⟨c.ell.toNat, hellLt⟩ ⟨k, hk⟩
    have hb1 : BitVec.ofNat 8 c.pc.toNat = c.pc := BitVec.eq_of_toNat_eq (by simp)
    have hb2 : BitVec.ofNat 3 c.ell.toNat = c.ell := BitVec.eq_of_toNat_eq (by simp)
    simp only [hb1, hb2] at hm
    dsimp only [dstIdx]
    rw [← hm, core_write_lane_we_eq ⟨k, hk⟩, evalProbeBit_wire]
    match k with
    | 0  => exact eTokW
    | 1  => exact eSsW
    | 2  => exact eDenW
    | 3  => exact eAW
    | 4  => exact eBW
    | 5  => exact eCW
    | 6  => exact eEW
    | 7  => exact eBestW
    | 8  => exact eWinW
    | 9  => exact eXW
    | 10 => exact eNW
    | 11 => exact eQW
    | 12 => exact eKW
    | 13 => exact eVW
    | 14 => exact eOutW
    | 15 => exact eScW
    | 16 => exact ePrW
    | 17 => exact eMaxW
    | 18 => exact eSumW
    | 19 => exact eAttW
    | 20 => exact eGateW
    | 21 => exact eUpW
    | 22 => exact eLogW
    | 23 => exact eKc0W.trans (by dsimp only [store]; simp [Bool.and_assoc])
    | 24 => exact eKc1W.trans (by dsimp only [store]; simp [Bool.and_assoc])
    | 25 => exact eVc0W.trans (by dsimp only [store]; simp [Bool.and_assoc])
    | 26 => exact eVc1W.trans (by dsimp only [store]; simp [Bool.and_assoc])
    | _ + 27 => omega
  exact activePhysicalRows_write_eq_aux preW postW store tapeWe length tapeWData c resVal hpcLt hellLt
    hLaneEq
    (core_dst_laneAddress_eq st hsh rx c hctrl hpcLt hellLt hiiLt hjjLt hkkLt)
    htapeWe (tape_wa_wireBitsEq st hsh rx length hlen) htapeWd hres

end Stories260k.Proof.CoreObserverCommon
