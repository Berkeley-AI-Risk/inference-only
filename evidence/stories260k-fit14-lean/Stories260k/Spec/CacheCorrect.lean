/-
  Unconditional KV-cache and incremental-execution correctness theorem for the
  Lean 4 reference service (`Stories260k.Spec.Service`):

  For EVERY `rom : RomFn` and EVERY finite pin history `pins : List (Bool × Bool)`
  starting from `tpReset`, whenever `tpCycle` commits a token `(tape, ans)`,
  we have:
      `ans = tpGreedy rom tape`.

  Uses ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) —
  zero `sorry`, zero `native_decide`.
-/

import Stories260k.Spec.Program
import Stories260k.Spec.Service
import Stories260k.Spec.ServiceV2

namespace Stories260k.Spec.CacheCorrect

open Stories260k.Spec

/-! ## Basic Helpers for `RamState`, `BEq Addr`, and `tpRunBlockAux` -/

private theorem romKind_beq_iff {r1 r2 : RomKind} : instBEqRomKind.beq r1 r2 = true ↔ r1 = r2 := by
  cases r1 <;> cases r2 <;> decide

private theorem bank_beq_iff {bk1 bk2 : Bank} : instBEqBank.beq bk1 bk2 = true ↔ bk1 = bk2 := by
  cases bk1 <;> cases bk2 <;> decide

private theorem addr_beq_iff {a1 a2 : Addr} : (a1 == a2) = true ↔ a1 = a2 := by
  cases a1 <;> cases a2 <;>
    simp [BEq.beq, instBEqAddr.beq, romKind_beq_iff, bank_beq_iff]

private theorem ramWrite_same (r : RamState) (a : Addr) (v : Int) :
    r.write a v a = v := by
  simp [RamState.write, addr_beq_iff]

private theorem ramWrite_ne (r : RamState) {a b : Addr} (h : b ≠ a) (v : Int) :
    r.write a v b = r b := by
  have hne : (b == a) = false := by
    cases hb : (b == a)
    · rfl
    · exact absurd (addr_beq_iff.mp hb) h
  simp [RamState.write, hne]

/-- Two RAM states agree on all addresses satisfying `P`. -/
def RamAgreeOn (P : Addr → Prop) (r1 r2 : RamState) : Prop :=
  ∀ a, P a → r1 a = r2 a

theorem ramAgreeOn_mono {P Q : Addr → Prop} {r1 r2 : RamState}
    (hsub : ∀ a, Q a → P a) (h : RamAgreeOn P r1 r2) : RamAgreeOn Q r1 r2 :=
  fun a ha => h a (hsub a ha)

theorem ramAgreeOn_write {P : Addr → Prop} {r1 r2 : RamState}
    (h : RamAgreeOn P r1 r2) (dst : Addr) (v : Int) :
    RamAgreeOn (fun a => P a ∨ a = dst) (r1.write dst v) (r2.write dst v) := by
  intro a ha
  by_cases heq : a = dst
  · subst heq; simp [ramWrite_same]
  · rcases ha with hp | rfl
    · simp [ramWrite_ne _ heq, h a hp]
    · exact absurd rfl heq

/-- Two tapes agree on all positions satisfying `T`. -/
def TapeAgreeOn (T : Nat → Prop) (t1 t2 : List Nat) : Prop :=
  ∀ p, T p → t1.getD p 0 = t2.getD p 0

theorem tapeAgreeOn_append_prefix (k : Nat) (tape extra : List Nat) (hk : k ≤ tape.length) :
    TapeAgreeOn (fun p => p < k) (tape ++ extra) tape := by
  intro p hp
  have hlt : p < tape.length := by omega
  simp [List.getD, List.getElem?_append_left hlt]

theorem tpRead_congr {P : Addr → Prop} {T : Nat → Prop}
    {r1 r2 : RamState} {t1 t2 : List Nat} (rom : RomFn)
    (hram : RamAgreeOn P r1 r2) (htape : TapeAgreeOn T t1 t2)
    (a : Addr) (ha : match a with | .rom _ _ _ _ => True | .idx1 .tape p => T p | x => P x) :
    tpRead a r1 rom t1 = tpRead a r2 rom t2 := by
  cases a with
  | rom k e r c => rfl
  | scalar bk => exact hram _ ha
  | idx1 bk i =>
    cases bk <;> first | exact hram _ ha | (simp only [tpRead]; rw [htape i ha])
  | idx2 bk i j => exact hram _ ha
  | idx3 bk e p i => exact hram _ ha

/-- Predicate saying operand `op` under `env` only reads addresses allowed by `(P, T)`. -/
def OperandAllowed (P : Addr → Prop) (T : Nat → Prop) (env : LoopEnv) : OperandExpr → Prop
  | .addr ae =>
    match tpEvalAddr env ae with
    | .rom _ _ _ _ => True
    | .idx1 .tape p => T p
    | a => P a
  | .imm _ => True
  | .idx _ => True

theorem tpTransaction_dst (dec : Instr × LoopEnv) (r : RamState) (rom : RomFn) (tape : List Nat) :
    (tpTransaction dec r rom tape).dst = tpEvalAddr dec.2 dec.1.dst := by
  rcases dec with ⟨ins, env⟩
  unfold tpTransaction
  dsimp only
  cases ins.op <;> rfl

theorem tpTransaction_congr {P : Addr → Prop} {T : Nat → Prop}
    {r1 r2 : RamState} {t1 t2 : List Nat} (rom : RomFn)
    (hram : RamAgreeOn P r1 r2) (htape : TapeAgreeOn T t1 t2)
    (dec : Instr × LoopEnv)
    (hargs : ∀ op ∈ dec.1.args, OperandAllowed P T dec.2 op) :
    tpTransaction dec r1 rom t1 = tpTransaction dec r2 rom t2 := by
  rcases dec with ⟨ins, env⟩
  have heval : tpEvalArgs ins.args env r1 rom t1 = tpEvalArgs ins.args env r2 rom t2 := by
    unfold tpEvalArgs
    apply List.map_congr_left
    intro op hop
    have ha := hargs op hop
    cases op with
    | addr ae =>
      simp only [OperandAllowed] at ha
      exact congrArg (some (tpEvalAddr env ae), ·) (tpRead_congr rom hram htape (tpEvalAddr env ae) ha)
    | imm v => rfl
    | idx e => rfl
  unfold tpTransaction
  simp only [heval]
  cases ins.op <;> simp [tpRead]

/-! ## Forward-Indexed Block Execution -/

/-- Run instructions `[idx, idx + rem)` of `blk` in order. -/
def tpRunBlockFrom (blk : Block) (rom : RomFn) (tape : List Nat) :
    Nat → Nat → RamState → RamState
  | _, 0, ram => ram
  | idx, rem + 1, ram =>
    let tx := tpTransaction (tpDecode blk idx) ram rom tape
    tpRunBlockFrom blk rom tape (idx + 1) rem (ram.write tx.dst tx.val)

theorem tpRunBlockAux_eq_from (blk : Block) (rom : RomFn) (tape : List Nat)
    (rem : Nat) (hrem : rem ≤ tpCount blk) (ram : RamState) :
    tpRunBlockAux blk rom tape rem ram =
    tpRunBlockFrom blk rom tape (tpCount blk - rem) rem ram := by
  induction rem generalizing ram with
  | zero => rfl
  | succ rem ih =>
    simp only [tpRunBlockAux, tpRunBlockFrom]
    have hidx : tpCount blk - (rem + 1) + 1 = tpCount blk - rem := by omega
    rw [ih (by omega), hidx]

theorem tpRunPlan_append (p1 p2 : List Block) (ram : RamState) (rom : RomFn) (tape : List Nat) :
    tpRunPlan (p1 ++ p2) ram rom tape = tpRunPlan p2 (tpRunPlan p1 ram rom tape) rom tape := by
  simp [tpRunPlan, List.foldl_append]

/-- **Master Block Agreement Lemma (Progressive Invariant `Inv k`)**. -/
theorem tpRunBlockFrom_agree (blk : Block) (rom : RomFn) {t1 t2 : List Nat}
    (T : Nat → Prop) (htape : TapeAgreeOn T t1 t2)
    (Inv : Nat → Addr → Prop)
    (hstep : ∀ k, k < tpCount blk →
      let dec := tpDecode blk k
      (∀ op ∈ dec.1.args, OperandAllowed (Inv k) T dec.2 op) ∧
      (∀ a, Inv (k + 1) a → Inv k a ∨ a = tpEvalAddr dec.2 dec.1.dst))
    (idx rem : Nat) (hb : idx + rem ≤ tpCount blk)
    {r1 r2 : RamState} (h0 : RamAgreeOn (Inv idx) r1 r2) :
    RamAgreeOn (Inv (idx + rem))
      (tpRunBlockFrom blk rom t1 idx rem r1)
      (tpRunBlockFrom blk rom t2 idx rem r2) := by
  induction rem generalizing idx r1 r2 with
  | zero => simpa [tpRunBlockFrom] using h0
  | succ rem ih =>
    simp only [tpRunBlockFrom]
    have hlt : idx < tpCount blk := by omega
    obtain ⟨hreads, hinv⟩ := hstep idx hlt
    have htx : tpTransaction (tpDecode blk idx) r1 rom t1 =
               tpTransaction (tpDecode blk idx) r2 rom t2 :=
      tpTransaction_congr rom h0 htape (tpDecode blk idx) hreads
    have hdst := tpTransaction_dst (tpDecode blk idx) r1 rom t1
    rw [htx]
    have hnext : RamAgreeOn (Inv (idx + 1))
        (r1.write (tpTransaction (tpDecode blk idx) r2 rom t2).dst (tpTransaction (tpDecode blk idx) r2 rom t2).val)
        (r2.write (tpTransaction (tpDecode blk idx) r2 rom t2).dst (tpTransaction (tpDecode blk idx) r2 rom t2).val) := by
      have hw := ramAgreeOn_write h0 (tpTransaction (tpDecode blk idx) r2 rom t2).dst
        (tpTransaction (tpDecode blk idx) r2 rom t2).val
      apply ramAgreeOn_mono _ hw
      intro a ha
      rw [← htx, hdst]
      exact hinv a ha
    have hres := ih (idx + 1) (by omega) hnext
    have heq : idx + 1 + rem = idx + (rem + 1) := by omega
    rw [heq] at hres
    exact hres

/-- Constant-invariant block agreement lemma. -/
theorem tpRunBlock_preserves_agree (blk : Block) (rom : RomFn) {t1 t2 : List Nat}
    (P : Addr → Prop) (T : Nat → Prop) (htape : TapeAgreeOn T t1 t2)
    (hstep : ∀ k < tpCount blk,
      let dec := tpDecode blk k
      ∀ op ∈ dec.1.args, OperandAllowed P T dec.2 op)
    {r1 r2 : RamState} (h0 : RamAgreeOn P r1 r2) :
    RamAgreeOn P (tpRunBlockAux blk rom t1 (tpCount blk) r1)
                 (tpRunBlockAux blk rom t2 (tpCount blk) r2) := by
  rw [tpRunBlockAux_eq_from blk rom t1 _ (Nat.le_refl _),
      tpRunBlockAux_eq_from blk rom t2 _ (Nat.le_refl _), Nat.sub_self]
  exact tpRunBlockFrom_agree blk rom T htape (fun _ => P)
    (fun k hk => ⟨hstep k hk, fun _ ha => Or.inl ha⟩) 0 (tpCount blk) (by omega) h0

/-- Progressive-init block agreement lemma (takes explicit `blk : Block`). -/
theorem tpRunBlock_init (blk : Block) (rom : RomFn) {t1 t2 : List Nat}
    (T : Nat → Prop) (htape : TapeAgreeOn T t1 t2)
    (P : Addr → Prop) (W : Nat → Addr → Prop)
    (hW0 : ∀ a, W 0 a → False)
    (hstep : ∀ k < tpCount blk,
      let dec := tpDecode blk k
      (∀ op ∈ dec.1.args, OperandAllowed (fun a => P a ∨ W k a) T dec.2 op) ∧
      (∀ a, W (k + 1) a → W k a ∨ a = tpEvalAddr dec.2 dec.1.dst))
    {r1 r2 : RamState} (h0 : RamAgreeOn P r1 r2) :
    RamAgreeOn (fun a => P a ∨ W (tpCount blk) a)
      (tpRunBlockAux blk rom t1 (tpCount blk) r1)
      (tpRunBlockAux blk rom t2 (tpCount blk) r2) := by
  rw [tpRunBlockAux_eq_from blk rom t1 _ (Nat.le_refl _),
      tpRunBlockAux_eq_from blk rom t2 _ (Nat.le_refl _), Nat.sub_self]
  have h0' : RamAgreeOn (fun a => P a ∨ W 0 a) r1 r2 := by
    intro a ha; rcases ha with hp | hw
    · exact h0 a hp
    · exact absurd hw (hW0 a)
  simpa using tpRunBlockFrom_agree blk rom T htape (fun k a => P a ∨ W k a)
    (fun k hk => by
      obtain ⟨hr, hw⟩ := hstep k hk
      refine ⟨hr, fun a ha => ?_⟩
      rcases ha with hp | hw1
      · exact Or.inl (Or.inl hp)
      · rcases hw a hw1 with hwk | hdst
        · exact Or.inl (Or.inr hwk)
        · exact Or.inr hdst)
    0 (tpCount blk) (by omega) h0'

/-- **Frame lemma**: if `blk` never writes to any address in `Q`, `blk` leaves `Q` unchanged. -/
theorem tpRunBlockFrom_frame (blk : Block) (rom : RomFn) (tape : List Nat)
    (Q : Addr → Prop)
    (hdisj : ∀ k < tpCount blk, ¬ Q (tpEvalAddr (tpDecode blk k).2 (tpDecode blk k).1.dst))
    (idx rem : Nat) (hb : idx + rem ≤ tpCount blk) (r : RamState) :
    RamAgreeOn Q (tpRunBlockFrom blk rom tape idx rem r) r := by
  induction rem generalizing idx r with
  | zero => intro a _; rfl
  | succ rem ih =>
    simp only [tpRunBlockFrom]
    have hlt : idx < tpCount blk := by omega
    have hrest := ih (idx + 1) (by omega)
      (r.write (tpTransaction (tpDecode blk idx) r rom tape).dst (tpTransaction (tpDecode blk idx) r rom tape).val)
    intro a ha
    rw [hrest a ha]
    have hdst := tpTransaction_dst (tpDecode blk idx) r rom tape
    have hne : a ≠ (tpTransaction (tpDecode blk idx) r rom tape).dst := by
      intro heq; rw [heq, hdst] at ha; exact hdisj idx hlt ha
    exact ramWrite_ne r hne _

theorem tpRunBlock_frame (blk : Block) (rom : RomFn) (tape : List Nat)
    (Q : Addr → Prop)
    (hdisj : ∀ k < tpCount blk, ¬ Q (tpEvalAddr (tpDecode blk k).2 (tpDecode blk k).1.dst))
    (r : RamState) :
    RamAgreeOn Q (tpRunBlockAux blk rom tape (tpCount blk) r) r := by
  rw [tpRunBlockAux_eq_from blk rom tape _ (Nat.le_refl _), Nat.sub_self]
  exact tpRunBlockFrom_frame blk rom tape Q hdisj 0 (tpCount blk) (by omega) r

/-! ## Live Cache Address Predicates -/

def KvBefore (cached : Nat) : Addr → Prop
  | .idx3 .kc ell p i => ell < 5 ∧ p < cached ∧ i < 32
  | .idx3 .vc ell p i => ell < 5 ∧ p < cached ∧ i < 32
  | _                 => False

def KvPartial (pos doneLayers : Nat) : Addr → Prop
  | .idx3 .kc ell p i => ell < 5 ∧ i < 32 ∧ (p < pos ∨ (p = pos ∧ ell < doneLayers))
  | .idx3 .vc ell p i => ell < 5 ∧ i < 32 ∧ (p < pos ∨ (p = pos ∧ ell < doneLayers))
  | _                 => False

def LiveCacheAddr (cached : Nat) : Addr → Prop
  | .idx3 .kc ell p i => ell < 5 ∧ p < cached ∧ i < 32
  | .idx3 .vc ell p i => ell < 5 ∧ p < cached ∧ i < 32
  | .idx1 .x i        => cached > 0 ∧ i < 64
  | _                 => False

theorem kvPartial_zero (pos : Nat) : ∀ a, KvPartial pos 0 a ↔ KvBefore pos a := by
  intro a; cases a with
  | idx3 bk ell p i => cases bk <;> simp [KvPartial, KvBefore] <;> omega
  | _ => simp [KvPartial, KvBefore]

theorem kvPartial_five (pos : Nat) : ∀ a, KvPartial pos 5 a ↔ KvBefore (pos + 1) a := by
  intro a; cases a with
  | idx3 bk ell p i => cases bk <;> simp [KvPartial, KvBefore] <;> omega
  | _ => simp [KvPartial, KvBefore]

/-! ## Component Soundness Lemmas -/

/-- `tpRms` reads only `input[0..width-1]` + ROM; outputs `n[0..width-1]`; preserves `P`. -/
theorem tpRms_sound (gain : RomKind) (input : Bank) (width layer pos : Nat)
    (hinput : input ≠ .tape) (rom : RomFn) {t1 t2 : List Nat} (P : Addr → Prop)
    (hIn : ∀ i < width, P (.idx1 input i))
    {r1 r2 : RamState} (h0 : RamAgreeOn P r1 r2) :
    RamAgreeOn (fun a => P a ∨ ∃ i < width, a = .idx1 .n i)
      (tpRunPlan (tpRms gain input width layer pos) r1 rom t1)
      (tpRunPlan (tpRms gain input width layer pos) r2 rom t2) := by
  have hT : TapeAgreeOn (fun _ => False) t1 t2 := fun _ h => False.elim h
  simp only [tpRms, tpRunPlan, List.foldl_cons, List.foldl_nil]
  let b0 : Block := { dims := [], body := [{ op := .copy, dst := .scalar .ss, args := [.imm 0] }], layer := layer, pos := pos }
  let b1 : Block := { dims := [width], body := [{ op := .mac, dst := .scalar .ss, args := [.addr (.scalar .ss), .addr (.idx1 input .varI), .addr (.idx1 input .varI)] }], layer := layer, pos := pos }
  let b2 : Block := { dims := [], body := [
      { op := .mac, dst := .scalar .den, args := [.imm 10737, .addr (.scalar .ss), .imm 256] },
      { op := .isqrt, dst := .scalar .den, args := [.addr (.scalar .den)] }], layer := layer, pos := pos }
  let b3 : Block := { dims := [width], body := [
      { op := .mul, dst := .scalar .a, args := [.addr (.idx1 input .varI), .addr (.rom gain .varEll (.const 0) .varI)] },
      { op := .mul, dst := .scalar .a, args := [.addr (.scalar .a), .imm 512] },
      { op := .div, dst := .scalar .a, args := [.addr (.scalar .a), .addr (.scalar .den)] },
      { op := .sat, dst := .idx1 .n .varI, args := [.addr (.scalar .a)] }], layer := layer, pos := pos }
  have hb0 := tpRunBlock_init b0 rom (fun _ => False) hT P (fun k a => k > 0 ∧ a = .scalar .ss)
    (by intro a h; omega)
    (fun k hk => by
      have hk0 : k = 0 := by simp [b0, tpCount, tpProduct] at hk; omega
      subst hk0
      refine ⟨fun op hop => ?_, fun a ha => Or.inr (by simp [b0, tpDecode, tpEvalAddr, ha.2])⟩
      simp [b0, tpDecode] at hop; subst hop; trivial)
    h0
  have hb0' := ramAgreeOn_mono (Q := fun a => P a ∨ a = .scalar .ss)
    (fun a ha => by rcases ha with hp | rfl; exact Or.inl hp; exact Or.inr ⟨by simp [b0, tpCount, tpProduct], rfl⟩) hb0
  have hb1 := tpRunBlock_preserves_agree b1 rom (fun a => P a ∨ a = .scalar .ss) (fun _ => False) hT
    (fun k hk op hop => by
      have hlt : k < width := by simp [b1, tpCount, tpProduct] at hk; omega
      simp [b1, tpDecode, List.getD, Nat.mod_one] at hop
      rcases hop with rfl | rfl
      · exact Or.inr rfl
      · simp [OperandAllowed, tpEvalAddr, b1, tpDecode, tpEvalIdx]
        cases input <;> simp_all [Or.inl])
    hb0'
  have hb2 := tpRunBlock_init b2 rom (fun _ => False) hT (fun a => P a ∨ a = .scalar .ss)
    (fun k a => k > 0 ∧ a = .scalar .den) (by intro a h; omega)
    (fun k hk => by
      have hk2 : k = 0 ∨ k = 1 := by simp [b2, tpCount, tpProduct] at hk; omega
      rcases hk2 with rfl | rfl
      · refine ⟨fun op hop => ?_, fun a ha => Or.inr (by simp [b2, tpDecode, tpEvalAddr, ha.2])⟩
        simp [b2, tpDecode] at hop
        rcases hop with rfl | rfl | rfl <;> simp [OperandAllowed, tpEvalAddr]
      · refine ⟨fun op hop => ?_, fun a ha => Or.inr (by simp [b2, tpDecode, tpEvalAddr, ha.2])⟩
        simp [b2, tpDecode] at hop; subst hop
        simp [OperandAllowed, tpEvalAddr])
    hb1
  have hb2' := ramAgreeOn_mono (Q := fun a => (P a ∨ a = .scalar .ss) ∨ a = .scalar .den)
    (fun a ha => by rcases ha with hp | rfl; exact Or.inl hp; exact Or.inr ⟨by simp [b2, tpCount, tpProduct], rfl⟩) hb2
  have hb3 := tpRunBlock_init b3 rom (fun _ => False) hT
    (fun a => (P a ∨ a = .scalar .ss) ∨ a = .scalar .den)
    (fun k a => (a = .scalar .a ∧ k % 4 > 0) ∨ (∃ i < k / 4, a = .idx1 .n i))
    (by intro a h; rcases h with ⟨_, h'⟩ | ⟨i, hi, _⟩ <;> omega)
    (fun k hk => by
      have hcnt : tpCount b3 = width * 4 := by simp [b3, tpCount, tpProduct]
      have hlt : k / 4 < width := by rw [hcnt] at hk; omega
      have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hmod with hm | hm | hm | hm
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b3, tpDecode, hm] at hop
          rcases hop with rfl | rfl
          · simp only [OperandAllowed, tpEvalAddr, b3, tpDecode, tpEvalIdx]
            cases input <;> simp_all [Or.inl]
          · simp [OperandAllowed, tpEvalAddr]
        · rcases ha with ⟨rfl, _⟩ | ⟨i, hi, rfl⟩
          · exact Or.inr (by simp [b3, tpDecode, hm, tpEvalAddr])
          · exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b3, tpDecode, hm] at hop
          rcases hop with rfl | rfl
          · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
          · trivial
        · rcases ha with ⟨rfl, _⟩ | ⟨i, hi, rfl⟩
          · exact Or.inr (by simp [b3, tpDecode, hm, tpEvalAddr])
          · exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b3, tpDecode, hm] at hop
          rcases hop with rfl | rfl
          · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
          · exact Or.inl (Or.inr rfl)
        · rcases ha with ⟨rfl, _⟩ | ⟨i, hi, rfl⟩
          · exact Or.inr (by simp [b3, tpDecode, hm, tpEvalAddr])
          · exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b3, tpDecode, hm] at hop; subst hop
          exact Or.inr (Or.inl ⟨rfl, by omega⟩)
        · rcases ha with ⟨_, hgt⟩ | ⟨i, hi, rfl⟩
          · omega
          · by_cases heq : i = k / 4
            · subst heq; exact Or.inr (by simp [b3, tpDecode, hm, tpEvalAddr, tpEvalIdx])
            · exact Or.inl (Or.inr ⟨i, by omega, rfl⟩))
    hb2'
  apply ramAgreeOn_mono _ hb3
  intro a ha
  rcases ha with hp | ⟨i, hi, rfl⟩
  · exact Or.inl (Or.inl (Or.inl hp))
  · exact Or.inr (Or.inr ⟨i, by simp [b3, tpCount, tpProduct]; omega, rfl⟩)

/-- `tpProject` reads only `src[0..cols-1]` + ROM; outputs `dst[0..rows-1]`; preserves `P`. -/
theorem tpProject_sound (weights : RomKind) (src dst : Bank) (rows cols : Nat)
    (divisor : Int) (layer pos : Nat) (hsrc : src ≠ .tape) (hdst : dst ≠ .tape)
    (rom : RomFn) {t1 t2 : List Nat} (P : Addr → Prop)
    (hIn : ∀ j < cols, P (.idx1 src j))
    {r1 r2 : RamState} (h0 : RamAgreeOn P r1 r2) :
    RamAgreeOn (fun a => P a ∨ ∃ i < rows, a = .idx1 dst i)
      (tpRunPlan (tpProject weights src dst rows cols divisor layer pos) r1 rom t1)
      (tpRunPlan (tpProject weights src dst rows cols divisor layer pos) r2 rom t2) := by
  have hT : TapeAgreeOn (fun _ => False) t1 t2 := fun _ h => False.elim h
  simp only [tpProject, tpRunPlan, List.foldl_cons, List.foldl_nil]
  let b0 : Block := { dims := [rows], body := [{ op := .copy, dst := .idx1 dst .varI, args := [.imm 0] }], layer := layer, pos := pos }
  let b1 : Block := { dims := [rows, cols], body := [{ op := .mac, dst := .idx1 dst .varI, args := [.addr (.idx1 dst .varI), .addr (.rom weights .varEll .varI .varJ), .addr (.idx1 src .varJ)] }], layer := layer, pos := pos }
  let b2 : Block := { dims := [rows], body := [
      { op := .div, dst := .scalar .a, args := [.addr (.idx1 dst .varI), .imm divisor] },
      { op := .sat, dst := .idx1 dst .varI, args := [.addr (.scalar .a)] }], layer := layer, pos := pos }
  have hb0 := tpRunBlock_init b0 rom (fun _ => False) hT P
    (fun k a => ∃ i < k, a = .idx1 dst i)
    (by intro a ⟨i, hi, _⟩; omega)
    (fun k hk => by
      refine ⟨fun op hop => ?_, fun a ⟨i, hi, heq⟩ => ?_⟩
      · simp [b0, tpDecode, List.getD, Nat.mod_one] at hop; subst hop; trivial
      · by_cases he : i = k
        · subst he; exact Or.inr (by simp [b0, tpDecode, List.getD, Nat.mod_one, tpEvalAddr, tpEvalIdx, heq])
        · exact Or.inl ⟨i, by omega, heq⟩)
    h0
  have hb0' := ramAgreeOn_mono (Q := fun a => P a ∨ ∃ i < rows, a = .idx1 dst i)
    (fun a ha => by simpa [b0, tpCount, tpProduct] using ha) hb0
  have hb1 := tpRunBlock_preserves_agree b1 rom (fun a => P a ∨ ∃ i < rows, a = .idx1 dst i) (fun _ => False) hT
    (fun k hk op hop => by
      have hcnt : tpCount b1 = rows * cols := by simp [b1, tpCount, tpProduct]
      rw [hcnt] at hk
      have hcols : cols > 0 := by cases cols with | zero => simp at hk | succ _ => omega
      have hmx : max 1 cols = cols := by omega
      have hi : k / cols < rows := Nat.div_lt_of_lt_mul (Nat.mul_comm rows cols ▸ hk)
      have hj : k % cols < cols := Nat.mod_lt k hcols
      simp [b1, tpDecode, List.getD, Nat.mod_one] at hop
      rcases hop with rfl | rfl | rfl
      · simp only [OperandAllowed, tpEvalAddr, b1, tpDecode, tpEvalIdx, hmx]
        cases dst <;> simp_all <;> exact Or.inr ⟨k / cols, hi, rfl⟩
      · simp [OperandAllowed, tpEvalAddr]
      · simp only [OperandAllowed, tpEvalAddr, b1, tpDecode, tpEvalIdx, hmx]
        cases src <;> simp_all [Or.inl])
    hb0'
  have hb2 := tpRunBlock_init b2 rom (fun _ => False) hT
    (fun a => P a ∨ ∃ i < rows, a = .idx1 dst i)
    (fun k a => a = .scalar .a ∧ k % 2 = 1)
    (by intro a ⟨_, h⟩; omega)
    (fun k hk => by
      have hcnt : tpCount b2 = rows * 2 := by simp [b2, tpCount, tpProduct]
      have hlt : k / 2 < rows := by rw [hcnt] at hk; omega
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h0m | h1m
      · refine ⟨fun op hop => ?_, fun a ⟨heq, _⟩ => Or.inr (by simp [b2, tpDecode, h0m, tpEvalAddr, heq])⟩
        simp [b2, tpDecode, h0m] at hop
        rcases hop with rfl | rfl
        · simp only [OperandAllowed, tpEvalAddr, b2, tpDecode, tpEvalIdx]
          cases dst <;> simp_all <;> exact Or.inl (Or.inr ⟨k / 2, hlt, rfl⟩)
        · trivial
      · refine ⟨fun op hop => ?_, fun a ⟨_, h1'⟩ => by omega⟩
        simp [b2, tpDecode, h1m] at hop; subst hop
        exact Or.inr ⟨rfl, h1m⟩)
    hb1
  exact ramAgreeOn_mono (fun a ha => Or.inl ha) hb2

/-- `tpRope` reads only `src[0..2n-1]` + ROM; preserves `P`. -/
theorem tpRope_sound (src : Bank) (n layer pos : Nat) (hsrc : src ≠ .tape)
    (rom : RomFn) {t1 t2 : List Nat} (P : Addr → Prop)
    (hIn : ∀ i < 2 * n, P (.idx1 src i))
    {r1 r2 : RamState} (h0 : RamAgreeOn P r1 r2) :
    RamAgreeOn P
      (tpRunPlan (tpRope src n layer pos) r1 rom t1)
      (tpRunPlan (tpRope src n layer pos) r2 rom t2) := by
  have hT : TapeAgreeOn (fun _ => False) t1 t2 := fun _ h => False.elim h
  simp only [tpRope, tpRunPlan, List.foldl_cons, List.foldl_nil]
  let b0 : Block := { dims := [n], body := [
      { op := .mul,  dst := .scalar .a, args := [.addr (.idx1 src .twiceI), .addr (.rom .cos (.const 0) .varPos .pairI)] },
      { op := .msub, dst := .scalar .b, args := [.addr (.scalar .a), .addr (.idx1 src .oddI), .addr (.rom .sin (.const 0) .varPos .pairI)] },
      { op := .mul,  dst := .scalar .a, args := [.addr (.idx1 src .twiceI), .addr (.rom .sin (.const 0) .varPos .pairI)] },
      { op := .mac,  dst := .scalar .c, args := [.addr (.scalar .a), .addr (.idx1 src .oddI), .addr (.rom .cos (.const 0) .varPos .pairI)] },
      { op := .div,  dst := .scalar .b, args := [.addr (.scalar .b), .imm 16384] },
      { op := .div,  dst := .scalar .c, args := [.addr (.scalar .c), .imm 16384] },
      { op := .sat,  dst := .idx1 src .twiceI, args := [.addr (.scalar .b)] },
      { op := .sat,  dst := .idx1 src .oddI,   args := [.addr (.scalar .c)] } ], layer := layer, pos := pos }
  have h := tpRunBlock_init b0 rom (fun _ => False) hT P
    (fun k a =>
      (a = .scalar .a ∧ (k % 8 = 1 ∨ k % 8 = 3)) ∨
      (a = .scalar .b ∧ (k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6)) ∨
      (a = .scalar .c ∧ (k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7)))
    (by intro a h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
    (fun k hk => by
      have hcnt : tpCount b0 = n * 8 := by simp [b0, tpCount, tpProduct]
      have hlt : k / 8 < n := by rw [hcnt] at hk; omega
      have h2 : 2 * (k / 8) < 2 * n := by omega
      have h21 : 2 * (k / 8) + 1 < 2 * n := by omega
      have hmod : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨
                  k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7 := by omega
      rcases hmod with hm | hm | hm | hm | hm | hm | hm | hm
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, hm] at hop; rcases hop with rfl | rfl
          · simp only [OperandAllowed, tpEvalAddr, b0, tpDecode, tpEvalIdx]; cases src <;> simp_all [Or.inl]
          · simp [OperandAllowed, tpEvalAddr]
        · rcases ha with ⟨rfl, _⟩ | ⟨_, h'⟩ | ⟨_, h'⟩
          · exact Or.inr (by simp [b0, tpDecode, hm, tpEvalAddr])
          · omega
          · omega
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, hm] at hop; rcases hop with rfl | rfl | rfl
          · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
          · simp only [OperandAllowed, tpEvalAddr, b0, tpDecode, tpEvalIdx]; cases src <;> simp_all [Or.inl]
          · simp [OperandAllowed, tpEvalAddr]
        · rcases ha with ⟨_, h'⟩ | ⟨rfl, _⟩ | ⟨_, h'⟩
          · omega
          · exact Or.inr (by simp [b0, tpDecode, hm, tpEvalAddr])
          · omega
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, hm] at hop; rcases hop with rfl | rfl
          · simp only [OperandAllowed, tpEvalAddr, b0, tpDecode, tpEvalIdx]; cases src <;> simp_all [Or.inl]
          · simp [OperandAllowed, tpEvalAddr]
        · rcases ha with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h'⟩
          · exact Or.inr (by simp [b0, tpDecode, hm, tpEvalAddr])
          · exact Or.inl (Or.inr (Or.inl ⟨rfl, by omega⟩))
          · omega
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, hm] at hop; rcases hop with rfl | rfl | rfl
          · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
          · simp only [OperandAllowed, tpEvalAddr, b0, tpDecode, tpEvalIdx]; cases src <;> simp_all [Or.inl]
          · simp [OperandAllowed, tpEvalAddr]
        · rcases ha with ⟨_, h'⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · omega
          · exact Or.inl (Or.inr (Or.inl ⟨rfl, by omega⟩))
          · exact Or.inr (by simp [b0, tpDecode, hm, tpEvalAddr])
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, hm] at hop; rcases hop with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
          · trivial
        · rcases ha with ⟨_, h'⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · omega
          · exact Or.inr (by simp [b0, tpDecode, hm, tpEvalAddr])
          · exact Or.inl (Or.inr (Or.inr ⟨rfl, by omega⟩))
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, hm] at hop; rcases hop with rfl | rfl
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
          · trivial
        · rcases ha with ⟨_, h'⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · omega
          · exact Or.inl (Or.inr (Or.inl ⟨rfl, by omega⟩))
          · exact Or.inr (by simp [b0, tpDecode, hm, tpEvalAddr])
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, hm] at hop; subst hop
          exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
        · rcases ha with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨rfl, _⟩
          · omega
          · omega
          · exact Or.inl (Or.inr (Or.inr ⟨rfl, by omega⟩))
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, hm] at hop; subst hop
          exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
        · rcases ha with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> omega)
    h0
  exact ramAgreeOn_mono (fun a ha => Or.inl ha) h

/-- `tpAttend` writes `kc[layer, pos, 0..31]` & `vc[layer, pos, 0..31]` from `k`/`v`,
    reads `q[0..63]` and `kc/vc` for `j ≤ pos`, outputs `att[0..63]`, and preserves `P`. -/
theorem tpAttend_sound (layer pos : Nat) (rom : RomFn) {t1 t2 : List Nat}
    (P : Addr → Prop)
    (hQ : ∀ i < 64, P (.idx1 .q i))
    (hK : ∀ i < 32, P (.idx1 .k i))
    (hV : ∀ i < 32, P (.idx1 .v i))
    (hKC : ∀ j < pos, ∀ i < 32, P (.idx3 .kc layer j i))
    (hVC : ∀ j < pos, ∀ i < 32, P (.idx3 .vc layer j i))
    {r1 r2 : RamState} (h0 : RamAgreeOn P r1 r2) :
    RamAgreeOn (fun a => P a ∨
        (∃ i < 32, a = .idx3 .kc layer pos i) ∨
        (∃ i < 32, a = .idx3 .vc layer pos i) ∨
        (∃ i < 64, a = .idx1 .att i))
      (tpRunPlan (tpAttend layer pos) r1 rom t1)
      (tpRunPlan (tpAttend layer pos) r2 rom t2) := by
  have hT : TapeAgreeOn (fun _ => False) t1 t2 := fun _ h => False.elim h
  simp only [tpAttend, tpRunPlan, List.foldl_cons, List.foldl_nil]
  let b0 : Block := { dims := [32], body := [
      { op := .copy, dst := .idx3 .kc .varEll .varPos .varI, args := [.addr (.idx1 .k .varI)] },
      { op := .copy, dst := .idx3 .vc .varEll .varPos .varI, args := [.addr (.idx1 .v .varI)] }], layer := layer, pos := pos }
  let b1 : Block := { dims := [8], body := [
      { op := .copy, dst := .idx1 .max .varI, args := [.imm (-1099511627776)] },
      { op := .copy, dst := .idx1 .sum .varI, args := [.imm 0] }], layer := layer, pos := pos }
  let b2 : Block := { dims := [8, pos + 1], body := [
      { op := .copy, dst := .idx2 .score .varI .varJ, args := [.imm 0] }], layer := layer, pos := pos }
  let b3 : Block := { dims := [8, pos + 1, 8], body := [
      { op := .mac, dst := .idx2 .score .varI .varJ,
        args := [.addr (.idx2 .score .varI .varJ), .addr (.idx1 .q .qcoordIK), .addr (.idx3 .kc .varEll .varJ .kvcoordIK)] }], layer := layer, pos := pos }
  let b4 : Block := { dims := [8, pos + 1], body := [
      { op := .mul, dst := .scalar .a, args := [.addr (.idx2 .score .varI .varJ), .imm 11585] },
      { op := .div, dst := .idx2 .score .varI .varJ, args := [.addr (.scalar .a), .imm 8388608] },
      { op := .max, dst := .idx1 .max .varI, args := [.addr (.idx1 .max .varI), .addr (.idx2 .score .varI .varJ)] }], layer := layer, pos := pos }
  let b5 : Block := { dims := [8, pos + 1], body := [
      { op := .sub, dst := .scalar .a, args := [.addr (.idx1 .max .varI), .addr (.idx2 .score .varI .varJ)] },
      { op := .lut, dst := .idx2 .prob .varI .varJ, args := [.addr (.scalar .a)] },
      { op := .add, dst := .idx1 .sum .varI, args := [.addr (.idx1 .sum .varI), .addr (.idx2 .prob .varI .varJ)] }], layer := layer, pos := pos }
  let b6 : Block := { dims := [64], body := [
      { op := .copy, dst := .idx1 .att .varI, args := [.imm 0] }], layer := layer, pos := pos }
  let b7 : Block := { dims := [8, pos + 1, 8], body := [
      { op := .mac, dst := .idx1 .att .qcoordIK,
        args := [.addr (.idx1 .att .qcoordIK), .addr (.idx2 .prob .varI .varJ), .addr (.idx3 .vc .varEll .varJ .kvcoordIK)] }], layer := layer, pos := pos }
  let b8 : Block := { dims := [64], body := [
      { op := .div, dst := .idx1 .att .varI, args := [.addr (.idx1 .att .varI), .addr (.idx1 .sum .headI)] }], layer := layer, pos := pos }
  let P1 : Addr → Prop := fun a => P a ∨ (∃ i < 32, a = .idx3 .kc layer pos i) ∨ (∃ i < 32, a = .idx3 .vc layer pos i)
  have hb0 := tpRunBlock_init b0 rom (fun _ => False) hT P
    (fun k a => (∃ i < (k + 1) / 2, a = .idx3 .kc layer pos i) ∨ (∃ i < k / 2, a = .idx3 .vc layer pos i))
    (by intro a h; rcases h with ⟨i, hi, _⟩ | ⟨i, hi, _⟩ <;> omega)
    (fun k hk => by
      have hcnt : tpCount b0 = 64 := by simp [b0, tpCount, tpProduct]
      have hlt : k / 2 < 32 := by rw [hcnt] at hk; omega
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h0m | h1m
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, h0m] at hop; subst hop; exact Or.inl (hK (k / 2) hlt)
        · rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
          · by_cases he : i = k / 2
            · subst he; exact Or.inr (by simp [b0, tpDecode, h0m, tpEvalAddr, tpEvalIdx])
            · exact Or.inl (Or.inl ⟨i, by omega, rfl⟩)
          · exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, h1m] at hop; subst hop; exact Or.inl (hV (k / 2) hlt)
        · rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
          · exact Or.inl (Or.inl ⟨i, by omega, rfl⟩)
          · by_cases he : i = k / 2
            · subst he; exact Or.inr (by simp [b0, tpDecode, h1m, tpEvalAddr, tpEvalIdx])
            · exact Or.inl (Or.inr ⟨i, by omega, rfl⟩))
    h0
  have hb0' := ramAgreeOn_mono (Q := P1) (fun a ha => by
    have hc : tpCount b0 = 64 := by simp [b0, tpCount, tpProduct]
    rw [hc]
    rcases ha with hp | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl hp
    · exact Or.inr (Or.inl ⟨i, by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)) hb0
  let P2 : Addr → Prop := fun a => P1 a ∨ (∃ i < 8, a = .idx1 .max i) ∨ (∃ i < 8, a = .idx1 .sum i)
  have hb1 := tpRunBlock_init b1 rom (fun _ => False) hT P1
    (fun k a => (∃ i < (k + 1) / 2, a = .idx1 .max i) ∨ (∃ i < k / 2, a = .idx1 .sum i))
    (by intro a h; rcases h with ⟨i, hi, _⟩ | ⟨i, hi, _⟩ <;> omega)
    (fun k hk => by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h0m | h1m
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b1, tpDecode, h0m] at hop; subst hop; trivial
        · rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
          · by_cases he : i = k / 2
            · subst he; exact Or.inr (by simp [b1, tpDecode, h0m, tpEvalAddr, tpEvalIdx])
            · exact Or.inl (Or.inl ⟨i, by omega, rfl⟩)
          · exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b1, tpDecode, h1m] at hop; subst hop; trivial
        · rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
          · exact Or.inl (Or.inl ⟨i, by omega, rfl⟩)
          · by_cases he : i = k / 2
            · subst he; exact Or.inr (by simp [b1, tpDecode, h1m, tpEvalAddr, tpEvalIdx])
            · exact Or.inl (Or.inr ⟨i, by omega, rfl⟩))
    hb0'
  have hb1' := ramAgreeOn_mono (Q := P2) (fun a ha => by
    have hc : tpCount b1 = 16 := by simp [b1, tpCount, tpProduct]
    rw [hc]
    rcases ha with hp | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl hp
    · exact Or.inr (Or.inl ⟨i, by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)) hb1
  let P3 : Addr → Prop := fun a => P2 a ∨ (∃ i < 8, ∃ j < pos + 1, a = .idx2 .score i j)
  have hb2 := tpRunBlock_init b2 rom (fun _ => False) hT P2
    (fun k a => ∃ idx < k, a = .idx2 .score (idx / (pos + 1)) (idx % (pos + 1)))
    (by intro a ⟨idx, hlt, _⟩; omega)
    (fun k hk => by
      refine ⟨fun op hop => ?_, fun a ha => ?_⟩
      · simp [b2, tpDecode, List.getD, Nat.mod_one] at hop; subst hop; trivial
      · rcases ha with ⟨idx, hlt, rfl⟩
        by_cases he : idx = k
        · subst he
          have hm1 : max 1 (pos + 1) = pos + 1 := by omega
          exact Or.inr (by simp [b2, tpDecode, List.getD, Nat.mod_one, tpEvalAddr, tpEvalIdx, hm1])
        · exact Or.inl ⟨idx, by omega, rfl⟩)
    hb1'
  have hb2' := ramAgreeOn_mono (Q := P3) (fun a ha => by
    rcases ha with hp | ⟨i, hi, j, hj, rfl⟩
    · exact Or.inl hp
    · refine Or.inr ⟨i * (pos + 1) + j, ?_, ?_⟩
      · have hc : tpCount b2 = 8 * (pos + 1) := by simp [b2, tpCount, tpProduct]
        rw [hc]
        have h1 : (i + 1) * (pos + 1) ≤ 8 * (pos + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h1; omega
      · have hd : (i * (pos + 1) + j) / (pos + 1) = i := by
          rw [Nat.mul_comm i (pos + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
        have hm : (i * (pos + 1) + j) % (pos + 1) = j := by
          rw [Nat.mul_comm i (pos + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        rw [hd, hm]) hb2
  have hb3 := tpRunBlock_preserves_agree b3 rom P3 (fun _ => False) hT
    (fun k hk op hop => by
      have hcnt : tpCount b3 = 8 * ((pos + 1) * 8) := by simp [b3, tpCount, tpProduct]
      rw [hcnt] at hk
      have hs0 : max 1 ((pos + 1) * 8) = (pos + 1) * 8 := by omega
      have hi : k / ((pos + 1) * 8) < 8 := Nat.div_lt_of_lt_mul (Nat.mul_comm 8 ((pos + 1) * 8) ▸ hk)
      have hj : (k % ((pos + 1) * 8)) / 8 < pos + 1 :=
        Nat.div_lt_of_lt_mul (by have := Nat.mod_lt k (show 0 < (pos + 1) * 8 by omega); exact Nat.mul_comm (pos + 1) 8 ▸ this)
      have hkk : (k % ((pos + 1) * 8)) % 8 < 8 := Nat.mod_lt _ (by omega)
      simp [b3, tpDecode, List.getD, Nat.mod_one] at hop
      rcases hop with rfl | rfl | rfl
      · simp [OperandAllowed, tpEvalAddr, b3, tpDecode, tpEvalIdx, hs0]
        exact Or.inr ⟨_, hi, _, hj, rfl⟩
      · simp [OperandAllowed, tpEvalAddr, b3, tpDecode, tpEvalIdx, hs0]
        exact Or.inl (Or.inl (Or.inl (hQ _ (by omega))))
      · simp [OperandAllowed, tpEvalAddr, b3, tpDecode, tpEvalIdx, hs0]
        by_cases hjp : (k % ((pos + 1) * 8)) / 8 < pos
        · exact Or.inl (Or.inl (Or.inl (hKC _ hjp _ (by omega))))
        · have hjeq : (k % ((pos + 1) * 8)) / 8 = pos := by omega
          rw [hjeq]
          exact Or.inl (Or.inl (Or.inr (Or.inl ⟨_, by omega, rfl⟩))))
    hb2'
  have hb4 := tpRunBlock_init b4 rom (fun _ => False) hT P3
    (fun k a => a = .scalar .a ∧ k % 3 = 1)
    (by intro a ⟨_, h⟩; omega)
    (fun k hk => by
      have hcnt : tpCount b4 = 8 * (pos + 1) * 3 := by simp [b4, tpCount, tpProduct]
      rw [hcnt] at hk
      have hiter : k / 3 < 8 * (pos + 1) := by omega
      have hm1 : max 1 (pos + 1) = pos + 1 := by omega
      have hi : (k / 3) / (pos + 1) < 8 := Nat.div_lt_of_lt_mul (Nat.mul_comm 8 (pos + 1) ▸ hiter)
      have hj : (k / 3) % (pos + 1) < pos + 1 := Nat.mod_lt _ (by omega)
      have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hm with h0m | h1m | h2m
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b4, tpDecode, List.getD, h0m] at hop; rcases hop with rfl | rfl
          · simp [OperandAllowed, tpEvalAddr, b4, tpDecode, tpEvalIdx, hm1, P3, P2, P1]
            exact Or.inr ⟨hi, hj⟩
          · trivial
        · rcases ha with ⟨rfl, _⟩
          exact Or.inr (by simp [b4, tpDecode, List.getD, h0m, tpEvalAddr])
      · refine ⟨fun op hop => ?_, fun a ⟨_, h'⟩ => by omega⟩
        simp [b4, tpDecode, List.getD, h1m] at hop; rcases hop with rfl | rfl
        · exact Or.inr ⟨rfl, h1m⟩
        · trivial
      · refine ⟨fun op hop => ?_, fun a ⟨_, h'⟩ => by omega⟩
        simp [b4, tpDecode, List.getD, h2m] at hop; rcases hop with rfl | rfl
        · simp [OperandAllowed, tpEvalAddr, b4, tpDecode, tpEvalIdx, hm1, P3, P2, P1]
          exact Or.inr hi
        · simp [OperandAllowed, tpEvalAddr, b4, tpDecode, tpEvalIdx, hm1, P3, P2, P1]
          exact Or.inr ⟨hi, hj⟩)
    hb3
  have hb4' := ramAgreeOn_mono (Q := P3) (fun a ha => Or.inl ha) hb4
  let P4 : Addr → Prop := fun a => P3 a ∨ (∃ i < 8, ∃ j < pos + 1, a = .idx2 .prob i j)
  have hb5 := tpRunBlock_init b5 rom (fun _ => False) hT P3
    (fun k a => (a = .scalar .a ∧ k % 3 = 1) ∨
                (∃ idx < (k + 1) / 3, a = .idx2 .prob (idx / (pos + 1)) (idx % (pos + 1))))
    (by intro a h; rcases h with ⟨_, h⟩ | ⟨idx, h, _⟩ <;> omega)
    (fun k hk => by
      have hcnt : tpCount b5 = 8 * (pos + 1) * 3 := by simp [b5, tpCount, tpProduct]
      rw [hcnt] at hk
      have hiter : k / 3 < 8 * (pos + 1) := by omega
      have hm1 : max 1 (pos + 1) = pos + 1 := by omega
      have hi : (k / 3) / (pos + 1) < 8 := Nat.div_lt_of_lt_mul (Nat.mul_comm 8 (pos + 1) ▸ hiter)
      have hj : (k / 3) % (pos + 1) < pos + 1 := Nat.mod_lt _ (by omega)
      have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hm with h0m | h1m | h2m
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b5, tpDecode, List.getD, h0m] at hop; rcases hop with rfl | rfl
          · simp [OperandAllowed, tpEvalAddr, b5, tpDecode, tpEvalIdx, hm1, P3, P2, P1]
            exact Or.inr hi
          · simp [OperandAllowed, tpEvalAddr, b5, tpDecode, tpEvalIdx, hm1, P3, P2, P1]
            exact Or.inr ⟨hi, hj⟩
        · rcases ha with ⟨rfl, _⟩ | ⟨idx, hlt, rfl⟩
          · exact Or.inr (by simp [b5, tpDecode, List.getD, h0m, tpEvalAddr])
          · exact Or.inl (Or.inr ⟨idx, by omega, rfl⟩)
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b5, tpDecode, List.getD, h1m] at hop; subst hop
          exact Or.inr (Or.inl ⟨rfl, h1m⟩)
        · rcases ha with ⟨_, h'⟩ | ⟨idx, hlt, rfl⟩
          · omega
          · by_cases he : idx = k / 3
            · subst he; exact Or.inr (by simp [b5, tpDecode, List.getD, h1m, tpEvalAddr, tpEvalIdx, hm1])
            · exact Or.inl (Or.inr ⟨idx, by omega, rfl⟩)
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b5, tpDecode, List.getD, h2m] at hop; rcases hop with rfl | rfl
          · simp [OperandAllowed, tpEvalAddr, b5, tpDecode, tpEvalIdx, hm1, P3, P2, P1]
            exact Or.inr hi
          · simp [OperandAllowed, tpEvalAddr, b5, tpDecode, tpEvalIdx, hm1, P3, P2, P1]
            exact Or.inr ⟨k / 3, by omega, rfl, rfl⟩
        · rcases ha with ⟨_, h'⟩ | ⟨idx, hlt, rfl⟩
          · omega
          · exact Or.inl (Or.inr ⟨idx, by omega, rfl⟩))
    hb4'
  have hb5' := ramAgreeOn_mono (Q := P4) (fun a ha => by
    rcases ha with hp | ⟨i, hi, j, hj, rfl⟩
    · exact Or.inl hp
    · refine Or.inr (Or.inr ⟨i * (pos + 1) + j, ?_, ?_⟩)
      · have hc : tpCount b5 = 8 * (pos + 1) * 3 := by simp [b5, tpCount, tpProduct]
        rw [hc]
        have h1 : (i + 1) * (pos + 1) ≤ 8 * (pos + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h1; omega
      · have hd : (i * (pos + 1) + j) / (pos + 1) = i := by
          rw [Nat.mul_comm i (pos + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
        have hm : (i * (pos + 1) + j) % (pos + 1) = j := by
          rw [Nat.mul_comm i (pos + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        rw [hd, hm]) hb5
  let P5 : Addr → Prop := fun a => P4 a ∨ (∃ i < 64, a = .idx1 .att i)
  have hb6 := tpRunBlock_init b6 rom (fun _ => False) hT P4
    (fun k a => ∃ i < k, a = .idx1 .att i)
    (by intro a ⟨i, hi, _⟩; omega)
    (fun k hk => by
      refine ⟨fun op hop => ?_, fun a ha => ?_⟩
      · simp [b6, tpDecode, List.getD, Nat.mod_one] at hop; subst hop; trivial
      · rcases ha with ⟨i, hi, rfl⟩
        by_cases he : i = k
        · subst he; exact Or.inr (by simp [b6, tpDecode, List.getD, Nat.mod_one, tpEvalAddr, tpEvalIdx])
        · exact Or.inl ⟨i, by omega, rfl⟩)
    hb5'
  have hb6' := ramAgreeOn_mono (Q := P5) (fun a ha => by simpa [b6, tpCount, tpProduct] using ha) hb6
  have hb7 := tpRunBlock_preserves_agree b7 rom P5 (fun _ => False) hT
    (fun k hk op hop => by
      have hcnt : tpCount b7 = 8 * ((pos + 1) * 8) := by simp [b7, tpCount, tpProduct]
      rw [hcnt] at hk
      have hs0 : max 1 ((pos + 1) * 8) = (pos + 1) * 8 := by omega
      have hi : k / ((pos + 1) * 8) < 8 := Nat.div_lt_of_lt_mul (Nat.mul_comm 8 ((pos + 1) * 8) ▸ hk)
      have hj : (k % ((pos + 1) * 8)) / 8 < pos + 1 :=
        Nat.div_lt_of_lt_mul (by have := Nat.mod_lt k (show 0 < (pos + 1) * 8 by omega); exact Nat.mul_comm (pos + 1) 8 ▸ this)
      have hkk : (k % ((pos + 1) * 8)) % 8 < 8 := Nat.mod_lt _ (by omega)
      simp [b7, tpDecode, List.getD, Nat.mod_one] at hop
      rcases hop with rfl | rfl | rfl
      · simp [OperandAllowed, tpEvalAddr, b7, tpDecode, tpEvalIdx, hs0]
        exact Or.inr ⟨_, by omega, rfl⟩
      · simp [OperandAllowed, tpEvalAddr, b7, tpDecode, tpEvalIdx, hs0]
        exact Or.inl (Or.inr ⟨_, hi, _, hj, rfl⟩)
      · simp [OperandAllowed, tpEvalAddr, b7, tpDecode, tpEvalIdx, hs0]
        by_cases hjp : (k % ((pos + 1) * 8)) / 8 < pos
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hVC _ hjp _ (by omega))))))
        · have hjeq : (k % ((pos + 1) * 8)) / 8 = pos := by omega
          rw [hjeq]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨_, by omega, rfl⟩))))))
    hb6'
  have hb8 := tpRunBlock_preserves_agree b8 rom P5 (fun _ => False) hT
    (fun k hk op hop => by
      have hlt : k < 64 := by simp [b8, tpCount, tpProduct] at hk; omega
      simp [b8, tpDecode, List.getD, Nat.mod_one] at hop
      rcases hop with rfl | rfl
      · simp [OperandAllowed, tpEvalAddr, b8, tpDecode, tpEvalIdx]
        exact Or.inr ⟨k, hlt, rfl⟩
      · simp [OperandAllowed, tpEvalAddr, b8, tpDecode, tpEvalIdx]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨k / 8, by omega, rfl⟩)))))
    hb7
  apply ramAgreeOn_mono _ hb8
  intro a ha
  rcases ha with hp | hkc | hvc | hatt
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hp))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl hkc)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hvc)))))
  · exact Or.inr hatt

private theorem residual_block_sound (layer pos : Nat) (rom : RomFn) {t1 t2 : List Nat}
    (P : Addr → Prop)
    (hX : ∀ i < 64, P (.idx1 .x i))
    (hOut : ∀ i < 64, P (.idx1 .out i))
    {r1 r2 : RamState} (h0 : RamAgreeOn P r1 r2) :
    RamAgreeOn P
      (tpRunPlan [{ dims := [64], body := [
          { op := .add, dst := .scalar .a, args := [.addr (.idx1 .x .varI), .addr (.idx1 .out .varI)] },
          { op := .sat, dst := .idx1 .x .varI, args := [.addr (.scalar .a)] }], layer := layer, pos := pos }] r1 rom t1)
      (tpRunPlan [{ dims := [64], body := [
          { op := .add, dst := .scalar .a, args := [.addr (.idx1 .x .varI), .addr (.idx1 .out .varI)] },
          { op := .sat, dst := .idx1 .x .varI, args := [.addr (.scalar .a)] }], layer := layer, pos := pos }] r2 rom t2) := by
  have hT : TapeAgreeOn (fun _ => False) t1 t2 := fun _ h => False.elim h
  simp only [tpRunPlan, List.foldl_cons, List.foldl_nil]
  let b0 : Block := { dims := [64], body := [
      { op := .add, dst := .scalar .a, args := [.addr (.idx1 .x .varI), .addr (.idx1 .out .varI)] },
      { op := .sat, dst := .idx1 .x .varI, args := [.addr (.scalar .a)] }], layer := layer, pos := pos }
  have h := tpRunBlock_init b0 rom (fun _ => False) hT P
    (fun k a => a = .scalar .a ∧ k % 2 = 1)
    (by intro a ⟨_, h⟩; omega)
    (fun k hk => by
      have hcnt : tpCount b0 = 128 := by simp [b0, tpCount, tpProduct]
      have hlt : k / 2 < 64 := by rw [hcnt] at hk; omega
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h0m | h1m
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, List.getD, h0m] at hop; rcases hop with rfl | rfl
          · exact Or.inl (hX (k / 2) hlt)
          · exact Or.inl (hOut (k / 2) hlt)
        · rcases ha with ⟨rfl, _⟩
          exact Or.inr (by simp [b0, tpDecode, List.getD, h0m, tpEvalAddr])
      · refine ⟨fun op hop => ?_, fun a ⟨_, h'⟩ => by omega⟩
        simp [b0, tpDecode, List.getD, h1m] at hop; subst hop
        exact Or.inr ⟨rfl, h1m⟩)
    h0
  exact ramAgreeOn_mono (fun a ha => Or.inl ha) h

private theorem swiglu_block_sound (layer pos : Nat) (rom : RomFn) {t1 t2 : List Nat}
    (P : Addr → Prop)
    (hG : ∀ i < 172, P (.idx1 .gate i))
    (hU : ∀ i < 172, P (.idx1 .up i))
    {r1 r2 : RamState} (h0 : RamAgreeOn P r1 r2) :
    RamAgreeOn P
      (tpRunPlan [{ dims := [172], body := [
          { op := .abs, dst := .scalar .a, args := [.addr (.idx1 .gate .varI)] },
          { op := .lut, dst := .scalar .e, args := [.addr (.scalar .a)] },
          { op := .signSelect, dst := .scalar .a, args := [.addr (.idx1 .gate .varI), .addr (.scalar .e), .imm 1073741824] },
          { op := .mul, dst := .scalar .b, args := [.addr (.idx1 .gate .varI), .addr (.idx1 .up .varI)] },
          { op := .mul, dst := .scalar .b, args := [.addr (.scalar .b), .addr (.scalar .a)] },
          { op := .add, dst := .scalar .a, args := [.imm 1073741824, .addr (.scalar .e)] },
          { op := .mul, dst := .scalar .a, args := [.addr (.scalar .a), .imm 256] },
          { op := .div, dst := .scalar .b, args := [.addr (.scalar .b), .addr (.scalar .a)] },
          { op := .sat, dst := .idx1 .gate .varI, args := [.addr (.scalar .b)] }], layer := layer, pos := pos }] r1 rom t1)
      (tpRunPlan [{ dims := [172], body := [
          { op := .abs, dst := .scalar .a, args := [.addr (.idx1 .gate .varI)] },
          { op := .lut, dst := .scalar .e, args := [.addr (.scalar .a)] },
          { op := .signSelect, dst := .scalar .a, args := [.addr (.idx1 .gate .varI), .addr (.scalar .e), .imm 1073741824] },
          { op := .mul, dst := .scalar .b, args := [.addr (.idx1 .gate .varI), .addr (.idx1 .up .varI)] },
          { op := .mul, dst := .scalar .b, args := [.addr (.scalar .b), .addr (.scalar .a)] },
          { op := .add, dst := .scalar .a, args := [.imm 1073741824, .addr (.scalar .e)] },
          { op := .mul, dst := .scalar .a, args := [.addr (.scalar .a), .imm 256] },
          { op := .div, dst := .scalar .b, args := [.addr (.scalar .b), .addr (.scalar .a)] },
          { op := .sat, dst := .idx1 .gate .varI, args := [.addr (.scalar .b)] }], layer := layer, pos := pos }] r2 rom t2) := by
  have hT : TapeAgreeOn (fun _ => False) t1 t2 := fun _ h => False.elim h
  simp only [tpRunPlan, List.foldl_cons, List.foldl_nil]
  let b0 : Block := { dims := [172], body := [
      { op := .abs, dst := .scalar .a, args := [.addr (.idx1 .gate .varI)] },
      { op := .lut, dst := .scalar .e, args := [.addr (.scalar .a)] },
      { op := .signSelect, dst := .scalar .a, args := [.addr (.idx1 .gate .varI), .addr (.scalar .e), .imm 1073741824] },
      { op := .mul, dst := .scalar .b, args := [.addr (.idx1 .gate .varI), .addr (.idx1 .up .varI)] },
      { op := .mul, dst := .scalar .b, args := [.addr (.scalar .b), .addr (.scalar .a)] },
      { op := .add, dst := .scalar .a, args := [.imm 1073741824, .addr (.scalar .e)] },
      { op := .mul, dst := .scalar .a, args := [.addr (.scalar .a), .imm 256] },
      { op := .div, dst := .scalar .b, args := [.addr (.scalar .b), .addr (.scalar .a)] },
      { op := .sat, dst := .idx1 .gate .varI, args := [.addr (.scalar .b)] }], layer := layer, pos := pos }
  have h := tpRunBlock_init b0 rom (fun _ => False) hT P
    (fun k a =>
      (a = .scalar .a ∧ (k % 9 = 1 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨ k % 9 = 6 ∨ k % 9 = 7)) ∨
      (a = .scalar .e ∧ (k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨ k % 9 = 5)) ∨
      (a = .scalar .b ∧ (k % 9 = 4 ∨ k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8)))
    (by intro a h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
    (fun k hk => by
      have hcnt : tpCount b0 = 172 * 9 := by simp [b0, tpCount, tpProduct]
      have hlt : k / 9 < 172 := by rw [hcnt] at hk; omega
      have hmod : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨
                  k % 9 = 4 ∨ k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
      rcases hmod with hm | hm | hm | hm | hm | hm | hm | hm | hm
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, hm] at hop; subst hop; exact Or.inl (hG (k / 9) hlt)
        · rcases ha with ⟨rfl, _⟩ | ⟨_, h'⟩ | ⟨_, h'⟩
          · exact Or.inr (by simp [b0, tpDecode, hm, tpEvalAddr])
          · omega
          · omega
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, hm] at hop; subst hop; exact Or.inr (Or.inl ⟨rfl, by omega⟩)
        · rcases ha with ⟨_, h'⟩ | ⟨rfl, _⟩ | ⟨_, h'⟩
          · omega
          · exact Or.inr (by simp [b0, tpDecode, hm, tpEvalAddr])
          · omega
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, hm] at hop; rcases hop with rfl | rfl | rfl
          · exact Or.inl (hG (k / 9) hlt)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
          · trivial
        · rcases ha with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h'⟩
          · exact Or.inr (by simp [b0, tpDecode, hm, tpEvalAddr])
          · exact Or.inl (Or.inr (Or.inl ⟨rfl, by omega⟩))
          · omega
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, hm] at hop; rcases hop with rfl | rfl
          · exact Or.inl (hG (k / 9) hlt)
          · exact Or.inl (hU (k / 9) hlt)
        · rcases ha with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl (Or.inl ⟨rfl, by omega⟩)
          · exact Or.inl (Or.inr (Or.inl ⟨rfl, by omega⟩))
          · exact Or.inr (by simp [b0, tpDecode, hm, tpEvalAddr])
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, hm] at hop; rcases hop with rfl | rfl
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
          · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
        · rcases ha with ⟨_, h'⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · omega
          · exact Or.inl (Or.inr (Or.inl ⟨rfl, by omega⟩))
          · exact Or.inr (by simp [b0, tpDecode, hm, tpEvalAddr])
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, hm] at hop; rcases hop with rfl | rfl
          · trivial
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
        · rcases ha with ⟨rfl, _⟩ | ⟨_, h'⟩ | ⟨rfl, _⟩
          · exact Or.inr (by simp [b0, tpDecode, hm, tpEvalAddr])
          · omega
          · exact Or.inl (Or.inr (Or.inr ⟨rfl, by omega⟩))
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, hm] at hop; rcases hop with rfl | rfl
          · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
          · trivial
        · rcases ha with ⟨rfl, _⟩ | ⟨_, h'⟩ | ⟨rfl, _⟩
          · exact Or.inr (by simp [b0, tpDecode, hm, tpEvalAddr])
          · omega
          · exact Or.inl (Or.inr (Or.inr ⟨rfl, by omega⟩))
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, hm] at hop; rcases hop with rfl | rfl
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
          · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
        · rcases ha with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨rfl, _⟩
          · omega
          · omega
          · exact Or.inr (by simp [b0, tpDecode, hm, tpEvalAddr])
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b0, tpDecode, hm] at hop; subst hop; exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
        · rcases ha with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> omega)
    h0
  exact ramAgreeOn_mono (fun a ha => Or.inl ha) h

theorem tpLayer_sound (ell pos : Nat) (hell : ell < 5) (rom : RomFn) {t1 t2 : List Nat}
    {r1 r2 : RamState}
    (h0 : RamAgreeOn (fun a => KvPartial pos ell a ∨ (∃ i < 64, a = .idx1 .x i)) r1 r2) :
    RamAgreeOn (fun a => KvPartial pos (ell + 1) a ∨ (∃ i < 64, a = .idx1 .x i))
      (tpRunPlan (tpLayer ell pos) r1 rom t1)
      (tpRunPlan (tpLayer ell pos) r2 rom t2) := by
  let P0 : Addr → Prop := fun a => KvPartial pos ell a ∨ (∃ i < 64, a = .idx1 .x i)
  unfold tpLayer
  simp only [tpRunPlan_append]
  have h1 := tpRms_sound .an .x 64 ell pos (by decide) rom (t1 := t1) (t2 := t2) P0 (fun i hi => Or.inr ⟨i, hi, rfl⟩) h0
  have h2 := tpProject_sound .wq .n .q 64 64 256 ell pos (by decide) (by decide) rom (t1 := t1) (t2 := t2) _
    (fun j hj => Or.inr ⟨j, hj, rfl⟩) h1
  have h3 := tpProject_sound .wk .n .k 32 64 256 ell pos (by decide) (by decide) rom (t1 := t1) (t2 := t2) _
    (fun j hj => Or.inl (Or.inr ⟨j, hj, rfl⟩)) h2
  have h4 := tpProject_sound .wv .n .v 32 64 512 ell pos (by decide) (by decide) rom (t1 := t1) (t2 := t2) _
    (fun j hj => Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩))) h3
  have h5 := tpRope_sound .q 32 ell pos (by decide) rom (t1 := t1) (t2 := t2) _
    (fun i hi => Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))) h4
  have h6 := tpRope_sound .k 16 ell pos (by decide) rom (t1 := t1) (t2 := t2) _
    (fun i hi => Or.inl (Or.inr ⟨i, hi, rfl⟩)) h5
  have h7 := tpAttend_sound ell pos rom (t1 := t1) (t2 := t2) _
    (fun i hi => Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩)))
    (fun i hi => Or.inl (Or.inr ⟨i, hi, rfl⟩))
    (fun i hi => Or.inr ⟨i, hi, rfl⟩)
    (fun j hj i hi => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hell, hi, Or.inl hj⟩)))))
    (fun j hj i hi => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hell, hi, Or.inl hj⟩)))))
    h6
  let P_next : Addr → Prop := fun a => KvPartial pos (ell + 1) a ∨ (∃ i < 64, a = .idx1 .x i)
  have h7' := ramAgreeOn_mono (Q := fun a => P_next a ∨ ∃ i < 64, a = .idx1 .att i) (fun a ha => by
    rcases ha with (hk | hx) | hatt
    · cases a with
      | idx3 bk e p i =>
        cases bk with
        | kc =>
          rcases hk with ⟨he, hi, hlt | ⟨rfl, hle⟩⟩
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨he, hi, Or.inl hlt⟩)))))
          · by_cases hEq : e = ell
            · subst hEq; exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨he, hi, Or.inr ⟨rfl, by omega⟩⟩)))))
        | vc =>
          rcases hk with ⟨he, hi, hlt | ⟨rfl, hle⟩⟩
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨he, hi, Or.inl hlt⟩)))))
          · by_cases hEq : e = ell
            · subst hEq; exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨he, hi, Or.inr ⟨rfl, by omega⟩⟩)))))
        | _ => exact False.elim hk
      | _ => exact False.elim hk
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
    · exact Or.inr (Or.inr (Or.inr hatt))) h7
  have h8 := tpProject_sound .wo .att .out 64 64 512 ell pos (by decide) (by decide) rom (t1 := t1) (t2 := t2) _
    (fun j hj => Or.inr ⟨j, hj, rfl⟩) h7'
  have h9 := residual_block_sound ell pos rom (t1 := t1) (t2 := t2) _
    (fun i hi => Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩)))
    (fun i hi => Or.inr ⟨i, hi, rfl⟩) h8
  have h9' := ramAgreeOn_mono (Q := P_next) (fun a ha => Or.inl (Or.inl ha)) h9
  have h10 := tpRms_sound .fn .x 64 ell pos (by decide) rom (t1 := t1) (t2 := t2) P_next (fun i hi => Or.inr ⟨i, hi, rfl⟩) h9'
  have h11 := tpProject_sound .w1 .n .gate 172 64 512 ell pos (by decide) (by decide) rom (t1 := t1) (t2 := t2) _
    (fun j hj => Or.inr ⟨j, hj, rfl⟩) h10
  have h12 := tpProject_sound .w3 .n .up 172 64 512 ell pos (by decide) (by decide) rom (t1 := t1) (t2 := t2) _
    (fun j hj => Or.inl (Or.inr ⟨j, hj, rfl⟩)) h11
  have h13 := swiglu_block_sound ell pos rom (t1 := t1) (t2 := t2) _
    (fun i hi => Or.inl (Or.inr ⟨i, hi, rfl⟩))
    (fun i hi => Or.inr ⟨i, hi, rfl⟩) h12
  have h14 := tpProject_sound .w2 .gate .out 64 172 512 ell pos (by decide) (by decide) rom (t1 := t1) (t2 := t2) _
    (fun j hj => Or.inl (Or.inr ⟨j, hj, rfl⟩)) h13
  have h15 := residual_block_sound ell pos rom (t1 := t1) (t2 := t2) _
    (fun i hi => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩)))))
    (fun i hi => Or.inr ⟨i, hi, rfl⟩) h14
  exact ramAgreeOn_mono (fun a ha => Or.inl (Or.inl (Or.inl (Or.inl ha)))) h15

theorem tpLayers_sound (r pos : Nat) (hr : r ≤ 5) (rom : RomFn) {t1 t2 : List Nat}
    {r1 r2 : RamState}
    (h0 : RamAgreeOn (fun a => KvPartial pos (5 - r) a ∨ (∃ i < 64, a = .idx1 .x i)) r1 r2) :
    RamAgreeOn (fun a => KvPartial pos 5 a ∨ (∃ i < 64, a = .idx1 .x i))
      (tpRunPlan (tpLayers r pos) r1 rom t1)
      (tpRunPlan (tpLayers r pos) r2 rom t2) := by
  induction r generalizing r1 r2 with
  | zero => simpa [tpLayers, tpRunPlan] using h0
  | succ r ih =>
    unfold tpLayers
    rw [tpRunPlan_append, tpRunPlan_append]
    have hstep := tpLayer_sound (5 - (r + 1)) pos (by omega) rom (t1 := t1) (t2 := t2) h0
    have heq : 5 - (r + 1) + 1 = 5 - r := by omega
    rw [heq] at hstep
    exact ih (by omega) hstep

theorem tpPosition_sound (pos : Nat) (rom : RomFn) {t1 t2 : List Nat}
    (htape : t1.getD pos 0 = t2.getD pos 0)
    {r1 r2 : RamState} (h0 : RamAgreeOn (KvBefore pos) r1 r2) :
    RamAgreeOn (LiveCacheAddr (pos + 1))
      (tpRunPlan (tpPosition pos) r1 rom t1)
      (tpRunPlan (tpPosition pos) r2 rom t2) := by
  have hT : TapeAgreeOn (fun p => p = pos) t1 t2 := fun p hp => hp ▸ htape
  unfold tpPosition
  rw [tpRunPlan_append, tpRunPlan_append]
  simp only [tpRunPlan, List.foldl_cons, List.foldl_nil]
  let b0 : Block := { dims := [], body := [{ op := .copy, dst := .scalar .token, args := [.addr (.idx1 .tape .varPos)] }], layer := 0, pos := pos }
  let b1 : Block := { dims := [64], body := [{ op := .embed, dst := .idx1 .x .varI, args := [.addr (.scalar .token), .idx .varI] }], layer := 0, pos := pos }
  have hb0 := tpRunBlock_init b0 rom (fun p => p = pos) hT (KvBefore pos)
    (fun k a => k > 0 ∧ a = .scalar .token) (by intro a h; omega)
    (fun k hk => by
      have hk0 : k = 0 := by simp [b0, tpCount, tpProduct] at hk; omega
      subst hk0
      refine ⟨fun op hop => ?_, fun a ha => Or.inr (by simp [b0, tpDecode, tpEvalAddr, ha.2])⟩
      simp [b0, tpDecode] at hop; subst hop
      simp [OperandAllowed, tpEvalAddr, b0, tpDecode, tpEvalIdx])
    h0
  have hb0' := ramAgreeOn_mono (Q := fun a => KvBefore pos a ∨ a = .scalar .token)
    (fun a ha => by rcases ha with hp | rfl; exact Or.inl hp; exact Or.inr ⟨by simp [b0, tpCount, tpProduct], rfl⟩) hb0
  have hb1 := tpRunBlock_init b1 rom (fun p => p = pos) hT (fun a => KvBefore pos a ∨ a = .scalar .token)
    (fun k a => ∃ i < k, a = .idx1 .x i) (by intro a ⟨i, hi, _⟩; omega)
    (fun k hk => by
      refine ⟨fun op hop => ?_, fun a ha => ?_⟩
      · simp [b1, tpDecode, List.getD, Nat.mod_one] at hop; rcases hop with rfl | rfl
        · exact Or.inl (Or.inr rfl)
        · trivial
      · rcases ha with ⟨i, hi, rfl⟩
        by_cases he : i = k
        · subst he; exact Or.inr (by simp [b1, tpDecode, List.getD, Nat.mod_one, tpEvalAddr, tpEvalIdx])
        · exact Or.inl ⟨i, by omega, rfl⟩)
    hb0'
  have hb1' := ramAgreeOn_mono (Q := fun a => KvPartial pos (5 - 5) a ∨ ∃ i < 64, a = .idx1 .x i)
    (fun a ha => by
      rcases ha with hk | hx
      · exact Or.inl (Or.inl ((kvPartial_zero pos a).mp hk))
      · exact Or.inr (by simpa [b1, tpCount, tpProduct] using hx)) hb1
  have hlayers := tpLayers_sound 5 pos (Nat.le_refl 5) rom (t1 := t1) (t2 := t2) hb1'
  apply ramAgreeOn_mono _ hlayers
  intro a ha
  cases a with
  | idx3 bk ell p i =>
    cases bk with
    | kc => exact Or.inl ((kvPartial_five pos _).mpr ha)
    | vc => exact Or.inl ((kvPartial_five pos _).mpr ha)
    | _ => exact False.elim ha
  | idx1 bk i =>
    cases bk with
    | x => exact Or.inr ⟨i, ha.2, rfl⟩
    | _ => exact False.elim ha
  | _ => exact False.elim ha

theorem tpHead_sound (pos : Nat) (rom : RomFn) {t1 t2 : List Nat}
    {r1 r2 : RamState} (h0 : RamAgreeOn (LiveCacheAddr (pos + 1)) r1 r2) :
    RamAgreeOn (fun a => LiveCacheAddr (pos + 1) a ∨ a = .scalar .winner)
      (tpRunPlan (tpHead pos) r1 rom t1)
      (tpRunPlan (tpHead pos) r2 rom t2) := by
  have hT : TapeAgreeOn (fun _ => False) t1 t2 := fun _ h => False.elim h
  unfold tpHead
  rw [tpRunPlan_append, tpRunPlan_append]
  have h1 := tpRms_sound .final .x 64 0 pos (by decide) rom (t1 := t1) (t2 := t2)
    (LiveCacheAddr (pos + 1)) (fun i hi => ⟨by omega, hi⟩) h0
  simp only [tpRunPlan, List.foldl_cons, List.foldl_nil]
  let b0 : Block := { dims := [512], body := [{ op := .copy, dst := .idx1 .logit .varI, args := [.imm 0] }], layer := 0, pos := pos }
  let b1 : Block := { dims := [512, 64], body := [{ op := .mac, dst := .idx1 .logit .varI, args := [.addr (.idx1 .logit .varI), .addr (.rom .emb (.const 0) .varI .varJ), .addr (.idx1 .n .varJ)] }], layer := 0, pos := pos }
  let b2 : Block := { dims := [], body := [
      { op := .copy, dst := .scalar .best, args := [.addr (.idx1 .logit (.const 0))] },
      { op := .copy, dst := .scalar .winner, args := [.imm 0] }], layer := 0, pos := pos }
  let b3 : Block := { dims := [512], body := [
      { op := .winner, dst := .scalar .winner, args := [.addr (.idx1 .logit .varI), .addr (.scalar .best), .idx .varI, .addr (.scalar .winner)] },
      { op := .max, dst := .scalar .best, args := [.addr (.scalar .best), .addr (.idx1 .logit .varI)] }], layer := 0, pos := pos }
  let P1 : Addr → Prop := fun a => LiveCacheAddr (pos + 1) a ∨ ∃ i < 64, a = .idx1 .n i
  let P2 : Addr → Prop := fun a => P1 a ∨ ∃ i < 512, a = .idx1 .logit i
  let P3 : Addr → Prop := fun a => P2 a ∨ a = .scalar .best ∨ a = .scalar .winner
  have h2 := tpRunBlock_init b0 rom (fun _ => False) hT P1
    (fun k a => ∃ i < k, a = .idx1 .logit i) (by intro a ⟨i, hi, _⟩; omega)
    (fun k hk => by
      refine ⟨fun op hop => ?_, fun a ha => ?_⟩
      · simp [b0, tpDecode, List.getD, Nat.mod_one] at hop; subst hop; trivial
      · rcases ha with ⟨i, hi, rfl⟩
        by_cases he : i = k
        · subst he; exact Or.inr (by simp [b0, tpDecode, List.getD, Nat.mod_one, tpEvalAddr, tpEvalIdx])
        · exact Or.inl ⟨i, by omega, rfl⟩)
    h1
  have h2' := ramAgreeOn_mono (Q := P2) (fun a ha => by simpa [b0, tpCount, tpProduct] using ha) h2
  have h3 := tpRunBlock_preserves_agree b1 rom P2 (fun _ => False) hT
    (fun k hk op hop => by
      have hcnt : tpCount b1 = 512 * 64 := by simp [b1, tpCount, tpProduct]
      rw [hcnt] at hk
      simp [b1, tpDecode, List.getD, Nat.mod_one] at hop
      rcases hop with rfl | rfl | rfl
      · simp [OperandAllowed, tpEvalAddr, b1, tpDecode, tpEvalIdx]
        exact Or.inr ⟨k / 64, by omega, rfl⟩
      · simp [OperandAllowed, tpEvalAddr]
      · simp [OperandAllowed, tpEvalAddr, b1, tpDecode, tpEvalIdx]
        exact Or.inl (Or.inr ⟨k % 64, by omega, rfl⟩))
    h2'
  have h4 := tpRunBlock_init b2 rom (fun _ => False) hT P2
    (fun k a => (k > 0 ∧ a = .scalar .best) ∨ (k > 1 ∧ a = .scalar .winner))
    (by intro a h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega)
    (fun k hk => by
      have hk2 : k = 0 ∨ k = 1 := by simp [b2, tpCount, tpProduct] at hk; omega
      rcases hk2 with rfl | rfl
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b2, tpDecode] at hop; subst hop
          exact Or.inl (Or.inr ⟨0, by omega, rfl⟩)
        · rcases ha with ⟨_, rfl⟩ | ⟨h', _⟩
          · exact Or.inr (by simp [b2, tpDecode, tpEvalAddr])
          · omega
      · refine ⟨fun op hop => ?_, fun a ha => ?_⟩
        · simp [b2, tpDecode] at hop; subst hop; trivial
        · rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inl (Or.inl ⟨by omega, rfl⟩)
          · exact Or.inr (by simp [b2, tpDecode, tpEvalAddr]))
    h3
  have h4' := ramAgreeOn_mono (Q := P3) (fun a ha => by
    have hc : tpCount b2 = 2 := by simp [b2, tpCount, tpProduct]
    rw [hc]
    rcases ha with hp | rfl | rfl
    · exact Or.inl hp
    · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨by omega, rfl⟩)) h4
  have h5 := tpRunBlock_preserves_agree b3 rom P3 (fun _ => False) hT
    (fun k hk op hop => by
      have hcnt : tpCount b3 = 1024 := by simp [b3, tpCount, tpProduct]
      have hlt : k / 2 < 512 := by rw [hcnt] at hk; omega
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h0m | h1m
      · simp [b3, tpDecode, h0m] at hop; rcases hop with rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inr ⟨k / 2, hlt, rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · trivial
        · exact Or.inr (Or.inr rfl)
      · simp [b3, tpDecode, h1m] at hop; rcases hop with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨k / 2, hlt, rfl⟩))
    h4'
  apply ramAgreeOn_mono _ h5
  intro a ha
  rcases ha with hl | rfl
  · exact Or.inl (Or.inl (Or.inl hl))
  · exact Or.inr (Or.inr rfl)

/-- Frame property of `tpHead`: `tpHead` NEVER writes `x`, `kc`, or `vc`, so it preserves
    `LiveCacheAddr` unchanged! -/
theorem tpHead_preserves_liveCache (pos : Nat) (rom : RomFn) (tape : List Nat) (r : RamState) :
    RamAgreeOn (LiveCacheAddr (pos + 1)) (tpRunPlan (tpHead pos) r rom tape) r := by
  have hblk : ∀ (blk : Block) (r0 : RamState),
      (∀ ins ∈ blk.body, match ins.dst with
        | .idx3 .kc _ _ _ | .idx3 .vc _ _ _ | .idx1 .x _ => False
        | _ => True) →
      RamAgreeOn (LiveCacheAddr (pos + 1)) (tpRunBlockAux blk rom tape (tpCount blk) r0) r0 := by
    intro blk r0 hbody
    apply tpRunBlock_frame blk rom tape (LiveCacheAddr (pos + 1))
    intro k hk hlive
    unfold tpDecode at hlive
    dsimp only at hlive
    have hmem : blk.body.getD (k % max 1 blk.body.length) { op := .copy, dst := .scalar .a, args := [.imm 0] } ∈ blk.body := by
      cases hbl : blk.body with
      | nil => simp [tpCount, hbl] at hk
      | cons x xs =>
        have hlt : k % max 1 (x :: xs).length < (x :: xs).length := by
          have : max 1 (x :: xs).length = (x :: xs).length := by simp
          rw [this]; exact Nat.mod_lt k (by simp)
        simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
    generalize blk.body.getD (k % max 1 blk.body.length) { op := .copy, dst := .scalar .a, args := [.imm 0] } = ins at hmem hlive
    have hok := hbody ins hmem
    cases hdst : ins.dst with
    | rom _ _ _ _ => rw [hdst] at hlive; exact hlive
    | scalar _ => rw [hdst] at hlive; exact hlive
    | idx1 bk _ =>
      rw [hdst] at hlive hok
      cases bk <;> first | exact hlive | exact hok
    | idx2 _ _ _ => rw [hdst] at hlive; exact hlive
    | idx3 bk _ _ _ =>
      rw [hdst] at hlive hok
      cases bk <;> first | exact hlive | exact hok
  have hplan : ∀ (blks : List Block) (r0 : RamState),
      (∀ blk ∈ blks, ∀ ins ∈ blk.body, match ins.dst with
        | .idx3 .kc _ _ _ | .idx3 .vc _ _ _ | .idx1 .x _ => False
        | _ => True) →
      RamAgreeOn (LiveCacheAddr (pos + 1)) (tpRunPlan blks r0 rom tape) r0 := by
    intro blks
    induction blks with
    | nil => intro r0 _ a _; rfl
    | cons b bs ih =>
      intro r0 hall
      simp only [tpRunPlan, List.foldl_cons]
      have h1 := hblk b r0 (hall b (by simp))
      have h2 := ih (tpRunBlockAux b rom tape (tpCount b) r0) (fun blk hb => hall blk (by simp [hb]))
      intro a ha
      change tpRunPlan bs (tpRunBlockAux b rom tape (tpCount b) r0) rom tape a = r0 a
      rw [h2 a ha, h1 a ha]
  apply hplan (tpHead pos) r
  intro blk hblk ins hins
  simp only [tpHead, tpRms, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hblk
  rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
     rcases hins with rfl | rfl | rfl | rfl <;> trivial)

/-! ## Prefix Plan Decomposition & Incremental-Equals-Fresh Theorem -/

def tpPrefixPlan (start : Nat) : Nat → List Block
  | 0 => []
  | r + 1 => tpPosition start ++ tpPrefixPlan (start + 1) r

theorem tpPrefixPlan_add (start a b : Nat) :
    tpPrefixPlan start (a + b) = tpPrefixPlan start a ++ tpPrefixPlan (start + a) b := by
  induction a generalizing start with
  | zero => simp [tpPrefixPlan]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [tpPrefixPlan, List.append_assoc]
    rw [ih (start + 1)]
    have h2 : start + 1 + a = start + (a + 1) := by omega
    rw [h2]

theorem tpPlan_eq_prefix_append_head (start n : Nat) :
    tpPlan start n = tpPrefixPlan start n ++ tpHead (start + n - 1) := by
  induction n generalizing start with
  | zero => simp [tpPlan, tpPrefixPlan]
  | succ n ih =>
    simp only [tpPlan, tpPrefixPlan, List.append_assoc]
    rw [ih (start + 1)]
    have h : start + 1 + n - 1 = start + (n + 1) - 1 := by omega
    rw [h]

theorem tpPrefixPlan_sound (start n : Nat) (rom : RomFn) {t1 t2 : List Nat}
    (htape : TapeAgreeOn (fun p => start ≤ p ∧ p < start + n) t1 t2)
    {r1 r2 : RamState} (h0 : RamAgreeOn (LiveCacheAddr start) r1 r2) :
    RamAgreeOn (LiveCacheAddr (start + n))
      (tpRunPlan (tpPrefixPlan start n) r1 rom t1)
      (tpRunPlan (tpPrefixPlan start n) r2 rom t2) := by
  induction n generalizing start r1 r2 with
  | zero => simpa [tpPrefixPlan, tpRunPlan] using h0
  | succ n ih =>
    simp only [tpPrefixPlan, tpRunPlan_append]
    have hkv0 : RamAgreeOn (KvBefore start) r1 r2 := by
      apply ramAgreeOn_mono _ h0
      intro a ha; cases a with
      | idx3 bk e p i => cases bk <;> exact ha
      | _ => exact False.elim ha
    have hpos := tpPosition_sound start rom (htape start ⟨Nat.le_refl _, by omega⟩) hkv0
    have hres := ih (start + 1) (fun p hp => htape p ⟨by omega, by omega⟩) hpos
    have heq : start + 1 + n = start + (n + 1) := by omega
    rw [heq] at hres
    exact hres

theorem incremental_plan_matches_fresh (rom : RomFn) (tape : List Nat) (ht : 0 < tape.length)
    (cached : Nat) (hc : cached ≤ tape.length) (ram : RamState)
    (hcache : RamAgreeOn (LiveCacheAddr cached) ram
        (tpRunPlan (tpPrefixPlan 0 cached) RamState.empty rom tape)) :
    let ramInc := tpRunPlan (tpPlan cached (tape.length - cached)) ram rom tape
    let ramFreshPrefix := tpRunPlan (tpPrefixPlan 0 tape.length) RamState.empty rom tape
    (ramInc (.scalar .winner)).toNat = tpGreedy rom tape ∧
    RamAgreeOn (LiveCacheAddr tape.length) ramInc ramFreshPrefix := by
  dsimp only
  let rem := tape.length - cached
  have hsum : cached + rem = tape.length := by omega
  have hsplit : tpPrefixPlan 0 tape.length = tpPrefixPlan 0 cached ++ tpPrefixPlan cached rem := by
    have := tpPrefixPlan_add 0 cached rem
    simpa [hsum] using this
  have hpref : RamAgreeOn (LiveCacheAddr tape.length)
      (tpRunPlan (tpPrefixPlan cached rem) ram rom tape)
      (tpRunPlan (tpPrefixPlan 0 tape.length) RamState.empty rom tape) := by
    rw [hsplit, tpRunPlan_append]
    have h := tpPrefixPlan_sound cached rem rom (t1 := tape) (t2 := tape) (fun _ _ => rfl) hcache
    simpa [hsum] using h
  have hhead : RamAgreeOn (fun a => LiveCacheAddr tape.length a ∨ a = .scalar .winner)
      (tpRunPlan (tpHead (tape.length - 1)) (tpRunPlan (tpPrefixPlan cached rem) ram rom tape) rom tape)
      (tpRunPlan (tpHead (tape.length - 1)) (tpRunPlan (tpPrefixPlan 0 tape.length) RamState.empty rom tape) rom tape) := by
    have h := tpHead_sound (tape.length - 1) rom (t1 := tape) (t2 := tape)
      (by simpa [Nat.sub_add_cancel ht] using hpref)
    simpa [Nat.sub_add_cancel ht] using h
  have hincEq : tpRunPlan (tpPlan cached rem) ram rom tape =
      tpRunPlan (tpHead (tape.length - 1)) (tpRunPlan (tpPrefixPlan cached rem) ram rom tape) rom tape := by
    rw [tpPlan_eq_prefix_append_head, hsum, tpRunPlan_append]
  have hfreshEq : tpRunPlan (tpPlan 0 tape.length) RamState.empty rom tape =
      tpRunPlan (tpHead (tape.length - 1)) (tpRunPlan (tpPrefixPlan 0 tape.length) RamState.empty rom tape) rom tape := by
    rw [tpPlan_eq_prefix_append_head, Nat.zero_add, tpRunPlan_append]
  constructor
  · unfold tpGreedy tpRead
    rw [hincEq, hfreshEq]
    exact congrArg Int.toNat (hhead (.scalar .winner) (Or.inr rfl))
  · rw [hincEq]
    have hframe := tpHead_preserves_liveCache (tape.length - 1) rom tape
      (tpRunPlan (tpPrefixPlan 0 tape.length) RamState.empty rom tape)
    rw [Nat.sub_add_cancel ht] at hframe
    intro a ha
    rw [hhead a (Or.inl ha), hframe a ha]

/-! ## Cycle-Level `tpCycle` / `tpEngine` Invariant and Main Theorem -/

def tpRunRemainder (plan : List Block) (index : Nat) (ram : RamState) (rom : RomFn) (tape : List Nat) :
    RamState :=
  match plan with
  | [] => ram
  | blk :: rest =>
    tpRunPlan rest (tpRunBlockFrom blk rom tape index (tpCount blk - index) ram) rom tape

theorem tpRunRemainder_zero (plan : List Block) (ram : RamState) (rom : RomFn) (tape : List Nat) :
    tpRunRemainder plan 0 ram rom tape = tpRunPlan plan ram rom tape := by
  cases plan with
  | nil => rfl
  | cons blk rest =>
    simp only [tpRunRemainder, tpRunPlan, List.foldl_cons, Nat.sub_zero]
    rw [tpRunBlockAux_eq_from blk rom tape (tpCount blk) (Nat.le_refl _), Nat.sub_self]

private theorem tpPlan_blocks_nonempty (start n : Nat) :
    ∀ blk ∈ tpPlan start n, tpCount blk > 0 := by
  have hRms : ∀ g i w l p, w > 0 → ∀ b ∈ tpRms g i w l p, tpCount b > 0 := by
    intro g i w l p hw b hb
    simp [tpRms] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp [tpCount, tpProduct] <;> omega
  have hProj : ∀ w s d r c div l p, r > 0 → c > 0 → ∀ b ∈ tpProject w s d r c div l p, tpCount b > 0 := by
    intro w s d r c div l p hr hc b hb
    simp [tpProject] at hb
    rcases hb with rfl | rfl | rfl
    · simp [tpCount, tpProduct]; omega
    · simp [tpCount, tpProduct]; exact Nat.mul_pos hr hc
    · simp [tpCount, tpProduct]; omega
  have hRope : ∀ s m l p, m > 0 → ∀ b ∈ tpRope s m l p, tpCount b > 0 := by
    intro s m l p hm b hb; simp [tpRope] at hb; subst hb; simp [tpCount, tpProduct]; omega
  have hAtt : ∀ l p, ∀ b ∈ tpAttend l p, tpCount b > 0 := by
    intro l p b hb
    simp [tpAttend] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [tpCount, tpProduct] <;> omega
  have hLayer : ∀ l p, ∀ b ∈ tpLayer l p, tpCount b > 0 := by
    intro l p b hb
    simp only [tpLayer, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with (((((((((((((hb | hb) | hb) | hb) | hb) | hb) | hb) | hb) | rfl) | hb) | hb) | hb) | rfl) | hb) | rfl
    · exact hRms _ _ _ _ _ (by omega) _ hb
    · exact hProj _ _ _ _ _ _ _ _ (by omega) (by omega) _ hb
    · exact hProj _ _ _ _ _ _ _ _ (by omega) (by omega) _ hb
    · exact hProj _ _ _ _ _ _ _ _ (by omega) (by omega) _ hb
    · exact hRope _ _ _ _ (by omega) _ hb
    · exact hRope _ _ _ _ (by omega) _ hb
    · exact hAtt _ _ _ hb
    · exact hProj _ _ _ _ _ _ _ _ (by omega) (by omega) _ hb
    · simp [tpCount, tpProduct]
    · exact hRms _ _ _ _ _ (by omega) _ hb
    · exact hProj _ _ _ _ _ _ _ _ (by omega) (by omega) _ hb
    · exact hProj _ _ _ _ _ _ _ _ (by omega) (by omega) _ hb
    · simp [tpCount, tpProduct]
    · exact hProj _ _ _ _ _ _ _ _ (by omega) (by omega) _ hb
    · simp [tpCount, tpProduct]
  have hLayers : ∀ r p, ∀ b ∈ tpLayers r p, tpCount b > 0 := by
    intro r
    induction r with
    | zero => intro p b hb; cases hb
    | succ r ih =>
      intro p b hb
      simp only [tpLayers, List.mem_append] at hb
      rcases hb with hb | hb
      · exact hLayer _ _ _ hb
      · exact ih _ _ hb
  have hPos : ∀ p, ∀ b ∈ tpPosition p, tpCount b > 0 := by
    intro p b hb
    simp only [tpPosition, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with (rfl | rfl) | hb
    · simp [tpCount, tpProduct]
    · simp [tpCount, tpProduct]
    · exact hLayers 5 p b hb
  have hHead : ∀ p, ∀ b ∈ tpHead p, tpCount b > 0 := by
    intro p b hb
    simp only [tpHead, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with hb | rfl | rfl | rfl | rfl
    · exact hRms _ _ _ _ _ (by omega) _ hb
    · simp [tpCount, tpProduct]
    · simp [tpCount, tpProduct]
    · simp [tpCount, tpProduct]
    · simp [tpCount, tpProduct]
  induction n generalizing start with
  | zero => exact hHead (start - 1)
  | succ n ih =>
    intro blk hblk
    simp only [tpPlan, List.mem_append] at hblk
    rcases hblk with hblk | hblk
    · exact hPos start blk hblk
    · exact ih (start + 1) blk hblk

private theorem liveCacheAddr_zero_false (a : Addr) : ¬ LiveCacheAddr 0 a := by
  intro ha
  cases a with
  | idx3 bk _ _ _ => cases bk <;> simp [LiveCacheAddr] at ha
  | idx1 bk _ => cases bk <;> simp [LiveCacheAddr] at ha
  | _ => exact ha

def ServiceInv (rom : RomFn) (s : ServiceState) : Prop :=
  s.cached ≤ s.tape.length ∧
  match s.plan with
  | [] =>
    RamAgreeOn (LiveCacheAddr s.cached) s.ram
      (tpRunPlan (tpPrefixPlan 0 s.cached) RamState.empty rom s.tape)
  | blk :: rest =>
    0 < s.tape.length ∧
    s.index < tpCount blk ∧
    (∀ b ∈ rest, tpCount b > 0) ∧
    (s.age > 0 → s.txn = some (tpTransaction (tpDecode blk s.index) s.ram rom s.tape)) ∧
    let ramFinal := tpRunRemainder (blk :: rest) s.index s.ram rom s.tape
    (ramFinal (.scalar .winner)).toNat = tpGreedy rom s.tape ∧
    RamAgreeOn (LiveCacheAddr s.tape.length) ramFinal
      (tpRunPlan (tpPrefixPlan 0 s.tape.length) RamState.empty rom s.tape)

theorem serviceInv_tpReset (rom : RomFn) : ServiceInv rom tpReset :=
  ⟨Nat.le_refl 0, fun a ha => absurd ha (liveCacheAddr_zero_false a)⟩

theorem serviceInv_tpEngine (rom : RomFn) {s : ServiceState} (hinv : ServiceInv rom s) :
    let r := tpEngine rom s
    ServiceInv rom r.1 ∧
    (match r.2.2 with | none => True | some (tape, ans) => ans = tpGreedy rom tape) := by
  rcases hinv with ⟨hcached, hbody⟩
  cases hplan : s.plan with
  | nil =>
    simp only [tpEngine, hplan]
    exact ⟨⟨hcached, by simpa [hplan] using hbody⟩, trivial⟩
  | cons blk rest =>
    simp only [hplan] at hbody
    rcases hbody with ⟨htpos, hidx, hrestPos, htxn, hwin, hfinal⟩
    unfold tpEngine
    simp only [hplan]
    have hcurTxEq :
        (if s.age == 0 then tpTransaction (tpDecode blk s.index) s.ram rom s.tape
         else s.txn.getD { op := .copy, args := [], dst := .scalar .a, val := 0 }) =
        tpTransaction (tpDecode blk s.index) s.ram rom s.tape := by
      by_cases hage : s.age == 0
      · simp [hage]
      · have hpos : s.age > 0 := by cases ha : s.age with | zero => simp [ha] at hage | succ _ => omega
        simp [hage, htxn hpos]
    simp only [hcurTxEq]
    by_cases hlast : (s.age == tpSlot (tpTransaction (tpDecode blk s.index) s.ram rom s.tape).op - 1) = true
    · -- Final cycle of current instruction (`lastp = true`)
      simp only [hlast, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hremStep :
          tpRunRemainder (blk :: rest) s.index s.ram rom s.tape =
          tpRunRemainder (if (s.index + 1 == tpCount blk) = true then rest else blk :: rest)
            (if (s.index + 1 == tpCount blk) = true then 0 else s.index + 1)
            (s.ram.write (tpTransaction (tpDecode blk s.index) s.ram rom s.tape).dst
                         (tpTransaction (tpDecode blk s.index) s.ram rom s.tape).val) rom s.tape := by
        have hsub : tpCount blk - s.index = (tpCount blk - (s.index + 1)) + 1 := by omega
        simp only [tpRunRemainder, hsub, tpRunBlockFrom]
        by_cases heb : (s.index + 1 == tpCount blk) = true
        · have heq : s.index + 1 = tpCount blk := beq_iff_eq.mp heb
          simp only [heb, ↓reduceIte]
          rw [heq, Nat.sub_self]; simp only [tpRunBlockFrom]
          exact (tpRunRemainder_zero rest _ rom s.tape).symm
        · simp only [heb, Bool.false_eq_true, ↓reduceIte]
      by_cases hdone : ((s.index + 1 == tpCount blk) && rest.isEmpty) = true
      · -- Whole plan completes & commits (`done = true`)
        simp only [Bool.true_and, hdone, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.and_eq_true] at hdone
        have heb : (s.index + 1 == tpCount blk) = true := hdone.1
        have hrestNil : rest = [] := by
          cases rest with | nil => rfl | cons _ _ => simp at hdone
        subst hrestNil
        have hrem1 : tpRunRemainder [blk] s.index s.ram rom s.tape =
            s.ram.write (tpTransaction (tpDecode blk s.index) s.ram rom s.tape).dst
                        (tpTransaction (tpDecode blk s.index) s.ram rom s.tape).val := by
          rw [hremStep]; simp [heb, tpRunRemainder]
        have hans : (tpRead (.scalar .winner)
            (s.ram.write (tpTransaction (tpDecode blk s.index) s.ram rom s.tape).dst
                         (tpTransaction (tpDecode blk s.index) s.ram rom s.tape).val) rom s.tape).toNat =
            tpGreedy rom s.tape := by
          unfold tpRead; rw [← hrem1]; exact hwin
        refine ⟨⟨by simp [tpReply], ?_⟩, hans⟩
        simp only [tpReply, heb, ↓reduceIte]
        have hprefSame : RamAgreeOn (LiveCacheAddr s.tape.length)
            (tpRunPlan (tpPrefixPlan 0 s.tape.length) RamState.empty rom s.tape)
            (tpRunPlan (tpPrefixPlan 0 s.tape.length) RamState.empty rom
              (s.tape ++ [(tpRead (.scalar .winner)
                (s.ram.write (tpTransaction (tpDecode blk s.index) s.ram rom s.tape).dst
                             (tpTransaction (tpDecode blk s.index) s.ram rom s.tape).val) rom s.tape).toNat])) := by
          simpa only [Nat.zero_add] using tpPrefixPlan_sound 0 s.tape.length rom
            (fun p hp => (tapeAgreeOn_append_prefix s.tape.length s.tape _ (Nat.le_refl _) p (by omega)).symm)
            (fun a ha => absurd ha (liveCacheAddr_zero_false a))
        intro a ha
        rw [← hrem1, hfinal a ha, hprefSame a ha, hrem1]
      · -- Plan continues (`done = false`)
        simp only [Bool.true_and, hdone, Bool.not_false, ↓reduceIte]
        refine ⟨⟨by by_cases hage0 : s.age == 0 <;> simp [hage0, hcached], ?_⟩, trivial⟩
        by_cases heb : (s.index + 1 == tpCount blk) = true
        · cases rest with
          | nil => exfalso; apply hdone; simp [heb]
          | cons b' rs' =>
            simp only [heb, ↓reduceIte] at hremStep ⊢
            by_cases hage0 : s.age == 0 <;> simp only [hage0, ↓reduceIte, Bool.false_eq_true]
            · refine ⟨htpos, hrestPos b' (by simp), fun b hb => hrestPos b (by simp [hb]),
                      fun hgt => by omega, ?_, ?_⟩
              · rw [← hremStep]; exact hwin
              · rw [← hremStep]; exact hfinal
            · refine ⟨htpos, hrestPos b' (by simp), fun b hb => hrestPos b (by simp [hb]),
                      fun hgt => by omega, ?_, ?_⟩
              · rw [← hremStep]; exact hwin
              · rw [← hremStep]; exact hfinal
        · simp only [heb, Bool.false_eq_true, ↓reduceIte] at hremStep ⊢
          have hne : s.index + 1 ≠ tpCount blk := fun h => heb (beq_iff_eq.mpr h)
          by_cases hage0 : s.age == 0 <;> simp only [hage0, ↓reduceIte, Bool.false_eq_true]
          · refine ⟨htpos, by omega, hrestPos, fun hgt => by omega, ?_, ?_⟩
            · rw [← hremStep]; exact hwin
            · rw [← hremStep]; exact hfinal
          · refine ⟨htpos, by omega, hrestPos, fun hgt => by omega, ?_, ?_⟩
            · rw [← hremStep]; exact hwin
            · rw [← hremStep]; exact hfinal
    · -- Non-final cycle (`lastp = false`)
      have hlastF : (s.age == tpSlot (tpTransaction (tpDecode blk s.index) s.ram rom s.tape).op - 1) = false := by
        cases hc : (s.age == tpSlot (tpTransaction (tpDecode blk s.index) s.ram rom s.tape).op - 1)
        · rfl
        · exact absurd hc hlast
      simp only [hlastF, Bool.not_false, ↓reduceIte]
      refine ⟨⟨by by_cases hage0 : s.age == 0 <;> simp [hage0, hcached], ?_⟩, trivial⟩
      by_cases hage0 : s.age == 0
      · simp only [hage0, ↓reduceIte]
        refine ⟨htpos, hidx, hrestPos, fun _ => trivial, hwin, hfinal⟩
      · have hpos : s.age > 0 := by cases ha : s.age with | zero => simp [ha] at hage0 | succ _ => omega
        simp only [hage0, Bool.false_eq_true, ↓reduceIte, hplan]
        refine ⟨htpos, hidx, hrestPos, fun _ => htxn hpos, hwin, hfinal⟩

private theorem serviceInv_tpDispatch (rom : RomFn) (packet : Option (List Nat)) (edge : Nat)
    {s : ServiceState} (hinv : ServiceInv rom s) :
    let r := tpDispatch rom packet edge s
    ServiceInv rom r.1 ∧
    (match r.2.2 with | none => True | some (tape, ans) => ans = tpGreedy rom tape) := by
  unfold tpDispatch
  dsimp only
  cases hop : tpKind packet with
  | none =>
    dsimp only
    split
    · exact serviceInv_tpEngine rom hinv
    · exact ⟨hinv, trivial⟩
  | some cmd =>
    cases cmd with
    | clear =>
      dsimp only
      split
      · exact ⟨⟨Nat.le_refl 0, fun a ha => absurd ha (liveCacheAddr_zero_false a)⟩, trivial⟩
      · split
        · exact serviceInv_tpEngine rom hinv
        · exact ⟨hinv, trivial⟩
    | malformed =>
      dsimp only
      split
      · exact serviceInv_tpEngine rom hinv
      · exact ⟨hinv, trivial⟩
    | append =>
      dsimp only
      split
      · exact serviceInv_tpEngine rom hinv
      · rename_i hnotbusy
        split
        · have hnil : s.plan = [] := by
            cases hp : s.plan with | nil => rfl | cons _ _ => simp [hp] at hnotbusy
          rcases hinv with ⟨hcached, hbody⟩
          simp only [hnil] at hbody
          refine ⟨⟨by simp [tpReply]; omega, ?_⟩, trivial⟩
          simp only [tpReply, hnil]
          have hprefSame : RamAgreeOn (LiveCacheAddr s.cached)
              (tpRunPlan (tpPrefixPlan 0 s.cached) RamState.empty rom s.tape)
              (tpRunPlan (tpPrefixPlan 0 s.cached) RamState.empty rom (s.tape ++ [tpToken packet])) := by
            simpa only [Nat.zero_add] using tpPrefixPlan_sound 0 s.cached rom
              (fun p hp => (tapeAgreeOn_append_prefix s.cached s.tape _ hcached p (by omega)).symm)
              (fun a ha => absurd ha (liveCacheAddr_zero_false a))
          intro a ha
          rw [hbody a ha, hprefSame a ha]
        · exact ⟨hinv, trivial⟩
    | step =>
      dsimp only
      split
      · exact serviceInv_tpEngine rom hinv
      · rename_i hnotbusy
        split
        · rename_i hcond
          have hnil : s.plan = [] := by
            cases hp : s.plan with | nil => rfl | cons _ _ => simp [hp] at hnotbusy
          rcases hinv with ⟨hcached, hbody⟩
          simp only [hnil] at hbody
          have htpos : 0 < s.tape.length := by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
            cases ht : s.tape with | nil => simp [ht] at hcond | cons _ _ => simp
          have hinc := incremental_plan_matches_fresh rom s.tape htpos s.cached hcached s.ram hbody
          have hnePlan : tpPlan s.cached (s.tape.length - s.cached) ≠ [] := by
            rw [tpPlan_eq_prefix_append_head]
            intro hemp
            have := List.append_eq_nil_iff.mp hemp
            simp [tpHead, tpRms] at this
          cases hpl : tpPlan s.cached (s.tape.length - s.cached) with
          | nil => exact absurd hpl hnePlan
          | cons blk rest =>
            have hposAll : ∀ b ∈ blk :: rest, tpCount b > 0 := by
              rw [← hpl]; exact tpPlan_blocks_nonempty s.cached (s.tape.length - s.cached)
            refine ⟨⟨hcached, ?_⟩, trivial⟩
            refine ⟨htpos, hposAll blk (by simp), fun b hb => hposAll b (by simp [hb]),
                    fun hgt => by simp at hgt, ?_, ?_⟩
            · rw [tpRunRemainder_zero, ← hpl]; exact hinc.1
            · rw [tpRunRemainder_zero, ← hpl]; exact hinc.2
        · exact ⟨hinv, trivial⟩

theorem serviceInv_tpCycle (rom : RomFn) (pins : Bool × Bool) (edge : Nat)
    {s : ServiceState} (hinv : ServiceInv rom s) :
    let r := tpCycle pins edge rom s
    ServiceInv rom r.1 ∧
    (match r.2.2 with | none => True | some (tape, ans) => ans = tpGreedy rom tape) := by
  unfold tpCycle
  split
  · exact ⟨serviceInv_tpReset rom, trivial⟩
  · dsimp only
    split
    · exact ⟨hinv, trivial⟩
    · exact serviceInv_tpDispatch rom (tpPacket s.rx.byte s.partial_).1 edge hinv

/-- Clean inductive criterion: matching serial TX + `tpV2EffectsOk` on every rising edge
    from any `ServiceInv`-valid state automatically discharges the 3rd conjunct
    (`ans = tpGreedy rom tape`) of `tpV2Matches`! -/
def tpV2EffectsAndTxOnly : List (Bool × Bool) → List EdgeRecord → Nat → RomFn → ServiceState → Prop
  | [], records, _, _, _ => records = []
  | pins :: restPins, records, edge, rom, s =>
    let (next, effects, _commit) := tpCycle pins edge rom s
    match records with
    | [] => False
    | rec :: restRecs =>
      rec.uartTx = some (tpTxPin next.tx) ∧
      tpV2EffectsOk effects rec.events = true ∧
      tpV2EffectsAndTxOnly restPins restRecs (edge + 1) rom next

theorem tpV2Matches_from_serviceInv
    (pins : List (Bool × Bool)) (records : List EdgeRecord) (edge : Nat)
    (rom : RomFn) (s : ServiceState) (hinv : ServiceInv rom s)
    (h : tpV2EffectsAndTxOnly pins records edge rom s) :
    tpV2Matches pins records edge rom s := by
  induction pins generalizing records edge s with
  | nil => exact h
  | cons p ps ih =>
    cases records with
    | nil => exact h
    | cons rec recs =>
      simp only [tpV2EffectsAndTxOnly] at h
      simp only [tpV2Matches]
      have hcyc := serviceInv_tpCycle rom p edge hinv
      rcases h with ⟨htx, heff, hrest⟩
      exact ⟨htx, heff, hcyc.2, ih recs (edge + 1) (tpCycle p edge rom s).1 hcyc.1 hrest⟩

/-- **Unconditional All-History Commit Correctness Theorem from `tpReset`**:
    For EVERY `rom : RomFn` and EVERY finite pin history, matching serial TX +
    `tpV2EffectsOk` implies FULL `tpV2Matches` (with every commit equal to `tpGreedy rom tape`). -/
theorem tpV2Matches_from_tpReset
    (pins : List (Bool × Bool)) (records : List EdgeRecord) (edge : Nat) (rom : RomFn)
    (h : tpV2EffectsAndTxOnly pins records edge rom tpReset) :
    tpV2Matches pins records edge rom tpReset :=
  tpV2Matches_from_serviceInv pins records edge rom tpReset (serviceInv_tpReset rom) h

end Stories260k.Spec.CacheCorrect
