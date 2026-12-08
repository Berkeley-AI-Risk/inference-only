/-
  Pure-Lean functional bridge between `stories260k_core` hardware registers
  (`CoreCtrlRegs`, `CoreReadLatches`, `ExpRegs`, `RootRegs`, `DivRegs`, `MulRegs`,
  `simpleVal`) and `Spec.Service.tpEngine` transactions across all 104 PCs.

  Zero netlist unfolding; compiles in seconds and feeds directly into `CoreRefinement.lean`.
-/

import Stories260k.Proof.CoreObserver

namespace Stories260k.Proof.CoreStepBridge

set_option linter.unusedSimpArgs false

open Stories260k Stories260k.Primitives Stories260k.Netlist Stories260k.Spec
open Stories260k.Generated.Service Stories260k.Generated.ObserverContacts Stories260k.Generated.RomData
open Stories260k.Observer
open Stories260k.Proof.ConeEngine Stories260k.Proof.ArithCommon Stories260k.Proof.ArithCones
open Stories260k.Proof.ServiceCones Stories260k.Proof.RomBinding
open Stories260k.Proof.CoreControl Stories260k.Proof.CorePlan Stories260k.Proof.CoreRanges
open Stories260k.Proof.CoreDatapathCones Stories260k.Proof.CoreDatapathMux
open Stories260k.Proof.CoreDatapathOps Stories260k.Proof.CoreDatapathSimple
open Stories260k.Proof.CoreDatapathDiv Stories260k.Proof.CoreDatapathMem
open Stories260k.Proof.MulUnit Stories260k.Proof.DivUnit Stories260k.Proof.RootUnit
open Stories260k.Proof.ExpUnit Stories260k.Proof.ServiceWrapper
open Stories260k.Proof.CoreObserverCommon Stories260k.Proof.CoreObserverReads
open Stories260k.Proof.CoreObserver

/-! ## 1. Active Transaction & Bitwidth Helpers -/

def curTx (c : CoreCtrlRegs) (ram : RamState) (tape : List Nat) : Transaction :=
  tpTransaction (pcInstr c.pc.toNat, ctrlEnv c) ram netlistRomFn tape

theorem curTx_op (c : CoreCtrlRegs) (ram : RamState) (tape : List Nat) :
    (curTx c ram tape).op = (pcInstr c.pc.toNat).op := by
  unfold curTx tpTransaction
  dsimp only
  cases (pcInstr c.pc.toNat).op <;> rfl

theorem curTx_tpSlot (c : CoreCtrlRegs) (ram : RamState) (tape : List Nat) (hpcLt : c.pc < 104#8) :
    tpSlot (curTx c ram tape).op = pcSlot c.pc := by
  rw [curTx_op]
  have hall : ∀ p : Fin 104, tpSlot (pcInstr p.val).op = pcSlot (BitVec.ofNat 8 p.val) := by native_decide
  have hbv : BitVec.ofNat 8 c.pc.toNat = c.pc := BitVec.eq_of_toNat_eq (by simp)
  simpa [hbv] using hall ⟨c.pc.toNat, hpcLt⟩

theorem curTx_eq_tpDecode (c : CoreCtrlRegs) (length : Nat) (ram : RamState) (tape : List Nat)
    (hg : CoreCtrlGood c length) (hbusy : c.busy = true) :
    tpTransaction (tpDecode (pcBlock c.pc.toNat c.ell.toNat c.pos.toNat c.lastQ.toNat) (cursorIndex c))
      ram netlistRomFn tape = curTx c ram tape := by
  unfold curTx
  rw [cursor_tpDecode_eq_pcInstr c length hg hbusy]

theorem curTx_dst (c : CoreCtrlRegs) (ram : RamState) (tape : List Nat)
    (hpcLt : c.pc < 104#8) (_hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (_hkkLt : c.kk.zeroExtend 10 < pcNk c.pc) :
    (curTx c ram tape).dst = corePcDst c := by
  have htr : ∀ (n : Nat) {m : Nat} (x : BitVec m), x.toNat < 2 ^ n → (x.truncate n).toNat = x.toNat := by
    intro n m x hx; rw [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]
  have hii : c.ii.toNat < (pcNi c.pc).toNat := by
    have h1 := BitVec.lt_def.mp hiiLt
    simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.ii.isLt; omega : c.ii.toNat < 1024)] using h1
  have hjj : c.jj.toNat < (pcNj c.pc c.pos).toNat := by
    have h1 := BitVec.lt_def.mp hjjLt
    simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.jj.isLt; omega : c.jj.toNat < 1024)] using h1
  have hdst : (curTx c ram tape).dst = tpEvalAddr (ctrlEnv c) (pcInstr c.pc.toNat).dst := by
    unfold curTx tpTransaction; dsimp only; cases (pcInstr c.pc.toNat).op <;> rfl
  rw [hdst]
  have hchk : ∀ p : Fin 104,
      let bv := BitVec.ofNat 8 p.val
      (match (pcInstr p.val).dst with
      | .scalar bnk => corePcDstBank bv == bnk
      | .idx1 bnk e =>
        corePcDstBank bv == bnk &&
        match bnk with
        | .x | .n | .q | .k | .v | .out | .max | .sum | .att | .gate | .up | .logit =>
          (e == .varI) || (e == .twiceI && (bv == 28#8 || bv == 36#8)) ||
          (e == .oddI && (bv == 29#8 || bv == 37#8)) ||
          (e == .qcoordIK && bv == 51#8)
        | _ => false
      | .idx2 bnk e1 e2 => corePcDstBank bv == bnk && (bnk == .score || bnk == .prob) && e1 == .varI && e2 == .varJ
      | .idx3 bnk e1 e2 e3 => corePcDstBank bv == bnk && (bnk == .kc || bnk == .vc) && e1 == .varEll && e2 == .varPos && e3 == .varI
      | .rom _ _ _ _ => false) = true := by native_decide
  have hpcBv : BitVec.ofNat 8 c.pc.toNat = c.pc := BitVec.eq_of_toNat_eq (by simp)
  have h1 := hchk ⟨c.pc.toNat, hpcLt⟩
  simp only [hpcBv] at h1
  have hposLt : c.pos.toNat < 128 := c.pos.isLt
  have hpcCases : ∀ (bnk : Bank) (P : BitVec 8 → Bool),
      (∀ p : Fin 104, corePcDstBank (BitVec.ofNat 8 p.val) = bnk → P (BitVec.ofNat 8 p.val) = true) →
      corePcDstBank c.pc = bnk → P c.pc = true := fun bnk P hf hb => by
    have := hf ⟨c.pc.toNat, hpcLt⟩; simpa [hpcBv] using this (by simpa [hpcBv] using hb)
  cases hde : (pcInstr c.pc.toNat).dst with
  | scalar bnk =>
    rw [hde] at h1; have hbk : corePcDstBank c.pc = bnk := beq_iff_eq.mp h1
    have hcore : corePcDst c = .scalar bnk := by
      have hsc : ∀ p : Fin 104,
          (match (pcInstr p.val).dst with
           | .scalar bnk => bnk == .token || bnk == .ss || bnk == .den || bnk == .a || bnk == .b || bnk == .c || bnk == .e || bnk == .best || bnk == .winner
           | _ => true) = true := by native_decide
      have hsc1 := hsc ⟨c.pc.toNat, hpcLt⟩
      rw [hde] at hsc1
      cases bnk with
      | token =>
        have hP := hpcCases .token (· == 0#8) (by decide) hbk
        unfold corePcDst; rw [beq_iff_eq.mp hP]; rfl
      | ss =>
        have hP := hpcCases .ss (fun p => p == 2#8 || p == 3#8 || p == 59#8 || p == 60#8 || p == 90#8 || p == 91#8) (by decide) hbk
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 2#8 ∨ c.pc = 3#8 ∨ c.pc = 59#8 ∨ c.pc = 60#8 ∨ c.pc = 90#8 ∨ c.pc = 91#8) with h | h | h | h | h | h <;> rw [h] <;> rfl
      | den =>
        have hP := hpcCases .den (fun p => p == 4#8 || p == 5#8 || p == 61#8 || p == 62#8 || p == 92#8 || p == 93#8) (by decide) hbk
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 4#8 ∨ c.pc = 5#8 ∨ c.pc = 61#8 ∨ c.pc = 62#8 ∨ c.pc = 92#8 ∨ c.pc = 93#8) with h | h | h | h | h | h <;> rw [h] <;> rfl
      | a =>
        have hc : c.pc = 6#8 ∨ c.pc = 7#8 ∨ c.pc = 8#8 ∨ c.pc = 12#8 ∨ c.pc = 16#8 ∨ c.pc = 20#8 ∨ c.pc = 22#8 ∨ c.pc = 24#8 ∨
            c.pc = 30#8 ∨ c.pc = 32#8 ∨ c.pc = 44#8 ∨ c.pc = 47#8 ∨ c.pc = 55#8 ∨ c.pc = 57#8 ∨ c.pc = 63#8 ∨ c.pc = 64#8 ∨
            c.pc = 65#8 ∨ c.pc = 69#8 ∨ c.pc = 73#8 ∨ c.pc = 75#8 ∨ c.pc = 77#8 ∨ c.pc = 80#8 ∨ c.pc = 81#8 ∨ c.pc = 86#8 ∨
            c.pc = 88#8 ∨ c.pc = 94#8 ∨ c.pc = 95#8 ∨ c.pc = 96#8 := by
          revert hpcLt hbk; generalize c.pc = p; revert p; decide
        unfold corePcDst
        rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
      | b =>
        have hP := hpcCases .b (fun p => p == 23#8 || p == 26#8 || p == 31#8 || p == 34#8 || p == 78#8 || p == 79#8 || p == 82#8) (by decide) hbk
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 23#8 ∨ c.pc = 26#8 ∨ c.pc = 31#8 ∨ c.pc = 34#8 ∨ c.pc = 78#8 ∨ c.pc = 79#8 ∨ c.pc = 82#8) with h | h | h | h | h | h | h <;> rw [h] <;> rfl
      | c =>
        have hP := hpcCases .c (fun p => p == 25#8 || p == 27#8 || p == 33#8 || p == 35#8) (by decide) hbk
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 25#8 ∨ c.pc = 27#8 ∨ c.pc = 33#8 ∨ c.pc = 35#8) with h | h | h | h <;> rw [h] <;> rfl
      | e =>
        have hP := hpcCases .e (· == 76#8) (by decide) hbk
        unfold corePcDst; rw [beq_iff_eq.mp hP]; rfl
      | best =>
        have hP := hpcCases .best (fun p => p == 100#8 || p == 103#8) (by decide) hbk
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 100#8 ∨ c.pc = 103#8) with h | h <;> rw [h] <;> rfl
      | winner =>
        have hP := hpcCases .winner (fun p => p == 101#8 || p == 102#8) (by decide) hbk
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 101#8 ∨ c.pc = 102#8) with h | h <;> rw [h] <;> rfl
      | _ => cases hsc1
    rw [hcore]; rfl
  | idx1 bnk e =>
    rw [hde] at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨hbk, he⟩
    have hmul2 : ∀ (b : Bool) (x : BitVec 9), x.toNat < 32 →
        ((x.truncate 6 <<< 1) + (if b then 1#6 else 0#6) : BitVec 6).toNat = 2 * x.toNat + if b then 1 else 0 := by
      intro b x hx
      have h6 : (x.truncate 6).toNat = x.toNat := htr 6 x (by omega)
      have hall : ∀ (a : BitVec 6) (f : Bool), a.toNat < 32 → ((a <<< 1) + (if f then 1#6 else 0#6) : BitVec 6).toNat = 2 * a.toNat + if f then 1 else 0 := by native_decide
      rw [hall (x.truncate 6) b (by omega), h6]
    have hmul2_5 : ∀ (b : Bool) (x : BitVec 9), x.toNat < 16 →
        ((x.truncate 5 <<< 1) + (if b then 1#5 else 0#5) : BitVec 5).toNat = 2 * x.toNat + if b then 1 else 0 := by
      intro b x hx
      have h5 : (x.truncate 5).toNat = x.toNat := htr 5 x (by omega)
      have hall : ∀ (a : BitVec 5) (f : Bool), a.toNat < 16 → ((a <<< 1) + (if f then 1#5 else 0#5) : BitVec 5).toNat = 2 * a.toNat + if f then 1 else 0 := by native_decide
      rw [hall (x.truncate 5) b (by omega), h5]
    have hmul8 : ∀ (a : BitVec 9) (b : BitVec 3), a.toNat < 8 →
        ((a.truncate 6 <<< 3) + b.zeroExtend 6 : BitVec 6).toNat = 8 * a.toNat + b.toNat := by
      intro a b ha
      have h6 : (a.truncate 6).toNat = a.toNat := htr 6 a (by omega)
      have hall : ∀ (x : BitVec 6) (y : BitVec 3), x.toNat < 8 → ((x <<< 3) + y.zeroExtend 6 : BitVec 6).toNat = 8 * x.toNat + y.toNat := by native_decide
      rw [hall (a.truncate 6) b (by omega), h6]
    cases bnk with
    | x =>
      have hP := hpcCases .x (fun p => p == 1#8 || p == 58#8 || p == 89#8) (by decide) hbk
      have heI : e = .varI := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
        rcases he with ((rfl | ⟨_, h28⟩) | ⟨_, h29⟩) | ⟨_, h51⟩
        · rfl
        · exfalso; revert hP h28; generalize c.pc = p; revert p; decide
        · exfalso; revert hP h29; generalize c.pc = p; revert p; decide
        · exfalso; revert hP h51; generalize c.pc = p; revert p; decide
      subst heI
      have hii64 : c.ii.toNat < 64 := by
        have hni : (pcNi c.pc).toNat = 64 := by revert hP; generalize c.pc = p; revert p; decide
        omega
      have hcore : corePcDst c = .idx1 .x (xWaSpec c).toNat := by
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 1#8 ∨ c.pc = 58#8 ∨ c.pc = 89#8) with h | h | h <;> rw [h] <;> rfl
      rw [hcore]; simp [tpEvalAddr, tpEvalIdx, ctrlEnv, xWaSpec, htr 6 c.ii hii64]
    | n =>
      have hP := hpcCases .n (fun p => p == 9#8 || p == 66#8 || p == 97#8) (by decide) hbk
      have heI : e = .varI := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
        rcases he with ((rfl | ⟨_, h28⟩) | ⟨_, h29⟩) | ⟨_, h51⟩
        · rfl
        · exfalso; revert hP h28; generalize c.pc = p; revert p; decide
        · exfalso; revert hP h29; generalize c.pc = p; revert p; decide
        · exfalso; revert hP h51; generalize c.pc = p; revert p; decide
      subst heI
      have hii64 : c.ii.toNat < 64 := by
        have hni : (pcNi c.pc).toNat = 64 := by revert hP; generalize c.pc = p; revert p; decide
        omega
      have hcore : corePcDst c = .idx1 .n (nWaSpec c).toNat := by
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 9#8 ∨ c.pc = 66#8 ∨ c.pc = 97#8) with h | h | h <;> rw [h] <;> rfl
      rw [hcore]; simp [tpEvalAddr, tpEvalIdx, ctrlEnv, nWaSpec, htr 6 c.ii hii64]
    | q =>
      have hP := hpcCases .q (fun p => p == 10#8 || p == 11#8 || p == 13#8 || p == 28#8 || p == 29#8) (by decide) hbk
      have hcore : corePcDst c = .idx1 .q (qWaSpec c).toNat := by
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 10#8 ∨ c.pc = 11#8 ∨ c.pc = 13#8 ∨ c.pc = 28#8 ∨ c.pc = 29#8) with h | h | h | h | h <;> rw [h] <;> rfl
      rw [hcore]; unfold qWaSpec
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
      rcases he with ((rfl | ⟨rfl, h28⟩) | ⟨rfl, h29⟩) | ⟨_, h51⟩
      · have hne : (c.pc == 28#8) = false ∧ (c.pc == 29#8) = false := by
          have hall : ∀ p : Fin 104, (pcInstr p.val).dst = .idx1 .q .varI → (BitVec.ofNat 8 p.val == 28#8) = false ∧ (BitVec.ofNat 8 p.val == 29#8) = false := by native_decide
          simpa [hpcBv] using hall ⟨c.pc.toNat, hpcLt⟩ hde
        have hii64 : c.ii.toNat < 64 := by
          have hni : (pcNi c.pc).toNat = 64 := by revert hP hne; generalize c.pc = p; revert p; decide
          omega
        simp [hne.1, hne.2, tpEvalAddr, tpEvalIdx, ctrlEnv, htr 6 c.ii hii64]
      · have h28' : c.pc = 28#8 := by revert hP h28; generalize c.pc = p; revert p; decide
        have hii32 : c.ii.toNat < 32 := by rw [h28'] at hii; simpa [pcNi] using hii
        have hm := hmul2 false c.ii hii32; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, Nat.add_zero] at hm
        simp only [h28', beq_self_eq_true, ↓reduceIte, tpEvalAddr, tpEvalIdx, ctrlEnv, hm]
      · have h29' : c.pc = 29#8 := by revert hP h29; generalize c.pc = p; revert p; decide
        have hii32 : c.ii.toNat < 32 := by rw [h29'] at hii; simpa [pcNi] using hii
        have hm := hmul2 true c.ii hii32; simp only [↓reduceIte] at hm
        simp only [h29', show (29#8 == 28#8) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, tpEvalAddr, tpEvalIdx, ctrlEnv, hm]
      · exfalso; revert hP h51; generalize c.pc = p; revert p; decide
    | k =>
      have hP := hpcCases .k (fun p => p == 14#8 || p == 15#8 || p == 17#8 || p == 36#8 || p == 37#8) (by decide) hbk
      have hcore : corePcDst c = .idx1 .k (kWaSpec c).toNat := by
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 14#8 ∨ c.pc = 15#8 ∨ c.pc = 17#8 ∨ c.pc = 36#8 ∨ c.pc = 37#8) with h | h | h | h | h <;> rw [h] <;> rfl
      rw [hcore]; unfold kWaSpec
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
      rcases he with ((rfl | ⟨rfl, h36⟩) | ⟨rfl, h37⟩) | ⟨_, h51⟩
      · have hne : (c.pc == 36#8) = false ∧ (c.pc == 37#8) = false := by
          have hall : ∀ p : Fin 104, (pcInstr p.val).dst = .idx1 .k .varI → (BitVec.ofNat 8 p.val == 36#8) = false ∧ (BitVec.ofNat 8 p.val == 37#8) = false := by native_decide
          simpa [hpcBv] using hall ⟨c.pc.toNat, hpcLt⟩ hde
        have hii32 : c.ii.toNat < 32 := by
          have hni : (pcNi c.pc).toNat = 32 := by revert hP hne; generalize c.pc = p; revert p; decide
          omega
        simp [hne.1, hne.2, tpEvalAddr, tpEvalIdx, ctrlEnv, htr 5 c.ii hii32]
      · have h36' : c.pc = 36#8 := by revert hP h36; generalize c.pc = p; revert p; decide
        have hii16 : c.ii.toNat < 16 := by rw [h36'] at hii; simpa [pcNi] using hii
        have hm := hmul2_5 false c.ii hii16; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, Nat.add_zero] at hm
        simp only [h36', beq_self_eq_true, ↓reduceIte, tpEvalAddr, tpEvalIdx, ctrlEnv, hm]
      · have h37' : c.pc = 37#8 := by revert hP h37; generalize c.pc = p; revert p; decide
        have hii16 : c.ii.toNat < 16 := by rw [h37'] at hii; simpa [pcNi] using hii
        have hm := hmul2_5 true c.ii hii16; simp only [↓reduceIte] at hm
        simp only [h37', show (37#8 == 36#8) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, tpEvalAddr, tpEvalIdx, ctrlEnv, hm]
      · exfalso; revert hP h51; generalize c.pc = p; revert p; decide
    | v =>
      have hP := hpcCases .v (fun p => p == 18#8 || p == 19#8 || p == 21#8) (by decide) hbk
      have heI : e = .varI := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
        rcases he with ((rfl | ⟨_, h28⟩) | ⟨_, h29⟩) | ⟨_, h51⟩
        · rfl
        · exfalso; revert hP h28; generalize c.pc = p; revert p; decide
        · exfalso; revert hP h29; generalize c.pc = p; revert p; decide
        · exfalso; revert hP h51; generalize c.pc = p; revert p; decide
      subst heI
      have hii32 : c.ii.toNat < 32 := by
        have hni : (pcNi c.pc).toNat = 32 := by revert hP; generalize c.pc = p; revert p; decide
        omega
      have hcore : corePcDst c = .idx1 .v (vWaSpec c).toNat := by
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 18#8 ∨ c.pc = 19#8 ∨ c.pc = 21#8) with h | h | h <;> rw [h] <;> rfl
      rw [hcore]; simp [tpEvalAddr, tpEvalIdx, ctrlEnv, vWaSpec, htr 5 c.ii hii32]
    | out =>
      have hP := hpcCases .out (fun p => p == 53#8 || p == 54#8 || p == 56#8 || p == 84#8 || p == 85#8 || p == 87#8) (by decide) hbk
      have heI : e = .varI := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
        rcases he with ((rfl | ⟨_, h28⟩) | ⟨_, h29⟩) | ⟨_, h51⟩
        · rfl
        · exfalso; revert hP h28; generalize c.pc = p; revert p; decide
        · exfalso; revert hP h29; generalize c.pc = p; revert p; decide
        · exfalso; revert hP h51; generalize c.pc = p; revert p; decide
      subst heI
      have hii64 : c.ii.toNat < 64 := by
        have hni : (pcNi c.pc).toNat = 64 := by revert hP; generalize c.pc = p; revert p; decide
        omega
      have hcore : corePcDst c = .idx1 .out (outWaSpec c).toNat := by
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 53#8 ∨ c.pc = 54#8 ∨ c.pc = 56#8 ∨ c.pc = 84#8 ∨ c.pc = 85#8 ∨ c.pc = 87#8) with h | h | h | h | h | h <;> rw [h] <;> rfl
      rw [hcore]; simp [tpEvalAddr, tpEvalIdx, ctrlEnv, outWaSpec, htr 6 c.ii hii64]
    | max =>
      have hP := hpcCases .max (fun p => p == 40#8 || p == 46#8) (by decide) hbk
      have heI : e = .varI := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
        rcases he with ((rfl | ⟨_, h28⟩) | ⟨_, h29⟩) | ⟨_, h51⟩
        · rfl
        · exfalso; revert hP h28; generalize c.pc = p; revert p; decide
        · exfalso; revert hP h29; generalize c.pc = p; revert p; decide
        · exfalso; revert hP h51; generalize c.pc = p; revert p; decide
      subst heI
      have hii8 : c.ii.toNat < 8 := by
        have hni : (pcNi c.pc).toNat = 8 := by revert hP; generalize c.pc = p; revert p; decide
        omega
      have hcore : corePcDst c = .idx1 .max (maxWaSpec c).toNat := by
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 40#8 ∨ c.pc = 46#8) with h | h <;> rw [h] <;> rfl
      rw [hcore]; simp [tpEvalAddr, tpEvalIdx, ctrlEnv, maxWaSpec, htr 3 c.ii hii8]
    | sum =>
      have hP := hpcCases .sum (fun p => p == 41#8 || p == 49#8) (by decide) hbk
      have heI : e = .varI := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
        rcases he with ((rfl | ⟨_, h28⟩) | ⟨_, h29⟩) | ⟨_, h51⟩
        · rfl
        · exfalso; revert hP h28; generalize c.pc = p; revert p; decide
        · exfalso; revert hP h29; generalize c.pc = p; revert p; decide
        · exfalso; revert hP h51; generalize c.pc = p; revert p; decide
      subst heI
      have hii8 : c.ii.toNat < 8 := by
        have hni : (pcNi c.pc).toNat = 8 := by revert hP; generalize c.pc = p; revert p; decide
        omega
      have hcore : corePcDst c = .idx1 .sum (sumWaSpec c).toNat := by
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 41#8 ∨ c.pc = 49#8) with h | h <;> rw [h] <;> rfl
      rw [hcore]; simp [tpEvalAddr, tpEvalIdx, ctrlEnv, sumWaSpec, htr 3 c.ii hii8]
    | att =>
      have hP := hpcCases .att (fun p => p == 50#8 || p == 51#8 || p == 52#8) (by decide) hbk
      have hcore : corePcDst c = .idx1 .att (attWaSpec c).toNat := by
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 50#8 ∨ c.pc = 51#8 ∨ c.pc = 52#8) with h | h | h <;> rw [h] <;> rfl
      rw [hcore]; unfold attWaSpec
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
      rcases he with ((rfl | ⟨_, h28⟩) | ⟨_, h29⟩) | ⟨rfl, h51⟩
      · have hne : (c.pc == 51#8) = false := by
          have hall : ∀ p : Fin 104, (pcInstr p.val).dst = .idx1 .att .varI → (BitVec.ofNat 8 p.val == 51#8) = false := by native_decide
          simpa [hpcBv] using hall ⟨c.pc.toNat, hpcLt⟩ hde
        have hii64 : c.ii.toNat < 64 := by
          have hni : (pcNi c.pc).toNat = 64 := by revert hP hne; generalize c.pc = p; revert p; decide
          omega
        simp [hne, tpEvalAddr, tpEvalIdx, ctrlEnv, htr 6 c.ii hii64]
      · exfalso; revert hP h28; generalize c.pc = p; revert p; decide
      · exfalso; revert hP h29; generalize c.pc = p; revert p; decide
      · have hii8 : c.ii.toNat < 8 := by rw [h51] at hii; simpa [pcNi] using hii
        have hm := hmul8 c.ii c.kk hii8
        simp only [h51, beq_self_eq_true, ↓reduceIte, tpEvalAddr, tpEvalIdx, ctrlEnv, hm]
    | gate =>
      have hP := hpcCases .gate (fun p => p == 67#8 || p == 68#8 || p == 70#8 || p == 83#8) (by decide) hbk
      have heI : e = .varI := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
        rcases he with ((rfl | ⟨_, h28⟩) | ⟨_, h29⟩) | ⟨_, h51⟩
        · rfl
        · exfalso; revert hP h28; generalize c.pc = p; revert p; decide
        · exfalso; revert hP h29; generalize c.pc = p; revert p; decide
        · exfalso; revert hP h51; generalize c.pc = p; revert p; decide
      subst heI
      have hii256 : c.ii.toNat < 256 := by
        have hni : (pcNi c.pc).toNat = 172 := by revert hP; generalize c.pc = p; revert p; decide
        omega
      have hcore : corePcDst c = .idx1 .gate (gateWaSpec c).toNat := by
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 67#8 ∨ c.pc = 68#8 ∨ c.pc = 70#8 ∨ c.pc = 83#8) with h | h | h | h <;> rw [h] <;> rfl
      rw [hcore]; simp [tpEvalAddr, tpEvalIdx, ctrlEnv, gateWaSpec, htr 8 c.ii hii256]
    | up =>
      have hP := hpcCases .up (fun p => p == 71#8 || p == 72#8 || p == 74#8) (by decide) hbk
      have heI : e = .varI := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
        rcases he with ((rfl | ⟨_, h28⟩) | ⟨_, h29⟩) | ⟨_, h51⟩
        · rfl
        · exfalso; revert hP h28; generalize c.pc = p; revert p; decide
        · exfalso; revert hP h29; generalize c.pc = p; revert p; decide
        · exfalso; revert hP h51; generalize c.pc = p; revert p; decide
      subst heI
      have hii256 : c.ii.toNat < 256 := by
        have hni : (pcNi c.pc).toNat = 172 := by revert hP; generalize c.pc = p; revert p; decide
        omega
      have hcore : corePcDst c = .idx1 .up (upWaSpec c).toNat := by
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 71#8 ∨ c.pc = 72#8 ∨ c.pc = 74#8) with h | h | h <;> rw [h] <;> rfl
      rw [hcore]; simp [tpEvalAddr, tpEvalIdx, ctrlEnv, upWaSpec, htr 8 c.ii hii256]
    | logit =>
      have hP := hpcCases .logit (fun p => p == 98#8 || p == 99#8) (by decide) hbk
      have heI : e = .varI := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
        rcases he with ((rfl | ⟨_, h28⟩) | ⟨_, h29⟩) | ⟨_, h51⟩
        · rfl
        · exfalso; revert hP h28; generalize c.pc = p; revert p; decide
        · exfalso; revert hP h29; generalize c.pc = p; revert p; decide
        · exfalso; revert hP h51; generalize c.pc = p; revert p; decide
      subst heI
      have hcore : corePcDst c = .idx1 .logit (logitWaSpec c).toNat := by
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 98#8 ∨ c.pc = 99#8) with h | h <;> rw [h] <;> rfl
      rw [hcore]; rfl
    | _ => cases he
  | idx2 bnk e1 e2 =>
    rw [hde] at h1
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨⟨⟨hbk, hsp⟩, rfl⟩, rfl⟩
    rcases hsp with rfl | rfl
    · have hP := hpcCases .score (fun p => p == 42#8 || p == 43#8 || p == 45#8) (by decide) hbk
      have hii8 : c.ii.toNat < 8 := by
        have hni : (pcNi c.pc).toNat = 8 := by revert hP; generalize c.pc = p; revert p; decide
        omega
      have hjj128 : c.jj.toNat < 128 := by
        have hnj : (pcNj c.pc c.pos).toNat = c.pos.toNat + 1 := by
          rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 42#8 ∨ c.pc = 43#8 ∨ c.pc = 45#8) with h | h | h <;>
            simp [h, pcNj, BitVec.toNat_add, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : c.pos.toNat < 1024), Nat.mod_eq_of_lt (by omega : c.pos.toNat + 1 < 1024)]
        omega
      have hcore : corePcDst c = .idx2 .score (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat := by
        unfold corePcDst; rcases (by revert hP; generalize c.pc = p; revert p; decide : c.pc = 42#8 ∨ c.pc = 43#8 ∨ c.pc = 45#8) with h | h | h <;> rw [h] <;> rfl
      rw [hcore]; simp [tpEvalAddr, tpEvalIdx, ctrlEnv, htr 3 c.ii hii8, htr 7 c.jj hjj128]
    · have hP := hpcCases .prob (· == 48#8) (by decide) hbk
      have h48 : c.pc = 48#8 := beq_iff_eq.mp hP
      have hii8 : c.ii.toNat < 8 := by rw [h48] at hii; simpa [pcNi] using hii
      have hjj128 : c.jj.toNat < 128 := by
        rw [h48] at hjj
        have hnj : (pcNj 48#8 c.pos).toNat = c.pos.toNat + 1 := by
          simp [pcNj, BitVec.toNat_add, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : c.pos.toNat < 1024), Nat.mod_eq_of_lt (by omega : c.pos.toNat + 1 < 1024)]
        omega
      have hcore : corePcDst c = .idx2 .prob (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat := by
        unfold corePcDst; rw [h48]; rfl
      rw [hcore]; simp [tpEvalAddr, tpEvalIdx, ctrlEnv, htr 3 c.ii hii8, htr 7 c.jj hjj128]
  | idx3 bnk e1 e2 e3 =>
    rw [hde] at h1
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨⟨⟨⟨hbk, hkv⟩, rfl⟩, rfl⟩, rfl⟩
    rcases hkv with rfl | rfl
    · have h38 : c.pc = 38#8 := beq_iff_eq.mp (hpcCases .kc (· == 38#8) (by decide) hbk)
      have hii32 : c.ii.toNat < 32 := by rw [h38] at hii; simpa [pcNi] using hii
      have hcore : corePcDst c = .idx3 .kc c.ell.toNat c.pos.toNat (c.ii.truncate 5).toNat := by
        unfold corePcDst; rw [h38]; rfl
      rw [hcore]; simp [tpEvalAddr, tpEvalIdx, ctrlEnv, htr 5 c.ii hii32]
    · have h39 : c.pc = 39#8 := beq_iff_eq.mp (hpcCases .vc (· == 39#8) (by decide) hbk)
      have hii32 : c.ii.toNat < 32 := by rw [h39] at hii; simpa [pcNi] using hii
      have hcore : corePcDst c = .idx3 .vc c.ell.toNat c.pos.toNat (c.ii.truncate 5).toNat := by
        unfold corePcDst; rw [h39]; rfl
      rw [hcore]; simp [tpEvalAddr, tpEvalIdx, ctrlEnv, htr 5 c.ii hii32]
  | rom _ _ _ _ => rw [hde] at h1; cases h1

def validRamAddr : Addr → Bool
  | .scalar .token | .scalar .ss | .scalar .den | .scalar .a | .scalar .b | .scalar .c
  | .scalar .e | .scalar .best | .scalar .winner
  | .idx1 .x _ | .idx1 .n _ | .idx1 .q _ | .idx1 .k _ | .idx1 .v _ | .idx1 .out _
  | .idx1 .gate _ | .idx1 .up _ | .idx1 .att _ | .idx1 .max _ | .idx1 .sum _ | .idx1 .logit _
  | .idx2 .score _ _ | .idx2 .prob _ _
  | .idx3 .kc _ _ _ | .idx3 .vc _ _ _ => true
  | _ => false

theorem validRamAddr_corePcDst (c : CoreCtrlRegs) : validRamAddr (corePcDst c) = true := by
  have hite : ∀ (P : Prop) [Decidable P] (a b : Addr),
      validRamAddr a = true → validRamAddr b = true → validRamAddr (if P then a else b) = true :=
    fun _ _ _ _ ha hb => by split <;> assumption
  unfold corePcDst
  repeat' (first | rfl | apply hite)

theorem bankValOk_implies_fitsSigned_addr (a : Addr) (v : Int) (hv : validRamAddr a = true) (h : bankValOk a v) :
    fitsSigned (addrBits a) v := by
  cases a with
  | scalar bnk =>
    cases bnk <;> (unfold validRamAddr at hv; dsimp only at hv; try contradiction) <;>
      (unfold bankValOk at h; unfold addrBits; dsimp only at h ⊢; first | exact h | (unfold fitsSigned; omega))
  | idx1 bnk _ =>
    cases bnk <;> (unfold validRamAddr at hv; dsimp only at hv; try contradiction) <;>
      (unfold bankValOk at h; unfold addrBits; dsimp only at h ⊢; exact h)
  | idx2 bnk _ _ =>
    cases bnk <;> (unfold validRamAddr at hv; dsimp only at hv; try contradiction) <;>
      (unfold bankValOk at h; unfold addrBits; dsimp only at h ⊢; exact h)
  | idx3 bnk _ _ _ =>
    cases bnk <;> (unfold validRamAddr at hv; dsimp only at hv; try contradiction) <;>
      (unfold bankValOk at h; unfold addrBits; dsimp only at h ⊢; exact h)
  | rom _ _ _ _ => cases hv

theorem bankValOk_implies_fitsSigned_dst (c : CoreCtrlRegs) (v : Int) (h : bankValOk (corePcDst c) v) :
    fitsSigned (bankBitWidth (corePcDstBank c.pc)) v := by
  rw [← addrBits_corePcDst_eq c]
  exact bankValOk_implies_fitsSigned_addr (corePcDst c) v (validRamAddr_corePcDst c) h

theorem bitVec_ofInt_truncate_eq {w : Nat} (hw : w ≤ 64) (v : Int) :
    BitVec.ofInt w v = (BitVec.ofInt 64 v).truncate w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hdiv : ((2 ^ w : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) := by exact_mod_cast Nat.pow_dvd_pow 2 hw
  have h1 : 0 ≤ v % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg v (by decide)
  have h2 : 0 ≤ v % ((2 ^ w : Nat) : Int) := Int.emod_nonneg v (by exact_mod_cast Nat.ne_of_gt (Nat.two_pow_pos w))
  have h3 := Int.emod_emod_of_dvd v hdiv
  have hcast : (((v % ((2 ^ 64 : Nat) : Int)).toNat % 2 ^ w : Nat) : Int) =
      (v % ((2 ^ 64 : Nat) : Int)) % ((2 ^ w : Nat) : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg h1]
  omega

theorem addrBits_corePcDst_le64 (c : CoreCtrlRegs) : addrBits (corePcDst c) ≤ 64 := by
  rw [addrBits_corePcDst_eq]; cases corePcDstBank c.pc <;> decide

/-! ## 2. Latch Matching Invariant & Preservation (`age = 0 → 1 → 2`) -/

/-- Exact match between hardware read latches `lat`/`wromBank` and `(ram, tape)` after `age = 0`. -/
def Age0LatchesMatch (c : CoreCtrlRegs) (ram : RamState) (tape : List Nat)
    (lat : CoreReadLatches) (wromBank : BitVec 4) : Prop :=
  (∀ (k : Nat), k < 47 →
    coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) ((weightAddrSpec c lat.token).extractLsb' 14 4) false = true →
    match k with
    | 0  => lat.tokenK = true ∧ lat.token = BitVec.ofInt 10 (ram (.scalar .token))
    | 1  => lat.ssK = true ∧ lat.ss = BitVec.ofInt 48 (ram (.scalar .ss))
    | 2  => lat.denK = true ∧ lat.den = BitVec.ofInt 48 (ram (.scalar .den))
    | 3  => lat.aK = true ∧ lat.a = BitVec.ofInt 64 (ram (.scalar .a))
    | 4  => lat.bK = true ∧ lat.b = BitVec.ofInt 64 (ram (.scalar .b))
    | 5  => lat.cK = true ∧ lat.c = BitVec.ofInt 64 (ram (.scalar .c))
    | 6  => lat.eK = true ∧ lat.e = BitVec.ofInt 32 (ram (.scalar .e))
    | 7  => lat.bestK = true ∧ lat.best = BitVec.ofInt 48 (ram (.scalar .best))
    | 8  => lat.winnerK = true ∧ lat.winner = BitVec.ofInt 10 (ram (.scalar .winner))
    | 9  => lat.xK = true ∧ lat.x = BitVec.ofInt 16 (ram (.idx1 .x (xRaSpec c).toNat))
    | 10 => lat.nK = true ∧ lat.n = BitVec.ofInt 16 (ram (.idx1 .n (nRaSpec c).toNat))
    | 11 => lat.qK = true ∧ lat.q = BitVec.ofInt 40 (ram (.idx1 .q (qRaSpec c).toNat))
    | 12 => lat.kK = true ∧ lat.k = BitVec.ofInt 40 (ram (.idx1 .k (kRaSpec c).toNat))
    | 13 => lat.vK = true ∧ lat.v = BitVec.ofInt 40 (ram (.idx1 .v (vRaSpec c).toNat))
    | 14 => lat.outK = true ∧ lat.out = BitVec.ofInt 40 (ram (.idx1 .out (outRaSpec c).toNat))
    | 15 => lat.scoreK = true ∧ lat.score = BitVec.ofInt 40 (ram (.idx2 .score (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat))
    | 16 => lat.probK = true ∧ lat.prob = BitVec.ofInt 32 (ram (.idx2 .prob (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat))
    | 17 => lat.maxK = true ∧ lat.max_ = BitVec.ofInt 48 (ram (.idx1 .max (maxRaSpec c).toNat))
    | 18 => lat.sumK = true ∧ lat.sum_ = BitVec.ofInt 40 (ram (.idx1 .sum (sumRaSpec c).toNat))
    | 19 => lat.attK = true ∧ lat.att = BitVec.ofInt 56 (ram (.idx1 .att (attRaSpec c).toNat))
    | 20 => lat.gateK = true ∧ lat.gate = BitVec.ofInt 40 (ram (.idx1 .gate (gateRaSpec c).toNat))
    | 21 => lat.upK = true ∧ lat.up = BitVec.ofInt 40 (ram (.idx1 .up (upRaSpec c).toNat))
    | 22 => lat.logitK = true ∧ lat.logit = BitVec.ofInt 40 (ram (.idx1 .logit (logitRaSpec c).toNat))
    | 23 => lat.kc0K = true ∧ lat.kc0 = BitVec.ofInt 16 (ram (.idx3 .kc c.ell.toNat (c.jj.truncate 7).toNat (((c.ii.extractLsb' 1 2) ++ c.kk).toNat)))
    | 24 => lat.kc1K = true ∧ lat.kc1 = BitVec.ofInt 16 (ram (.idx3 .kc c.ell.toNat (c.jj.truncate 7).toNat (((c.ii.extractLsb' 1 2) ++ c.kk).toNat)))
    | 25 => lat.vc0K = true ∧ lat.vc0 = BitVec.ofInt 16 (ram (.idx3 .vc c.ell.toNat (c.jj.truncate 7).toNat (((c.ii.extractLsb' 1 2) ++ c.kk).toNat)))
    | 26 => lat.vc1K = true ∧ lat.vc1 = BitVec.ofInt 16 (ram (.idx3 .vc c.ell.toNat (c.jj.truncate 7).toNat (((c.ii.extractLsb' 1 2) ++ c.kk).toNat)))
    | 43 => lat.rotaryK = true ∧ lat.rotary = BitVec.ofInt 16 (decodeRotaryWord (rotaryRaSpec c).toNat)
    | 46 => lat.tapeK = true ∧ lat.tape = BitVec.ofNat 9 (tape.getD c.pos.toNat 0)
    | _ => True) ∧
  (c.pc = 43#8 → lat.kcSelK = true ∧ lat.kcSel = c.ell.getLsbD 2) ∧
  (c.pc = 51#8 → lat.vcSelK = true ∧ lat.vcSel = c.ell.getLsbD 2) ∧
  (isWeightPc c.pc = true → c.pc ≠ 1#8 →
    lat.weightK = true ∧
    lat.weightQ = BitVec.ofInt 10 (decodeWeightWord (weightAddrSpec c lat.token).toNat) ∧
    wromBank = (weightAddrSpec c lat.token).extractLsb' 14 4)

def Age1WeightMatch (c : CoreCtrlRegs) (lat : CoreReadLatches) (wromBank : BitVec 4) : Prop :=
  c.pc = 1#8 →
    lat.weightK = true ∧
    lat.weightQ = BitVec.ofInt 10 (decodeWeightWord (weightAddrSpec c lat.token).toNat) ∧
    wromBank = (weightAddrSpec c lat.token).extractLsb' 14 4

def LatchesInv (c : CoreCtrlRegs) (ram : RamState) (tape : List Nat)
    (lat : CoreReadLatches) (wromBank : BitVec 4) : Prop :=
  c.busy = true →
    (c.age = 1#7 → Age0LatchesMatch c ram tape lat wromBank) ∧
    (c.age = 2#7 → Age0LatchesMatch c ram tape lat wromBank ∧ Age1WeightMatch c lat wromBank)

/-- Every active read lane `k < 27` at `age = 0` is in `written` (from `CoreStepOk`). -/
theorem age0_readLane_written (c : CoreCtrlRegs) (ram : RamState) (written : Addr → Bool)
    (tape : List Nat) (tok : BitVec 10) (wbank : BitVec 4)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hkkLt : c.kk.zeroExtend 10 < pcNk c.pc)
    (hfinalEll : c.pc = 94#8 → c.ell = 0#3)
    (hStepOk : CoreStepOk c.pc.toNat written (curTx c ram tape)) :
    ∀ k < 27,
      coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) wbank false = true →
      written (coreReadLaneAddr c tok k) = true := by
  have hEv := evalAddr_eq_coreReadLaneAddr c tok hpcLt hellLt hiiLt hjjLt hkkLt hfinalEll
  have hpcBv : BitVec.ofNat 8 c.pc.toNat = c.pc := BitVec.eq_of_toNat_eq (by simp)
  have hmemBank : ∀ (p : Fin 104) (e : Bool) (k : Fin 27),
      coreReadLaneRe k.val (BitVec.ofNat 8 p.val) 0#7 e 0#4 false = true →
      (pcInstr p.val).args.any (fun op => match op with
        | .addr ae => expectedBankLane e 0#4 false (addrExprBankName ae) == k.val
        | _ => false) = true := by native_decide
  intro k hk hre
  have hre0 : coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) 0#4 false = true := by
    have : ∀ (k : Nat), k < 27 →
        coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) wbank false =
        coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) 0#4 false := by
      intro k hk
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 => rfl
      | _ + 27 => omega
    rwa [this k hk] at hre
  have hany := hmemBank ⟨c.pc.toNat, hpcLt⟩ (c.ell.getLsbD 2) ⟨k, hk⟩ (by simpa [hpcBv] using hre0)
  rw [List.any_eq_true] at hany
  rcases hany with ⟨op, hopMem, hopEq⟩
  cases op with
  | imm _ => cases hopEq
  | idx _ => cases hopEq
  | addr ae =>
    have hlaneEq : expectedBankLane (c.ell.getLsbD 2) 0#4 false (addrExprBankName ae) = k := beq_iff_eq.mp hopEq
    have hlaneSame : expectedBankLane (c.ell.getLsbD 2) ((weightAddrSpec c tok).extractLsb' 14 4) false (addrExprBankName ae) = k := by
      have hneW : addrExprBankName ae ≠ ":weights" := by
        intro hw; rw [hw] at hlaneEq; simp [expectedBankLane] at hlaneEq; omega
      have hneE : addrExprBankName ae ≠ ":exp" := by
        intro he; rw [he] at hlaneEq; simp [expectedBankLane] at hlaneEq; omega
      have : expectedBankLane (c.ell.getLsbD 2) ((weightAddrSpec c tok).extractLsb' 14 4) false (addrExprBankName ae) =
          expectedBankLane (c.ell.getLsbD 2) 0#4 false (addrExprBankName ae) := by
        unfold expectedBankLane; repeat' (split <;> first | rfl | contradiction)
      rw [this, hlaneEq]
    have haEq := hEv ae hopMem
    rw [hlaneSame] at haEq
    -- `(some (tpEvalAddr (ctrlEnv c) ae), ...)` is in `(curTx c ram tape).args`!
    have hinArgs : (some (tpEvalAddr (ctrlEnv c) ae), tpRead (tpEvalAddr (ctrlEnv c) ae) ram netlistRomFn tape) ∈
        (curTx c ram tape).args := by
      have h1 : (some (tpEvalAddr (ctrlEnv c) ae), tpRead (tpEvalAddr (ctrlEnv c) ae) ram netlistRomFn tape) ∈
          tpEvalArgs (pcInstr c.pc.toNat).args (ctrlEnv c) ram netlistRomFn tape := by
        unfold tpEvalArgs
        exact List.mem_map.mpr ⟨.addr ae, hopMem, rfl⟩
      unfold curTx tpTransaction
      dsimp only
      cases (pcInstr c.pc.toNat).op
      all_goals try exact h1
      all_goals exact List.mem_append_left _ h1
    have hw := hStepOk.1 _ hinArgs
    dsimp only at hw
    rw [haEq] at hw
    cases hca : coreReadLaneAddr c tok k with
    | rom _ _ _ _ =>
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 => simp [coreReadLaneAddr] at hca
      | _ + 27 => omega
    | scalar _ => rw [hca] at hw; exact hw
    | idx1 bnk _ =>
      cases bnk <;> (try (rw [hca] at hw; exact hw))
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 => simp [coreReadLaneAddr] at hca
      | _ + 27 => omega
    | idx2 _ _ _ => rw [hca] at hw; exact hw
    | idx3 _ _ _ _ => rw [hca] at hw; exact hw

private theorem scoreProb_ra_div_mod (a : BitVec 3) (b : BitVec 7) :
    (a ++ b).toNat / 128 = a.toNat ∧ (a ++ b).toNat % 128 = b.toNat := by
  have hall : ∀ (x : BitVec 3) (y : BitVec 7), (x ++ y).toNat / 128 = x.toNat ∧ (x ++ y).toNat % 128 = y.toNat := by native_decide
  exact hall a b

private theorem kv_ra_div_mod (c : CoreCtrlRegs) (hellLt : c.ell < 5#3) :
    let kvRa := kvRa14Spec c
    (c.ell.getLsbD 2 = false → kvRa.toNat / 4096 = c.ell.toNat) ∧
    (c.ell.getLsbD 2 = true → c.ell.toNat = 4) ∧
    (kvRa.toNat % 4096) / 32 = (c.jj.truncate 7).toNat ∧
    kvRa.toNat % 32 = ((c.ii.extractLsb' 1 2) ++ c.kk).toNat := by
  have hall : ∀ (e : BitVec 2) (j : BitVec 7) (m : BitVec 5),
      ((e ++ j) ++ m : BitVec 14).toNat = e.toNat * 4096 + j.toNat * 32 + m.toNat := by
    intro e j m
    have hbv : ((e ++ j) ++ m).zeroExtend 15 =
        e.zeroExtend 15 * 4096#15 + j.zeroExtend 15 * 32#15 + m.zeroExtend 15 := by bv_decide
    have hnat := congrArg BitVec.toNat hbv
    have he := e.isLt; have hj := j.isLt; have hm := m.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at hnat
    rw [Nat.mod_eq_of_lt (by omega : ((e ++ j) ++ m).toNat < 2 ^ 15),
        Nat.mod_eq_of_lt (by omega : e.toNat < 2 ^ 15),
        Nat.mod_eq_of_lt (by omega : j.toNat < 2 ^ 15),
        Nat.mod_eq_of_lt (by omega : m.toNat < 2 ^ 15)] at hnat
    omega
  have hval : (kvRa14Spec c).toNat =
      (c.ell.truncate 2).toNat * 4096 + (c.jj.truncate 7).toNat * 32 + ((c.ii.extractLsb' 1 2) ++ c.kk).toNat := by
    have hassoc : kvRa14Spec c = ((c.ell.truncate 2 ++ c.jj.truncate 7) ++ (c.ii.extractLsb' 1 2 ++ c.kk)) := by
      unfold kvRa14Spec; bv_decide
    rw [hassoc]; exact hall _ _ _
  have he2 := (c.ell.truncate 2).isLt
  have hj7 := (c.jj.truncate 7).isLt
  have hm5 := ((c.ii.extractLsb' 1 2) ++ c.kk).isLt
  have h3 := c.ell.isLt
  refine ⟨?_, ?_, by omega, by omega⟩
  · intro hlo
    have hlt4 : c.ell.toNat < 4 := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] at hlo
      simp only [decide_eq_false_iff_not] at hlo; omega
    have ht : (c.ell.truncate 2).toNat = c.ell.toNat := by
      rw [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt4]
    omega
  · intro hhi
    have hlt5 : c.ell.toNat < 5 := hellLt
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] at hhi
    simp only [decide_eq_true_eq] at hhi; omega

/-- On `age = 0 → 1`, `nextCoreReadLatches` establishes `Age0LatchesMatch`! -/
theorem nextCoreReadLatches_age0_establishes (c : CoreCtrlRegs) (ram : RamState)
    (written : Addr → Bool) (tape : List Nat) (lat : CoreReadLatches) (wromBank : BitVec 4)
    (hbusy : c.busy = true) (hfault : c.fault = false) (hage0 : c.age = 0#7)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hkkLt : c.kk.zeroExtend 10 < pcNk c.pc)
    (hfinalEll : c.pc = 94#8 → c.ell = 0#3)
    (hStepOk : CoreStepOk c.pc.toNat written (curTx c ram tape)) :
    let tapeNext := if c.pc == 0#8 then BitVec.ofNat 9 (tape.getD c.pos.toNat 0) else lat.tape
    let tapeKNext := if c.pc == 0#8 then true else lat.tapeK
    let lat' := nextCoreReadLatches c true ram written lat tapeNext tapeKNext
    let wread := (c.pc != 1#8) && isWeightPc c.pc
    let wromBank' := if wread then (weightAddrSpec c lat.token).extractLsb' 14 4 else wromBank
    Age0LatchesMatch { c with age := 1#7 } ram tape lat' wromBank' := by
  intro tapeNext tapeKNext lat' wread wromBank'
  have hWr := age0_readLane_written c ram written tape lat.token ((weightAddrSpec c lat'.token).extractLsb' 14 4)
    hpcLt hellLt hiiLt hjjLt hkkLt hfinalEll hStepOk
  have hlive : (c.busy && true && !c.fault) = true := by simp [hbusy, hfault]
  have hfetch : (c.busy && true && !c.fault && (c.age == 0#7)) = true := by simp [hbusy, hfault, hage0]
  have hsc := scoreProb_ra_div_mod (c.ii.truncate 3) (c.jj.truncate 7)
  have hkv := kv_ra_div_mod c hellLt
  have hwaddrSame : c.pc ≠ 1#8 → weightAddrSpec c lat'.token = weightAddrSpec c lat.token := by
    intro hne
    have hne' : (c.pc == 1#8) = false := beq_false_of_ne hne
    have htokSame : lat'.token = lat.token := by simp [lat', nextCoreReadLatches, hfetch, hne']
    rw [htokSame]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk hre
    dsimp only at hre ⊢
    have hreC : coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) ((weightAddrSpec c lat'.token).extractLsb' 14 4) false = true := hre
    match k with
    | 0  =>
      have hW : written (.scalar .token) = true := hWr 0 (by omega) hreC
      have hp : (c.pc == 1#8) = true := hreC
      simp [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, hW]
    | 1  =>
      have hW : written (.scalar .ss) = true := hWr 1 (by omega) hreC
      have hp : (c.pc == 3#8 || c.pc == 4#8 || c.pc == 60#8 || c.pc == 61#8 || c.pc == 91#8 || c.pc == 92#8) = true := hreC
      simp [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, hW]
    | 2  =>
      have hW : written (.scalar .den) = true := hWr 2 (by omega) hreC
      have hp : (c.pc == 5#8 || c.pc == 8#8 || c.pc == 62#8 || c.pc == 65#8 || c.pc == 93#8 || c.pc == 96#8) = true := hreC
      simp [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, hW]
    | 3  =>
      have hW : written (.scalar .a) = true := hWr 3 (by omega) hreC
      have hp : (c.pc == 7#8 || c.pc == 8#8 || c.pc == 9#8 || c.pc == 13#8 || c.pc == 17#8 || c.pc == 21#8 ||
          c.pc == 23#8 || c.pc == 25#8 || c.pc == 31#8 || c.pc == 33#8 || c.pc == 45#8 || c.pc == 48#8 || c.pc == 56#8 || c.pc == 58#8 ||
          c.pc == 64#8 || c.pc == 65#8 || c.pc == 66#8 || c.pc == 70#8 || c.pc == 74#8 || c.pc == 76#8 || c.pc == 79#8 || c.pc == 81#8 ||
          c.pc == 82#8 || c.pc == 87#8 || c.pc == 89#8 || c.pc == 95#8 || c.pc == 96#8 || c.pc == 97#8) = true := hreC
      simp [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, hW]
    | 4  =>
      have hW : written (.scalar .b) = true := hWr 4 (by omega) hreC
      have hp : (c.pc == 26#8 || c.pc == 28#8 || c.pc == 34#8 || c.pc == 36#8 || c.pc == 79#8 || c.pc == 82#8 || c.pc == 83#8) = true := hreC
      simp [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, hW]
    | 5  =>
      have hW : written (.scalar .c) = true := hWr 5 (by omega) hreC
      have hp : (c.pc == 27#8 || c.pc == 29#8 || c.pc == 35#8 || c.pc == 37#8) = true := hreC
      simp [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, hW]
    | 6  =>
      have hW : written (.scalar .e) = true := hWr 6 (by omega) hreC
      have hp : (c.pc == 77#8 || c.pc == 80#8) = true := hreC
      simp [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, hW]
    | 7  =>
      have hW : written (.scalar .best) = true := hWr 7 (by omega) hreC
      have hp : (c.pc == 102#8 || c.pc == 103#8) = true := hreC
      simp [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, hW]
    | 8  =>
      have hW : written (.scalar .winner) = true := hWr 8 (by omega) hreC
      have hp : (c.pc == 102#8) = true := hreC
      simp [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, hW]
    | 9  =>
      have hW : written (.idx1 .x (xRaSpec c).toNat) = true := hWr 9 (by omega) hreC
      have hp : (c.pc == 3#8 || c.pc == 6#8 || c.pc == 57#8 || c.pc == 60#8 || c.pc == 63#8 || c.pc == 88#8 || c.pc == 91#8 || c.pc == 94#8) = true := hreC
      simp only [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, Bool.and_true, Bool.true_and, Bool.not_false, beq_self_eq_true, ↓reduceIte, hW, and_self]
    | 10 =>
      have hW : written (.idx1 .n (nRaSpec c).toNat) = true := hWr 10 (by omega) hreC
      have hp : (c.pc == 11#8 || c.pc == 15#8 || c.pc == 19#8 || c.pc == 68#8 || c.pc == 72#8 || c.pc == 99#8) = true := hreC
      simp only [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, Bool.and_true, Bool.true_and, Bool.not_false, beq_self_eq_true, ↓reduceIte, hW, and_self]
    | 11 =>
      have hW : written (.idx1 .q (qRaSpec c).toNat) = true := hWr 11 (by omega) hreC
      have hp : (c.pc == 11#8 || c.pc == 12#8 || c.pc == 22#8 || c.pc == 23#8 || c.pc == 24#8 || c.pc == 25#8 || c.pc == 43#8) = true := hreC
      simp only [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, Bool.and_true, Bool.true_and, Bool.not_false, beq_self_eq_true, ↓reduceIte, hW, and_self]
    | 12 =>
      have hW : written (.idx1 .k (kRaSpec c).toNat) = true := hWr 12 (by omega) hreC
      have hp : (c.pc == 15#8 || c.pc == 16#8 || c.pc == 30#8 || c.pc == 31#8 || c.pc == 32#8 || c.pc == 33#8 || c.pc == 38#8) = true := hreC
      simp only [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, Bool.and_true, Bool.true_and, Bool.not_false, beq_self_eq_true, ↓reduceIte, hW, and_self]
    | 13 =>
      have hW : written (.idx1 .v (vRaSpec c).toNat) = true := hWr 13 (by omega) hreC
      have hp : (c.pc == 19#8 || c.pc == 20#8 || c.pc == 39#8) = true := hreC
      simp only [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, Bool.and_true, Bool.true_and, Bool.not_false, beq_self_eq_true, ↓reduceIte, hW, and_self]
    | 14 =>
      have hW : written (.idx1 .out (outRaSpec c).toNat) = true := hWr 14 (by omega) hreC
      have hp : (c.pc == 54#8 || c.pc == 55#8 || c.pc == 57#8 || c.pc == 85#8 || c.pc == 86#8 || c.pc == 88#8) = true := hreC
      simp only [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, Bool.and_true, Bool.true_and, Bool.not_false, beq_self_eq_true, ↓reduceIte, hW, and_self]
    | 15 =>
      have hW : written (.idx2 .score (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat) = true := hWr 15 (by omega) hreC
      have hp : (c.pc == 43#8 || c.pc == 44#8 || c.pc == 46#8 || c.pc == 47#8) = true := hreC
      simp only [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, Bool.and_true, Bool.true_and,
        Bool.not_false, beq_self_eq_true, ↓reduceIte, scoreRaSpec, hsc.1, hsc.2, hW, and_self]
    | 16 =>
      have hW : written (.idx2 .prob (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat) = true := hWr 16 (by omega) hreC
      have hp : (c.pc == 49#8 || c.pc == 51#8) = true := hreC
      simp only [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, Bool.and_true, Bool.true_and,
        Bool.not_false, beq_self_eq_true, ↓reduceIte, probRaSpec, hsc.1, hsc.2, hW, and_self]
    | 17 =>
      have hW : written (.idx1 .max (maxRaSpec c).toNat) = true := hWr 17 (by omega) hreC
      have hp : (c.pc == 46#8 || c.pc == 47#8) = true := hreC
      simp only [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, Bool.and_true, Bool.true_and, Bool.not_false, beq_self_eq_true, ↓reduceIte, hW, and_self]
    | 18 =>
      have hW : written (.idx1 .sum (sumRaSpec c).toNat) = true := hWr 18 (by omega) hreC
      have hp : (c.pc == 49#8 || c.pc == 52#8) = true := hreC
      simp only [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, Bool.and_true, Bool.true_and, Bool.not_false, beq_self_eq_true, ↓reduceIte, hW, and_self]
    | 19 =>
      have hW : written (.idx1 .att (attRaSpec c).toNat) = true := hWr 19 (by omega) hreC
      have hp : (c.pc == 51#8 || c.pc == 52#8 || c.pc == 54#8) = true := hreC
      simp only [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, Bool.and_true, Bool.true_and, Bool.not_false, beq_self_eq_true, ↓reduceIte, hW, and_self]
    | 20 =>
      have hW : written (.idx1 .gate (gateRaSpec c).toNat) = true := hWr 20 (by omega) hreC
      have hp : (c.pc == 68#8 || c.pc == 69#8 || c.pc == 75#8 || c.pc == 77#8 || c.pc == 78#8 || c.pc == 85#8) = true := hreC
      simp only [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, Bool.and_true, Bool.true_and, Bool.not_false, beq_self_eq_true, ↓reduceIte, hW, and_self]
    | 21 =>
      have hW : written (.idx1 .up (upRaSpec c).toNat) = true := hWr 21 (by omega) hreC
      have hp : (c.pc == 72#8 || c.pc == 73#8 || c.pc == 78#8) = true := hreC
      simp only [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, Bool.and_true, Bool.true_and, Bool.not_false, beq_self_eq_true, ↓reduceIte, hW, and_self]
    | 22 =>
      have hW : written (.idx1 .logit (logitRaSpec c).toNat) = true := hWr 22 (by omega) hreC
      have hp : (c.pc == 99#8 || c.pc == 100#8 || c.pc == 102#8 || c.pc == 103#8) = true := hreC
      simp only [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp, Bool.and_true, Bool.true_and, Bool.not_false, beq_self_eq_true, ↓reduceIte, hW, and_self]
    | 23 =>
      have hW : written (.idx3 .kc c.ell.toNat (c.jj.truncate 7).toNat (c.ii.extractLsb' 1 2 ++ c.kk).toNat) = true := hWr 23 (by omega) hreC
      have hp : ((c.pc == 43#8) && !c.ell.getLsbD 2) = true := hreC
      rcases (Bool.and_eq_true _ _).mp hp with ⟨hp43, hlo⟩
      have hloF : c.ell.getLsbD 2 = false := by cases h : c.ell.getLsbD 2 with | false => rfl | true => rw [h] at hlo; cases hlo
      simp only [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp43, hloF, Bool.and_true, Bool.true_and,
        Bool.not_false, beq_self_eq_true, ↓reduceIte, hkv.1 hloF, hkv.2.2.1, hkv.2.2.2, hW, and_self]
    | 24 =>
      have hW : written (.idx3 .kc c.ell.toNat (c.jj.truncate 7).toNat (c.ii.extractLsb' 1 2 ++ c.kk).toNat) = true := hWr 24 (by omega) hreC
      have hp : ((c.pc == 43#8) && c.ell.getLsbD 2) = true := hreC
      rcases (Bool.and_eq_true _ _).mp hp with ⟨hp43, hhi⟩
      have h4 := hkv.2.1 hhi
      have hW4 : written (.idx3 .kc 4 (c.jj.truncate 7).toNat (c.ii.extractLsb' 1 2 ++ c.kk).toNat) = true := by rwa [h4] at hW
      simp only [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp43, hhi, h4, Bool.and_true, Bool.true_and,
        Bool.not_false, beq_self_eq_true, ↓reduceIte, hkv.2.2.1, hkv.2.2.2, hW4, and_self]
    | 25 =>
      have hW : written (.idx3 .vc c.ell.toNat (c.jj.truncate 7).toNat (c.ii.extractLsb' 1 2 ++ c.kk).toNat) = true := hWr 25 (by omega) hreC
      have hp : ((c.pc == 51#8) && !c.ell.getLsbD 2) = true := hreC
      rcases (Bool.and_eq_true _ _).mp hp with ⟨hp51, hlo⟩
      have hloF : c.ell.getLsbD 2 = false := by cases h : c.ell.getLsbD 2 with | false => rfl | true => rw [h] at hlo; cases hlo
      simp only [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp51, hloF, Bool.and_true, Bool.true_and,
        Bool.not_false, beq_self_eq_true, ↓reduceIte, hkv.1 hloF, hkv.2.2.1, hkv.2.2.2, hW, and_self]
    | 26 =>
      have hW : written (.idx3 .vc c.ell.toNat (c.jj.truncate 7).toNat (c.ii.extractLsb' 1 2 ++ c.kk).toNat) = true := hWr 26 (by omega) hreC
      have hp : ((c.pc == 51#8) && c.ell.getLsbD 2) = true := hreC
      rcases (Bool.and_eq_true _ _).mp hp with ⟨hp51, hhi⟩
      have h4 := hkv.2.1 hhi
      have hW4 : written (.idx3 .vc 4 (c.jj.truncate 7).toNat (c.ii.extractLsb' 1 2 ++ c.kk).toNat) = true := by rwa [h4] at hW
      simp only [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp51, hhi, h4, Bool.and_true, Bool.true_and,
        Bool.not_false, beq_self_eq_true, ↓reduceIte, hkv.2.2.1, hkv.2.2.2, hW4, and_self]
    | 43 =>
      have hp : (c.pc == 22#8 || c.pc == 23#8 || c.pc == 24#8 || c.pc == 25#8 ||
          c.pc == 30#8 || c.pc == 31#8 || c.pc == 32#8 || c.pc == 33#8) = true := hreC
      simp [lat', nextCoreReadLatches, hbusy, hfault, hage0, hp]
    | 46 =>
      have hp : (c.pc == 0#8) = true := hreC
      simp [lat', nextCoreReadLatches, hbusy, hfault, hage0, tapeNext, tapeKNext, hp]
    | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 44 | 45 => trivial
    | _ + 47 => omega
  · intro h43; dsimp only at h43; simp [lat', nextCoreReadLatches, hbusy, hfault, hage0, h43]
  · intro h51; dsimp only at h51; simp [lat', nextCoreReadLatches, hbusy, hfault, hage0, h51]
  · intro hisW hne1
    dsimp only at hisW hne1 ⊢
    have hne1b : (c.pc != 1#8) = true := by simp [bne, beq_false_of_ne hne1]
    have hwrT : wread = true := by simp [wread, hne1b, hisW]
    rw [hwaddrSame hne1]
    simp [lat', nextCoreReadLatches, hbusy, hfault, hage0, hne1b, hisW, wromBank', hwrT]

/-- On `age = 1 → 2`, `nextCoreReadLatches` preserves `Age0LatchesMatch` and establishes `Age1WeightMatch`! -/
theorem nextCoreReadLatches_age1_preserves (c : CoreCtrlRegs) (ram : RamState)
    (written : Addr → Bool) (tape : List Nat) (lat : CoreReadLatches) (wromBank : BitVec 4)
    (hbusy : c.busy = true) (hfault : c.fault = false) (hage1 : c.age = 1#7)
    (hAge0 : Age0LatchesMatch c ram tape lat wromBank) :
    let lat' := nextCoreReadLatches c true ram written lat lat.tape lat.tapeK
    let wread := c.pc == 1#8
    let wromBank' := if wread then (weightAddrSpec c lat.token).extractLsb' 14 4 else wromBank
    Age0LatchesMatch { c with age := 2#7 } ram tape lat' wromBank' ∧
    Age1WeightMatch { c with age := 2#7 } lat' wromBank' := by
  intro lat' wread wromBank'
  have htokEq : lat'.token = lat.token := by simp [lat', nextCoreReadLatches, hage1]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k hk hre
    have hre' : coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) ((weightAddrSpec c lat.token).extractLsb' 14 4) false = true := by
      simpa [htokEq] using hre
    have h0 := hAge0.1 k hk hre'
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 43 | 46 =>
      simpa [lat', nextCoreReadLatches, hage1] using h0
    | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 44 | 45 => trivial
    | _ + 47 => omega
  · intro h43; simpa [lat', nextCoreReadLatches, hage1] using hAge0.2.1 h43
  · intro h51; simpa [lat', nextCoreReadLatches, hage1] using hAge0.2.2.1 h51
  · intro hisW hne1
    have hne1b : (c.pc == 1#8) = false := beq_false_of_ne hne1
    have h0 := hAge0.2.2.2 hisW hne1
    simpa [lat', nextCoreReadLatches, hbusy, hfault, hage1, hne1b, htokEq, wromBank', wread] using h0
  · intro h1
    have h1b : (c.pc == 1#8) = true := by rw [h1]; rfl
    simp [lat', nextCoreReadLatches, hbusy, hfault, hage1, h1b, htokEq, wromBank', wread]

/-! ## 3. Exact 104-PC Operand Equality (`dpArg0Spec`, `dpArg1Spec`, `dpArg2Spec`, `dpSimpleSpec`) -/

/-- Exact operand-source tag for every slot of `dpArg0Val` / `dpArg1Val` / `dpArg2Val`. -/
private inductive ArgSrc where
  | const (v : Int)
  | idxI
  | lane (k : Nat) -- 0..22, 43 (rotary), 46 (tape)
  | weightQ
  | kc
  | vc
  deriving DecidableEq

private def arg0SrcOf (pc : Nat) : ArgSrc :=
  if pc == 0 then .lane 46
  else if pc == 1 then .lane 0
  else if pc == 3 || pc == 60 || pc == 91 then .lane 1
  else if pc == 4 || pc == 61 || pc == 92 then .const 10737
  else if pc == 5 || pc == 62 || pc == 93 then .lane 2
  else if pc == 6 || pc == 57 || pc == 63 || pc == 88 || pc == 94 then .lane 9
  else if pc == 7 || pc == 8 || pc == 9 || pc == 13 || pc == 17 || pc == 21 ||
          pc == 23 || pc == 25 || pc == 31 || pc == 33 || pc == 45 || pc == 48 ||
          pc == 56 || pc == 58 || pc == 64 || pc == 65 || pc == 66 || pc == 70 ||
          pc == 74 || pc == 76 || pc == 81 || pc == 87 || pc == 89 || pc == 95 ||
          pc == 96 || pc == 97 then .lane 3
  else if pc == 11 || pc == 12 || pc == 22 || pc == 24 then .lane 11
  else if pc == 15 || pc == 16 || pc == 30 || pc == 32 || pc == 38 then .lane 12
  else if pc == 19 || pc == 20 || pc == 39 then .lane 13
  else if pc == 26 || pc == 28 || pc == 34 || pc == 36 || pc == 79 || pc == 82 || pc == 83 then .lane 4
  else if pc == 27 || pc == 29 || pc == 35 || pc == 37 then .lane 5
  else if pc == 40 then .const (-1099511627776)
  else if pc == 43 || pc == 44 then .lane 15
  else if pc == 46 || pc == 47 then .lane 17
  else if pc == 49 then .lane 18
  else if pc == 51 || pc == 52 then .lane 19
  else if pc == 54 || pc == 55 || pc == 85 || pc == 86 then .lane 14
  else if pc == 68 || pc == 69 || pc == 75 || pc == 77 || pc == 78 then .lane 20
  else if pc == 72 || pc == 73 then .lane 21
  else if pc == 80 then .const 1073741824
  else if pc == 99 || pc == 100 || pc == 102 then .lane 22
  else if pc == 103 then .lane 7
  else .const 0

private def arg1SrcOf (pc : Nat) : ArgSrc :=
  if pc == 1 then .idxI
  else if pc == 3 || pc == 60 || pc == 91 then .lane 9
  else if pc == 4 || pc == 61 || pc == 92 then .lane 1
  else if pc == 6 || pc == 11 || pc == 15 || pc == 19 || pc == 54 ||
          pc == 63 || pc == 68 || pc == 72 || pc == 85 || pc == 94 || pc == 99 then .weightQ
  else if pc == 7 || pc == 20 || pc == 55 || pc == 64 || pc == 69 ||
          pc == 73 || pc == 86 || pc == 95 then .const 512
  else if pc == 8 || pc == 65 || pc == 96 then .lane 2
  else if pc == 12 || pc == 16 || pc == 81 then .const 256
  else if pc == 22 || pc == 24 || pc == 30 || pc == 32 then .lane 43
  else if pc == 23 || pc == 25 || pc == 43 then .lane 11
  else if pc == 26 || pc == 27 || pc == 34 || pc == 35 then .const 16384
  else if pc == 31 || pc == 33 then .lane 12
  else if pc == 44 then .const 11585
  else if pc == 45 then .const 8388608
  else if pc == 46 || pc == 47 then .lane 15
  else if pc == 49 || pc == 51 then .lane 16
  else if pc == 52 then .lane 18
  else if pc == 57 || pc == 88 then .lane 14
  else if pc == 77 || pc == 80 then .lane 6
  else if pc == 78 then .lane 21
  else if pc == 79 || pc == 82 then .lane 3
  else if pc == 102 then .lane 7
  else if pc == 103 then .lane 22
  else .const 0

private def arg2SrcOf (pc : Nat) : ArgSrc :=
  if pc == 3 || pc == 60 || pc == 91 then .lane 9
  else if pc == 4 || pc == 61 || pc == 92 then .const 256
  else if pc == 11 || pc == 15 || pc == 19 || pc == 68 || pc == 72 || pc == 99 then .lane 10
  else if pc == 23 || pc == 25 || pc == 31 || pc == 33 then .lane 43
  else if pc == 43 then .kc
  else if pc == 51 then .vc
  else if pc == 54 then .lane 19
  else if pc == 77 then .const 1073741824
  else if pc == 85 then .lane 20
  else if pc == 102 then .idxI
  else .const 0

private def evalArgSrc (src : ArgSrc) (ii : BitVec 9) (lat : CoreReadLatches) : BitVec 64 :=
  match src with
  | .const v => BitVec.ofInt 64 v
  | .idxI    => ii.zeroExtend 64
  | .lane 0  => lat.token.signExtend 64
  | .lane 1  => lat.ss.signExtend 64
  | .lane 2  => lat.den.signExtend 64
  | .lane 3  => lat.a
  | .lane 4  => lat.b
  | .lane 5  => lat.c
  | .lane 6  => lat.e.signExtend 64
  | .lane 7  => lat.best.signExtend 64
  | .lane 8  => lat.winner.signExtend 64
  | .lane 9  => lat.x.signExtend 64
  | .lane 10 => lat.n.signExtend 64
  | .lane 11 => lat.q.signExtend 64
  | .lane 12 => lat.k.signExtend 64
  | .lane 13 => lat.v.signExtend 64
  | .lane 14 => lat.out.signExtend 64
  | .lane 15 => lat.score.signExtend 64
  | .lane 16 => lat.prob.signExtend 64
  | .lane 17 => lat.max_.signExtend 64
  | .lane 18 => lat.sum_.signExtend 64
  | .lane 19 => lat.att.signExtend 64
  | .lane 20 => lat.gate.signExtend 64
  | .lane 21 => lat.up.signExtend 64
  | .lane 22 => lat.logit.signExtend 64
  | .lane 43 => lat.rotary.signExtend 64
  | .lane 46 => lat.tape.zeroExtend 64
  | .lane _  => 0#64
  | .weightQ => lat.weightQ.signExtend 64
  | .kc      => (if lat.kcSel then lat.kc1 else lat.kc0).signExtend 64
  | .vc      => (if lat.vcSel then lat.vc1 else lat.vc0).signExtend 64

private def knownArgSrc (src : ArgSrc) (lat : CoreReadLatches) : Bool :=
  match src with
  | .const _ | .idxI => true
  | .lane 0  => lat.tokenK
  | .lane 1  => lat.ssK
  | .lane 2  => lat.denK
  | .lane 3  => lat.aK
  | .lane 4  => lat.bK
  | .lane 5  => lat.cK
  | .lane 6  => lat.eK
  | .lane 7  => lat.bestK
  | .lane 8  => lat.winnerK
  | .lane 9  => lat.xK
  | .lane 10 => lat.nK
  | .lane 11 => lat.qK
  | .lane 12 => lat.kK
  | .lane 13 => lat.vK
  | .lane 14 => lat.outK
  | .lane 15 => lat.scoreK
  | .lane 16 => lat.probK
  | .lane 17 => lat.maxK
  | .lane 18 => lat.sumK
  | .lane 19 => lat.attK
  | .lane 20 => lat.gateK
  | .lane 21 => lat.upK
  | .lane 22 => lat.logitK
  | .lane 43 => lat.rotaryK
  | .lane 46 => lat.tapeK
  | .lane _  => true
  | .weightQ => lat.weightK
  | .kc      => lat.kcSelK && (if lat.kcSel then lat.kc1K else lat.kc0K)
  | .vc      => lat.vcSelK && (if lat.vcSel then lat.vc1K else lat.vc0K)

private def argSrcOfOperand : Option OperandExpr → ArgSrc
  | none => .const 0
  | some (.imm v) => .const v
  | some (.idx .varI) => .idxI
  | some (.idx _) => .const 0
  | some (.addr ae) =>
    match addrExprBankName ae with
    | ":token"  => .lane 0  | ":ss"    => .lane 1  | ":den"   => .lane 2
    | ":a"      => .lane 3  | ":b"     => .lane 4  | ":c"     => .lane 5
    | ":e"      => .lane 6  | ":best"  => .lane 7  | ":winner" => .lane 8
    | ":x"      => .lane 9  | ":n"     => .lane 10 | ":q"     => .lane 11
    | ":k"      => .lane 12 | ":v"     => .lane 13 | ":out"   => .lane 14
    | ":score"  => .lane 15 | ":prob"  => .lane 16 | ":max"   => .lane 17
    | ":sum"    => .lane 18 | ":att"   => .lane 19 | ":gate"  => .lane 20
    | ":up"     => .lane 21 | ":logit" => .lane 22 | ":rotary" => .lane 43
    | ":tape"   => .lane 46 | ":weights" => .weightQ
    | ":kc"     => .kc      | ":vc"    => .vc
    | _         => .const 0

private theorem dpArg_eq_evalArgSrc (pc : BitVec 8) (hpc : pc < 104#8) (ii : BitVec 9) (lat : CoreReadLatches) :
    dpArg0Spec pc lat = evalArgSrc (arg0SrcOf pc.toNat) ii lat ∧
    dpArg0KnownSpec pc lat = knownArgSrc (arg0SrcOf pc.toNat) lat ∧
    dpArg1Spec pc ii lat = evalArgSrc (arg1SrcOf pc.toNat) ii lat ∧
    dpArg1KnownSpec pc lat = knownArgSrc (arg1SrcOf pc.toNat) lat ∧
    dpArg2Spec pc ii lat = evalArgSrc (arg2SrcOf pc.toNat) ii lat ∧
    dpArg2KnownSpec pc lat = knownArgSrc (arg2SrcOf pc.toNat) lat := by
  have hall : ∀ p : Fin 104,
      let bv := BitVec.ofNat 8 p.val
      dpArg0Spec bv lat = evalArgSrc (arg0SrcOf p.val) ii lat ∧
      dpArg0KnownSpec bv lat = knownArgSrc (arg0SrcOf p.val) lat ∧
      dpArg1Spec bv ii lat = evalArgSrc (arg1SrcOf p.val) ii lat ∧
      dpArg1KnownSpec bv lat = knownArgSrc (arg1SrcOf p.val) lat ∧
      dpArg2Spec bv ii lat = evalArgSrc (arg2SrcOf p.val) ii lat ∧
      dpArg2KnownSpec bv lat = knownArgSrc (arg2SrcOf p.val) lat := by
    intro ⟨p, hp⟩
    match p with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
    | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39
    | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59
    | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 | 77 | 78 | 79
    | 80 | 81 | 82 | 83 | 84 | 85 | 86 | 87 | 88 | 89 | 90 | 91 | 92 | 93 | 94 | 95 | 96 | 97 | 98 | 99
    | 100 | 101 | 102 | 103 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | _ + 104 => omega
  have hbv : BitVec.ofNat 8 pc.toNat = pc := BitVec.eq_of_toNat_eq (by simp)
  simpa [hbv] using hall ⟨pc.toNat, hpc⟩

private theorem argSrc_matches_pcInstr : ∀ p : Fin 104,
    arg0SrcOf p.val = argSrcOfOperand (pcInstr p.val).args[0]? ∧
    arg1SrcOf p.val = argSrcOfOperand (pcInstr p.val).args[1]? ∧
    arg2SrcOf p.val = argSrcOfOperand (pcInstr p.val).args[2]? := by
  native_decide

private theorem argSrc_re_active : ∀ p : Fin 104,
    let bv := BitVec.ofNat 8 p.val
    (∀ slot : Fin 3,
      let src := match slot.val with | 0 => arg0SrcOf p.val | 1 => arg1SrcOf p.val | _ => arg2SrcOf p.val
      (match src with
      | .lane k => coreReadLaneRe k bv 0#7 false 0#4 false
      | .weightQ => isWeightPc bv && (bv != 1#8)
      | .kc => bv == 43#8
      | .vc => bv == 51#8
      | _ => true) = true) := by
  native_decide

private theorem rotary_decode_eq_netlistRomFn (c : CoreCtrlRegs) (_hpc : c.pc < 104#8) :
    decodeRotaryWord (rotaryRaSpec c).toNat =
      netlistRomFn (if (c.pc == 23#8 || c.pc == 24#8 || c.pc == 31#8 || c.pc == 32#8) then .sin else .cos)
        0 c.pos.toNat (c.ii.truncate 2).toNat := by
  have hall : ∀ (s : Bool) (p : BitVec 7) (q : BitVec 2),
      (BitVec.ofBool s ++ p ++ q : BitVec 10).toNat = (if s then 512 else 0) + p.toNat * 4 + q.toNat := by native_decide
  dsimp only [netlistRomFn, rotaryRaSpec]
  rw [hall]
  cases (c.pc == 23#8 || c.pc == 24#8 || c.pc == 31#8 || c.pc == 32#8) <;> simp

private theorem weight_decode_eq_netlistRomFn (c : CoreCtrlRegs) (tok : BitVec 10)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (htokLt : (c.pc == 1#8) = true → tok.toNat < 512)
    (hfinalEll : c.pc = 94#8 → c.ell = 0#3)
    (hisW : isWeightPc c.pc = true) :
    decodeWeightWord (weightAddrSpec c tok).toNat =
      tpRead (coreReadLaneAddr c tok 27) RamState.empty netlistRomFn [] := by
  have hf := weightAddrSpec_toNat_eq c tok hpcLt hellLt hiiLt hjjLt htokLt hfinalEll
  have hpcCases : c.pc = 1#8 ∨ c.pc = 6#8 ∨ c.pc = 11#8 ∨ c.pc = 15#8 ∨ c.pc = 19#8 ∨ c.pc = 54#8 ∨ c.pc = 63#8 ∨
      c.pc = 68#8 ∨ c.pc = 72#8 ∨ c.pc = 85#8 ∨ c.pc = 94#8 ∨ c.pc = 99#8 := by
    revert hisW; generalize c.pc = p; revert p; decide
  rcases hpcCases with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · rw [hf.1 hp]; simp [coreReadLaneAddr, hp, tpRead, netlistRomFn]
  · rw [hf.2.1 hp]; simp [coreReadLaneAddr, hp, tpRead, netlistRomFn]
  · rw [hf.2.2.1 hp]; simp [coreReadLaneAddr, hp, tpRead, netlistRomFn]
  · rw [hf.2.2.2.1 hp]; simp [coreReadLaneAddr, hp, tpRead, netlistRomFn]
  · rw [hf.2.2.2.2.1 hp]; simp [coreReadLaneAddr, hp, tpRead, netlistRomFn]
  · rw [hf.2.2.2.2.2.1 hp]; simp [coreReadLaneAddr, hp, tpRead, netlistRomFn]
  · rw [hf.2.2.2.2.2.2.1 hp]; simp [coreReadLaneAddr, hp, tpRead, netlistRomFn]
  · rw [hf.2.2.2.2.2.2.2.1 hp]; simp [coreReadLaneAddr, hp, tpRead, netlistRomFn]
  · rw [hf.2.2.2.2.2.2.2.2.1 hp]; simp [coreReadLaneAddr, hp, tpRead, netlistRomFn]
  · rw [hf.2.2.2.2.2.2.2.2.2.1 hp]; simp [coreReadLaneAddr, hp, tpRead, netlistRomFn]
  · rw [hf.2.2.2.2.2.2.2.2.2.2.1 hp]; simp [coreReadLaneAddr, hp, tpRead, netlistRomFn]
  · rw [hf.2.2.2.2.2.2.2.2.2.2.2 hp]; simp [coreReadLaneAddr, hp, tpRead, netlistRomFn]

private theorem evalArgSrc_slot_eq (c : CoreCtrlRegs) (ram : RamState) (written : Addr → Bool)
    (tape : List Nat) (lat : CoreReadLatches) (wromBank : BitVec 4)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hkkLt : c.kk.zeroExtend 10 < pcNk c.pc)
    (hfinalEll : c.pc = 94#8 → c.ell = 0#3)
    (htapeLt : c.pc = 0#8 → tape.getD c.pos.toNat 0 < 512)
    (hbw : BankWidthInv ram written)
    (hStepOk : CoreStepOk c.pc.toNat written (curTx c ram tape))
    (hAge0 : Age0LatchesMatch c ram tape lat wromBank)
    (slot : Fin 3) :
    let src := match slot.val with | 0 => arg0SrcOf c.pc.toNat | 1 => arg1SrcOf c.pc.toNat | _ => arg2SrcOf c.pc.toNat
    knownArgSrc src lat = true ∧
    evalArgSrc src c.ii lat = BitVec.ofInt 64
      ((tpEvalArgs (pcInstr c.pc.toNat).args (ctrlEnv c) ram netlistRomFn tape).getD slot.val (none, 0)).2 := by
  have hpcBv : BitVec.ofNat 8 c.pc.toNat = c.pc := BitVec.eq_of_toNat_eq (by simp)
  have hEv := evalAddr_eq_coreReadLaneAddr c lat.token hpcLt hellLt hiiLt hjjLt hkkLt hfinalEll
  have hWr := age0_readLane_written c ram written tape lat.token ((weightAddrSpec c lat.token).extractLsb' 14 4)
    hpcLt hellLt hiiLt hjjLt hkkLt hfinalEll hStepOk
  have hM := argSrc_matches_pcInstr ⟨c.pc.toNat, hpcLt⟩
  have hAct := argSrc_re_active ⟨c.pc.toNat, hpcLt⟩ slot
  simp only [hpcBv] at hAct
  have hSrcOp : (match slot.val with | 0 => arg0SrcOf c.pc.toNat | 1 => arg1SrcOf c.pc.toNat | _ => arg2SrcOf c.pc.toNat) =
      argSrcOfOperand (pcInstr c.pc.toNat).args[slot.val]? := by
    match slot with | ⟨0, _⟩ => exact hM.1 | ⟨1, _⟩ => exact hM.2.1 | ⟨2, _⟩ => exact hM.2.2
  have hGet : ((tpEvalArgs (pcInstr c.pc.toNat).args (ctrlEnv c) ram netlistRomFn tape).getD slot.val (none, 0)).2 =
      match (pcInstr c.pc.toNat).args[slot.val]? with
      | none => 0
      | some (.imm v) => v
      | some (.idx e) => Int.ofNat (tpEvalIdx (ctrlEnv c) e)
      | some (.addr ae) => tpRead (tpEvalAddr (ctrlEnv c) ae) ram netlistRomFn tape := by
    unfold tpEvalArgs List.getD
    rw [List.getElem?_map]
    cases (pcInstr c.pc.toNat).args[slot.val]? with
    | none => rfl
    | some op => cases op <;> rfl
  dsimp only
  rw [hGet]
  cases hop : (pcInstr c.pc.toNat).args[slot.val]? with
  | none =>
    rw [hop] at hSrcOp; rw [hSrcOp]; exact ⟨rfl, rfl⟩
  | some op =>
    rw [hop] at hSrcOp
    have hopMem : op ∈ (pcInstr c.pc.toNat).args := List.mem_of_getElem? hop
    cases op with
    | imm v =>
      rw [hSrcOp]; exact ⟨rfl, rfl⟩
    | idx e =>
      have heI : e = .varI := by
        have hall : ∀ p : Fin 104, ((pcInstr p.val).args.all fun | .idx .varI => true | .idx _ => false | _ => true) = true := by native_decide
        have h1 := List.all_eq_true.mp (hall ⟨c.pc.toNat, hpcLt⟩) (.idx e) hopMem
        cases e <;> simp at h1 ⊢
      subst heI
      rw [hSrcOp]
      refine ⟨rfl, ?_⟩
      dsimp only [argSrcOfOperand, evalArgSrc, tpEvalIdx, ctrlEnv]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
      have hiiLt9 : c.ii.toNat < 512 := c.ii.isLt
      change c.ii.toNat % 2 ^ 64 = ((c.ii.toNat : Int) % (2 ^ 64 : Int)).toNat
      rw [Nat.mod_eq_of_lt (by omega), Int.emod_eq_of_lt (by omega) (by omega)]; rfl
    | addr ae =>
      dsimp only
      have hEvAe := hEv ae hopMem
      rw [hEvAe]
      -- Helper for signed lanes `0..22`: `bitVec_signExtend_ofInt`
      have hSignedLane : ∀ (k w : Nat) (hw0 : 0 < w) (hwLe : w ≤ 64) (a : Addr),
          k < 23 →
          (match slot.val with | 0 => arg0SrcOf c.pc.toNat | 1 => arg1SrcOf c.pc.toNat | _ => arg2SrcOf c.pc.toNat) = .lane k →
          a = coreReadLaneAddr c lat.token k →
          validRamAddr a = true →
          addrBits a = w →
          (∀ t, tpRead a ram netlistRomFn t = ram a) →
          expectedBankLane (c.ell.getLsbD 2) ((weightAddrSpec c lat.token).extractLsb' 14 4) false (addrExprBankName ae) = k →
          (knownArgSrc (.lane k) lat = true ∧ evalArgSrc (.lane k) c.ii lat = (BitVec.ofInt w (ram a)).signExtend 64) →
          knownArgSrc (.lane k) lat = true ∧
          evalArgSrc (.lane k) c.ii lat = BitVec.ofInt 64 (tpRead (coreReadLaneAddr c lat.token
            (expectedBankLane (c.ell.getLsbD 2) ((weightAddrSpec c lat.token).extractLsb' 14 4) false (addrExprBankName ae))) ram netlistRomFn tape) := by
        intro k w hw0 hwLe a hk23 hsrc ha hva hab htp hexp hke
        rw [hexp, ← ha, htp]
        refine ⟨hke.1, ?_⟩
        rw [hke.2]
        rw [hsrc] at hAct
        have hre : coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) ((weightAddrSpec c lat.token).extractLsb' 14 4) false = true := by
          match k with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
          | 16 | 17 | 18 | 19 | 20 | 21 | 22 => exact hAct
          | _ + 23 => omega
        have hwr := hWr k (by omega) hre
        rw [← ha] at hwr
        have hf := bankValOk_implies_fitsSigned_addr a (ram a) hva (hbw a hwr)
        rw [hab] at hf
        exact bitVec_signExtend_ofInt hw0 hwLe (ram a) hf
      have hReLane : ∀ k, k < 23 ∨ k = 43 ∨ k = 46 →
          (match slot.val with | 0 => arg0SrcOf c.pc.toNat | 1 => arg1SrcOf c.pc.toNat | _ => arg2SrcOf c.pc.toNat) = .lane k →
          coreReadLaneRe k c.pc 0#7 (c.ell.getLsbD 2) ((weightAddrSpec c lat.token).extractLsb' 14 4) false = true := by
        intro k hk hsrc; rw [hsrc] at hAct
        rcases hk with hk23 | rfl | rfl
        · match k with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
          | 16 | 17 | 18 | 19 | 20 | 21 | 22 => exact hAct
          | _ + 23 => omega
        · exact hAct
        · exact hAct
      have hne : ∀ p : Fin 104, ((pcInstr p.val).args.all fun
          | .addr ae' => addrExprBankName ae' ∈ [":token", ":ss", ":den", ":a", ":b", ":c", ":e", ":best", ":winner",
            ":x", ":n", ":q", ":k", ":v", ":out", ":score", ":prob", ":max", ":sum", ":att", ":gate",
            ":up", ":logit", ":rotary", ":tape", ":weights", ":kc", ":vc"]
          | _ => true) = true := by native_decide
      have hbkMem := List.all_eq_true.mp (hne ⟨c.pc.toNat, hpcLt⟩) (.addr ae) hopMem
      simp only [decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hbkMem
      rcases hbkMem with hbk | hbk | hbk | hbk | hbk | hbk | hbk | hbk | hbk | hbk | hbk | hbk |
        hbk | hbk | hbk | hbk | hbk | hbk | hbk | hbk | hbk | hbk | hbk | hbk | hbk | hbk | hbk | hbk <;>
        simp [argSrcOfOperand, hbk] at hSrcOp
      -- Now handle every valid bank name (cleanly, 2 lines each!)
      · rw [hSrcOp]; have h0 : lat.tokenK = true ∧ lat.token = BitVec.ofInt 10 (ram (.scalar .token)) := hAge0.1 0 (by omega) (hReLane 0 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 0 10 (by omega) (by omega) (.scalar .token) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.ssK = true ∧ lat.ss = BitVec.ofInt 48 (ram (.scalar .ss)) := hAge0.1 1 (by omega) (hReLane 1 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 1 48 (by omega) (by omega) (.scalar .ss) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.denK = true ∧ lat.den = BitVec.ofInt 48 (ram (.scalar .den)) := hAge0.1 2 (by omega) (hReLane 2 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 2 48 (by omega) (by omega) (.scalar .den) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.aK = true ∧ lat.a = BitVec.ofInt 64 (ram (.scalar .a)) := hAge0.1 3 (by omega) (hReLane 3 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 3 64 (by omega) (by omega) (.scalar .a) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2, BitVec.signExtend_eq]⟩
      · rw [hSrcOp]; have h0 : lat.bK = true ∧ lat.b = BitVec.ofInt 64 (ram (.scalar .b)) := hAge0.1 4 (by omega) (hReLane 4 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 4 64 (by omega) (by omega) (.scalar .b) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2, BitVec.signExtend_eq]⟩
      · rw [hSrcOp]; have h0 : lat.cK = true ∧ lat.c = BitVec.ofInt 64 (ram (.scalar .c)) := hAge0.1 5 (by omega) (hReLane 5 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 5 64 (by omega) (by omega) (.scalar .c) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2, BitVec.signExtend_eq]⟩
      · rw [hSrcOp]; have h0 : lat.eK = true ∧ lat.e = BitVec.ofInt 32 (ram (.scalar .e)) := hAge0.1 6 (by omega) (hReLane 6 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 6 32 (by omega) (by omega) (.scalar .e) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.bestK = true ∧ lat.best = BitVec.ofInt 48 (ram (.scalar .best)) := hAge0.1 7 (by omega) (hReLane 7 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 7 48 (by omega) (by omega) (.scalar .best) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.winnerK = true ∧ lat.winner = BitVec.ofInt 10 (ram (.scalar .winner)) := hAge0.1 8 (by omega) (hReLane 8 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 8 10 (by omega) (by omega) (.scalar .winner) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.xK = true ∧ lat.x = BitVec.ofInt 16 (ram (.idx1 .x (xRaSpec c).toNat)) := hAge0.1 9 (by omega) (hReLane 9 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 9 16 (by omega) (by omega) (.idx1 .x (xRaSpec c).toNat) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.nK = true ∧ lat.n = BitVec.ofInt 16 (ram (.idx1 .n (nRaSpec c).toNat)) := hAge0.1 10 (by omega) (hReLane 10 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 10 16 (by omega) (by omega) (.idx1 .n (nRaSpec c).toNat) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.qK = true ∧ lat.q = BitVec.ofInt 40 (ram (.idx1 .q (qRaSpec c).toNat)) := hAge0.1 11 (by omega) (hReLane 11 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 11 40 (by omega) (by omega) (.idx1 .q (qRaSpec c).toNat) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.kK = true ∧ lat.k = BitVec.ofInt 40 (ram (.idx1 .k (kRaSpec c).toNat)) := hAge0.1 12 (by omega) (hReLane 12 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 12 40 (by omega) (by omega) (.idx1 .k (kRaSpec c).toNat) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.vK = true ∧ lat.v = BitVec.ofInt 40 (ram (.idx1 .v (vRaSpec c).toNat)) := hAge0.1 13 (by omega) (hReLane 13 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 13 40 (by omega) (by omega) (.idx1 .v (vRaSpec c).toNat) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.outK = true ∧ lat.out = BitVec.ofInt 40 (ram (.idx1 .out (outRaSpec c).toNat)) := hAge0.1 14 (by omega) (hReLane 14 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 14 40 (by omega) (by omega) (.idx1 .out (outRaSpec c).toNat) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.scoreK = true ∧ lat.score = BitVec.ofInt 40 (ram (.idx2 .score (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat)) := hAge0.1 15 (by omega) (hReLane 15 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 15 40 (by omega) (by omega) (.idx2 .score (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.probK = true ∧ lat.prob = BitVec.ofInt 32 (ram (.idx2 .prob (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat)) := hAge0.1 16 (by omega) (hReLane 16 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 16 32 (by omega) (by omega) (.idx2 .prob (c.ii.truncate 3).toNat (c.jj.truncate 7).toNat) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.maxK = true ∧ lat.max_ = BitVec.ofInt 48 (ram (.idx1 .max (maxRaSpec c).toNat)) := hAge0.1 17 (by omega) (hReLane 17 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 17 48 (by omega) (by omega) (.idx1 .max (maxRaSpec c).toNat) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.sumK = true ∧ lat.sum_ = BitVec.ofInt 40 (ram (.idx1 .sum (sumRaSpec c).toNat)) := hAge0.1 18 (by omega) (hReLane 18 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 18 40 (by omega) (by omega) (.idx1 .sum (sumRaSpec c).toNat) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.attK = true ∧ lat.att = BitVec.ofInt 56 (ram (.idx1 .att (attRaSpec c).toNat)) := hAge0.1 19 (by omega) (hReLane 19 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 19 56 (by omega) (by omega) (.idx1 .att (attRaSpec c).toNat) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.gateK = true ∧ lat.gate = BitVec.ofInt 40 (ram (.idx1 .gate (gateRaSpec c).toNat)) := hAge0.1 20 (by omega) (hReLane 20 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 20 40 (by omega) (by omega) (.idx1 .gate (gateRaSpec c).toNat) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.upK = true ∧ lat.up = BitVec.ofInt 40 (ram (.idx1 .up (upRaSpec c).toNat)) := hAge0.1 21 (by omega) (hReLane 21 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 21 40 (by omega) (by omega) (.idx1 .up (upRaSpec c).toNat) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · rw [hSrcOp]; have h0 : lat.logitK = true ∧ lat.logit = BitVec.ofInt 40 (ram (.idx1 .logit (logitRaSpec c).toNat)) := hAge0.1 22 (by omega) (hReLane 22 (Or.inl (by omega)) hSrcOp)
        exact hSignedLane 22 40 (by omega) (by omega) (.idx1 .logit (logitRaSpec c).toNat) (by omega) hSrcOp rfl rfl rfl (fun _ => rfl) (by rw [hbk]; rfl) ⟨h0.1, by simp only [evalArgSrc, h0.2]⟩
      · -- `:rotary` (lane 43)
        rw [hSrcOp]
        have h0 : lat.rotaryK = true ∧ lat.rotary = BitVec.ofInt 16 (decodeRotaryWord (rotaryRaSpec c).toNat) :=
          hAge0.1 43 (by omega) (hReLane 43 (Or.inr (Or.inl rfl)) hSrcOp)
        refine ⟨h0.1, ?_⟩
        simp only [evalArgSrc, h0.2, expectedBankLane, hbk]
        have hf : fitsSigned 16 (decodeRotaryWord (rotaryRaSpec c).toNat) := by
          have := decodeRotaryWord_bounds (rotaryRaSpec c).toNat; unfold fitsSigned; omega
        rw [bitVec_signExtend_ofInt (by decide) (by decide) _ hf, rotary_decode_eq_netlistRomFn c hpcLt]
        simp [coreReadLaneAddr, tpRead]
      · -- `:tape` (lane 46)
        rw [hSrcOp]
        have hre46 := hReLane 46 (Or.inr (Or.inr rfl)) hSrcOp
        have hpc0 : c.pc = 0#8 := beq_iff_eq.mp hre46
        have h0 : lat.tapeK = true ∧ lat.tape = BitVec.ofNat 9 (tape.getD c.pos.toNat 0) :=
          hAge0.1 46 (by omega) hre46
        refine ⟨h0.1, ?_⟩
        simp only [evalArgSrc, h0.2, expectedBankLane, hbk, coreReadLaneAddr, tpRead]
        have hlt := htapeLt hpc0
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
        have hg : tape[c.pos.toNat]?.getD 0 = tape.getD c.pos.toNat 0 := rfl
        rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
        change tape.getD c.pos.toNat 0 = ((tape[c.pos.toNat]?.getD 0 : Int) % (2 ^ 64 : Int)).toNat
        rw [hg, Int.emod_eq_of_lt (by omega) (by omega)]; rfl
      · -- `:weights` (`weightQ`, `pc ≠ 1`)
        rw [hSrcOp] at hAct ⊢
        dsimp only at hAct
        simp only [Bool.and_eq_true, bne_iff_ne] at hAct
        rcases hAct with ⟨hisW, hne1⟩
        rcases hAge0.2.2.2 hisW hne1 with ⟨hwK, hwQ, _⟩
        refine ⟨hwK, ?_⟩
        simp only [evalArgSrc, hwQ, expectedBankLane, hbk]
        have hf : fitsSigned 10 (decodeWeightWord (weightAddrSpec c lat.token).toNat) := by
          have := decodeWeightWord_bounds (weightAddrSpec c lat.token).toNat; unfold fitsSigned; omega
        rw [bitVec_signExtend_ofInt (by decide) (by decide) _ hf,
            weight_decode_eq_netlistRomFn c lat.token hpcLt hellLt hiiLt hjjLt (fun h => absurd (beq_iff_eq.mp h) hne1) hfinalEll hisW]
        have h27 : coreReadLaneAddr c lat.token (27 + ((weightAddrSpec c lat.token).extractLsb' 14 4).toNat) =
            coreReadLaneAddr c lat.token 27 := by
          have hcases : ((weightAddrSpec c lat.token).extractLsb' 14 4).toNat = 0 ∨
            ((weightAddrSpec c lat.token).extractLsb' 14 4).toNat = 1 ∨ ((weightAddrSpec c lat.token).extractLsb' 14 4).toNat = 2 ∨
            ((weightAddrSpec c lat.token).extractLsb' 14 4).toNat = 3 ∨ ((weightAddrSpec c lat.token).extractLsb' 14 4).toNat = 4 ∨
            ((weightAddrSpec c lat.token).extractLsb' 14 4).toNat = 5 ∨ ((weightAddrSpec c lat.token).extractLsb' 14 4).toNat = 6 ∨
            ((weightAddrSpec c lat.token).extractLsb' 14 4).toNat = 7 ∨ ((weightAddrSpec c lat.token).extractLsb' 14 4).toNat = 8 ∨
            ((weightAddrSpec c lat.token).extractLsb' 14 4).toNat = 9 ∨ ((weightAddrSpec c lat.token).extractLsb' 14 4).toNat = 10 ∨
            ((weightAddrSpec c lat.token).extractLsb' 14 4).toNat = 11 ∨ ((weightAddrSpec c lat.token).extractLsb' 14 4).toNat = 12 ∨
            ((weightAddrSpec c lat.token).extractLsb' 14 4).toNat = 13 ∨ ((weightAddrSpec c lat.token).extractLsb' 14 4).toNat = 14 ∨
            ((weightAddrSpec c lat.token).extractLsb' 14 4).toNat = 15 := by have := ((weightAddrSpec c lat.token).extractLsb' 14 4).isLt; omega
          rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
        rw [h27]
        have hrom : ∀ r1 r2 t1 t2, tpRead (coreReadLaneAddr c lat.token 27) r1 netlistRomFn t1 =
            tpRead (coreReadLaneAddr c lat.token 27) r2 netlistRomFn t2 := by
          intro r1 r2 t1 t2
          have hite : ∀ (P : Prop) [Decidable P] (a b : Addr),
              tpRead a r1 netlistRomFn t1 = tpRead a r2 netlistRomFn t2 →
              tpRead b r1 netlistRomFn t1 = tpRead b r2 netlistRomFn t2 →
              tpRead (if P then a else b) r1 netlistRomFn t1 = tpRead (if P then a else b) r2 netlistRomFn t2 :=
            fun _ _ _ _ ha hb => by split <;> assumption
          unfold coreReadLaneAddr; dsimp only
          repeat' (first | rfl | apply hite)
        rw [hrom RamState.empty ram [] tape]
      · -- `:kc` (`pc = 43`)
        rw [hSrcOp] at hAct ⊢
        dsimp only at hAct
        have hpc43 : c.pc = 43#8 := beq_iff_eq.mp hAct
        rcases hAge0.2.1 hpc43 with ⟨hselK, hsel⟩
        cases hhi : c.ell.getLsbD 2
        · have hre : coreReadLaneRe 23 c.pc 0#7 (c.ell.getLsbD 2) ((weightAddrSpec c lat.token).extractLsb' 14 4) false = true := by
            rw [hpc43, hhi]; rfl
          have h0 : lat.kc0K = true ∧ lat.kc0 = BitVec.ofInt 16 (ram (.idx3 .kc c.ell.toNat (c.jj.truncate 7).toNat (c.ii.extractLsb' 1 2 ++ c.kk).toNat)) :=
            hAge0.1 23 (by omega) hre
          have hwr := hWr 23 (by omega) hre
          have hf := bankValOk_implies_fitsSigned_addr _ _ rfl (hbw _ hwr)
          refine ⟨by simp only [knownArgSrc, hselK, hsel, hhi, Bool.true_and, Bool.false_eq_true, ↓reduceIte, h0.1], ?_⟩
          simp only [evalArgSrc, hsel, hhi, Bool.false_eq_true, ↓reduceIte, h0.2, expectedBankLane, hbk, coreReadLaneAddr, tpRead]
          exact bitVec_signExtend_ofInt (by decide) (by decide) _ hf
        · have hre : coreReadLaneRe 24 c.pc 0#7 (c.ell.getLsbD 2) ((weightAddrSpec c lat.token).extractLsb' 14 4) false = true := by
            rw [hpc43, hhi]; rfl
          have h0 : lat.kc1K = true ∧ lat.kc1 = BitVec.ofInt 16 (ram (.idx3 .kc c.ell.toNat (c.jj.truncate 7).toNat (c.ii.extractLsb' 1 2 ++ c.kk).toNat)) :=
            hAge0.1 24 (by omega) hre
          have hwr := hWr 24 (by omega) hre
          have hf := bankValOk_implies_fitsSigned_addr _ _ rfl (hbw _ hwr)
          refine ⟨by simp only [knownArgSrc, hselK, hsel, hhi, Bool.true_and, ↓reduceIte, h0.1], ?_⟩
          simp only [evalArgSrc, hsel, hhi, ↓reduceIte, h0.2, expectedBankLane, hbk, coreReadLaneAddr, tpRead]
          exact bitVec_signExtend_ofInt (by decide) (by decide) _ hf
      · -- `:vc` (`pc = 51`)
        rw [hSrcOp] at hAct ⊢
        dsimp only at hAct
        have hpc51 : c.pc = 51#8 := beq_iff_eq.mp hAct
        rcases hAge0.2.2.1 hpc51 with ⟨hselK, hsel⟩
        cases hhi : c.ell.getLsbD 2
        · have hre : coreReadLaneRe 25 c.pc 0#7 (c.ell.getLsbD 2) ((weightAddrSpec c lat.token).extractLsb' 14 4) false = true := by
            rw [hpc51, hhi]; rfl
          have h0 : lat.vc0K = true ∧ lat.vc0 = BitVec.ofInt 16 (ram (.idx3 .vc c.ell.toNat (c.jj.truncate 7).toNat (c.ii.extractLsb' 1 2 ++ c.kk).toNat)) :=
            hAge0.1 25 (by omega) hre
          have hwr := hWr 25 (by omega) hre
          have hf := bankValOk_implies_fitsSigned_addr _ _ rfl (hbw _ hwr)
          refine ⟨by simp only [knownArgSrc, hselK, hsel, hhi, Bool.true_and, Bool.false_eq_true, ↓reduceIte, h0.1], ?_⟩
          simp only [evalArgSrc, hsel, hhi, Bool.false_eq_true, ↓reduceIte, h0.2, expectedBankLane, hbk, coreReadLaneAddr, tpRead]
          exact bitVec_signExtend_ofInt (by decide) (by decide) _ hf
        · have hre : coreReadLaneRe 26 c.pc 0#7 (c.ell.getLsbD 2) ((weightAddrSpec c lat.token).extractLsb' 14 4) false = true := by
            rw [hpc51, hhi]; rfl
          have h0 : lat.vc1K = true ∧ lat.vc1 = BitVec.ofInt 16 (ram (.idx3 .vc c.ell.toNat (c.jj.truncate 7).toNat (c.ii.extractLsb' 1 2 ++ c.kk).toNat)) :=
            hAge0.1 26 (by omega) hre
          have hwr := hWr 26 (by omega) hre
          have hf := bankValOk_implies_fitsSigned_addr _ _ rfl (hbw _ hwr)
          refine ⟨by simp only [knownArgSrc, hselK, hsel, hhi, Bool.true_and, ↓reduceIte, h0.1], ?_⟩
          simp only [evalArgSrc, hsel, hhi, ↓reduceIte, h0.2, expectedBankLane, hbk, coreReadLaneAddr, tpRead]
          exact bitVec_signExtend_ofInt (by decide) (by decide) _ hf

private theorem argVal_eq_getD (n : Nat) (args : List (Option Addr × Int)) :
    argVal n args = (args.getD n (none, 0)).2 := by
  induction n generalizing args with
  | zero => cases args <;> rfl
  | succ n ih => cases args with | nil => rfl | cons _ xs => exact ih xs

private theorem curTx_args_slot_eq (c : CoreCtrlRegs) (ram : RamState) (tape : List Nat) (slot : Nat)
    (hpc : c.pc < 104#8)
    (h0 : slot = 0 ∨ (slot = 1 ∧ isLutPc c.pc = false) ∨ (slot = 2 ∧ c.pc ≠ 1#8)) :
    argVal slot (curTx c ram tape).args =
      ((tpEvalArgs (pcInstr c.pc.toNat).args (ctrlEnv c) ram netlistRomFn tape).getD slot (none, 0)).2 := by
  rw [argVal_eq_getD]
  have hlt : c.pc.toNat < 104 := hpc
  have hpcLt : (pcInstr c.pc.toNat).op = .embed → c.pc = 1#8 := by
    intro hop
    have hall : ∀ p : Fin 104, (pcInstr p.val).op = .embed → p.val = 1 := by native_decide
    exact BitVec.eq_of_toNat_eq (hall ⟨c.pc.toNat, hlt⟩ hop)
  have hpcLut : (pcInstr c.pc.toNat).op = .lut → isLutPc c.pc = true := by
    intro hop
    have hall : ∀ p : Fin 104, (pcInstr p.val).op = .lut → isLutPc (BitVec.ofNat 8 p.val) = true := by native_decide
    have hbv : BitVec.ofNat 8 c.pc.toNat = c.pc := BitVec.eq_of_toNat_eq (by simp)
    simpa [hbv] using hall ⟨c.pc.toNat, hlt⟩ hop
  unfold curTx tpTransaction
  dsimp only
  cases hop : (pcInstr c.pc.toNat).op
  all_goals try rfl
  · -- embed: `args = base ++ [w]` where `base.length = 2`!
    have h1 := hpcLt hop
    have hlen2 : (tpEvalArgs (pcInstr c.pc.toNat).args (ctrlEnv c) ram netlistRomFn tape).length = 2 := by
      have : c.pc.toNat = 1 := by rw [h1]; rfl
      rw [this]; rfl
    rcases h0 with rfl | ⟨rfl, _⟩ | ⟨rfl, hne⟩
    · have hlt0 : 0 < (tpEvalArgs (pcInstr c.pc.toNat).args (ctrlEnv c) ram netlistRomFn tape).length := by omega
      dsimp only [List.getD]; rw [List.getElem?_append_left hlt0]
    · have hlt1 : 1 < (tpEvalArgs (pcInstr c.pc.toNat).args (ctrlEnv c) ram netlistRomFn tape).length := by omega
      dsimp only [List.getD]; rw [List.getElem?_append_left hlt1]
    · exact absurd h1 hne
  · -- lut: `args = base ++ [exp]` where `base.length = 1`!
    have hl := hpcLut hop
    have hlen1 : (tpEvalArgs (pcInstr c.pc.toNat).args (ctrlEnv c) ram netlistRomFn tape).length = 1 := by
      have hcases : c.pc.toNat = 48 ∨ c.pc.toNat = 76 := by
        have hall : ∀ p : Fin 104, isLutPc (BitVec.ofNat 8 p.val) = true → p.val = 48 ∨ p.val = 76 := by native_decide
        have hbv : BitVec.ofNat 8 c.pc.toNat = c.pc := BitVec.eq_of_toNat_eq (by simp)
        exact hall ⟨c.pc.toNat, hlt⟩ (by simpa [hbv] using hl)
      rcases hcases with h | h <;> rw [h] <;> rfl
    rcases h0 with rfl | ⟨rfl, hnl⟩ | ⟨rfl, _⟩
    · have hlt0 : 0 < (tpEvalArgs (pcInstr c.pc.toNat).args (ctrlEnv c) ram netlistRomFn tape).length := by omega
      dsimp only [List.getD]; rw [List.getElem?_append_left hlt0]
    · rw [hl] at hnl; cases hnl
    · have hle2 : (tpEvalArgs (pcInstr c.pc.toNat).args (ctrlEnv c) ram netlistRomFn tape).length ≤ 2 := by omega
      have hnone : (tpEvalArgs (pcInstr c.pc.toNat).args (ctrlEnv c) ram netlistRomFn tape)[2]? = none :=
        List.getElem?_eq_none (by omega)
      dsimp only [List.getD]; rw [List.getElem?_append_right hle2, hlen1, hnone]; rfl

/-- **Master 104-PC Latch-to-Operand Bridge**:
    From `Age0LatchesMatch`, EVERY `dpArg0Spec`, `dpArg1Spec`, `dpArg2Spec` is known and equals
    `BitVec.ofInt 64 (argVal {0,1,2} tx.args)`, plus `lat.winner` on `pc = 102` and `lat.weightQ` on `pc = 1`! -/
theorem latches_operands_eq (c : CoreCtrlRegs) (ram : RamState) (written : Addr → Bool)
    (tape : List Nat) (lat : CoreReadLatches) (wromBank : BitVec 4)
    (hpcLt : c.pc < 104#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hkkLt : c.kk.zeroExtend 10 < pcNk c.pc)
    (hfinalEll : c.pc = 94#8 → c.ell = 0#3)
    (htapeLt : c.pc = 0#8 → tape.getD c.pos.toNat 0 < 512)
    (hbw : BankWidthInv ram written)
    (hStepOk : CoreStepOk c.pc.toNat written (curTx c ram tape))
    (hAge0 : Age0LatchesMatch c ram tape lat wromBank) :
    let tx := curTx c ram tape
    dpArg0KnownSpec c.pc lat = true ∧
    dpArg1KnownSpec c.pc lat = true ∧
    dpArg2KnownSpec c.pc lat = true ∧
    dpArg0Spec c.pc lat = BitVec.ofInt 64 (argVal 0 tx.args) ∧
    (isLutPc c.pc = false → dpArg1Spec c.pc c.ii lat = BitVec.ofInt 64 (argVal 1 tx.args)) ∧
    (c.pc ≠ 1#8 → dpArg2Spec c.pc c.ii lat = BitVec.ofInt 64 (argVal 2 tx.args)) ∧
    (c.pc = 102#8 → lat.winnerK = true ∧ lat.winner = BitVec.ofInt 10 (argVal 3 tx.args) ∧
      lat.winner.signExtend 64 = BitVec.ofInt 64 (argVal 3 tx.args)) ∧
    (c.pc = 1#8 → lat.tokenK = true ∧ lat.token = BitVec.ofInt 10 (ram (.scalar .token)) ∧
      lat.token.toNat = (ram (.scalar .token)).toNat ∧ lat.token.toNat < 512) := by
  intro tx
  have hDp := dpArg_eq_evalArgSrc c.pc hpcLt c.ii lat
  have hS0 := evalArgSrc_slot_eq c ram written tape lat wromBank hpcLt hellLt hiiLt hjjLt hkkLt hfinalEll htapeLt hbw hStepOk hAge0 ⟨0, by decide⟩
  have hS1 := evalArgSrc_slot_eq c ram written tape lat wromBank hpcLt hellLt hiiLt hjjLt hkkLt hfinalEll htapeLt hbw hStepOk hAge0 ⟨1, by decide⟩
  have hS2 := evalArgSrc_slot_eq c ram written tape lat wromBank hpcLt hellLt hiiLt hjjLt hkkLt hfinalEll htapeLt hbw hStepOk hAge0 ⟨2, by decide⟩
  change knownArgSrc (arg0SrcOf c.pc.toNat) lat = true ∧
    evalArgSrc (arg0SrcOf c.pc.toNat) c.ii lat = _ at hS0
  change knownArgSrc (arg1SrcOf c.pc.toNat) lat = true ∧
    evalArgSrc (arg1SrcOf c.pc.toNat) c.ii lat = _ at hS1
  change knownArgSrc (arg2SrcOf c.pc.toNat) lat = true ∧
    evalArgSrc (arg2SrcOf c.pc.toNat) c.ii lat = _ at hS2
  refine ⟨by rw [hDp.2.1]; exact hS0.1,
          by rw [hDp.2.2.2.1]; exact hS1.1,
          by rw [hDp.2.2.2.2.2]; exact hS2.1,
          by rw [hDp.1, hS0.2, ← curTx_args_slot_eq c ram tape 0 hpcLt (Or.inl rfl)],
          fun hnl => by rw [hDp.2.2.1, hS1.2, ← curTx_args_slot_eq c ram tape 1 hpcLt (Or.inr (Or.inl ⟨rfl, hnl⟩))],
          fun hne1 => by rw [hDp.2.2.2.2.1, hS2.2, ← curTx_args_slot_eq c ram tape 2 hpcLt (Or.inr (Or.inr ⟨rfl, hne1⟩))],
          ?_, ?_⟩
  · intro h102
    have hre8 : coreReadLaneRe 8 c.pc 0#7 (c.ell.getLsbD 2) ((weightAddrSpec c lat.token).extractLsb' 14 4) false = true := by
      simp [coreReadLaneRe, h102]
    have h8 := hAge0.1 8 (by omega) hre8
    have harg3 : argVal 3 tx.args = ram (.scalar .winner) := by
      have hn : c.pc.toNat = 102 := by rw [h102]; rfl
      simp [tx, curTx, hn, pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpRead, argVal]
    have hwr8 := age0_readLane_written c ram written tape lat.token ((weightAddrSpec c lat.token).extractLsb' 14 4)
      hpcLt hellLt hiiLt hjjLt hkkLt hfinalEll hStepOk 8 (by omega) hre8
    have hf := bankValOk_implies_fitsSigned_addr (.scalar .winner) _ rfl (hbw _ hwr8)
    exact ⟨h8.1, by rw [harg3]; exact h8.2, by rw [h8.2, harg3]; exact bitVec_signExtend_ofInt (by decide) (by decide) _ hf⟩
  · intro h1
    have hre0 : coreReadLaneRe 0 c.pc 0#7 (c.ell.getLsbD 2) ((weightAddrSpec c lat.token).extractLsb' 14 4) false = true := by
      simp [coreReadLaneRe, h1]
    have h0 := hAge0.1 0 (by omega) hre0
    have hwr0 := age0_readLane_written c ram written tape lat.token ((weightAddrSpec c lat.token).extractLsb' 14 4)
      hpcLt hellLt hiiLt hjjLt hkkLt hfinalEll hStepOk 0 (by omega) hre0
    have htokOk : 0 ≤ ram (.scalar .token) ∧ ram (.scalar .token) < 512 := hbw (.scalar .token) hwr0
    have htn : (BitVec.ofInt 10 (ram (.scalar .token))).toNat = (ram (.scalar .token)).toNat := by
      rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
    exact ⟨h0.1, h0.2, by rw [h0.2, htn], by rw [h0.2, htn]; omega⟩

/-- On `pc = 1` at `age = 2`, `lat.weightQ` matches `BitVec.ofInt 10 tx.val` and `lat.weightQ.signExtend 64 = BitVec.ofInt 64 tx.val`! -/
theorem embed_weightQ_eq (c : CoreCtrlRegs) (ram : RamState) (written : Addr → Bool)
    (tape : List Nat) (lat : CoreReadLatches) (wromBank : BitVec 4)
    (h1 : c.pc = 1#8) (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hStepOk : CoreStepOk c.pc.toNat written (curTx c ram tape))
    (hAge0 : Age0LatchesMatch c ram tape lat wromBank)
    (hAge1 : Age1WeightMatch c lat wromBank) :
    let tx := curTx c ram tape
    lat.weightK = true ∧
    lat.weightQ = BitVec.ofInt 10 tx.val ∧
    lat.weightQ.signExtend 64 = BitVec.ofInt 64 tx.val ∧
    tx.val = argVal 2 tx.args ∧
    tx.val = netlistRomFn .emb 0 lat.token.toNat c.ii.toNat := by
  intro tx
  have hpcLt : c.pc < 104#8 := by rw [h1]; decide
  have hre0 : coreReadLaneRe 0 c.pc 0#7 (c.ell.getLsbD 2) ((weightAddrSpec c lat.token).extractLsb' 14 4) false = true := by
    simp [coreReadLaneRe, h1]
  have htok0 := hAge0.1 0 (by omega) hre0
  have hn1 : c.pc.toNat = 1 := by rw [h1]; rfl
  have htx1 : tx = tpTransaction (pcInstr 1, ctrlEnv c) ram netlistRomFn tape := by
    simp [tx, curTx, hn1]
  have htokBnd : 0 ≤ ram (.scalar .token) ∧ ram (.scalar .token) < 512 := by
    have hOk := hStepOk.2.2
    unfold curTx at hOk
    rw [hn1] at hOk
    simpa [pcInstr, tpTransaction, tpEvalArgs, tpEvalAddr, tpRead, argVal] using ⟨hOk.1, hOk.2.1⟩
  have htokNat : lat.token.toNat = (ram (.scalar .token)).toNat := by
    rw [htok0.2, BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
  have htokLt : (c.pc == 1#8) = true → lat.token.toNat < 512 := fun _ => by omega
  rcases hAge1 h1 with ⟨hwK, hwQ, _⟩
  have hdec := weight_decode_eq_netlistRomFn c lat.token hpcLt hellLt hiiLt hjjLt htokLt
    (fun h => by rw [h1] at h; cases h) (by rw [h1]; decide)
  have hdec' : decodeWeightWord (weightAddrSpec c lat.token).toNat = netlistRomFn .emb 0 lat.token.toNat c.ii.toNat := by
    simpa [coreReadLaneAddr, h1, tpRead] using hdec
  have hvalEq : tx.val = netlistRomFn .emb 0 lat.token.toNat c.ii.toNat := by
    rw [htx1, htokNat]; rfl
  have harg2 : tx.val = argVal 2 tx.args := by rw [htx1]; rfl
  have hf10 : fitsSigned 10 tx.val := by
    rw [hvalEq, ← hdec']
    have := decodeWeightWord_bounds (weightAddrSpec c lat.token).toNat
    unfold fitsSigned; omega
  refine ⟨hwK, by rw [hwQ, hdec', ← hvalEq], ?_, harg2, hvalEq⟩
  rw [hwQ, hdec', ← hvalEq]
  exact bitVec_signExtend_ofInt (by decide) (by decide) _ hf10

/-! ## 4. Pure-Lean `dpSimpleSpec` = `BitVec.ofInt 64 tx.val` on All Fast PCs! -/

private theorem bitVec_ofInt_sub (w : Nat) (a b : Int) :
    BitVec.ofInt w (a - b) = BitVec.ofInt w a - BitVec.ofInt w b := by
  have hsub : BitVec.ofInt w a - BitVec.ofInt w b = BitVec.ofInt w a + (-BitVec.ofInt w b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_neg]
    rw [Nat.add_mod_mod, Nat.add_comm]
  rw [hsub, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, ← Int.sub_eq_add_neg]

theorem dpSimpleSpec_eq_txVal (c : CoreCtrlRegs) (ram : RamState) (written : Addr → Bool)
    (tape : List Nat) (lat : CoreReadLatches) (wromBank : BitVec 4)
    (expEndpt : Bool) (expRom : BitVec 31)
    (hfast : CoreDatapathSimple.isFastPc c.pc = true)
    (hellLt : c.ell < 5#3)
    (hiiLt : c.ii.zeroExtend 10 < pcNi c.pc)
    (hjjLt : c.jj.zeroExtend 10 < pcNj c.pc c.pos)
    (hkkLt : c.kk.zeroExtend 10 < pcNk c.pc)
    (hfinalEll : c.pc = 94#8 → c.ell = 0#3)
    (htapeLt : c.pc = 0#8 → tape.getD c.pos.toNat 0 < 512)
    (hbw : BankWidthInv ram written)
    (hStepOk : CoreStepOk c.pc.toNat written (curTx c ram tape))
    (hAge0 : Age0LatchesMatch c ram tape lat wromBank)
    (hAge1 : Age1WeightMatch c lat wromBank)
    (hExpVal : isLutPc c.pc = true →
      Int.ofNat (if expEndpt then 121#31 else expRom).toNat = (curTx c ram tape).val) :
    dpSimpleSpec c.pc (dpArg0Spec c.pc lat) (dpArg1Spec c.pc c.ii lat)
      lat.weightQ expEndpt expRom c.ii lat.winner =
      BitVec.ofInt 64 (curTx c ram tape).val := by
  have hpcLt : c.pc < 104#8 := by
    unfold CoreDatapathSimple.isFastPc at hfast
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast; exact hfast.1.1.1
  have hOp := latches_operands_eq c ram written tape lat wromBank hpcLt hellLt hiiLt hjjLt hkkLt hfinalEll htapeLt hbw hStepOk hAge0
  rcases hOp with ⟨_, _, _, ha0Eq, ha1Eq, _, hwin102, _⟩
  let tx := curTx c ram tape
  have htxOp : tx.op = (pcInstr c.pc.toNat).op := curTx_op c ram tape
  have hOpOk := hStepOk.2.2
  have hvalOfTx : tx.op ≠ .embed → tx.op ≠ .lut → tx.val = tpValue tx.op tx.args := by
    intro hneE hneL
    dsimp only [tx]; unfold curTx tpTransaction; dsimp only
    cases hop' : (pcInstr c.pc.toNat).op with
    | embed => rw [htxOp, hop'] at hneE; exact absurd rfl hneE
    | lut => rw [htxOp, hop'] at hneL; exact absurd rfl hneL
    | _ => rfl
  have hmsb64 : ∀ (a : Int), fitsSigned 64 a → (BitVec.ofInt 64 a).getLsbD 63 = decide (a < 0) := by
    intro a hf
    have htoI : (BitVec.ofInt 64 a).toInt = a := bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) a hf
    have h1 : (BitVec.ofInt 64 a).getLsbD 63 = (BitVec.ofInt 64 a).msb := (BitVec.msb_eq_getLsbD_last _).symm
    rw [h1, BitVec.msb_eq_decide]
    have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
    have h63 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
    unfold BitVec.toInt at htoI
    have hlt := (BitVec.ofInt 64 a).isLt
    by_cases hge : 2 ^ 63 ≤ (BitVec.ofInt 64 a).toNat
    · have hnot : ¬ (2 * (BitVec.ofInt 64 a).toNat < 2 ^ 64) := by omega
      simp only [hnot, ↓reduceIte] at htoI
      simp only [hge, decide_true]; symm; apply decide_eq_true; omega
    · have hlt2 : 2 * (BitVec.ofInt 64 a).toNat < 2 ^ 64 := by omega
      simp only [hlt2, ↓reduceIte] at htoI
      simp only [hge, decide_false]; symm; apply decide_eq_false; omega
  have hslt_iff : ∀ (a b : Int), fitsSigned 64 a → fitsSigned 64 b →
      BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = decide (a < b) := by
    intro a b ha hb
    rw [BitVec.slt, bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) a ha,
        bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) b hb]
  have hfastOp : ∀ p : Fin 104,
      let bv := BitVec.ofNat 8 p.val
      CoreDatapathSimple.isFastPc bv = true →
      ((bv == 1#8) = true ↔ (pcInstr p.val).op = .embed) ∧
      ((bv == 48#8 || bv == 76#8) = true ↔ (pcInstr p.val).op = .lut) ∧
      ((bv == 49#8 || bv == 57#8 || bv == 80#8 || bv == 88#8) = true ↔ (pcInstr p.val).op = .add) ∧
      ((bv == 47#8) = true ↔ (pcInstr p.val).op = .sub) ∧
      ((bv == 75#8) = true ↔ (pcInstr p.val).op = .abs) ∧
      ((bv == 9#8 || bv == 13#8 || bv == 17#8 || bv == 21#8 || bv == 28#8 || bv == 29#8 ||
        bv == 36#8 || bv == 37#8 || bv == 56#8 || bv == 58#8 || bv == 66#8 || bv == 70#8 ||
        bv == 74#8 || bv == 83#8 || bv == 87#8 || bv == 89#8 || bv == 97#8) = true ↔ (pcInstr p.val).op = .sat) ∧
      ((bv == 46#8 || bv == 103#8) = true ↔ (pcInstr p.val).op = .max) ∧
      ((bv == 77#8) = true ↔ (pcInstr p.val).op = .signSelect) ∧
      ((bv == 102#8) = true ↔ (pcInstr p.val).op = .winner) ∧
      ((pcInstr p.val).op ∈ [Op.embed, .lut, .add, .sub, .abs, .sat, .max, .signSelect, .winner, .copy]) := by
    native_decide
  have hpcBv : BitVec.ofNat 8 c.pc.toNat = c.pc := BitVec.eq_of_toNat_eq (by simp)
  have hF := hfastOp ⟨c.pc.toNat, hpcLt⟩ (by simpa [hpcBv] using hfast)
  simp only [hpcBv] at hF
  rcases hF with ⟨hEmb, hLut, hAdd, hSub, hAbs, hSat, hMax, hSS, hWin, hMem⟩
  rw [← htxOp] at hEmb hLut hAdd hSub hAbs hSat hMax hSS hWin hMem
  have hbF : ∀ {b : Bool} {P : Prop}, (b = true ↔ P) → ¬ P → b = false := by
    intro b P h hnp; cases hb : b; rfl; exact absurd (h.mp hb) hnp
  change dpSimpleSpec c.pc (dpArg0Spec c.pc lat) (dpArg1Spec c.pc c.ii lat)
      lat.weightQ expEndpt expRom c.ii lat.winner = BitVec.ofInt 64 tx.val
  unfold dpSimpleSpec
  cases hop : tx.op with
  | copy =>
    rw [hbF hEmb (by rw [hop]; decide), hbF hLut (by rw [hop]; decide), hbF hAdd (by rw [hop]; decide),
        hbF hSub (by rw [hop]; decide), hbF hAbs (by rw [hop]; decide), hbF hSat (by rw [hop]; decide),
        hbF hMax (by rw [hop]; decide), hbF hSS (by rw [hop]; decide), hbF hWin (by rw [hop]; decide)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ha0Eq, hvalOfTx (by rw [hop]; decide) (by rw [hop]; decide), hop]
    simp only [tpValue, argVal_eq_getD]; rfl
  | embed =>
    have h1 := hEmb.mpr hop
    rw [h1]; simp only [↓reduceIte]
    exact (embed_weightQ_eq c ram written tape lat wromBank (beq_iff_eq.mp h1) hellLt hiiLt hjjLt hStepOk hAge0 hAge1).2.2.1
  | lut =>
    have hl := hLut.mpr hop
    rw [hbF hEmb (by rw [hop]; decide), hl]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hlut : isLutPc c.pc = true := hl
    have hev := hExpVal hlut
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    rw [← hev]
    have hlt31 : (if expEndpt = true then 121#31 else expRom).toNat < 2 ^ 31 := BitVec.isLt _
    rw [Nat.mod_eq_of_lt (by omega)]
    change (if expEndpt = true then 121#31 else expRom).toNat =
      (((if expEndpt = true then 121#31 else expRom).toNat : Int) % (2 ^ 64 : Int)).toNat
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
  | add =>
    have ha := hAdd.mpr hop
    have hnl : isLutPc c.pc = false := hbF hLut (by rw [hop]; decide)
    rw [hbF hEmb (by rw [hop]; decide), show (c.pc == 48#8 || c.pc == 76#8) = false from hnl, ha]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ha0Eq, ha1Eq hnl, hvalOfTx (by rw [hop]; decide) (by rw [hop]; decide), hop]; simp only [tpValue, argVal_eq_getD]
    exact (BitVec.ofInt_add _ _).symm
  | sub =>
    have hs := hSub.mpr hop
    have hnl : isLutPc c.pc = false := hbF hLut (by rw [hop]; decide)
    rw [hbF hEmb (by rw [hop]; decide), show (c.pc == 48#8 || c.pc == 76#8) = false from hnl,
        hbF hAdd (by rw [hop]; decide), hs]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ha0Eq, ha1Eq hnl, hvalOfTx (by rw [hop]; decide) (by rw [hop]; decide), hop]; simp only [tpValue, argVal_eq_getD]
    exact (bitVec_ofInt_sub 64 _ _).symm
  | abs =>
    have hab := hAbs.mpr hop
    rw [hbF hEmb (by rw [hop]; decide), hbF hLut (by rw [hop]; decide), hbF hAdd (by rw [hop]; decide),
        hbF hSub (by rw [hop]; decide), hab]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ha0Eq, hvalOfTx (by rw [hop]; decide) (by rw [hop]; decide), hop]; simp only [tpValue]
    rw [hop] at hOpOk
    have hf64 : fitsSigned 64 (argVal 0 tx.args) := hOpOk.1
    rw [hmsb64 _ hf64, argVal_eq_getD]
    by_cases hneg : (tx.args.getD 0 (none, 0)).2 < 0
    · simp only [hneg, decide_true, ↓reduceIte]
      rw [← BitVec.ofInt_neg]; congr 1
      simp only [Int.ofNat_eq_natCast]; omega
    · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
      congr 1; simp only [Int.ofNat_eq_natCast]; omega
  | sat =>
    have hs := hSat.mpr hop
    rw [hbF hEmb (by rw [hop]; decide), hbF hLut (by rw [hop]; decide), hbF hAdd (by rw [hop]; decide),
        hbF hSub (by rw [hop]; decide), hbF hAbs (by rw [hop]; decide), hs]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ha0Eq, hvalOfTx (by rw [hop]; decide) (by rw [hop]; decide), hop]; simp only [tpValue]
    rw [hop] at hOpOk
    have hf64 : fitsSigned 64 (argVal 0 tx.args) := hOpOk
    have hlo : BitVec.slt (BitVec.ofInt 64 (argVal 0 tx.args)) (BitVec.ofInt 64 (-32768)) =
        decide (argVal 0 tx.args < -32768) := hslt_iff _ _ hf64 (by unfold fitsSigned; omega)
    have hhi : BitVec.slt 32767#64 (BitVec.ofInt 64 (argVal 0 tx.args)) =
        decide (32767 < argVal 0 tx.args) := hslt_iff 32767 _ (by unfold fitsSigned; omega) hf64
    rw [hlo, hhi, argVal_eq_getD]
    by_cases h1 : (tx.args.getD 0 (none, 0)).2 < -32768
    · rw [decide_eq_true h1]; simp only [↓reduceIte]; congr 1; omega
    · by_cases h2 : 32767 < (tx.args.getD 0 (none, 0)).2
      · rw [decide_eq_false h1, decide_eq_true h2]; simp only [Bool.false_eq_true, ↓reduceIte]
        have : max (-32768) (min 32767 (tx.args.getD 0 (none, 0)).2) = 32767 := by omega
        rw [this]; rfl
      · rw [decide_eq_false h1, decide_eq_false h2]; simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; omega
  | max =>
    have hm := hMax.mpr hop
    have hnl : isLutPc c.pc = false := hbF hLut (by rw [hop]; decide)
    rw [hbF hEmb (by rw [hop]; decide), show (c.pc == 48#8 || c.pc == 76#8) = false from hnl,
        hbF hAdd (by rw [hop]; decide), hbF hSub (by rw [hop]; decide), hbF hAbs (by rw [hop]; decide),
        hbF hSat (by rw [hop]; decide), hm]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ha0Eq, ha1Eq hnl, hvalOfTx (by rw [hop]; decide) (by rw [hop]; decide), hop]; simp only [tpValue]
    rw [hop] at hOpOk
    rw [hslt_iff _ _ hOpOk.2 hOpOk.1, argVal_eq_getD, argVal_eq_getD]
    by_cases h : (tx.args.getD 1 (none, 0)).2 < (tx.args.getD 0 (none, 0)).2
    · rw [decide_eq_true h]; simp only [↓reduceIte]; congr 1
      have : max (tx.args.getD 0 (none, 0)).2 (tx.args.getD 1 (none, 0)).2 = (tx.args.getD 0 (none, 0)).2 := by omega
      exact this.symm
    · rw [decide_eq_false h]; simp only [Bool.false_eq_true, ↓reduceIte]; congr 1
      have : max (tx.args.getD 0 (none, 0)).2 (tx.args.getD 1 (none, 0)).2 = (tx.args.getD 1 (none, 0)).2 := by omega
      exact this.symm
  | signSelect =>
    have hs := hSS.mpr hop
    have hnl : isLutPc c.pc = false := hbF hLut (by rw [hop]; decide)
    rw [hbF hEmb (by rw [hop]; decide), show (c.pc == 48#8 || c.pc == 76#8) = false from hnl,
        hbF hAdd (by rw [hop]; decide), hbF hSub (by rw [hop]; decide), hbF hAbs (by rw [hop]; decide),
        hbF hSat (by rw [hop]; decide), hbF hMax (by rw [hop]; decide), hs]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ha0Eq, ha1Eq hnl, hvalOfTx (by rw [hop]; decide) (by rw [hop]; decide), hop]; simp only [tpValue]
    rw [hop] at hOpOk
    rw [hmsb64 _ hOpOk.1, argVal_eq_getD, argVal_eq_getD]
    have hpc77 : c.pc.toNat = 77 := by have := beq_iff_eq.mp hs; rw [this]; rfl
    have harg2 : (tx.args.getD 2 (none, 0)).2 = 1073741824 := by
      simp [tx, curTx, hpc77, pcInstr, tpTransaction, tpEvalArgs]
    rw [harg2]
    by_cases hneg : (tx.args.getD 0 (none, 0)).2 < 0
    · rw [decide_eq_true hneg]; simp only [hneg, ↓reduceIte]; rfl
    · rw [decide_eq_false hneg]; simp only [hneg, Bool.false_eq_true, ↓reduceIte]; rfl
  | winner =>
    have hw := hWin.mpr hop
    have h102 : c.pc = 102#8 := beq_iff_eq.mp hw
    have hnl : isLutPc c.pc = false := hbF hLut (by rw [hop]; decide)
    rw [hbF hEmb (by rw [hop]; decide), show (c.pc == 48#8 || c.pc == 76#8) = false from hnl,
        hbF hAdd (by rw [hop]; decide), hbF hSub (by rw [hop]; decide), hbF hAbs (by rw [hop]; decide),
        hbF hSat (by rw [hop]; decide), hbF hMax (by rw [hop]; decide), hbF hSS (by rw [hop]; decide), hw]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ha0Eq, ha1Eq hnl, hvalOfTx (by rw [hop]; decide) (by rw [hop]; decide), hop]; simp only [tpValue]
    rw [hop] at hOpOk
    rw [hslt_iff _ _ hOpOk.2.1 hOpOk.1, (hwin102 h102).2.2, argVal_eq_getD, argVal_eq_getD, argVal_eq_getD]
    have hpc102 : c.pc.toNat = 102 := by rw [h102]; rfl
    have harg2 : (tx.args.getD 2 (none, 0)).2 = Int.ofNat c.ii.toNat := by
      simp [tx, curTx, hpc102, pcInstr, tpTransaction, tpEvalArgs, tpEvalIdx, ctrlEnv]
    have hii64 : c.ii.zeroExtend 64 = BitVec.ofInt 64 (Int.ofNat c.ii.toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
      have hlt : c.ii.toNat < 512 := c.ii.isLt
      rw [Nat.mod_eq_of_lt (by omega)]
      change c.ii.toNat = ((c.ii.toNat : Int) % (2 ^ 64 : Int)).toNat
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
    rw [harg2, hii64]
    by_cases hgt : (tx.args.getD 1 (none, 0)).2 < (tx.args.getD 0 (none, 0)).2
    · have hgt' : (tx.args.getD 0 (none, 0)).2 > (tx.args.getD 1 (none, 0)).2 := by omega
      rw [decide_eq_true hgt]; simp only [hgt', ↓reduceIte]
    · have hngt' : ¬ ((tx.args.getD 0 (none, 0)).2 > (tx.args.getD 1 (none, 0)).2) := by omega
      rw [decide_eq_false hgt]; simp only [hngt', Bool.false_eq_true, ↓reduceIte]; rfl
  | _ => rw [hop] at hMem; simp at hMem

/-! ## 5. Pipeline Unit Invariants (`Exp`, `Root`, `Div`, `Mul`, `Simple`) & Single-Step Preservation -/

/-- Exact `exponential` pipeline invariant. -/
def ExpStateInv (c : CoreCtrlRegs) (tx : Transaction) (e : ExpRegs) : Prop :=
  ExpGood e ∧
  e.valid = (c.busy && isLutPc c.pc && (c.age == 2#7)) ∧
  (c.busy = true → isLutPc c.pc = true → c.age = 2#7 →
    Int.ofNat (expValueOf e).toNat = tx.val ∧
    e.endpt = expIsEndpt (BitVec.ofInt 64 (argVal 0 tx.args)) ∧
    (e.endpt = false → e.romVal.toNat = tx.val.toNat ∧ e.romVal.toNat ≤ 1073741824))

theorem expStateInv_reset (tx : Transaction) : ExpStateInv coreCtrlReset tx expReset :=
  ⟨⟨rfl, fun h => nomatch h⟩, rfl, fun h => nomatch h⟩

theorem expStateInv_step (permit : Bool) (c c' : CoreCtrlRegs) (tx tx' : Transaction)
    (arg0 : BitVec 64) (e : ExpRegs)
    (_he : ExpStateInv c tx e)
    (hGood' : ExpGood (expStep permit c.toStatus arg0 e))
    (hc' :
      if !permit then c'.busy = false
      else if !c.busy then c'.age = 0#7
      else if pcIsFinalAge c.pc c.age then c'.age = 0#7
      else c'.busy = true ∧ c'.pc = c.pc ∧ c'.age = c.age + 1#7 ∧ tx' = tx)
    (hfault : c.fault = false)
    (hAgeLt : c.busy = true → c.age.toNat < pcSlot c.pc)
    (hLutArg : c.busy = true → permit = true → isLutPc c.pc = true → c.age = 1#7 →
      arg0 = BitVec.ofInt 64 (argVal 0 tx.args) ∧
      fitsSigned 64 (argVal 0 tx.args) ∧
      tx.val = netlistRomFn .exp 0 0 (max 0 (min 4096 (argVal 0 tx.args))).toNat) :
    ExpStateInv c' tx' (expStep permit c.toStatus arg0 e) := by
  refine ⟨hGood', ?_, ?_⟩
  · cases hp : permit
    · rw [hp] at hc'; simp only [Bool.not_false, ↓reduceIte] at hc'
      simp [expStep, CoreCtrlRegs.toStatus, hp, hc']
    · rw [hp] at hc'; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc'
      cases hb : c.busy
      · rw [hb] at hc'; simp only [Bool.not_false, ↓reduceIte] at hc'
        simp [expStep, CoreCtrlRegs.toStatus, hb, hc']
      · rw [hb] at hc'; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc'
        cases hfa : pcIsFinalAge c.pc c.age
        · rw [hfa] at hc'; simp only [Bool.false_eq_true, ↓reduceIte] at hc'
          rcases hc' with ⟨hb', hpc', hage', _⟩
          have h12 : (c.age == 1#7) = (c.age + 1#7 == 2#7) := by bv_decide
          simp [expStep, CoreCtrlRegs.toStatus, hb, hp, hfault, hb', hpc', hage', h12, Bool.and_comm]
        · rw [hfa] at hc'; simp only [↓reduceIte] at hc'
          have hne1 : (c.age == 1#7) = false := by
            cases h1 : (c.age == 1#7)
            · rfl
            · have : c.age = 1#7 := beq_iff_eq.mp h1
              rw [this] at hfa; unfold pcIsFinalAge at hfa; split at hfa <;> cases hfa
          simp [expStep, CoreCtrlRegs.toStatus, hne1, hc']
  · intro hb' hlut' hage2'
    cases hp : permit
    · rw [hp] at hc'; simp only [Bool.not_false, ↓reduceIte] at hc'; rw [hc'] at hb'; cases hb'
    · rw [hp] at hc'; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc'
      cases hb : c.busy
      · rw [hb] at hc'; simp only [Bool.not_false, ↓reduceIte] at hc'; rw [hc'] at hage2'; cases hage2'
      · rw [hb] at hc'; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc'
        cases hfa : pcIsFinalAge c.pc c.age
        · rw [hfa] at hc'; simp only [Bool.false_eq_true, ↓reduceIte] at hc'
          rcases hc' with ⟨_, hpc', hage', htx'⟩
          rw [hpc'] at hlut'; rw [htx']
          have hage1 : c.age = 1#7 := by
            have hlt := hAgeLt hb
            have hadd : c.age + 1#7 = 2#7 := by rw [← hage', hage2']
            revert hadd; bv_decide
          rcases hLutArg hb hp hlut' hage1 with ⟨ha0, hf64, htxVal⟩
          have hfire : (c.toStatus.busy && true && !c.toStatus.fault && (c.toStatus.age == 1#7) && isLutPc c.toStatus.pc) = true := by
            simp [CoreCtrlRegs.toStatus, hb, hfault, hage1, hlut']
          have hm := exp_step_matches_rom true c.toStatus arg0 e hfire
          have ha0Int : arg0.toInt = argVal 0 tx.args := by
            rw [ha0]; exact bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) _ hf64
          have hval : Int.ofNat (expValueOf (expStep true c.toStatus arg0 e)).toNat = tx.val := by
            rw [hm.2, ha0Int, htxVal]
          have hend : (expStep true c.toStatus arg0 e).endpt = expIsEndpt (BitVec.ofInt 64 (argVal 0 tx.args)) := by
            unfold expStep; simp only [hfire, ↓reduceIte, ha0]
          refine ⟨hval, hend, ?_⟩
          intro hendF
          rw [hp] at hGood'
          have hvalNN : 0 ≤ tx.val := by rw [← hval]; exact Int.natCast_nonneg _
          have hvalidT : (expStep true c.toStatus arg0 e).valid = true := by
            unfold expStep; simp only [hfire, ↓reduceIte]
          have hromBnd := (hGood'.2 hvalidT).2 hendF
          have h31 : (2 ^ 31 : Nat) = 2147483648 := by decide
          have htrunc : ((expStep true c.toStatus arg0 e).romVal.truncate 31).toNat =
              (expStep true c.toStatus arg0 e).romVal.toNat := by
            rw [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
          have hv2 : (expStep true c.toStatus arg0 e).romVal.toNat = tx.val.toNat := by
            have h1 : expValueOf (expStep true c.toStatus arg0 e) = (expStep true c.toStatus arg0 e).romVal.truncate 31 := by
              unfold expValueOf; rw [hendF]; rfl
            rw [h1, htrunc] at hval
            simp only [Int.ofNat_eq_natCast] at hval; omega
          exact ⟨hv2, hromBnd.2.2⟩
        · rw [hfa] at hc'; simp only [↓reduceIte] at hc'; rw [hc'] at hage2'; cases hage2'

/-- Initial `RootRegs` loaded at `age = 2` for radicand `x : BitVec 45`. -/
def rootLoadRegs (x : BitVec 45) : RootRegs :=
  { busy := true, valid := false, iter := 0#5, rad := 0#1 ++ x, rem := 0#45, root := 0#23, res := 0#23 }

private theorem rootBusyIter_succ_right (n : Nat) (r : RootRegs) :
    rootBusyIter (n + 1) r = rootBusyStep (rootBusyIter n r) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => exact ih (rootBusyStep r)

/-- Exact `root` pipeline invariant using `rootBusyIter` + `root_23_cycles_exact`. -/
def RootStateInv (c : CoreCtrlRegs) (tx : Transaction) (r : RootRegs) : Prop :=
  if c.busy && isRootPc c.pc && decide (3 ≤ c.age.toNat) then
    let x : BitVec 45 := (BitVec.ofInt 64 (argVal 0 tx.args)).extractLsb' 0 45
    if c.age.toNat < 26 then
      r = rootBusyIter (c.age.toNat - 3) (rootLoadRegs x)
    else
      r.busy = false ∧ r.valid = true ∧ Int.ofNat r.res.toNat = tx.val
  else
    r.busy = false ∧ r.valid = false

theorem rootStateInv_reset (tx : Transaction) : RootStateInv coreCtrlReset tx rootReset := by
  simp [RootStateInv, coreCtrlReset, rootReset]

theorem rootStateInv_ready_valid {c : CoreCtrlRegs} {tx : Transaction} {r : RootRegs}
    (hr : RootStateInv c tx r) (hbusy : c.busy = true) (hroot : isRootPc c.pc = true) :
    (c.age = 2#7 → r.busy = false ∧ r.valid = false) ∧
    (pcIsFinalAge c.pc c.age = true → r.busy = false ∧ r.valid = true ∧ Int.ofNat r.res.toNat = tx.val) ∧
    (3 ≤ c.age.toNat → c.age.toNat < 26 → r.busy = true ∧ r.valid = false) := by
  have h127 : pcIsFinalAge c.pc c.age = true → c.age = 127#7 := by
    intro hf; unfold pcIsFinalAge pcIsSlow at hf
    simp only [hroot, Bool.or_true, ↓reduceIte, beq_iff_eq] at hf; exact hf
  refine ⟨?_, ?_, ?_⟩
  · intro h2; unfold RootStateInv at hr; simp [hbusy, hroot, h2] at hr; exact hr
  · intro hf; have h7 := h127 hf
    unfold RootStateInv at hr; simp [hbusy, hroot, h7] at hr; exact hr
  · intro hge hlt
    unfold RootStateInv at hr
    simp only [hbusy, hroot, hge, decide_true, Bool.and_true, ↓reduceIte, hlt] at hr
    rw [hr]
    have hinv := rootBusyIter_inv ((BitVec.ofInt 64 (argVal 0 tx.args)).extractLsb' 0 45) 0 (c.age.toNat - 3)
      (by omega) (rootLoadRegs _) (rootInv_zero _)
    have hlt23 := hinv.2.1 (by omega)
    exact ⟨hlt23.1, hlt23.2.1⟩

theorem rootStateInv_step (permit : Bool) (c c' : CoreCtrlRegs) (tx tx' : Transaction)
    (arg0 : BitVec 45) (r : RootRegs)
    (hr : RootStateInv c tx r)
    (hfault : c.fault = false)
    (hAgeLt : c.busy = true → c.age.toNat < pcSlot c.pc)
    (hc' :
      if !permit then c'.busy = false
      else if !c.busy then c'.age = 0#7
      else if pcIsFinalAge c.pc c.age then c'.age = 0#7
      else c'.busy = true ∧ c'.pc = c.pc ∧ c'.age = c.age + 1#7 ∧ tx' = tx)
    (hRootArg : c.busy = true → permit = true → isRootPc c.pc = true → c.age = 2#7 →
      arg0 = (BitVec.ofInt 64 (argVal 0 tx.args)).extractLsb' 0 45)
    (hRootOk : c.busy = true → permit = true → isRootPc c.pc = true →
      0 ≤ argVal 0 tx.args ∧ argVal 0 tx.args < 35184372088832 ∧
      tx.val = tpIsqrt (argVal 0 tx.args)) :
    RootStateInv c' tx' (rootStep permit c.toStatus arg0 r) := by
  cases hp : permit
  · rw [hp] at hc'; simp only [Bool.not_false, ↓reduceIte] at hc'
    simp [RootStateInv, rootStep, hp, hc']
  · rw [hp] at hc'; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc'
    cases hb : c.busy
    · unfold RootStateInv at hr; rw [hb] at hc' hr; simp only [Bool.not_false, ↓reduceIte] at hc'
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr
      simp [RootStateInv, rootStep, CoreCtrlRegs.toStatus, hb, hc', hr.1, hr.2]
    · rw [hb] at hc'; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc'
      cases hroot : isRootPc c.pc
      · unfold RootStateInv at hr; simp only [hb, hroot, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr
        have hstepEq : (rootStep true c.toStatus arg0 r).busy = false ∧ (rootStep true c.toStatus arg0 r).valid = false := by
          simp [rootStep, CoreCtrlRegs.toStatus, hroot, hr.1, hr.2]
        cases hfa : pcIsFinalAge c.pc c.age
        · rw [hfa] at hc'; simp only [Bool.false_eq_true, ↓reduceIte] at hc'
          rcases hc' with ⟨hb', hpc', _, _⟩
          unfold RootStateInv
          simp only [hb', hpc', hroot, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact hstepEq
        · rw [hfa] at hc'; simp only [↓reduceIte] at hc'
          unfold RootStateInv
          simp only [hc', show (0#7).toNat = 0 from rfl, show ¬ (3 ≤ 0) by decide,
            decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact hstepEq
      · -- Active `isRootPc c.pc = true`!
        have hslot : pcSlot c.pc = 128 := by simp [pcSlot, hroot]
        have hageLt128 : c.age.toNat < 128 := by rw [← hslot]; exact hAgeLt hb
        cases hfa : pcIsFinalAge c.pc c.age
        · rw [hfa] at hc'; simp only [Bool.false_eq_true, ↓reduceIte] at hc'
          rcases hc' with ⟨hb', hpc', hage', htx'⟩
          have hne127 : c.age ≠ 127#7 := by
            intro h; rw [h] at hfa; simp [pcIsFinalAge, pcIsSlow, hroot] at hfa
          have hageLt127 : c.age.toNat < 127 := by
            have : c.age.toNat ≠ 127 := fun h => hne127 (BitVec.eq_of_toNat_eq h); omega
          have hageAdd : c'.age.toNat = c.age.toNat + 1 := by
            rw [hage', BitVec.toNat_add]; simp; omega
          have hrespF : (c.toStatus.busy && true && !c.toStatus.fault && (c.toStatus.age == 127#7) && isRootPc c.toStatus.pc) = false := by
            simp [CoreCtrlRegs.toStatus, beq_false_of_ne hne127]
          by_cases hlt2 : c.age.toNat < 2
          · have hlt3 : ¬ (3 ≤ c.age.toNat) := by omega
            have hlt3' : ¬ (3 ≤ c'.age.toNat) := by omega
            have hne2 : (c.age == 2#7) = false := beq_false_of_ne (fun h => by rw [h] at hlt2; simp at hlt2)
            unfold RootStateInv at hr; simp [hb, hroot, hlt3] at hr
            unfold RootStateInv; simp [hb', hpc', hroot, hlt3', rootStep, CoreCtrlRegs.toStatus, hne2, hrespF, hr.1, hr.2]
          · by_cases heq2 : c.age.toNat = 2
            · have h2 : c.age = 2#7 := BitVec.eq_of_toNat_eq heq2
              have hlt3 : ¬ (3 ≤ c.age.toNat) := by omega
              unfold RootStateInv at hr; simp [hb, hroot, hlt3] at hr
              have ha0 := hRootArg hb hp hroot h2
              have hreqT : (c.toStatus.busy && true && !c.toStatus.fault && (c.toStatus.age == 2#7) && isRootPc c.toStatus.pc && (true && !r.busy && !r.valid)) = true := by
                simp [CoreCtrlRegs.toStatus, hb, hfault, h2, hroot, hr.1, hr.2]
              have hload : rootStep true c.toStatus arg0 r = rootLoadRegs ((BitVec.ofInt 64 (argVal 0 tx.args)).extractLsb' 0 45) := by
                unfold rootStep rootLoadRegs
                dsimp only; rw [hreqT, ha0, hr.2]; simp [hrespF]
              unfold RootStateInv
              simp only [hb', hpc', hroot, htx', show 3 ≤ c'.age.toNat by omega, decide_true, Bool.and_true, ↓reduceIte,
                show c'.age.toNat < 26 by omega, show c'.age.toNat - 3 = 0 by omega, hload]
              rfl
            · by_cases hlt25 : c.age.toNat < 25
              · have hge3 : 3 ≤ c.age.toNat := by omega
                have hlt26 : c.age.toNat < 26 := by omega
                have hbv := (rootStateInv_ready_valid hr hb hroot).2.2 hge3 hlt26
                unfold RootStateInv at hr; simp [hb, hroot, hge3, hlt26] at hr
                have hne2 : (c.age == 2#7) = false := beq_false_of_ne (fun h => by rw [h] at hge3; simp at hge3)
                have hstepBusy : rootStep true c.toStatus arg0 r = rootBusyStep r := by
                  unfold rootStep rootBusyStep; simp [CoreCtrlRegs.toStatus, hne2, hrespF, hbv.1, hbv.2]
                unfold RootStateInv
                rw [hstepBusy, hr]
                simp only [hb', hpc', hroot, htx', show 3 ≤ c'.age.toNat by omega, decide_true, Bool.and_true, ↓reduceIte,
                  show c'.age.toNat < 26 by omega, show c'.age.toNat - 3 = (c.age.toNat - 3) + 1 by omega]
                exact (rootBusyIter_succ_right _ _).symm
              · by_cases heq25 : c.age.toNat = 25
                · have hge3 : 3 ≤ c.age.toNat := by omega
                  have hlt26 : c.age.toNat < 26 := by omega
                  have hbv := (rootStateInv_ready_valid hr hb hroot).2.2 hge3 hlt26
                  unfold RootStateInv at hr; simp [hb, hroot, hge3, hlt26] at hr
                  have hne2 : (c.age == 2#7) = false := beq_false_of_ne (fun h => by rw [h] at hge3; simp at hge3)
                  have hstepBusy : rootStep true c.toStatus arg0 r = rootBusyStep r := by
                    unfold rootStep rootBusyStep; simp [CoreCtrlRegs.toStatus, hne2, hbv.1, hbv.2]
                  have h23 : rootBusyStep r = rootBusyIter 23 (rootLoadRegs ((BitVec.ofInt 64 (argVal 0 tx.args)).extractLsb' 0 45)) := by
                    rw [hr, show c.age.toNat - 3 = 22 by omega]; exact (rootBusyIter_succ_right 22 _).symm
                  have hex := root_23_cycles_exact ((BitVec.ofInt 64 (argVal 0 tx.args)).extractLsb' 0 45)
                  rcases hRootOk hb hp hroot with ⟨hnn, hlt45, htxIsq⟩
                  have hxEq : Int.ofNat ((BitVec.ofInt 64 (argVal 0 tx.args)).extractLsb' 0 45).toNat = argVal 0 tx.args := by
                    rw [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, BitVec.toNat_ofInt]
                    have h64 : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
                    have h45 : (2 ^ 45 : Nat) = 35184372088832 := by decide
                    rw [h64, h45, Int.emod_eq_of_lt (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
                    exact Int.toNat_of_nonneg hnn
                  unfold RootStateInv
                  rw [hstepBusy, h23]
                  dsimp only [rootLoadRegs] at hex ⊢
                  simp only [hb', hpc', hroot, htx', show 3 ≤ c'.age.toNat by omega, decide_true, Bool.and_true, ↓reduceIte,
                    show ¬ (c'.age.toNat < 26) by omega]
                  exact ⟨hex.1, hex.2.1, by rw [hex.2.2, hxEq, htxIsq]⟩
                · -- `26 ≤ c.age.toNat < 127`: hold finished `r`!
                  have hge26 : 26 ≤ c.age.toNat := by omega
                  unfold RootStateInv at hr
                  simp only [hb, hroot, show 3 ≤ c.age.toNat by omega, decide_true, Bool.and_true, ↓reduceIte,
                    show ¬ (c.age.toNat < 26) by omega] at hr
                  have hne2 : (c.age == 2#7) = false := beq_false_of_ne (fun h => by rw [h] at hge26; simp at hge26)
                  have hhold : rootStep true c.toStatus arg0 r = r := by
                    rcases r with ⟨rb, rv, rit, rra, rre, rro, rrs⟩
                    dsimp only at hr; rcases hr with ⟨rfl, rfl, _⟩
                    unfold rootStep; dsimp only; rw [hrespF]; simp [CoreCtrlRegs.toStatus, hne2]
                  unfold RootStateInv
                  rw [hhold]
                  simp only [hb', hpc', hroot, htx', show 3 ≤ c'.age.toNat by omega, decide_true, Bool.and_true, ↓reduceIte,
                    show ¬ (c'.age.toNat < 26) by omega]
                  exact hr
        · -- `pcIsFinalAge = true`: `c.age = 127#7`, retire `r` (`busy := false, valid := false`)!
          rw [hfa] at hc'; simp only [↓reduceIte] at hc'
          have h127 : c.age = 127#7 := by
            unfold pcIsFinalAge pcIsSlow at hfa; simp only [hroot, Bool.or_true, ↓reduceIte, beq_iff_eq] at hfa; exact hfa
          have hbv := (rootStateInv_ready_valid hr hb hroot).2.1 hfa
          have hrespT : (c.toStatus.busy && true && !c.toStatus.fault && (c.toStatus.age == 127#7) && isRootPc c.toStatus.pc) = true := by
            simp [CoreCtrlRegs.toStatus, hb, hfault, h127, hroot]
          have hret : (rootStep true c.toStatus arg0 r).busy = false ∧ (rootStep true c.toStatus arg0 r).valid = false := by
            unfold rootStep; dsimp only; rw [hrespT]; simp [CoreCtrlRegs.toStatus, h127, hbv.1, hbv.2.1]
          unfold RootStateInv
          simp only [hc', show (0#7).toNat = 0 from rfl, show ¬ (3 ≤ 0) by decide,
            decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact hret

/-- Initial `DivRegs` loaded at `age = 2` for `(num, den) : BitVec 64 × BitVec 64`. -/
def divLoadRegs (num den : BitVec 64) : DivRegs :=
  { busy := true, neg := num.getLsbD 63, dbz := (den == 0#64), valid := false, fault := false,
    iter := 0#6, divis := den, divid := if num.getLsbD 63 then -num else num,
    quot := 0#63, rem := 0#64, res := 0#64 }

private theorem divBusyIter_succ_right (n : Nat) (d : DivRegs) :
    divBusyIter (n + 1) d = divBusyStep (divBusyIter n d) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => exact ih (divBusyStep d)

/-- Exact `divider` pipeline invariant using `divBusyIter` + `div_64_cycles_exact`. -/
def DivStateInv (c : CoreCtrlRegs) (tx : Transaction) (d : DivRegs) : Prop :=
  if c.busy && isDivPc c.pc && decide (3 ≤ c.age.toNat) then
    let num : BitVec 64 := BitVec.ofInt 64 (argVal 0 tx.args)
    let den : BitVec 64 := BitVec.ofInt 64 (argVal 1 tx.args)
    if c.age.toNat < 67 then
      d = divBusyIter (c.age.toNat - 3) (divLoadRegs num den)
    else
      d.busy = false ∧ d.valid = true ∧ d.fault = false ∧ d.res.toInt = tx.val
  else
    d.busy = false ∧ d.valid = false ∧ d.fault = false

theorem divStateInv_reset (tx : Transaction) : DivStateInv coreCtrlReset tx divReset := by
  simp [DivStateInv, coreCtrlReset, divReset]

private theorem divLoadRegs_divInv (num den : BitVec 64)
    (hnum : num.toInt.natAbs < 2 ^ 63) (hden0 : 0 < den.toNat) (hden : den.toNat < 2 ^ 63) :
    DivInv (num.getLsbD 63) num.toInt.natAbs den.toNat 0 (divLoadRegs num den) := by
  have hdbz : (den == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; rw [h] at hden0; simp at hden0
  have hmag : (if num.getLsbD 63 then -num else num) = BitVec.ofNat 64 num.toInt.natAbs := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : num.toInt.natAbs < 2 ^ 64)]
    have hlt := num.isLt
    have h63 : num.getLsbD 63 = decide (2 * num.toNat ≥ 2 ^ 64) := by
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
      by_cases h : 2 * num.toNat ≥ 2 ^ 64
      · have : num.toNat / 2 ^ 63 = 1 := by omega
        simp [h, this]
      · have : num.toNat / 2 ^ 63 = 0 := by omega
        simp [h, this]
    rw [h63]; unfold BitVec.toInt
    by_cases h : 2 * num.toNat ≥ 2 ^ 64
    · have hnot : ¬ (2 * num.toNat < 2 ^ 64) := by omega
      simp only [h, decide_true, hnot, ↓reduceIte, BitVec.toNat_neg]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hlt2 : 2 * num.toNat < 2 ^ 64 := by omega
      simp only [h, decide_false, Bool.false_eq_true, hlt2, ↓reduceIte]; omega
  have heq : divLoadRegs num den =
      { busy := true, neg := num.getLsbD 63, dbz := false, valid := false, fault := false,
        iter := 0#6, divis := BitVec.ofNat 64 den.toNat, divid := BitVec.ofNat 64 num.toInt.natAbs,
        quot := 0#63, rem := 0#64, res := 0#64 } := by
    unfold divLoadRegs; rw [hdbz, hmag, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [heq]; exact divInv_zero _ _ _ hnum hden0 hden

theorem divStateInv_ready_valid {c : CoreCtrlRegs} {tx : Transaction} {d : DivRegs}
    (hd : DivStateInv c tx d) (hbusy : c.busy = true) (hdiv : isDivPc c.pc = true)
    (hDivOk : (argVal 0 tx.args).natAbs < 2 ^ 63 ∧ 0 < argVal 1 tx.args ∧ argVal 1 tx.args < 2 ^ 63) :
    (c.age = 2#7 → d.busy = false ∧ d.valid = false ∧ d.fault = false) ∧
    (pcIsFinalAge c.pc c.age = true → d.busy = false ∧ d.valid = true ∧ d.fault = false ∧ d.res.toInt = tx.val) ∧
    (3 ≤ c.age.toNat → c.age.toNat < 67 → d.busy = true ∧ d.valid = false ∧ d.fault = false) := by
  have h127 : pcIsFinalAge c.pc c.age = true → c.age = 127#7 := by
    intro hf; unfold pcIsFinalAge pcIsSlow at hf
    simp only [hdiv, Bool.true_or, ↓reduceIte, beq_iff_eq] at hf; exact hf
  refine ⟨?_, ?_, ?_⟩
  · intro h2; unfold DivStateInv at hd; simp [hbusy, hdiv, h2] at hd; exact hd
  · intro hf; have h7 := h127 hf
    unfold DivStateInv at hd; simp [hbusy, hdiv, h7] at hd; exact hd
  · intro hge hlt
    unfold DivStateInv at hd
    simp only [hbusy, hdiv, hge, decide_true, Bool.and_true, ↓reduceIte, hlt] at hd
    rw [hd]
    let num := BitVec.ofInt 64 (argVal 0 tx.args)
    let den := BitVec.ofInt 64 (argVal 1 tx.args)
    have hnumI : num.toInt = argVal 0 tx.args :=
      bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) _ (by unfold fitsSigned; omega)
    have hdenN : den.toNat = (argVal 1 tx.args).toNat := by
      dsimp only [den]; rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
    have hinv := divBusyIter_inv (num.getLsbD 63) num.toInt.natAbs den.toNat 0 (c.age.toNat - 3)
      (by rw [hnumI]; exact hDivOk.1) (by rw [hdenN]; omega) (by rw [hdenN]; omega) (by omega)
      (divLoadRegs num den) (divLoadRegs_divInv num den (by rw [hnumI]; exact hDivOk.1) (by rw [hdenN]; omega) (by rw [hdenN]; omega))
    have hlt64 := hinv.2.2.2.2.1 (by omega)
    exact ⟨hlt64.1, hlt64.2.1, hlt64.2.2.1⟩

theorem divStateInv_step (permit : Bool) (c c' : CoreCtrlRegs) (tx tx' : Transaction)
    (arg0 arg1 : BitVec 64) (d : DivRegs)
    (hd : DivStateInv c tx d)
    (hfault : c.fault = false)
    (hAgeLt : c.busy = true → c.age.toNat < pcSlot c.pc)
    (hc' :
      if !permit then c'.busy = false
      else if !c.busy then c'.age = 0#7
      else if pcIsFinalAge c.pc c.age then c'.age = 0#7
      else c'.busy = true ∧ c'.pc = c.pc ∧ c'.age = c.age + 1#7 ∧ tx' = tx)
    (hDivArg : c.busy = true → permit = true → isDivPc c.pc = true → c.age = 2#7 →
      arg0 = BitVec.ofInt 64 (argVal 0 tx.args) ∧ arg1 = BitVec.ofInt 64 (argVal 1 tx.args))
    (hDivOk : c.busy = true → permit = true → isDivPc c.pc = true →
      (argVal 0 tx.args).natAbs < 2 ^ 63 ∧ 0 < argVal 1 tx.args ∧ argVal 1 tx.args < 2 ^ 63 ∧
      tx.val = tpRound (argVal 0 tx.args) (argVal 1 tx.args)) :
    DivStateInv c' tx' (divStep permit c.toStatus arg0 arg1 d) := by
  cases hp : permit
  · rw [hp] at hc'; simp only [Bool.not_false, ↓reduceIte] at hc'
    simp [DivStateInv, divStep, hp, hc']
  · rw [hp] at hc'; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc'
    cases hb : c.busy
    · unfold DivStateInv at hd; rw [hb] at hc' hd; simp only [Bool.not_false, ↓reduceIte] at hc'
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hd
      simp [DivStateInv, divStep, CoreCtrlRegs.toStatus, hb, hc', hd.1, hd.2.1, hd.2.2]
    · rw [hb] at hc'; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc'
      cases hdiv : isDivPc c.pc
      · unfold DivStateInv at hd; simp only [hb, hdiv, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hd
        have hstepEq : (divStep true c.toStatus arg0 arg1 d).busy = false ∧
            (divStep true c.toStatus arg0 arg1 d).valid = false ∧
            (divStep true c.toStatus arg0 arg1 d).fault = false := by
          simp [divStep, CoreCtrlRegs.toStatus, hdiv, hd.1, hd.2.1, hd.2.2]
        cases hfa : pcIsFinalAge c.pc c.age
        · rw [hfa] at hc'; simp only [Bool.false_eq_true, ↓reduceIte] at hc'
          rcases hc' with ⟨hb', hpc', _, _⟩
          unfold DivStateInv
          simp only [hb', hpc', hdiv, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact hstepEq
        · rw [hfa] at hc'; simp only [↓reduceIte] at hc'
          unfold DivStateInv
          simp only [hc', show (0#7).toNat = 0 from rfl, show ¬ (3 ≤ 0) by decide,
            decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact hstepEq
      · rcases hDivOk hb hp hdiv with ⟨hnumAbs, hdenPos, hdenLt, htxRnd⟩
        have hOk3 : (argVal 0 tx.args).natAbs < 2 ^ 63 ∧ 0 < argVal 1 tx.args ∧ argVal 1 tx.args < 2 ^ 63 :=
          ⟨hnumAbs, hdenPos, hdenLt⟩
        have hslot : pcSlot c.pc = 128 := by simp [pcSlot, hdiv]
        have hageLt128 : c.age.toNat < 128 := by rw [← hslot]; exact hAgeLt hb
        cases hfa : pcIsFinalAge c.pc c.age
        · rw [hfa] at hc'; simp only [Bool.false_eq_true, ↓reduceIte] at hc'
          rcases hc' with ⟨hb', hpc', hage', htx'⟩
          have hne127 : c.age ≠ 127#7 := by
            intro h; rw [h] at hfa; simp [pcIsFinalAge, pcIsSlow, hdiv] at hfa
          have hageLt127 : c.age.toNat < 127 := by
            have : c.age.toNat ≠ 127 := fun h => hne127 (BitVec.eq_of_toNat_eq h); omega
          have hageAdd : c'.age.toNat = c.age.toNat + 1 := by
            rw [hage', BitVec.toNat_add]; simp; omega
          have hrespF : (c.toStatus.busy && true && !c.toStatus.fault && (c.toStatus.age == 127#7) && isDivPc c.toStatus.pc) = false := by
            simp [CoreCtrlRegs.toStatus, beq_false_of_ne hne127]
          by_cases hlt2 : c.age.toNat < 2
          · have hlt3 : ¬ (3 ≤ c.age.toNat) := by omega
            have hlt3' : ¬ (3 ≤ c'.age.toNat) := by omega
            have hne2 : (c.age == 2#7) = false := beq_false_of_ne (fun h => by rw [h] at hlt2; simp at hlt2)
            unfold DivStateInv at hd; simp [hb, hdiv, hlt3] at hd
            unfold DivStateInv; simp [hb', hpc', hdiv, hlt3', divStep, CoreCtrlRegs.toStatus, hne2, hrespF, hd.1, hd.2.1, hd.2.2]
          · by_cases heq2 : c.age.toNat = 2
            · have h2 : c.age = 2#7 := BitVec.eq_of_toNat_eq heq2
              have hlt3 : ¬ (3 ≤ c.age.toNat) := by omega
              unfold DivStateInv at hd; simp [hb, hdiv, hlt3] at hd
              rcases hDivArg hb hp hdiv h2 with ⟨ha0, ha1⟩
              have hreqT : (c.toStatus.busy && true && !c.toStatus.fault && (c.toStatus.age == 2#7) && isDivPc c.toStatus.pc && (true && !d.busy && !d.valid)) = true := by
                simp [CoreCtrlRegs.toStatus, hb, hfault, h2, hdiv, hd.1, hd.2.1]
              have hload : divStep true c.toStatus arg0 arg1 d = divLoadRegs (BitVec.ofInt 64 (argVal 0 tx.args)) (BitVec.ofInt 64 (argVal 1 tx.args)) := by
                unfold divStep divLoadRegs
                dsimp only; rw [hreqT, ha0, ha1, hd.2.1]; simp [hrespF]
              unfold DivStateInv
              simp only [hb', hpc', hdiv, htx', show 3 ≤ c'.age.toNat by omega, decide_true, Bool.and_true, ↓reduceIte,
                show c'.age.toNat < 67 by omega, show c'.age.toNat - 3 = 0 by omega, hload]
              rfl
            · by_cases hlt66 : c.age.toNat < 66
              · have hge3 : 3 ≤ c.age.toNat := by omega
                have hlt67 : c.age.toNat < 67 := by omega
                have hbv := (divStateInv_ready_valid hd hb hdiv hOk3).2.2 hge3 hlt67
                unfold DivStateInv at hd; simp [hb, hdiv, hge3, hlt67] at hd
                have hne2 : (c.age == 2#7) = false := beq_false_of_ne (fun h => by rw [h] at hge3; simp at hge3)
                have hstepBusy : divStep true c.toStatus arg0 arg1 d = divBusyStep d := by
                  unfold divStep divBusyStep; simp [CoreCtrlRegs.toStatus, hne2, hrespF, hbv.1, hbv.2.1]
                unfold DivStateInv
                rw [hstepBusy, hd]
                simp only [hb', hpc', hdiv, htx', show 3 ≤ c'.age.toNat by omega, decide_true, Bool.and_true, ↓reduceIte,
                  show c'.age.toNat < 67 by omega, show c'.age.toNat - 3 = (c.age.toNat - 3) + 1 by omega]
                exact (divBusyIter_succ_right _ _).symm
              · by_cases heq66 : c.age.toNat = 66
                · have hge3 : 3 ≤ c.age.toNat := by omega
                  have hlt67 : c.age.toNat < 67 := by omega
                  have hbv := (divStateInv_ready_valid hd hb hdiv hOk3).2.2 hge3 hlt67
                  unfold DivStateInv at hd; simp [hb, hdiv, hge3, hlt67] at hd
                  have hne2 : (c.age == 2#7) = false := beq_false_of_ne (fun h => by rw [h] at hge3; simp at hge3)
                  have hstepBusy : divStep true c.toStatus arg0 arg1 d = divBusyStep d := by
                    unfold divStep divBusyStep; simp [CoreCtrlRegs.toStatus, hne2, hbv.1, hbv.2.1]
                  let num := BitVec.ofInt 64 (argVal 0 tx.args)
                  let den := BitVec.ofInt 64 (argVal 1 tx.args)
                  have h64 : divBusyStep d = divBusyIter 64 (divLoadRegs num den) := by
                    rw [hd, show c.age.toNat - 3 = 63 by omega]; exact (divBusyIter_succ_right 63 _).symm
                  have hnumI : num.toInt = argVal 0 tx.args :=
                    bitVec_toInt_ofInt_of_fitsSigned 64 (by omega) _ (by unfold fitsSigned; omega)
                  have hdenN : den.toNat = (argVal 1 tx.args).toNat := by
                    dsimp only [den]; rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
                  have hdenI : Int.ofNat den.toNat = argVal 1 tx.args := by
                    rw [hdenN]; exact Int.toNat_of_nonneg (by omega)
                  have hex := div_64_cycles_exact num den (by rw [hnumI]; exact hnumAbs) (by rw [hdenN]; omega) (by rw [hdenN]; omega)
                  unfold DivStateInv
                  rw [hstepBusy, h64]
                  dsimp only [divLoadRegs] at hex ⊢
                  simp only [hb', hpc', hdiv, htx', show 3 ≤ c'.age.toNat by omega, decide_true, Bool.and_true, ↓reduceIte,
                    show ¬ (c'.age.toNat < 67) by omega]
                  exact ⟨hex.1, hex.2.1, hex.2.2.1, by rw [hex.2.2.2, hnumI, hdenI, htxRnd]⟩
                · -- `67 ≤ c.age.toNat < 127`: hold finished `d`!
                  have hge67 : 67 ≤ c.age.toNat := by omega
                  unfold DivStateInv at hd
                  simp only [hb, hdiv, show 3 ≤ c.age.toNat by omega, decide_true, Bool.and_true, ↓reduceIte,
                    show ¬ (c.age.toNat < 67) by omega] at hd
                  have hne2 : (c.age == 2#7) = false := beq_false_of_ne (fun h => by rw [h] at hge67; simp at hge67)
                  have hhold : divStep true c.toStatus arg0 arg1 d = d := by
                    rcases d with ⟨db, dng, ddb, dv, dfl, dit, ddv, ddd, dq, drm, drs⟩
                    dsimp only at hd; rcases hd with ⟨rfl, rfl, rfl, _⟩
                    unfold divStep; dsimp only; rw [hrespF]; simp [CoreCtrlRegs.toStatus, hne2]
                  unfold DivStateInv
                  rw [hhold]
                  simp only [hb', hpc', hdiv, htx', show 3 ≤ c'.age.toNat by omega, decide_true, Bool.and_true, ↓reduceIte,
                    show ¬ (c'.age.toNat < 67) by omega]
                  exact hd
        · -- `pcIsFinalAge = true`: `c.age = 127#7`, retire `d`!
          rw [hfa] at hc'; simp only [↓reduceIte] at hc'
          have h127 : c.age = 127#7 := by
            unfold pcIsFinalAge pcIsSlow at hfa; simp only [hdiv, Bool.true_or, ↓reduceIte, beq_iff_eq] at hfa; exact hfa
          have hbv := (divStateInv_ready_valid hd hb hdiv hOk3).2.1 hfa
          have hrespT : (c.toStatus.busy && true && !c.toStatus.fault && (c.toStatus.age == 127#7) && isDivPc c.toStatus.pc) = true := by
            simp [CoreCtrlRegs.toStatus, hb, hfault, h127, hdiv]
          have hret : (divStep true c.toStatus arg0 arg1 d).busy = false ∧
              (divStep true c.toStatus arg0 arg1 d).valid = false ∧
              (divStep true c.toStatus arg0 arg1 d).fault = false := by
            unfold divStep; dsimp only; rw [hrespT]; simp [CoreCtrlRegs.toStatus, h127, hbv.1, hbv.2.1, hbv.2.2.1]
          unfold DivStateInv
          simp only [hc', show (0#7).toNat = 0 from rfl, show ¬ (3 ≤ 0) by decide,
            decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact hret

/-- Exact `mul` pipeline invariant (`age = 3` loads `acc` + DSP, `age = 4` computes `prod`, `age ≥ 5` computes `mac`). -/
def MulStateInv (c : CoreCtrlRegs) (tx : Transaction) (m : MulRegs) : Prop :=
  c.busy = true → isMultiplyPc c.pc = true →
    let genA := if isMulPc c.pc then argVal 0 tx.args else argVal 1 tx.args
    let genB := if isMulPc c.pc then argVal 1 tx.args else argVal 2 tx.args
    let acc0 : BitVec 64 := if isMulPc c.pc then 0#64 else BitVec.ofInt 64 (argVal 0 tx.args)
    (c.age = 3#7 →
      m.accKnown = true ∧ m.acc = acc0 ∧
      (isW10Pc c.pc = false → m.dsp01Known = true ∧ m.mulA = BitVec.ofInt 47 genA ∧ m.mulB = BitVec.ofInt 33 genB) ∧
      (isW10Pc c.pc = true → m.dsp2Known = true ∧ m.w10Coeff = BitVec.ofInt 10 genA ∧ m.w10Act = BitVec.ofInt 16 genB)) ∧
    (c.age = 4#7 →
      m.accKnown = true ∧ m.acc = acc0 ∧ m.prodKnown = true ∧ m.prod = BitVec.ofInt 64 (genA * genB)) ∧
    (5 ≤ c.age.toNat → m.macKnown = true ∧ m.mac = BitVec.ofInt 64 tx.val)

theorem mulStateInv_cold (tx : Transaction) : MulStateInv coreCtrlReset tx mulCold :=
  fun h => nomatch h

theorem mulStateInv_step (permit : Bool) (c c' : CoreCtrlRegs) (tx tx' : Transaction)
    (arg0 : BitVec 64) (mulAIn : BitVec 47) (mulBIn : BitVec 33)
    (w10CoeffIn : BitVec 10) (w10ActIn : BitVec 16) (m : MulRegs)
    (hm : MulStateInv c tx m)
    (hfault : c.fault = false)
    (hAgeLt : c.busy = true → c.age.toNat < pcSlot c.pc)
    (hc' :
      if !permit then c'.busy = false
      else if !c.busy then c'.age = 0#7
      else if pcIsFinalAge c.pc c.age then c'.age = 0#7
      else c'.busy = true ∧ c'.pc = c.pc ∧ c'.age = c.age + 1#7 ∧ tx' = tx)
    (hMulIn : c.busy = true → permit = true → isMultiplyPc c.pc = true → c.age = 2#7 →
      let genA := if isMulPc c.pc then argVal 0 tx.args else argVal 1 tx.args
      let genB := if isMulPc c.pc then argVal 1 tx.args else argVal 2 tx.args
      arg0 = BitVec.ofInt 64 (argVal 0 tx.args) ∧
      (isW10Pc c.pc = false → mulAIn = BitVec.ofInt 47 genA ∧ mulBIn = BitVec.ofInt 33 genB) ∧
      (isW10Pc c.pc = true → w10CoeffIn = BitVec.ofInt 10 genA ∧ w10ActIn = BitVec.ofInt 16 genB))
    (hMulOk : c.busy = true → permit = true → isMultiplyPc c.pc = true →
      let genA := if isMulPc c.pc then argVal 0 tx.args else argVal 1 tx.args
      let genB := if isMulPc c.pc then argVal 1 tx.args else argVal 2 tx.args
      fitsSigned 47 genA ∧ fitsSigned 33 genB ∧
      (isW10Pc c.pc = true → fitsSigned 10 genA ∧ fitsSigned 16 genB) ∧
      tx.val = if isMulPc c.pc then genA * genB else if isMsubPc c.pc then argVal 0 tx.args - genA * genB else argVal 0 tx.args + genA * genB) :
    MulStateInv c' tx' (mulStep permit c.toStatus arg0 mulAIn mulBIn w10CoeffIn w10ActIn m) := by
  intro hb' hmul'
  cases hp : permit
  · rw [hp] at hc'; simp only [Bool.not_false, ↓reduceIte] at hc'; rw [hc'] at hb'; cases hb'
  · rw [hp] at hc'; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc'
    cases hb : c.busy
    · rw [hb] at hc'; simp only [Bool.not_false, ↓reduceIte] at hc'
      refine ⟨fun h => (by rw [hc'] at h; cases h), fun h => (by rw [hc'] at h; cases h), fun h => (by rw [hc'] at h; simp at h)⟩
    · rw [hb] at hc'; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc'
      cases hfa : pcIsFinalAge c.pc c.age
      · rw [hfa] at hc'; simp only [Bool.false_eq_true, ↓reduceIte] at hc'
        rcases hc' with ⟨_, hpc', hage', htx'⟩
        rw [hpc'] at hmul'; rw [htx']
        have hmC := hm hb hmul'
        rcases hMulOk hb hp hmul' with ⟨hfA, hfB, hfW10, htxVal⟩
        have hageAdd : c'.age.toNat = c.age.toNat + 1 := by
          have hslot : pcSlot c.pc = 8 := by
            have hall : ∀ p : BitVec 8, isMultiplyPc p = true → pcSlot p = 8 := by decide
            exact hall c.pc hmul'
          have hlt := hAgeLt hb; rw [hslot] at hlt
          rw [hage', BitVec.toNat_add]; simp; omega
        refine ⟨?_, ?_, ?_⟩
        · intro h3'
          have h2 : c.age = 2#7 := by
            have : c.age.toNat = 2 := by rw [h3'] at hageAdd; simp at hageAdd; omega
            exact BitVec.eq_of_toNat_eq this
          rcases hMulIn hb hp hmul' h2 with ⟨ha0, hgen, hw10⟩
          have hiss : (c.busy && true && !c.fault && (c.age == 2#7) && isMultiplyPc c.pc) = true := by
            simp [hb, hfault, h2, hmul']
          rw [hpc']
          unfold mulStep; dsimp only [CoreCtrlRegs.toStatus]
          rw [hiss, ha0]
          simp only [↓reduceIte]
          refine ⟨trivial, trivial, fun hnw => ?_, fun hw => ?_⟩
          · rcases hgen hnw with ⟨hA, hB⟩; simp [hnw, hA, hB]
          · rcases hw10 hw with ⟨hC, hA⟩; simp [hw, hC, hA]
        · intro h4'
          have h3 : c.age = 3#7 := by
            have : c.age.toNat = 3 := by rw [h4'] at hageAdd; simp at hageAdd; omega
            exact BitVec.eq_of_toNat_eq this
          rcases hmC.1 h3 with ⟨haccK, hacc, hd01, hd2⟩
          have hne2 : (c.busy && true && !c.fault && (c.age == 2#7) && isMultiplyPc c.pc) = false := by
            simp [h3]
          have hpr3 : (c.busy && true && !c.fault && (c.age == 3#7) && isMultiplyPc c.pc) = true := by
            simp [hb, hfault, h3, hmul']
          rw [hpc']
          unfold mulStep; dsimp only [CoreCtrlRegs.toStatus]
          rw [hne2, hpr3]
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hw : isW10Pc c.pc
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rcases hd01 hw with ⟨hdK, hA, hB⟩
            refine ⟨haccK, hacc, by simp [haccK, hdK], ?_⟩
            rw [hA, hB, bitVec_toInt_ofInt_of_fitsSigned 47 (by omega) _ hfA,
                bitVec_toInt_ofInt_of_fitsSigned 33 (by omega) _ hfB]
          · simp only [↓reduceIte]
            rcases hd2 hw with ⟨hdK, hC, hA⟩
            rcases hfW10 hw with ⟨hf10, hf16⟩
            refine ⟨haccK, hacc, by simp [haccK, hdK], ?_⟩
            rw [hC, hA, bitVec_toInt_ofInt_of_fitsSigned 10 (by omega) _ hf10,
                bitVec_toInt_ofInt_of_fitsSigned 16 (by omega) _ hf16]
        · intro hge5'
          by_cases h4 : c.age.toNat = 4
          · have h4bv : c.age = 4#7 := BitVec.eq_of_toNat_eq h4
            rcases hmC.2.1 h4bv with ⟨haccK, hacc, hprodK, hprod⟩
            have hmac4 : (c.busy && true && !c.fault && (c.age == 4#7) && isMultiplyPc c.pc) = true := by
              simp [hb, hfault, h4bv, hmul']
            unfold mulStep; dsimp only [CoreCtrlRegs.toStatus]
            rw [hmac4]
            simp only [↓reduceIte]
            refine ⟨by simp [haccK, hprodK], ?_⟩
            rw [hacc, hprod, htxVal]
            cases hmul0 : isMulPc c.pc
            · cases hmsub : isMsubPc c.pc
              · simp [BitVec.ofInt_add]
              · simp [bitVec_ofInt_sub]
            · have hmsubF : isMsubPc c.pc = false := by revert hmul0; generalize c.pc = p; revert p; decide
              simp [hmsubF]
          · have hge5 : 5 ≤ c.age.toNat := by omega
            have hne4 : (c.busy && true && !c.fault && (c.age == 4#7) && isMultiplyPc c.pc) = false := by
              have : (c.age == 4#7) = false := beq_false_of_ne (fun h => by rw [h] at hge5; simp at hge5)
              simp [this]
            unfold mulStep; dsimp only [CoreCtrlRegs.toStatus]
            rw [hne4]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact hmC.2.2 hge5
      · rw [hfa] at hc'; simp only [↓reduceIte] at hc'
        refine ⟨fun h => (by rw [hc'] at h; cases h), fun h => (by rw [hc'] at h; cases h), fun h => (by rw [hc'] at h; simp at h)⟩

/-- Exact `simple` pipeline invariant (`age ≥ 3` holds `BitVec.ofInt 64 tx.val`). -/
def SimpleStateInv (c : CoreCtrlRegs) (tx : Transaction) (simpleVal : BitVec 64) (simpleK : Bool) : Prop :=
  c.busy = true → CoreDatapathSimple.isFastPc c.pc = true → 3 ≤ c.age.toNat →
    simpleK = true ∧ simpleVal = BitVec.ofInt 64 tx.val

theorem simpleStateInv_cold (tx : Transaction) : SimpleStateInv coreCtrlReset tx 0#64 false :=
  fun h => nomatch h

theorem simpleStateInv_step (permit : Bool) (c c' : CoreCtrlRegs) (tx tx' : Transaction)
    (simpleVal simpleD : BitVec 64) (simpleK simpleDK : Bool)
    (hs : SimpleStateInv c tx simpleVal simpleK)
    (hfault : c.fault = false)
    (hAgeLt : c.busy = true → c.age.toNat < pcSlot c.pc)
    (hc' :
      if !permit then c'.busy = false
      else if !c.busy then c'.age = 0#7
      else if pcIsFinalAge c.pc c.age then c'.age = 0#7
      else c'.busy = true ∧ c'.pc = c.pc ∧ c'.age = c.age + 1#7 ∧ tx' = tx)
    (hSimpIn : c.busy = true → permit = true → CoreDatapathSimple.isFastPc c.pc = true → c.age = 2#7 →
      simpleDK = true ∧ simpleD = BitVec.ofInt 64 tx.val) :
    let issueFast := c.busy && permit && !c.fault && (c.age == 2#7) && CoreControl.isFastPc c.pc
    SimpleStateInv c' tx' (if issueFast then simpleD else simpleVal) (if issueFast then simpleDK else simpleK) := by
  intro issueFast hb' hfast' hge3'
  cases hp : permit
  · rw [hp] at hc'; simp only [Bool.not_false, ↓reduceIte] at hc'; rw [hc'] at hb'; cases hb'
  · rw [hp] at hc'; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc'
    cases hb : c.busy
    · rw [hb] at hc'; simp only [Bool.not_false, ↓reduceIte] at hc'; rw [hc'] at hge3'; simp at hge3'
    · rw [hb] at hc'; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc'
      cases hfa : pcIsFinalAge c.pc c.age
      · rw [hfa] at hc'; simp only [Bool.false_eq_true, ↓reduceIte] at hc'
        rcases hc' with ⟨_, hpc', hage', htx'⟩
        rw [hpc'] at hfast'; subst htx'
        have hageAdd : c'.age.toNat = c.age.toNat + 1 := by
          have hslot : pcSlot c.pc = 8 := by
            have hall : ∀ p : BitVec 8, CoreDatapathSimple.isFastPc p = true → pcSlot p = 8 := by decide
            exact hall c.pc hfast'
          have hlt := hAgeLt hb; rw [hslot] at hlt
          rw [hage', BitVec.toNat_add]; simp; omega
        by_cases h2 : c.age.toNat = 2
        · have h2bv : c.age = 2#7 := BitVec.eq_of_toNat_eq h2
          have hisT : issueFast = true := by
            dsimp only [issueFast]; rw [hb, hp, hfault, h2bv]; exact hfast'
          simp only [hisT, ↓reduceIte]
          exact hSimpIn hb hp hfast' h2bv
        · have hge3 : 3 ≤ c.age.toNat := by omega
          have hisF : issueFast = false := by
            have : (c.age == 2#7) = false := beq_false_of_ne (fun h => by rw [h] at hge3; simp at hge3)
            simp [issueFast, this]
          simp only [hisF, Bool.false_eq_true, ↓reduceIte]
          exact hs hb hfast' hge3
      · rw [hfa] at hc'; simp only [↓reduceIte] at hc'; rw [hc'] at hge3'; simp at hge3'

/-! ## 6. Master `noBad` & Final-Age `dpResultSpec` Lemmas -/

theorem core_noBad_holds (c : CoreCtrlRegs) (tx : Transaction)
    (e : ExpRegs) (r : RootRegs) (d : DivRegs)
    (hbusy : c.busy = true)
    (he : ExpStateInv c tx e) (hr : RootStateInv c tx r) (hd : DivStateInv c tx d)
    (hDivOk : isDivPc c.pc = true →
      (argVal 0 tx.args).natAbs < 2 ^ 63 ∧ 0 < argVal 1 tx.args ∧ argVal 1 tx.args < 2 ^ 63) :
    let issue := c.age == 2#7
    let store := pcIsFinalAge c.pc c.age
    let divReady := !d.busy && !d.valid
    let rootReady := !r.busy && !r.valid
    (issue && ((isDivPc c.pc && !divReady) || (isRootPc c.pc && !rootReady) || (isLutPc c.pc && !e.valid))) = false ∧
    (store && ((isDivPc c.pc && (!d.valid || d.fault)) || (isRootPc c.pc && !r.valid))) = false := by
  constructor
  · cases h2 : (c.age == 2#7)
    · rfl
    · have h2eq : c.age = 2#7 := beq_iff_eq.mp h2
      have h1 : (isDivPc c.pc && !(!d.busy && !d.valid)) = false := by
        cases hdv : isDivPc c.pc
        · rfl
        · rcases (divStateInv_ready_valid hd hbusy hdv (hDivOk hdv)).1 h2eq with ⟨hb, hv, _⟩
          simp [hb, hv]
      have h2' : (isRootPc c.pc && !(!r.busy && !r.valid)) = false := by
        cases hrt : isRootPc c.pc
        · rfl
        · rcases (rootStateInv_ready_valid hr hbusy hrt).1 h2eq with ⟨hb, hv⟩
          simp [hb, hv]
      have h3 : (isLutPc c.pc && !e.valid) = false := by
        cases hlt : isLutPc c.pc
        · rfl
        · rw [he.2.1, hbusy, hlt, h2eq]; rfl
      simp only [h1, h2', h3, Bool.or_false, Bool.and_false]
  · cases hfa : pcIsFinalAge c.pc c.age
    · rfl
    · have h1 : (isDivPc c.pc && (!d.valid || d.fault)) = false := by
        cases hdv : isDivPc c.pc
        · rfl
        · rcases (divStateInv_ready_valid hd hbusy hdv (hDivOk hdv)).2.1 hfa with ⟨_, hv, hf, _⟩
          simp [hv, hf]
      have h2' : (isRootPc c.pc && !r.valid) = false := by
        cases hrt : isRootPc c.pc
        · rfl
        · rcases (rootStateInv_ready_valid hr hbusy hrt).2.1 hfa with ⟨_, hv, _⟩
          simp [hv]
      simp only [h1, h2', Bool.or_false, Bool.and_false]

theorem dpResultSpec_at_finalAge (c : CoreCtrlRegs) (tx : Transaction)
    (r : RootRegs) (d : DivRegs) (m : MulRegs) (simpleVal : BitVec 64) (simpleK : Bool)
    (hbusy : c.busy = true) (hpcLt : c.pc < 104#8) (hfa : pcIsFinalAge c.pc c.age = true)
    (hr : RootStateInv c tx r) (hd : DivStateInv c tx d) (hm : MulStateInv c tx m)
    (hs : SimpleStateInv c tx simpleVal simpleK)
    (hDivOk : isDivPc c.pc = true →
      (argVal 0 tx.args).natAbs < 2 ^ 63 ∧ 0 < argVal 1 tx.args ∧ argVal 1 tx.args < 2 ^ 63) :
    (if isMultiplyPc c.pc then m.macKnown
     else if isDivPc c.pc then true
     else if isRootPc c.pc then true
     else simpleK) = true ∧
    dpResultSpec c.pc m.mac d.res simpleVal r.res = BitVec.ofInt 64 tx.val := by
  have hageGe5 : 5 ≤ c.age.toNat := by
    unfold pcIsFinalAge at hfa; split at hfa
    · have : c.age = 127#7 := beq_iff_eq.mp hfa; rw [this]; decide
    · have : c.age = 7#7 := beq_iff_eq.mp hfa; rw [this]; decide
  unfold dpResultSpec
  cases hmul : isMultiplyPc c.pc
  · cases hdv : isDivPc c.pc
    · cases hrt : isRootPc c.pc
      · have hfast : CoreDatapathSimple.isFastPc c.pc = true := by
          unfold CoreDatapathSimple.isFastPc; simp [hpcLt, hmul, hdv, hrt]
        exact hs hbusy hfast (by omega)
      · rcases (rootStateInv_ready_valid hr hbusy hrt).2.1 hfa with ⟨_, _, hres⟩
        refine ⟨rfl, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
        rw [← hres]
        have hlt23 := r.res.isLt
        rw [Nat.mod_eq_of_lt (by omega)]
        change r.res.toNat = ((r.res.toNat : Int) % (2 ^ 64 : Int)).toNat
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
    · rcases (divStateInv_ready_valid hd hbusy hdv (hDivOk hdv)).2.1 hfa with ⟨_, _, _, hres⟩
      refine ⟨rfl, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hres]; exact (BitVec.ofInt_toInt (x := d.res)).symm
  · exact (hm hbusy hmul).2.2 hageGe5

end Stories260k.Proof.CoreStepBridge

