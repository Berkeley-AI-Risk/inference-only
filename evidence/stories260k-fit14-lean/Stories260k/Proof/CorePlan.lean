/-
  Pure-Lean schedule correspondence between `stories260k_core`'s hardware controller
  (`CoreCtrlRegs` / `coreCtrlStep`) and `Spec.Service.tpEngine`'s `(plan, index, age)`.

  Proves (with zero `sorry` and zero netlist unfolding):
    1. `CoreCtrlGood` invariant preservation on reset, cancel, start, and every active step.
    2. `cursorPlan` / `cursorIndex` matches `tpPlan cached (length - cached)` on `start`.
    3. `tpDecode blk (cursorIndex c)` recovers the exact instruction & `LoopEnv` for all 104 PCs.
    4. Every active step of `coreCtrlStep` (with `bad = false`) advances `(cursorPlan, cursorIndex, age)`
       in exact 1-to-1 lockstep with `tpEngine`, and hardware `done` matches `tpEngine`'s `done`.
-/

import Stories260k.Spec.Service
import Stories260k.Proof.CoreControl

namespace Stories260k.Proof.CorePlan

set_option linter.unusedSimpArgs false

open Stories260k.Spec
open Stories260k.Proof.ArithCommon Stories260k.Proof.CoreControl

/-! ## 1. PC-to-Block Tables (`0..103` → 53 blocks `B00..B52`) -/

def pcBlockIdx (pc : Nat) : Nat :=
  if pc == 0 then 0 else if pc == 1 then 1 else if pc == 2 then 2 else if pc == 3 then 3
  else if pc ≤ 5 then 4 else if pc ≤ 9 then 5 else if pc == 10 then 6 else if pc == 11 then 7
  else if pc ≤ 13 then 8 else if pc == 14 then 9 else if pc == 15 then 10 else if pc ≤ 17 then 11
  else if pc == 18 then 12 else if pc == 19 then 13 else if pc ≤ 21 then 14 else if pc ≤ 29 then 15
  else if pc ≤ 37 then 16 else if pc ≤ 39 then 17 else if pc ≤ 41 then 18 else if pc == 42 then 19
  else if pc == 43 then 20 else if pc ≤ 46 then 21 else if pc ≤ 49 then 22 else if pc == 50 then 23
  else if pc == 51 then 24 else if pc == 52 then 25 else if pc == 53 then 26 else if pc == 54 then 27
  else if pc ≤ 56 then 28 else if pc ≤ 58 then 29 else if pc == 59 then 30 else if pc == 60 then 31
  else if pc ≤ 62 then 32 else if pc ≤ 66 then 33 else if pc == 67 then 34 else if pc == 68 then 35
  else if pc ≤ 70 then 36 else if pc == 71 then 37 else if pc == 72 then 38 else if pc ≤ 74 then 39
  else if pc ≤ 83 then 40 else if pc == 84 then 41 else if pc == 85 then 42 else if pc ≤ 87 then 43
  else if pc ≤ 89 then 44 else if pc == 90 then 45 else if pc == 91 then 46 else if pc ≤ 93 then 47
  else if pc ≤ 97 then 48 else if pc == 98 then 49 else if pc == 99 then 50 else if pc ≤ 101 then 51
  else 52

def pcBlockWidth (pc : Nat) : Nat :=
  let bi := pcBlockIdx pc
  if bi == 4 || bi == 8 || bi == 11 || bi == 14 || bi == 17 || bi == 18 ||
     bi == 28 || bi == 29 || bi == 32 || bi == 36 || bi == 39 || bi == 43 ||
     bi == 44 || bi == 47 || bi == 51 || bi == 52 then 2
  else if bi == 21 || bi == 22 then 3
  else if bi == 5 || bi == 33 || bi == 48 then 4
  else if bi == 15 || bi == 16 then 8
  else if bi == 40 then 9
  else 1

def pcSlot (pc : BitVec 8) : Nat :=
  if isDivPc pc || isRootPc pc then 128 else 8

/-! ## 2. Controller Well-Formedness Invariant (`CoreCtrlGood`) -/

def CoreCtrlGood (c : CoreCtrlRegs) (length : Nat) : Prop :=
  c.fault = false ∧
  c.pc.toNat < 104 ∧
  c.ell.toNat < 5 ∧
  c.ii.toNat < (pcNi c.pc).toNat ∧
  c.jj.toNat < (pcNj c.pc c.pos).toNat ∧
  c.kk.toNat < (pcNk c.pc).toNat ∧
  c.age.toNat < pcSlot c.pc ∧
  (c.busy = true →
    0 < length ∧ length ≤ 128 ∧
    c.lastQ.toNat + 1 = length ∧
    c.pos.toNat ≤ c.lastQ.toNat ∧
    (c.pc.toNat < 2 → c.ell = 0#3) ∧
    (90 ≤ c.pc.toNat → c.ell = 0#3 ∧ c.pos = c.lastQ))

theorem coreCtrlGood_reset (length : Nat) : CoreCtrlGood coreCtrlReset length := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro h; cases h

theorem coreCtrlGood_bv_bounds {c : CoreCtrlRegs} {length : Nat} (hg : CoreCtrlGood c length) :
    c.pc < 104#8 ∧ c.ell < 5#3 ∧
    c.ii.zeroExtend 10 < pcNi c.pc ∧
    c.jj.zeroExtend 10 < pcNj c.pc c.pos ∧
    c.kk.zeroExtend 10 < pcNk c.pc := by
  rcases hg with ⟨_, hpc, hell, hii, hjj, hkk, _, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact BitVec.lt_def.mpr hpc
  · exact BitVec.lt_def.mpr hell
  · rw [BitVec.lt_def, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.ii.isLt; omega)]
    exact hii
  · rw [BitVec.lt_def, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.jj.isLt; omega)]
    exact hjj
  · rw [BitVec.lt_def, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.kk.isLt; omega)]
    exact hkk

/-! ## 3. Exact Mapping `(CoreCtrlRegs) → (List Block × Nat)` -/

def cursorPlan (c : CoreCtrlRegs) : List Block :=
  if !c.busy then []
  else
    let pc := c.pc.toNat
    let bi := pcBlockIdx pc
    let pos := c.pos.toNat
    let lastQ := c.lastQ.toNat
    let ell := c.ell.toNat
    if pc < 2 then
      (tpPosition pos).drop bi ++ tpPlan (pos + 1) (lastQ - pos)
    else if pc < 90 then
      (tpLayer ell pos).drop (bi - 2) ++ tpLayers (4 - ell) pos ++ tpPlan (pos + 1) (lastQ - pos)
    else
      (tpHead lastQ).drop (bi - 45)

def cursorIndex (c : CoreCtrlRegs) : Nat :=
  if !c.busy then 0
  else
    let pc := c.pc.toNat
    let w := pcBlockWidth pc
    let nj := (pcNj c.pc c.pos).toNat
    let nk := (pcNk c.pc).toNat
    let iter := (c.ii.toNat * nj + c.jj.toNat) * nk + c.kk.toNat
    iter * w + (pc - (pcBlockFirst c.pc).toNat)

/-- Direct PC-indexed lookup of the current `Block` in `cursorPlan`. -/
def pcBlock (pc : Nat) (ell pos lastQ : Nat) : Block :=
  let bi := pcBlockIdx pc
  if pc < 2 then
    (tpPosition pos).getD bi { dims := [], body := [], layer := 0, pos := 0 }
  else if pc < 90 then
    (tpLayer ell pos).getD (bi - 2) { dims := [], body := [], layer := 0, pos := 0 }
  else
    (tpHead lastQ).getD (bi - 45) { dims := [], body := [], layer := 0, pos := 0 }

/-! ## 4. Structural List Lemmas for `tpPosition`, `tpLayer`, `tpLayers`, `tpHead`, `tpPlan` -/

theorem tpLayer_length (ell pos : Nat) : (tpLayer ell pos).length = 43 := by
  simp [tpLayer, tpRms, tpProject, tpRope, tpAttend]

theorem tpLayers_length (r pos : Nat) : (tpLayers r pos).length = r * 43 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [tpLayers, List.length_append, tpLayer_length, ih]
    omega

theorem tpPosition_length (pos : Nat) : (tpPosition pos).length = 2 + 5 * 43 := by
  simp [tpPosition, tpLayers_length]

theorem tpHead_length (pos : Nat) : (tpHead pos).length = 8 := by
  simp [tpHead, tpRms]

theorem tpPosition_drop2 (pos : Nat) :
    (tpPosition pos).drop 2 = tpLayer 0 pos ++ tpLayers 4 pos := by
  rfl

theorem tpLayers_succ (ell pos : Nat) (hell : ell < 4) :
    tpLayers (4 - ell) pos = tpLayer (ell + 1) pos ++ tpLayers (4 - (ell + 1)) pos := by
  match ell with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => omega

theorem tpPlan_step (pos lastQ : Nat) (hlt : pos < lastQ) :
    tpPlan (pos + 1) (lastQ - pos) =
      tpPosition (pos + 1) ++ tpPlan (pos + 2) (lastQ - (pos + 1)) := by
  have hsub : lastQ - pos = (lastQ - (pos + 1)) + 1 := by omega
  rw [hsub]
  rfl

theorem tpPlan_end (lastQ : Nat) :
    tpPlan (lastQ + 1) 0 = tpHead lastQ := by
  simp [tpPlan]

/-- On `start` (from idle, `cached < length ≤ 128`), `cursorPlan` = `tpPlan cached (length - cached)`
    and `cursorIndex` = 0! -/
theorem cursorPlan_start (cached length : Nat) (h1 : cached < length) (h2 : length ≤ 128) :
    let c' : CoreCtrlRegs :=
      { busy := true, fault := false, pc := 0#8, age := 0#7,
        pos := BitVec.ofNat 7 cached, lastQ := BitVec.ofNat 7 (length - 1),
        ell := 0#3, ii := 0#9, jj := 0#8, kk := 0#3 }
    CoreCtrlGood c' length ∧
    cursorPlan c' = tpPlan cached (length - cached) ∧
    cursorIndex c' = 0 := by
  have hpos : (BitVec.ofNat 7 cached).toNat = cached := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hlq : (BitVec.ofNat 7 (length - 1)).toNat = length - 1 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, rfl⟩
  · dsimp only [CoreCtrlGood]
    refine ⟨rfl, by decide, by decide, by decide, by simp [pcNj], by decide, by decide, ?_⟩
    intro _
    refine ⟨by omega, h2, by rw [hlq]; omega, by rw [hpos, hlq]; omega, fun _ => rfl, fun h => by simp at h⟩
  · simp only [cursorPlan, Bool.not_true, BitVec.toNat_ofNat, pcBlockIdx, hpos, hlq]
    have hrem : length - cached = (length - 1 - cached) + 1 := by omega
    rw [hrem]
    rfl

/-! ## 5. Exact Per-PC Properties (Verified Exhaustively Over All 104 PCs!) -/

private def pcMetaCheck (pc : Nat) : Bool :=
  let bv := BitVec.ofNat 8 pc
  let bf := pcBlockFirst bv
  let bi := pcBlockIdx pc
  let w := pcBlockWidth pc
  let bl := pcBlockLast bv
  decide (bf.toNat ≤ pc) &&
  decide (pc - bf.toNat < w) &&
  (bl == decide (pc - bf.toNat + 1 == w)) &&
  (if !bl then
     (pcBlockIdx (pc + 1) == bi) && (pcBlockFirst (BitVec.ofNat 8 (pc + 1)) == bf) &&
     (decide (pc + 1 < 2) == decide (pc < 2)) && (decide (pc + 1 < 90) == decide (pc < 90))
   else true) &&
  (if bl && decide (pc < 103) then
     (pcBlockIdx (pc + 1) == bi + 1) && ((pcBlockFirst (BitVec.ofNat 8 (pc + 1))).toNat == pc + 1)
   else true) &&
  decide ((pcNi bv).toNat > 0) && decide ((pcNi bv).toNat ≤ 512) &&
  decide ((pcNk bv).toNat > 0) && decide ((pcNk bv).toNat ≤ 8) &&
  (if decide (pc < 2) then decide (bi < 2) else true) &&
  (if decide (2 ≤ pc) && decide (pc < 90) then decide (2 ≤ bi) && decide (bi < 45) else true) &&
  (if decide (90 ≤ pc) then decide (45 ≤ bi) && decide (bi < 53) else true) &&
  (decide (bi == 52) == decide (102 ≤ pc)) &&
  (if decide (2 ≤ pc) && decide (pc < 88) then decide (bi < 44) else true) &&
  (if decide (90 ≤ pc) && decide (pc < 102) then decide (bi < 52) else true) &&
  decide (bf.toNat < 104) &&
  (pcBlockIdx bf.toNat == bi) &&
  (pcBlockFirst bf == bf) &&
  (decide (bf.toNat < 2) == decide (pc < 2)) &&
  (decide (bf.toNat < 90) == decide (pc < 90)) &&
  (pcBlockWidth bf.toNat == w) &&
  (pcNi bf == pcNi bv) &&
  (pcNk bf == pcNk bv)

private theorem pcMetaCheck_all : ∀ i : Fin 104, pcMetaCheck i.val = true := by native_decide

/-- Pure `Fin 104` decidable properties of `pcBlockIdx`, `pcBlockFirst`, `pcBlockLast`, `pcBlockWidth`, `pcNi`, `pcNk`, `pcSlot`. -/
theorem pcMeta_all (pc : Nat) (hpc : pc < 104) :
    let bv := BitVec.ofNat 8 pc
    (pcBlockFirst bv).toNat ≤ pc ∧
    pc - (pcBlockFirst bv).toNat < pcBlockWidth pc ∧
    (pcBlockLast bv = true ↔ pc - (pcBlockFirst bv).toNat + 1 = pcBlockWidth pc) ∧
    (pcBlockLast bv = false → pcBlockIdx (pc + 1) = pcBlockIdx pc ∧ pcBlockFirst (BitVec.ofNat 8 (pc + 1)) = pcBlockFirst bv ∧ ((pc + 1 < 2) ↔ (pc < 2)) ∧ ((pc + 1 < 90) ↔ (pc < 90))) ∧
    (pcBlockLast bv = true → pc < 103 → pcBlockIdx (pc + 1) = pcBlockIdx pc + 1 ∧ (pcBlockFirst (BitVec.ofNat 8 (pc + 1))).toNat = pc + 1) ∧
    (pcNi bv).toNat > 0 ∧ (pcNi bv).toNat ≤ 512 ∧ (pcNk bv).toNat > 0 ∧ (pcNk bv).toNat ≤ 8 ∧
    (pc < 2 → pcBlockIdx pc < 2) ∧
    (2 ≤ pc → pc < 90 → 2 ≤ pcBlockIdx pc ∧ pcBlockIdx pc < 45) ∧
    (90 ≤ pc → 45 ≤ pcBlockIdx pc ∧ pcBlockIdx pc < 53) ∧
    (pcBlockIdx pc = 52 ↔ 102 ≤ pc) ∧
    (2 ≤ pc → pc < 88 → pcBlockIdx pc < 44) ∧
    (90 ≤ pc → pc < 102 → pcBlockIdx pc < 52) ∧
    (pcBlockFirst bv).toNat < 104 ∧
    pcBlockIdx (pcBlockFirst bv).toNat = pcBlockIdx pc ∧
    pcBlockFirst (pcBlockFirst bv) = pcBlockFirst bv ∧
    ((pcBlockFirst bv).toNat < 2 ↔ pc < 2) ∧
    ((pcBlockFirst bv).toNat < 90 ↔ pc < 90) ∧
    pcBlockWidth (pcBlockFirst bv).toNat = pcBlockWidth pc ∧
    pcNi (pcBlockFirst bv) = pcNi bv ∧
    pcNk (pcBlockFirst bv) = pcNk bv := by
  have h := pcMetaCheck_all ⟨pc, hpc⟩
  unfold pcMetaCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩
  refine ⟨h1, h2, ?_, ?_, ?_, h6, h7, h8, h9, ?_, ?_, ?_, ?_, ?_, ?_, h16, h17, h18, ?_, ?_, h21, h22, h23⟩
  · rw [h3]; simp
  · intro hbl; rw [hbl] at h4; simp only [Bool.not_false, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h4
    exact ⟨h4.1.1.1, h4.1.1.2,
      by rw [← decide_eq_true_eq (p := pc + 1 < 2), h4.1.2, decide_eq_true_eq],
      by rw [← decide_eq_true_eq (p := pc + 1 < 90), h4.2, decide_eq_true_eq]⟩
  · intro hbl hlt; simp only [hbl, hlt, and_self, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h5
    exact h5
  · intro hlt; simp only [hlt, ↓reduceIte, decide_eq_true_eq] at h10; exact h10
  · intro hlo hhi; simp only [hlo, hhi, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h11; exact h11
  · intro hlo; simp only [hlo, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h12; exact h12
  · rw [← decide_eq_true_eq (p := 102 ≤ pc), ← h13]; simp
  · intro hlo hhi; simp only [hlo, hhi, and_self, ↓reduceIte, decide_eq_true_eq] at h14; exact h14
  · intro hlo hhi; simp only [hlo, hhi, and_self, ↓reduceIte, decide_eq_true_eq] at h15; exact h15
  · rw [← decide_eq_true_eq (p := (pcBlockFirst (BitVec.ofNat 8 pc)).toNat < 2), h19, decide_eq_true_eq]
  · rw [← decide_eq_true_eq (p := (pcBlockFirst (BitVec.ofNat 8 pc)).toNat < 90), h20, decide_eq_true_eq]

theorem pcNj_pos (pc : BitVec 8) (pos : BitVec 7) :
    0 < (pcNj pc pos).toNat ∧ (pcNj pc pos).toNat ≤ 172 := by
  unfold pcNj
  split
  · simp
  · split
    · simp
    · split
      · have h7 := pos.isLt
        have hadd : (pos.zeroExtend 10 + 1#10).toNat = pos.toNat + 1 := by
          rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          simp [Nat.mod_eq_of_lt (by omega : pos.toNat < 1024), Nat.mod_eq_of_lt (by omega : pos.toNat + 1 < 1024)]
        rw [hadd]; omega
      · simp

theorem pcNj_blockFirst (pc : Nat) (hpc : pc < 104) (pos : BitVec 7) :
    pcNj (pcBlockFirst (BitVec.ofNat 8 pc)) pos = pcNj (BitVec.ofNat 8 pc) pos := by
  have hall : ∀ i : Fin 104,
      (let bv := BitVec.ofNat 8 i.val; let bf := pcBlockFirst bv;
       ((bf == 85#8) == (bv == 85#8)) &&
       ((bf == 11#8 || bf == 15#8 || bf == 19#8 || bf == 54#8 || bf == 68#8 || bf == 72#8 || bf == 99#8) ==
        (bv == 11#8 || bv == 15#8 || bv == 19#8 || bv == 54#8 || bv == 68#8 || bv == 72#8 || bv == 99#8)) &&
       (((42#8 ≤ bf && bf ≤ 49#8) || bf == 51#8) ==
        ((42#8 ≤ bv && bv ≤ 49#8) || bv == 51#8))) = true := by native_decide
  have h := hall ⟨pc, hpc⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  unfold pcNj
  rw [h.1.1, h.1.2, h.2]

private theorem pcBlock_spec_pos (pc ell pos lastQ : Nat) (hpc : pc < 2) :
    let bv := BitVec.ofNat 8 pc
    let blk := pcBlock pc ell pos lastQ
    blk.layer = 0 ∧ blk.pos = pos ∧ blk.body.length = pcBlockWidth pc ∧
    tpSlot (blk.body.getD (pc - (pcBlockFirst bv).toNat) { op := .copy, dst := .scalar .a, args := [.imm 0] }).op = pcSlot bv ∧
    (pos < 128 →
      match blk.dims with
      | [] => (pcNi bv).toNat = 1 ∧ (pcNj bv (BitVec.ofNat 7 pos)).toNat = 1 ∧ (pcNk bv).toNat = 1
      | [d0] => (pcNi bv).toNat = d0 ∧ (pcNj bv (BitVec.ofNat 7 pos)).toNat = 1 ∧ (pcNk bv).toNat = 1
      | _ => False) := by
  match pc with
  | 0 =>
    simp only [pcBlock, pcBlockIdx, pcBlockWidth, pcBlockFirst, pcNi, pcNj, pcNk, pcSlot,
      isDivPc, isRootPc, tpPosition, tpSlot, List.getD, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, Option.getD]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | 1 =>
    simp only [pcBlock, pcBlockIdx, pcBlockWidth, pcBlockFirst, pcNi, pcNj, pcNk, pcSlot,
      isDivPc, isRootPc, tpPosition, tpSlot, List.getD, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | _ + 2 => omega

private theorem pcBlock_spec_head (pc ell pos lastQ : Nat) (hlo : 90 ≤ pc) (hhi : pc < 104) :
    let bv := BitVec.ofNat 8 pc
    let blk := pcBlock pc ell pos lastQ
    blk.layer = 0 ∧ blk.pos = lastQ ∧ blk.body.length = pcBlockWidth pc ∧
    tpSlot (blk.body.getD (pc - (pcBlockFirst bv).toNat) { op := .copy, dst := .scalar .a, args := [.imm 0] }).op = pcSlot bv ∧
    (pos < 128 →
      match blk.dims with
      | [] => (pcNi bv).toNat = 1 ∧ (pcNj bv (BitVec.ofNat 7 pos)).toNat = 1 ∧ (pcNk bv).toNat = 1
      | [d0] => (pcNi bv).toNat = d0 ∧ (pcNj bv (BitVec.ofNat 7 pos)).toNat = 1 ∧ (pcNk bv).toNat = 1
      | [d0, d1] => (pcNi bv).toNat = d0 ∧ (pcNj bv (BitVec.ofNat 7 pos)).toNat = d1 ∧ (pcNk bv).toNat = 1
      | [d0, d1, d2] => (pcNi bv).toNat = d0 ∧ (pcNj bv (BitVec.ofNat 7 pos)).toNat = d1 ∧ (pcNk bv).toNat = d2
      | _ => False) := by
  obtain ⟨k, rfl⟩ : ∃ k, pc = 90 + k := ⟨pc - 90, by omega⟩
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 =>
    simp only [pcBlock, pcBlockIdx, pcBlockWidth, pcBlockFirst, pcNi, pcNj, pcNk, pcSlot,
      isDivPc, isRootPc, tpHead, tpRms, tpSlot, List.getD, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | _ + 14 => omega

set_option maxHeartbeats 800000 in
private theorem pcBlock_spec_layer (pc ell pos lastQ : Nat) (hlo : 2 ≤ pc) (hhi : pc < 90) :
    let bv := BitVec.ofNat 8 pc
    let blk := pcBlock pc ell pos lastQ
    blk.layer = ell ∧ blk.pos = pos ∧ blk.body.length = pcBlockWidth pc ∧
    tpSlot (blk.body.getD (pc - (pcBlockFirst bv).toNat) { op := .copy, dst := .scalar .a, args := [.imm 0] }).op = pcSlot bv ∧
    (pos < 128 →
      match blk.dims with
      | [] => (pcNi bv).toNat = 1 ∧ (pcNj bv (BitVec.ofNat 7 pos)).toNat = 1 ∧ (pcNk bv).toNat = 1
      | [d0] => (pcNi bv).toNat = d0 ∧ (pcNj bv (BitVec.ofNat 7 pos)).toNat = 1 ∧ (pcNk bv).toNat = 1
      | [d0, d1] => (pcNi bv).toNat = d0 ∧ (pcNj bv (BitVec.ofNat 7 pos)).toNat = d1 ∧ (pcNk bv).toNat = 1
      | [d0, d1, d2] => (pcNi bv).toNat = d0 ∧ (pcNj bv (BitVec.ofNat 7 pos)).toNat = d1 ∧ (pcNk bv).toNat = d2
      | _ => False) := by
  have hnjPos : pos < 128 → ((BitVec.ofNat 7 pos).zeroExtend 10 + 1#10).toNat = pos + 1 := fun hp => by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega : pos < 1024), Nat.mod_eq_of_lt (by omega : pos + 1 < 1024)]
  obtain ⟨k, rfl⟩ : ∃ k, pc = 2 + k := ⟨pc - 2, by omega⟩
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13
  | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27
  | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39
  | 48 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62
  | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76
  | 77 | 78 | 79 | 80 | 81 | 82 | 83 | 84 | 85 | 86 | 87 =>
    simp only [pcBlock, pcBlockIdx, pcBlockWidth, pcBlockFirst, pcNi, pcNj, pcNk, pcSlot,
      isDivPc, isRootPc, tpLayer, tpRms, tpProject, tpRope, tpAttend, tpSlot,
      List.getD, List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 49 =>
    simp only [pcBlock, pcBlockIdx, pcBlockWidth, pcBlockFirst, pcNi, pcNj, pcNk, pcSlot,
      isDivPc, isRootPc, tpLayer, tpRms, tpProject, tpRope, tpAttend, tpSlot,
      List.getD, List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    exact ⟨rfl, rfl, rfl, rfl, fun hp => ⟨rfl, hnjPos hp, rfl⟩⟩
  | _ + 88 => omega

/-- Exact relation between `pc` (0..103) and the corresponding block in `tpPosition`/`tpLayer`/`tpHead`. -/
theorem pcBlock_spec (pc ell pos lastQ : Nat) (hpc : pc < 104) :
    let bv := BitVec.ofNat 8 pc
    let blk := pcBlock pc ell pos lastQ
    let bpos := if pc < 90 then pos else lastQ
    let bell := if pc < 2 || 90 ≤ pc then 0 else ell
    blk.layer = bell ∧
    blk.pos = bpos ∧
    blk.body.length = pcBlockWidth pc ∧
    pc - (pcBlockFirst bv).toNat < pcBlockWidth pc ∧
    (pcBlockLast bv = true ↔ pc - (pcBlockFirst bv).toNat + 1 = pcBlockWidth pc) ∧
    (pcBlockLast bv = false → pcBlockIdx (pc + 1) = pcBlockIdx pc ∧ pcBlockFirst (BitVec.ofNat 8 (pc + 1)) = pcBlockFirst bv) ∧
    (pcBlockLast bv = true → pc < 103 → pcBlockIdx (pc + 1) = pcBlockIdx pc + 1 ∧ (pcBlockFirst (BitVec.ofNat 8 (pc + 1))).toNat = pc + 1) ∧
    tpSlot (blk.body.getD (pc - (pcBlockFirst bv).toNat) { op := .copy, dst := .scalar .a, args := [.imm 0] }).op = pcSlot bv ∧
    (pcNi bv).toNat > 0 ∧ (pcNj bv (BitVec.ofNat 7 pos)).toNat > 0 ∧ (pcNk bv).toNat > 0 ∧
    (pos < 128 →
      let ni := (pcNi bv).toNat
      let nj := (pcNj bv (BitVec.ofNat 7 pos)).toNat
      let nk := (pcNk bv).toNat
      (match blk.dims with
       | [] => ni = 1 ∧ nj = 1 ∧ nk = 1
       | [d0] => ni = d0 ∧ nj = 1 ∧ nk = 1
       | [d0, d1] => ni = d0 ∧ nj = d1 ∧ nk = 1
       | [d0, d1, d2] => ni = d0 ∧ nj = d1 ∧ nk = d2
       | _ => False)) := by
  have hm := pcMeta_all pc hpc
  have hnj := (pcNj_pos (BitVec.ofNat 8 pc) (BitVec.ofNat 7 pos)).1
  by_cases h1 : pc < 2
  · have hb := pcBlock_spec_pos pc ell pos lastQ h1
    have hlt90 : pc < 90 := by omega
    simp only [h1, hlt90, Bool.true_or, ↓reduceIte]
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hm.2.1, hm.2.2.1, fun h => ⟨(hm.2.2.2.1 h).1, (hm.2.2.2.1 h).2.1⟩,
      hm.2.2.2.2.1, hb.2.2.2.1, hm.2.2.2.2.2.1, hnj, hm.2.2.2.2.2.2.2.1, fun hp => by
        have hd := hb.2.2.2.2 hp
        cases hdm : (pcBlock pc ell pos lastQ).dims with
        | nil => rw [hdm] at hd; exact hd
        | cons d0 ds =>
          cases ds with
          | nil => rw [hdm] at hd; exact hd
          | cons _ _ => rw [hdm] at hd; exact False.elim hd⟩
  · by_cases h2 : pc < 90
    · have hb := pcBlock_spec_layer pc ell pos lastQ (by omega) h2
      have hnot90 : ¬ (90 ≤ pc) := by omega
      simp only [h1, h2, hnot90, decide_eq_true_eq, Bool.false_or, ↓reduceIte]
      exact ⟨hb.1, hb.2.1, hb.2.2.1, hm.2.1, hm.2.2.1, fun h => ⟨(hm.2.2.2.1 h).1, (hm.2.2.2.1 h).2.1⟩,
        hm.2.2.2.2.1, hb.2.2.2.1, hm.2.2.2.2.2.1, hnj, hm.2.2.2.2.2.2.2.1, hb.2.2.2.2⟩
    · have hb := pcBlock_spec_head pc ell pos lastQ (by omega) hpc
      have hge90 : 90 ≤ pc := by omega
      simp only [h1, h2, hge90, decide_eq_true_eq, Bool.or_true, ↓reduceIte]
      exact ⟨hb.1, hb.2.1, hb.2.2.1, hm.2.1, hm.2.2.1, fun h => ⟨(hm.2.2.2.1 h).1, (hm.2.2.2.1 h).2.1⟩,
        hm.2.2.2.2.1, hb.2.2.2.1, hm.2.2.2.2.2.1, hnj, hm.2.2.2.2.2.2.2.1, hb.2.2.2.2⟩

/-- Head decomposition of `cursorPlan c` whenever `c.busy = true`. -/
theorem cursorPlan_cons {c : CoreCtrlRegs} {length : Nat}
    (hg : CoreCtrlGood c length) (hbusy : c.busy = true) :
    ∃ rest : List Block,
      cursorPlan c = pcBlock c.pc.toNat c.ell.toNat c.pos.toNat c.lastQ.toNat :: rest ∧
      (rest.isEmpty = true ↔ c.pc.toNat ≥ 102) := by
  rcases hg with ⟨_, hpc, hell, _, _, _, _, hb⟩
  rcases hb hbusy with ⟨_, _, _, hposLe, _, _⟩
  rcases pcMeta_all c.pc.toNat hpc with
    ⟨_, _, _, _, _, _, _, _, _, hbi2, hbiLayer, hbiHead, hbi52, _, _, _, _, _, _, _, _, _, _⟩
  unfold cursorPlan pcBlock
  simp only [hbusy, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hlt2
    have hbi : pcBlockIdx c.pc.toNat < 2 := hbi2 hlt2
    have hlen : pcBlockIdx c.pc.toNat < (tpPosition c.pos.toNat).length := by
      rw [tpPosition_length]; omega
    rw [List.drop_eq_getElem_cons hlen, List.cons_append]
    refine ⟨(tpPosition c.pos.toNat).drop (pcBlockIdx c.pc.toNat + 1) ++ tpPlan (c.pos.toNat + 1) (c.lastQ.toNat - c.pos.toNat), ?_, ?_⟩
    · simp [List.getD, hlen]
    · have hne : ((tpPosition c.pos.toNat).drop (pcBlockIdx c.pc.toNat + 1)).length > 0 := by
        simp [tpPosition_length]; omega
      have hnot : ¬ (c.pc.toNat ≥ 102) := by omega
      simp only [hnot, iff_false]
      intro hnil
      rw [List.isEmpty_iff] at hnil
      have := congrArg List.length hnil
      simp only [List.length_append, List.length_nil] at this
      omega
  · split
    · rename_i hge2 hlt90
      have hbi := hbiLayer (by omega) hlt90
      have hlen : pcBlockIdx c.pc.toNat - 2 < (tpLayer c.ell.toNat c.pos.toNat).length := by
        rw [tpLayer_length]; omega
      rw [List.drop_eq_getElem_cons hlen, List.cons_append, List.cons_append]
      refine ⟨(tpLayer c.ell.toNat c.pos.toNat).drop (pcBlockIdx c.pc.toNat - 2 + 1) ++ tpLayers (4 - c.ell.toNat) c.pos.toNat ++ tpPlan (c.pos.toNat + 1) (c.lastQ.toNat - c.pos.toNat), ?_, ?_⟩
      · simp [List.getD, hlen]
      · have hnot : ¬ (c.pc.toNat ≥ 102) := by omega
        have hplanNe : (tpPlan (c.pos.toNat + 1) (c.lastQ.toNat - c.pos.toNat)).length > 0 := by
          cases hrem : c.lastQ.toNat - c.pos.toNat
          · simp [tpPlan, tpHead_length]
          · simp [tpPlan, tpPosition_length]; omega
        simp only [hnot, iff_false]
        intro hnil
        rw [List.isEmpty_iff] at hnil
        have := congrArg List.length hnil
        simp only [List.length_append, List.length_nil] at this
        omega
    · rename_i hge2 hge90
      have hbi := hbiHead (by omega)
      have hlen : pcBlockIdx c.pc.toNat - 45 < (tpHead c.lastQ.toNat).length := by
        rw [tpHead_length]; omega
      rw [List.drop_eq_getElem_cons hlen]
      refine ⟨(tpHead c.lastQ.toNat).drop (pcBlockIdx c.pc.toNat - 45 + 1), ?_, ?_⟩
      · simp [List.getD, hlen]
      · have hiff : (tpHead c.lastQ.toNat).drop (pcBlockIdx c.pc.toNat - 45 + 1) = [] ↔ pcBlockIdx c.pc.toNat = 52 := by
          rw [List.drop_eq_nil_iff, tpHead_length]; omega
        rw [List.isEmpty_iff, hiff]
        exact hbi52

/-! ## 6. Exact `tpDecode` & `tpCount` Correspondence -/

/-- For every active controller state, `tpDecode` on the head block at `cursorIndex c` recovers
    the exact instruction at `pc - blockFirst` and the exact `LoopEnv` `(ell, pos, ii, jj, kk)`! -/
theorem tpDecode_cursorIndex {c : CoreCtrlRegs} {length : Nat}
    (hg : CoreCtrlGood c length) (hbusy : c.busy = true) :
    let blk := pcBlock c.pc.toNat c.ell.toNat c.pos.toNat c.lastQ.toNat
    let off := c.pc.toNat - (pcBlockFirst c.pc).toNat
    let instr := blk.body.getD off { op := .copy, dst := .scalar .a, args := [.imm 0] }
    tpDecode blk (cursorIndex c) =
      (instr, { ell := c.ell.toNat, pos := c.pos.toNat, i := c.ii.toNat, j := c.jj.toNat, k := c.kk.toNat }) ∧
    tpSlot instr.op = pcSlot c.pc ∧
    tpCount blk = (pcNi c.pc).toNat * (pcNj c.pc c.pos).toNat * (pcNk c.pc).toNat * pcBlockWidth c.pc.toNat := by
  rcases hg with ⟨_, hpc, hell, hii, hjj, hkk, _, hb⟩
  rcases hb hbusy with ⟨_, hlenLe, hlqEq, hposLe, hlt2, hge90⟩
  have hposLt : c.pos.toNat < 128 := by omega
  have hbv : BitVec.ofNat 8 c.pc.toNat = c.pc := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt c.pc.isLt]
  have hbvPos : BitVec.ofNat 7 c.pos.toNat = c.pos := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt c.pos.isLt]
  have hsp := pcBlock_spec c.pc.toNat c.ell.toNat c.pos.toNat c.lastQ.toNat hpc
  rw [hbv, hbvPos] at hsp
  rcases hsp with ⟨hlay, hposEq, hblen, hoffLt, _, _, _, hslot, hniPos, hnjPos, hnkPos, hdims⟩
  have hdims' := hdims hposLt
  dsimp only
  -- Rewrite `blk.layer = c.ell.toNat` and `blk.pos = c.pos.toNat`
  have hbell : (if c.pc.toNat < 2 || 90 ≤ c.pc.toNat then 0 else c.ell.toNat) = c.ell.toNat := by
    by_cases h1 : c.pc.toNat < 2
    · have he := hlt2 h1; simp [h1, he]
    · by_cases h2 : 90 ≤ c.pc.toNat
      · have he := (hge90 h2).1; simp [h1, h2, he]
      · simp [h1, h2]
  have hbpos : (if c.pc.toNat < 90 then c.pos.toNat else c.lastQ.toNat) = c.pos.toNat := by
    by_cases h1 : c.pc.toNat < 90
    · simp [h1]
    · have hp := (hge90 (by omega)).2; simp [h1, hp]
  rw [hbell] at hlay
  rw [hbpos] at hposEq
  have hwPos : 0 < pcBlockWidth c.pc.toNat := by omega
  have hidxEq : cursorIndex c =
      ((c.ii.toNat * (pcNj c.pc c.pos).toNat + c.jj.toNat) * (pcNk c.pc).toNat + c.kk.toNat) *
        pcBlockWidth c.pc.toNat + (c.pc.toNat - (pcBlockFirst c.pc).toNat) := by
    simp [cursorIndex, hbusy]
  let ni := (pcNi c.pc).toNat
  let nj := (pcNj c.pc c.pos).toNat
  let nk := (pcNk c.pc).toNat
  let w := pcBlockWidth c.pc.toNat
  let off := c.pc.toNat - (pcBlockFirst c.pc).toNat
  let iter := (c.ii.toNat * nj + c.jj.toNat) * nk + c.kk.toNat
  have hdivW : (iter * w + off) / w = iter := by
    rw [Nat.mul_comm iter w, Nat.mul_add_div hwPos, Nat.div_eq_of_lt hoffLt, Nat.add_zero]
  have hmodW : (iter * w + off) % w = off := by
    rw [Nat.mul_comm iter w, Nat.mul_add_mod, Nat.mod_eq_of_lt hoffLt]
  refine ⟨?_, hslot, ?_⟩
  · unfold tpDecode
    rw [hidxEq, hblen, Nat.max_eq_right hwPos]
    change (let width := w; let iter_ := (iter * w + off) / width; _) = _
    dsimp only
    rw [hdivW, hmodW, hlay, hposEq]
    cases hd : (pcBlock c.pc.toNat c.ell.toNat c.pos.toNat c.lastQ.toNat).dims with
    | nil =>
      rw [hd] at hdims'
      rcases hdims' with ⟨h1, h2, h3⟩
      have hi0 : c.ii.toNat = 0 := by omega
      have hj0 : c.jj.toNat = 0 := by omega
      have hk0 : c.kk.toNat = 0 := by omega
      simp only [hi0, hj0, hk0]
      rfl
    | cons d0 ds =>
      cases ds with
      | nil =>
        rw [hd] at hdims'
        rcases hdims' with ⟨h1, h2, h3⟩
        have hj0 : c.jj.toNat = 0 := by omega
        have hk0 : c.kk.toNat = 0 := by omega
        have hiter : iter = c.ii.toNat := by dsimp only [iter, nj, nk]; rw [h2, h3, hj0, hk0]; omega
        simp only [hiter, hj0, hk0]
        rfl
      | cons d1 ds2 =>
        cases ds2 with
        | nil =>
          rw [hd] at hdims'
          rcases hdims' with ⟨h1, h2, h3⟩
          have hk0 : c.kk.toNat = 0 := by omega
          have hiter : iter = c.ii.toNat * d1 + c.jj.toNat := by dsimp only [iter, nj, nk]; rw [h2, h3, hk0]; omega
          have hd1Pos : 0 < d1 := by omega
          have hq : (c.ii.toNat * d1 + c.jj.toNat) / d1 = c.ii.toNat := by
            rw [Nat.mul_comm c.ii.toNat d1, Nat.mul_add_div hd1Pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hr : (c.ii.toNat * d1 + c.jj.toNat) % d1 = c.jj.toNat := by
            rw [Nat.mul_comm c.ii.toNat d1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          simp only [Nat.max_eq_right hd1Pos, hiter, hq, hr, hk0]
          rfl
        | cons d2 ds3 =>
          cases ds3 with
          | nil =>
            rw [hd] at hdims'
            rcases hdims' with ⟨h1, h2, h3⟩
            have hd1Pos : 0 < d1 := by omega
            have hd2Pos : 0 < d2 := by omega
            have hd12Pos : 0 < d1 * d2 := Nat.mul_pos hd1Pos hd2Pos
            have hiter : iter = c.ii.toNat * (d1 * d2) + (c.jj.toNat * d2 + c.kk.toNat) := by
              dsimp only [iter, nj, nk]; rw [h2, h3, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
            have hremLt : c.jj.toNat * d2 + c.kk.toNat < d1 * d2 := by
              have h1' : c.jj.toNat + 1 ≤ d1 := by omega
              have h2' : (c.jj.toNat + 1) * d2 ≤ d1 * d2 := Nat.mul_le_mul_right d2 h1'
              rw [Nat.add_mul, Nat.one_mul] at h2'; omega
            have hq0 : iter / (d1 * d2) = c.ii.toNat := by
              rw [hiter, Nat.mul_comm c.ii.toNat (d1 * d2), Nat.mul_add_div hd12Pos, Nat.div_eq_of_lt hremLt, Nat.add_zero]
            have hr0 : iter % (d1 * d2) = c.jj.toNat * d2 + c.kk.toNat := by
              rw [hiter, Nat.mul_comm c.ii.toNat (d1 * d2), Nat.mul_add_mod, Nat.mod_eq_of_lt hremLt]
            have hq1 : (c.jj.toNat * d2 + c.kk.toNat) / d2 = c.jj.toNat := by
              rw [Nat.mul_comm c.jj.toNat d2, Nat.mul_add_div hd2Pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
            have hr1 : (c.jj.toNat * d2 + c.kk.toNat) % d2 = c.kk.toNat := by
              rw [Nat.mul_comm c.jj.toNat d2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            simp only [Nat.max_eq_right hd12Pos, Nat.max_eq_right hd2Pos, hq0, hr0, hq1, hr1]
            rfl
          | cons _ _ =>
            rw [hd] at hdims'; exact False.elim hdims'
  · unfold tpCount
    rw [hblen]
    cases hd : (pcBlock c.pc.toNat c.ell.toNat c.pos.toNat c.lastQ.toNat).dims with
    | nil =>
      rw [hd] at hdims'; rcases hdims' with ⟨h1, h2, h3⟩; simp [tpProduct, h1, h2, h3]
    | cons d0 ds =>
      cases ds with
      | nil =>
        rw [hd] at hdims'; rcases hdims' with ⟨h1, h2, h3⟩; simp [tpProduct, h1, h2, h3]
      | cons d1 ds2 =>
        cases ds2 with
        | nil =>
          rw [hd] at hdims'; rcases hdims' with ⟨h1, h2, h3⟩; simp [tpProduct, h1, h2, h3]
        | cons d2 ds3 =>
          cases ds3 with
          | nil =>
            rw [hd] at hdims'; rcases hdims' with ⟨h1, h2, h3⟩
            simp [tpProduct, h1, h2, h3, Nat.mul_assoc]
          | cons _ _ =>
            rw [hd] at hdims'; exact False.elim hdims'

/-! ## 7. Main Lockstep Step Theorem: `coreCtrlStep` Refines `tpEngine` -/

/-- Exact lockstep refinement of `coreCtrlStep` (active, `permit = true`, `start = false`,
    no fault) against `tpEngine`'s `(plan, index, age, done)` transition! -/
theorem coreCtrlStep_refines_tpEngine
    (c : CoreCtrlRegs) (length : Nat) (cached : BitVec 7)
    (rootBusy rootValid expOk divValid divBusy divFault : Bool)
    (hg : CoreCtrlGood c length) (hbusy : c.busy = true)
    (hnoBad :
      let issue := c.age == 2#7
      let store := pcIsFinalAge c.pc c.age
      let divReady := !divBusy && !divValid
      let rootReady := !rootBusy && !rootValid
      (issue && ((isDivPc c.pc && !divReady) || (isRootPc c.pc && !rootReady) || (isLutPc c.pc && !expOk))) = false ∧
      (store && ((isDivPc c.pc && (!divValid || divFault)) || (isRootPc c.pc && !rootValid))) = false) :
    let c' := coreCtrlStep true false (BitVec.ofNat 8 length) cached rootBusy rootValid expOk divValid divBusy divFault c
    let blk := pcBlock c.pc.toNat c.ell.toNat c.pos.toNat c.lastQ.toNat
    let rest := (cursorPlan c).tail
    let lastp := c.age.toNat == pcSlot c.pc - 1
    let endBlock := cursorIndex c + 1 == tpCount blk
    let done := lastp && endBlock && rest.isEmpty
    -- 1. `CoreCtrlGood` is preserved!
    CoreCtrlGood c' length ∧
    -- 2. Hardware `finalAge` & `done` match `tpEngine`'s `lastp` & `done`!
    pcIsFinalAge c.pc c.age = lastp ∧
    (pcIsFinalAge c.pc c.age && (c.pc == 103#8) && (c.ii == 511#9)) = done ∧
    -- 3. `(cursorPlan c', cursorIndex c', c'.age.toNat)` equals `tpEngine`'s next `(plan', index', age')`!
    cursorPlan c' = (if lastp && endBlock then rest else blk :: rest) ∧
    cursorIndex c' = (if !lastp then cursorIndex c else if endBlock then 0 else cursorIndex c + 1) ∧
    c'.age.toNat = (if !lastp then c.age.toNat + 1 else 0) ∧
    c'.busy = !done := by
  intro c' blk rest lastp endBlock done
  have hcons := cursorPlan_cons hg hbusy
  rcases hcons with ⟨rest0, hplanEq, hrestEmpty⟩
  have hrestEq : rest = rest0 := by dsimp only [rest]; rw [hplanEq]; rfl
  have hdec := tpDecode_cursorIndex hg hbusy
  rcases hdec with ⟨_, _, hcntEq⟩
  rcases hg with ⟨hfault, hpc, hell, hii, hjj, hkk, hage, hb⟩
  rcases hb hbusy with ⟨hlenPos, hlenLe, hlqEq, hposLe, hlt2, hge90⟩
  have hposLt : c.pos.toNat < 128 := by omega
  have hbv : BitVec.ofNat 8 c.pc.toNat = c.pc := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt c.pc.isLt]
  have hbvPos : BitVec.ofNat 7 c.pos.toNat = c.pos := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt c.pos.isLt]
  have hmeta := pcMeta_all c.pc.toNat hpc
  rw [hbv] at hmeta
  have hsp := pcBlock_spec c.pc.toNat c.ell.toNat c.pos.toNat c.lastQ.toNat hpc
  rw [hbv, hbvPos] at hsp
  rcases hsp with ⟨_, _, _, hoffLt, hblIff, hblFalse, hblTrue, _, hniPos, hnjPos, hnkPos, _⟩
  -- Check `finalAge = lastp`
  have hfinalEq : pcIsFinalAge c.pc c.age = lastp := by
    by_cases h1 : (isDivPc c.pc || isRootPc c.pc) = true
    · simp only [pcIsFinalAge, pcIsSlow, lastp, pcSlot, h1, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
      exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
    · have h1' : (isDivPc c.pc || isRootPc c.pc) = false := Bool.eq_false_iff.mpr h1
      simp only [pcIsFinalAge, pcIsSlow, lastp, pcSlot, h1', Bool.false_eq_true, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
      exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  -- Compute `c'` cleanly with `bad = false`, `live = true`, `start = false`, `permit = true`
  have hbad0 :
      ((c.busy && true && !c.fault && (c.age == 2#7) &&
          (isDivPc c.pc && !(true && !divBusy && !divValid) ||
            isRootPc c.pc && !(true && !rootBusy && !rootValid) ||
            isLutPc c.pc && !expOk)) ||
       (c.busy && true && !c.fault && pcIsFinalAge c.pc c.age &&
          (isDivPc c.pc && (!divValid || divFault) || isRootPc c.pc && !rootValid))) = false := by
    simp only [hbusy, hfault, Bool.and_true, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff]
    exact hnoBad
  -- Evaluate `kkMore, jjMore, iiMore` in Nat
  have hkkMore : decide (c.kk.zeroExtend 10 + 1#10 < pcNk c.pc) = decide (c.kk.toNat + 1 < (pcNk c.pc).toNat) := by
    have hlt : c.kk.toNat + 1 < 1024 := by have := c.kk.isLt; omega
    simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := c.kk.isLt; omega : c.kk.toNat < 1024),
      Nat.mod_eq_of_lt hlt]
  have hjjMore : decide (c.jj.zeroExtend 10 + 1#10 < pcNj c.pc c.pos) = decide (c.jj.toNat + 1 < (pcNj c.pc c.pos).toNat) := by
    have hlt : c.jj.toNat + 1 < 1024 := by have := c.jj.isLt; omega
    simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := c.jj.isLt; omega : c.jj.toNat < 1024),
      Nat.mod_eq_of_lt hlt]
  have hiiMore : decide (c.ii.zeroExtend 10 + 1#10 < pcNi c.pc) = decide (c.ii.toNat + 1 < (pcNi c.pc).toNat) := by
    have hlt : c.ii.toNat + 1 < 1024 := by have := c.ii.isLt; omega
    simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := c.ii.isLt; omega : c.ii.toNat < 1024),
      Nat.mod_eq_of_lt hlt]
  -- Exact equivalence of `endBlock` (`cursorIndex c + 1 == tpCount blk`) and `bl && !kkMore && !jjMore && !iiMore`!
  let ni := (pcNi c.pc).toNat
  let nj := (pcNj c.pc c.pos).toNat
  let nk := (pcNk c.pc).toNat
  let w := pcBlockWidth c.pc.toNat
  let off := c.pc.toNat - (pcBlockFirst c.pc).toNat
  have hcurIdx : cursorIndex c = ((c.ii.toNat * nj + c.jj.toNat) * nk + c.kk.toNat) * w + off := by
    simp [cursorIndex, hbusy, nj, nk, w, off]
  have hendEq : endBlock = (pcBlockLast c.pc && !decide (c.kk.toNat + 1 < nk) &&
      !decide (c.jj.toNat + 1 < nj) && !decide (c.ii.toNat + 1 < ni)) := by
    dsimp only [endBlock]
    rw [hcurIdx, hcntEq]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hblIff]
    constructor
    · intro heq
      have h1 : off + 1 ≤ w := by omega
      have h2 : c.kk.toNat + 1 ≤ nk := by omega
      have h3 : c.jj.toNat + 1 ≤ nj := by omega
      have h4 : c.ii.toNat + 1 ≤ ni := by omega
      have ha : c.ii.toNat * nj + c.jj.toNat + 1 ≤ ni * nj := by
        have h := Nat.mul_le_mul_right nj h4
        rw [Nat.add_mul, Nat.one_mul] at h; omega
      have hiterLe : (c.ii.toNat * nj + c.jj.toNat) * nk + c.kk.toNat + 1 ≤ ni * nj * nk := by
        have h := Nat.mul_le_mul_right nk ha
        rw [Nat.add_mul, Nat.one_mul] at h; omega
      have hwPos : 0 < w := by omega
      have hmul : (((c.ii.toNat * nj + c.jj.toNat) * nk + c.kk.toNat) + 1) * w ≤ ni * nj * nk * w :=
        Nat.mul_le_mul_right w hiterLe
      rw [Nat.add_mul, Nat.one_mul] at hmul
      dsimp only [ni, nj, nk, w, off] at heq h1 h2 h3 h4 ha hiterLe hwPos hmul ⊢
      have hoffEq : c.pc.toNat - (pcBlockFirst c.pc).toNat + 1 = pcBlockWidth c.pc.toNat := by omega
      have hiterEq : (c.ii.toNat * (pcNj c.pc c.pos).toNat + c.jj.toNat) * (pcNk c.pc).toNat + c.kk.toNat + 1 =
          (pcNi c.pc).toNat * (pcNj c.pc c.pos).toNat * (pcNk c.pc).toNat := by
        have hmw : (((c.ii.toNat * (pcNj c.pc c.pos).toNat + c.jj.toNat) * (pcNk c.pc).toNat + c.kk.toNat) + 1) * pcBlockWidth c.pc.toNat =
            (pcNi c.pc).toNat * (pcNj c.pc c.pos).toNat * (pcNk c.pc).toNat * pcBlockWidth c.pc.toNat := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        exact Nat.eq_of_mul_eq_mul_right hwPos hmw
      have hkkEq : c.kk.toNat + 1 = (pcNk c.pc).toNat := by
        have hstep := Nat.mul_le_mul_right (pcNk c.pc).toNat ha
        rw [Nat.add_mul, Nat.one_mul] at hstep; omega
      have hjjEq : c.jj.toNat + 1 = (pcNj c.pc c.pos).toNat := by
        have h1' : (c.ii.toNat * (pcNj c.pc c.pos).toNat + c.jj.toNat + 1) * (pcNk c.pc).toNat =
            (pcNi c.pc).toNat * (pcNj c.pc c.pos).toNat * (pcNk c.pc).toNat := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2' : c.ii.toNat * (pcNj c.pc c.pos).toNat + c.jj.toNat + 1 =
            (pcNi c.pc).toNat * (pcNj c.pc c.pos).toNat := Nat.eq_of_mul_eq_mul_right hnkPos h1'
        have hstep := Nat.mul_le_mul_right (pcNj c.pc c.pos).toNat h4
        rw [Nat.add_mul, Nat.one_mul] at hstep; omega
      have hiiEq : c.ii.toNat + 1 = (pcNi c.pc).toNat := by
        have h1' : (c.ii.toNat * (pcNj c.pc c.pos).toNat + c.jj.toNat + 1) * (pcNk c.pc).toNat =
            (pcNi c.pc).toNat * (pcNj c.pc c.pos).toNat * (pcNk c.pc).toNat := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2' : c.ii.toNat * (pcNj c.pc c.pos).toNat + c.jj.toNat + 1 =
            (pcNi c.pc).toNat * (pcNj c.pc c.pos).toNat := Nat.eq_of_mul_eq_mul_right hnkPos h1'
        have h3' : (c.ii.toNat + 1) * (pcNj c.pc c.pos).toNat =
            (pcNi c.pc).toNat * (pcNj c.pc c.pos).toNat := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact Nat.eq_of_mul_eq_mul_right hnjPos h3'
      exact ⟨⟨⟨hoffEq, by omega⟩, by omega⟩, by omega⟩
    · rintro ⟨⟨⟨hoffEq, hkkMax⟩, hjjMax⟩, hiiMax⟩
      have hkkEq : c.kk.toNat + 1 = nk := by omega
      have hjjEq : c.jj.toNat + 1 = nj := by omega
      have hiiEq : c.ii.toNat + 1 = ni := by omega
      have h1 : c.ii.toNat * nj + c.jj.toNat + 1 = ni * nj := by
        have h := Nat.add_mul c.ii.toNat 1 nj; rw [Nat.one_mul, hiiEq] at h; omega
      have h2 : (c.ii.toNat * nj + c.jj.toNat) * nk + c.kk.toNat + 1 = ni * nj * nk := by
        have h := Nat.add_mul (c.ii.toNat * nj + c.jj.toNat) 1 nk; rw [Nat.one_mul, h1] at h; omega
      have h3 := Nat.add_mul ((c.ii.toNat * nj + c.jj.toNat) * nk + c.kk.toNat) 1 w
      rw [Nat.one_mul, h2] at h3
      dsimp only [ni, nj, nk, w, off] at hoffEq h3 ⊢
      omega
  -- Exact equivalence of `done` and `lastp && (c.pc == 103#8) && (c.ii == 511#9)`!
  have hdoneEq : (pcIsFinalAge c.pc c.age && (c.pc == 103#8) && (c.ii == 511#9)) = done := by
    dsimp only [done]
    rw [hfinalEq, hendEq, hrestEq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, hrestEmpty, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨hlp, h103⟩, h511⟩
      refine ⟨⟨hlp, ⟨⟨⟨by rw [h103]; decide, ?_⟩, ?_⟩, ?_⟩⟩, by rw [h103]; decide⟩
      · dsimp only [nk]; rw [h103]; change ¬ (c.kk.toNat + 1 < 1); omega
      · dsimp only [nj]; rw [h103]; change ¬ (c.jj.toNat + 1 < 1); omega
      · dsimp only [ni]; rw [h103, h511]; decide
    · rintro ⟨⟨hlp, ⟨⟨⟨hbl, _⟩, _⟩, hiiMax⟩⟩, hge102⟩
      have h103 : c.pc = 103#8 := by
        have hpc102 : c.pc.toNat = 102 ∨ c.pc.toNat = 103 := by omega
        rcases hpc102 with h102 | h103n
        · have : c.pc = 102#8 := BitVec.eq_of_toNat_eq h102
          rw [this] at hbl; simp [pcBlockLast] at hbl
        · exact BitVec.eq_of_toNat_eq h103n
      refine ⟨⟨hlp, h103⟩, ?_⟩
      apply BitVec.eq_of_toNat_eq
      dsimp only [ni] at hiiMax
      rw [h103] at hii hiiMax
      change c.ii.toNat < 512 at hii
      change ¬ (c.ii.toNat + 1 < 512) at hiiMax
      change c.ii.toNat = 511
      omega
  -- Now simplify `c'` and split into `!lastp` vs `lastp`!
  have hlastpOr : lastp = false ∨ lastp = true := (Bool.eq_false_or_eq_true _).symm
  rcases hlastpOr with hlpF | hlpT
  · -- Case 1: `!lastp` (`age` increments by 1; all other controller registers hold!)
    have hfaF : pcIsFinalAge c.pc c.age = false := by rw [hfinalEq, hlpF]
    have hdoneF : done = false := by dsimp only [done]; rw [hlpF]; rfl
    have hc'Eq : c' = { c with age := c.age + 1#7 } := by
      dsimp only [c', coreCtrlStep]
      rw [hbad0]
      simp only [hbusy, hfault, hfaF, Bool.not_true, Bool.false_and, Bool.and_true, Bool.not_false,
        Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hageLt : c.age.toNat + 1 < pcSlot c.pc := by
      dsimp only [lastp] at hlpF
      have : c.age.toNat ≠ pcSlot c.pc - 1 := by simpa [beq_iff_eq] using hlpF
      omega
    have hageAdd : (c.age + 1#7).toNat = c.age.toNat + 1 := by
      rw [BitVec.toNat_add]
      have hslotLe : pcSlot c.pc ≤ 128 := by unfold pcSlot; split <;> omega
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨?_, hfinalEq, hdoneEq, ?_, ?_, ?_, ?_⟩
    · rw [hc'Eq]
      refine ⟨hfault, hpc, hell, hii, hjj, hkk, by rw [hageAdd]; exact hageLt,
        fun _ => ⟨hlenPos, hlenLe, hlqEq, hposLe, hlt2, hge90⟩⟩
    · rw [hc'Eq, hlpF, hrestEq]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rw [← hplanEq]; rfl
    · rw [hc'Eq, hlpF]; simp [cursorIndex]
    · rw [hc'Eq, hlpF]; simp [hageAdd]
    · rw [hc'Eq, hdoneF]; simp [hbusy]
  · -- Case 2: `lastp = true` (`age` resets to 0; advance pc / kk / jj / ii / ell / pos / done!)
    have hfaT : pcIsFinalAge c.pc c.age = true := by rw [hfinalEq, hlpT]
    have hage0 : c'.age = 0#7 := by
      dsimp only [c', coreCtrlStep]
      rw [hbad0]
      simp only [hbusy, hfault, hfaT, Bool.not_true, Bool.false_and, Bool.and_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte]
    -- Split into `!endBlock` vs `endBlock`!
    cases heb : endBlock
    · -- Subcase 2a: `endBlock = false` (stay in same block `blk :: rest`, `cursorIndex c' = cursorIndex c + 1`!)
      have hdoneF : done = false := by dsimp only [done]; rw [heb]; simp
      have hnotEnd : (pcBlockLast c.pc && !decide (c.kk.toNat + 1 < nk) &&
          !decide (c.jj.toNat + 1 < nj) && !decide (c.ii.toNat + 1 < ni)) = false := by
        rw [← hendEq, heb]
      -- Sub-split on `pcBlockLast c.pc`
      cases hbl : pcBlockLast c.pc
      · -- Within-body step: `pc' = pc + 1`, `kk/jj/ii/ell/pos` unchanged!
        have hblF := hmeta.2.2.2.1 hbl
        have hpcLt103 : c.pc.toNat < 103 := by
          by_cases hlt103 : c.pc.toNat < 103
          · exact hlt103
          · have h103 : c.pc = 103#8 := BitVec.eq_of_toNat_eq (by simp; omega)
            rw [h103] at hbl; simp [pcBlockLast] at hbl
        have hpcAdd : (c.pc + 1#8).toNat = c.pc.toNat + 1 := by
          rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : c.pc.toNat + 1 < 256)]
        have hc'Eq : c' = { c with pc := c.pc + 1#8, age := 0#7 } := by
          dsimp only [c', coreCtrlStep]
          rw [hbad0]
          simp only [hbusy, hfault, hfaT, hbl, Bool.not_true, Bool.false_and, Bool.and_true,
            Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        have hpc'Lt : (c.pc + 1#8).toNat < 104 := by omega
        -- Same block (`pcBlockIdx (pc+1) = pcBlockIdx pc`) → same `(ni, nj, nk, w)` and same region (`<2`, `<90`, `≥90`)!
        have hsp' := pcBlock_spec (c.pc.toNat + 1) c.ell.toNat c.pos.toNat c.lastQ.toNat (by omega)
        have hbv' : BitVec.ofNat 8 (c.pc.toNat + 1) = c.pc + 1#8 := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hpcAdd, Nat.mod_eq_of_lt (by omega)]
        rw [hbv', hbvPos] at hsp'
        have hreg2 : (c.pc.toNat + 1 < 2) ↔ (c.pc.toNat < 2) := hblF.2.2.1
        have hreg90 : (c.pc.toNat + 1 < 90) ↔ (c.pc.toNat < 90) := hblF.2.2.2
        -- Same `pcBlockIdx` implies same `pcBlock` → same `dims` → same `ni, nj, nk, w`!
        have hblkSame : pcBlock (c.pc.toNat + 1) c.ell.toNat c.pos.toNat c.lastQ.toNat = blk := by
          dsimp only [blk, pcBlock]
          rw [hblF.1]
          by_cases h1 : c.pc.toNat < 2
          · simp [h1, hreg2.mpr h1]
          · by_cases h2 : c.pc.toNat < 90
            · simp [h1, h2, mt hreg2.mp h1, hreg90.mpr h2]
            · simp [h1, h2, mt hreg2.mp h1, mt hreg90.mp h2]
        have hdimsSame : (pcNi (c.pc + 1#8)).toNat = ni ∧ (pcNj (c.pc + 1#8) c.pos).toNat = nj ∧
            (pcNk (c.pc + 1#8)).toNat = nk ∧ pcBlockWidth (c.pc.toNat + 1) = w := by
          have h1 := (pcBlock_spec c.pc.toNat c.ell.toNat c.pos.toNat c.lastQ.toNat hpc)
          rw [hbv, hbvPos] at h1
          have hd1 := h1.2.2.2.2.2.2.2.2.2.2.2 hposLt
          have hd2 := hsp'.2.2.2.2.2.2.2.2.2.2.2 hposLt
          rw [hblkSame] at hd2
          have hwEq : pcBlockWidth (c.pc.toNat + 1) = w := by
            have := hsp'.2.2.1; rw [hblkSame] at this; exact this.symm.trans h1.2.2.1
          cases hd : blk.dims with
          | nil => rw [hd] at hd1 hd2; omega
          | cons d0 ds =>
            cases ds with
            | nil => rw [hd] at hd1 hd2; omega
            | cons d1 ds2 =>
              cases ds2 with
              | nil => rw [hd] at hd1 hd2; omega
              | cons d2 ds3 =>
                cases ds3 with
                | nil => rw [hd] at hd1 hd2; omega
                | cons _ _ => rw [hd] at hd1; exact False.elim hd1
        have hslotPos : 0 < pcSlot (c.pc + 1#8) := by unfold pcSlot; split <;> omega
        refine ⟨?_, hfinalEq, hdoneEq, ?_, ?_, ?_, ?_⟩
        · rw [hc'Eq]
          refine ⟨hfault, hpc'Lt, hell,
            by rw [hdimsSame.1]; exact hii,
            by rw [hdimsSame.2.1]; exact hjj,
            by rw [hdimsSame.2.2.1]; exact hkk,
            by simp [hslotPos], fun _ => ?_⟩
          refine ⟨hlenPos, hlenLe, hlqEq, hposLe,
            fun h => hlt2 (hreg2.mp (by rw [hpcAdd] at h; exact h)),
            fun h => hge90 (by rw [hpcAdd] at h; have := mt hreg90.mpr (by omega); omega)⟩
        · rw [hc'Eq, hlpT, hrestEq]; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rw [← hplanEq]
          unfold cursorPlan
          simp only [hbusy, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpcAdd, hblF.1]
          by_cases h1 : c.pc.toNat < 2
          · simp [h1, hreg2.mpr h1]
          · by_cases h2 : c.pc.toNat < 90
            · simp [h1, h2, mt hreg2.mp h1, hreg90.mpr h2]
            · simp [h1, h2, mt hreg2.mp h1, mt hreg90.mp h2]
        · rw [hc'Eq, hlpT]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simp only [cursorIndex, hbusy, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hpcAdd, hdimsSame.2.2.2, hdimsSame.2.1, hdimsSame.2.2.1, ← hbv', hblF.2.1]
          have hbfLe : (pcBlockFirst c.pc).toNat ≤ c.pc.toNat := hmeta.1
          dsimp only [nj, nk, w]
          omega
        · rw [hage0, hlpT]; rfl
        · rw [hc'Eq, hdoneF]; simp [hbusy]
      · -- `pcBlockLast c.pc = true`, `endBlock = false`: wrap `pc` to `pcBlockFirst c.pc` and increment `(ii, jj, kk)`!
        have hoffMax : off + 1 = w := hblIff.mp hbl
        have hmore : decide (c.kk.toNat + 1 < nk) = true ∨ decide (c.jj.toNat + 1 < nj) = true ∨ decide (c.ii.toNat + 1 < ni) = true := by
          simp only [hbl, Bool.true_and, Bool.and_eq_false_iff, Bool.not_eq_false'] at hnotEnd
          rcases hnotEnd with (h1 | h2) | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        -- `bf := pcBlockFirst c.pc` is in the SAME block as `c.pc`!
        have hnjBf : (pcNj (pcBlockFirst c.pc) c.pos).toNat = nj := by
          have h := pcNj_blockFirst c.pc.toNat hpc c.pos
          rw [hbv] at h; rw [h]
        have hbfProps :
            (pcBlockFirst c.pc).toNat < 104 ∧
            pcBlockIdx (pcBlockFirst c.pc).toNat = pcBlockIdx c.pc.toNat ∧
            pcBlockFirst (pcBlockFirst c.pc) = pcBlockFirst c.pc ∧
            ((pcBlockFirst c.pc).toNat < 2 ↔ c.pc.toNat < 2) ∧
            ((pcBlockFirst c.pc).toNat < 90 ↔ c.pc.toNat < 90) ∧
            pcBlockWidth (pcBlockFirst c.pc).toNat = w ∧
            (pcNi (pcBlockFirst c.pc)).toNat = ni ∧
            (pcNj (pcBlockFirst c.pc) c.pos).toNat = nj ∧
            (pcNk (pcBlockFirst c.pc)).toNat = nk :=
          ⟨hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           congrArg BitVec.toNat hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hnjBf,
           congrArg BitVec.toNat hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        have hmoreOr : (decide (c.kk.toNat + 1 < nk) || decide (c.jj.toNat + 1 < nj) || decide (c.ii.toNat + 1 < ni)) = true := by
          rcases hmore with h | h | h <;> simp [h]
        have hnotEnd2 : (!decide (c.kk.toNat + 1 < nk) && !decide (c.jj.toNat + 1 < nj) && !decide (c.ii.toNat + 1 < ni)) = false := by
          simpa [hbl] using hnotEnd
        dsimp only [ni, nj, nk] at hmoreOr hnotEnd2
        have hc'Fields :
            c'.busy = true ∧ c'.fault = false ∧ c'.pc = pcBlockFirst c.pc ∧ c'.age = 0#7 ∧
            c'.pos = c.pos ∧ c'.lastQ = c.lastQ ∧ c'.ell = c.ell ∧
            c'.kk = (if decide (c.kk.toNat + 1 < nk) then c.kk + 1#3 else 0#3) ∧
            c'.jj = (if !decide (c.kk.toNat + 1 < nk) then (if decide (c.jj.toNat + 1 < nj) then c.jj + 1#8 else 0#8) else c.jj) ∧
            c'.ii = (if !decide (c.kk.toNat + 1 < nk) && !decide (c.jj.toNat + 1 < nj) then (if decide (c.ii.toNat + 1 < ni) then c.ii + 1#9 else 0#9) else c.ii) := by
          dsimp only [c', coreCtrlStep]
          rw [hbad0]
          simp only [hbusy, hfault, hfaT, hbl, hkkMore, hjjMore, hiiMore, hmoreOr,
            Bool.not_true, Bool.and_true, Bool.not_false, Bool.true_and,
            Bool.false_eq_true, ↓reduceIte]
          have hne3 : (!decide (c.kk.toNat + 1 < (pcNk c.pc).toNat) && !decide (c.jj.toNat + 1 < (pcNj c.pc c.pos).toNat) && !decide (c.ii.toNat + 1 < (pcNi c.pc).toNat) && (c.pc == 103#8)) = false := by
            rw [hnotEnd2]; rfl
          have hne4 : (!decide (c.kk.toNat + 1 < (pcNk c.pc).toNat) && !decide (c.jj.toNat + 1 < (pcNj c.pc c.pos).toNat) && !decide (c.ii.toNat + 1 < (pcNi c.pc).toNat) && (c.pc == 89#8)) = false := by
            rw [hnotEnd2]; rfl
          simp only [hne3, hne4, Bool.false_and, Bool.false_eq_true, ↓reduceIte, true_and]
          exact ⟨rfl, rfl, rfl⟩
        rcases hc'Fields with ⟨hcb', hcf', hpc', hage', hpos', hlq', hell', hkk', hjj', hii'⟩
        -- Prove exact `(ii', jj', kk')` bounds and lexicographic `iter' = iter + 1`!
        have hlex : c'.ii.toNat < ni ∧ c'.jj.toNat < nj ∧ c'.kk.toNat < nk ∧
            (c'.ii.toNat * nj + c'.jj.toNat) * nk + c'.kk.toNat =
            (c.ii.toNat * nj + c.jj.toNat) * nk + c.kk.toNat + 1 := by
          have hnkLe8 : nk ≤ 8 := hmeta.2.2.2.2.2.2.2.2.1
          have hnjLe172 : nj ≤ 172 := (pcNj_pos c.pc c.pos).2
          have hniLe512 : ni ≤ 512 := hmeta.2.2.2.2.2.2.1
          by_cases hkm : c.kk.toNat + 1 < nk
          · have hkkAdd : (c.kk + 1#3).toNat = c.kk.toNat + 1 := by
              rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : c.kk.toNat + 1 < 8)]
            rw [hkk', hjj', hii']
            simp only [decide_eq_true hkm, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hkkAdd]
            exact ⟨hii, hjj, hkm, by omega⟩
          · by_cases hjm : c.jj.toNat + 1 < nj
            · have hjjAdd : (c.jj + 1#8).toNat = c.jj.toNat + 1 := by
                rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : c.jj.toNat + 1 < 256)]
              rw [hkk', hjj', hii']
              simp only [decide_eq_false hkm, decide_eq_true hjm, Bool.not_false, Bool.not_true,
                Bool.and_false, Bool.false_eq_true, ↓reduceIte, hjjAdd, BitVec.toNat_ofNat, Nat.zero_mod]
              have hkkMax : c.kk.toNat + 1 = nk := by omega
              refine ⟨hii, hjm, hnkPos, ?_⟩
              have h1 : (c.ii.toNat * nj + (c.jj.toNat + 1)) * nk =
                  (c.ii.toNat * nj + c.jj.toNat) * nk + nk := by
                rw [← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
              omega
            · have him : c.ii.toNat + 1 < ni := by
                rcases hmore with h | h | h
                · exact absurd (of_decide_eq_true h) hkm
                · exact absurd (of_decide_eq_true h) hjm
                · exact of_decide_eq_true h
              have hiiAdd : (c.ii + 1#9).toNat = c.ii.toNat + 1 := by
                rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : c.ii.toNat + 1 < 512)]
              rw [hkk', hjj', hii']
              simp only [decide_eq_false hkm, decide_eq_false hjm, decide_eq_true him, Bool.not_false,
                Bool.and_true, Bool.false_eq_true, ↓reduceIte, hiiAdd, BitVec.toNat_ofNat, Nat.zero_mod]
              have hkkMax : c.kk.toNat + 1 = nk := by omega
              have hjjMax : c.jj.toNat + 1 = nj := by omega
              refine ⟨him, hnjPos, hnkPos, ?_⟩
              have h1 : ((c.ii.toNat + 1) * nj) * nk = (c.ii.toNat * nj + nj) * nk := by
                rw [Nat.add_mul, Nat.one_mul]
              have h2 : (c.ii.toNat * nj + c.jj.toNat + 1) * nk = (c.ii.toNat * nj + c.jj.toNat) * nk + nk := by
                rw [Nat.add_mul, Nat.one_mul]
              have h3 : c.ii.toNat * nj + c.jj.toNat + 1 = c.ii.toNat * nj + nj := by omega
              rw [h3] at h2
              rw [Nat.add_zero, Nat.add_zero, h1]; omega
        have hslotPos : 0 < pcSlot c'.pc := by unfold pcSlot; split <;> omega
        refine ⟨?_, hfinalEq, hdoneEq, ?_, ?_, ?_, ?_⟩
        · refine ⟨hcf', by rw [hpc']; exact hbfProps.1, by rw [hell']; exact hell,
            by rw [hpc', hbfProps.2.2.2.2.2.2.1]; exact hlex.1,
            by rw [hpc', hpos', hbfProps.2.2.2.2.2.2.2.1]; exact hlex.2.1,
            by rw [hpc', hbfProps.2.2.2.2.2.2.2.2]; exact hlex.2.2.1,
            by rw [hage']; simp [hslotPos], fun _ => ?_⟩
          refine ⟨hlenPos, hlenLe, by rw [hlq']; exact hlqEq, by rw [hpos', hlq']; exact hposLe,
            fun h => by rw [hell']; exact hlt2 (hbfProps.2.2.2.1.mp (by rw [← hpc']; exact h)),
            fun h => by
              rw [hpc'] at h
              have hnot90 : ¬ (pcBlockFirst c.pc).toNat < 90 := by omega
              have h90 : 90 ≤ c.pc.toNat := by
                have := mt hbfProps.2.2.2.2.1.mpr hnot90; omega
              rw [hell', hpos', hlq']; exact hge90 h90⟩
        · rw [hlpT, hrestEq]; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rw [← hplanEq]
          unfold cursorPlan
          simp only [hcb', hbusy, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpc', hpos', hlq', hell', hbfProps.2.1]
          by_cases h1 : c.pc.toNat < 2
          · simp [h1, hbfProps.2.2.2.1.mpr h1]
          · by_cases h2 : c.pc.toNat < 90
            · simp [h1, h2, mt hbfProps.2.2.2.1.mp h1, hbfProps.2.2.2.2.1.mpr h2]
            · simp [h1, h2, mt hbfProps.2.2.2.1.mp h1, mt hbfProps.2.2.2.2.1.mp h2]
        · rw [hlpT]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hcurIdx]
          simp only [cursorIndex, hcb', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpc', hpos',
            hbfProps.2.2.2.2.2.1, hbfProps.2.2.2.2.2.2.2.1, hbfProps.2.2.2.2.2.2.2.2,
            hbfProps.2.2.1, Nat.sub_self, Nat.add_zero]
          have hstep := hlex.2.2.2
          rw [hstep, Nat.add_mul, Nat.one_mul]
          dsimp only [off, w] at hoffMax ⊢
          omega
        · rw [hage0, hlpT]; rfl
        · rw [hcb', hdoneF]; rfl
    · -- Subcase 2b: `endBlock = true` (advance to `rest`, `cursorIndex c' = 0`!)
      have hendT : (pcBlockLast c.pc && !decide (c.kk.toNat + 1 < nk) &&
          !decide (c.jj.toNat + 1 < nj) && !decide (c.ii.toNat + 1 < ni)) = true := by
        rw [← hendEq, heb]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hendT
      rcases hendT with ⟨⟨⟨hbl, hkkMax⟩, hjjMax⟩, hiiMax⟩
      dsimp only [ni, nj, nk] at hkkMax hjjMax hiiMax
      -- Extract all fields of `c'` at `endBlock = true`!
      have hc'Fields :
          c'.busy = !(c.pc == 103#8) ∧ c'.fault = false ∧ c'.age = 0#7 ∧
          c'.ii = 0#9 ∧ c'.jj = 0#8 ∧ c'.kk = 0#3 ∧ c'.lastQ = c.lastQ ∧
          c'.pc = (if c.pc == 103#8 then c.pc else if c.pc != 89#8 then c.pc + 1#8 else if decide (c.ell < 4#3) then 2#8 else if decide (c.pos < c.lastQ) then 0#8 else 90#8) ∧
          c'.pos = (if (c.pc == 89#8) && !decide (c.ell < 4#3) && decide (c.pos < c.lastQ) then c.pos + 1#7 else c.pos) ∧
          c'.ell = (if c.pc == 89#8 then (if decide (c.ell < 4#3) then c.ell + 1#3 else 0#3) else c.ell) := by
        dsimp only [c', coreCtrlStep]
        rw [hbad0]
        simp only [hbusy, hfault, hfaT, hbl, hkkMore, hjjMore, hiiMore,
          decide_eq_false hkkMax, decide_eq_false hjjMax, decide_eq_false hiiMax,
          Bool.not_true, Bool.and_true, Bool.not_false, Bool.true_and,
          Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        cases h103 : (c.pc == 103#8) <;> simp
      rcases hc'Fields with ⟨hcb', hcf', hage', hii', hjj', hkk', hlq', hpc', hpos', hell'⟩
      -- Check `done = (c.pc == 103#8)`
      have hdone103 : done = (c.pc == 103#8) := by
        dsimp only [done]; rw [hlpT, heb, hrestEq]; simp only [Bool.true_and]
        apply Bool.eq_iff_iff.mpr
        rw [hrestEmpty, beq_iff_eq]
        constructor
        · intro h102
          have : c.pc.toNat = 102 ∨ c.pc.toNat = 103 := by omega
          rcases this with h | h
          · have : c.pc = 102#8 := BitVec.eq_of_toNat_eq h
            rw [this] at hbl; simp [pcBlockLast] at hbl
          · exact BitVec.eq_of_toNat_eq h
        · intro h103; rw [h103]; decide
      -- Helper to prove `cursorIndex c' = 0` whenever `c'.ii = 0, c'.jj = 0, c'.kk = 0` and `pcBlockFirst c'.pc = c'.pc`!
      have mkIdx0 : (c'.busy = true → (pcBlockFirst c'.pc).toNat = c'.pc.toNat) → cursorIndex c' = 0 := by
        intro hbf0
        unfold cursorIndex
        cases hb' : c'.busy
        · rfl
        · simp [hii', hjj', hkk', hbf0 hb']
      -- Now split into the 4 clean end-of-block transitions!
      by_cases h103 : c.pc = 103#8
      · -- (i) `pc = 103`: finish! `c'.busy = false`, `rest = []`!
        have hdoneT : done = true := by rw [hdone103, h103]; rfl
        have hrestNil : rest = [] := by
          rw [← List.isEmpty_iff, hrestEq, hrestEmpty, h103]; decide
        have hcb'F : c'.busy = false := by rw [hcb', h103]; rfl
        have hpc'Eq : c'.pc = 103#8 := by rw [hpc', h103]; rfl
        have hslotPos : 0 < pcSlot c'.pc := by unfold pcSlot; split <;> omega
        refine ⟨?_, hfinalEq, hdoneEq, ?_, ?_, ?_, ?_⟩
        · refine ⟨hcf', by rw [hpc'Eq]; decide, by rw [hell', h103]; exact hell,
            by rw [hii', hpc'Eq]; decide, by rw [hjj', hpc'Eq]; simp [pcNj], by rw [hkk', hpc'Eq]; decide,
            by rw [hage']; simp [hslotPos], fun h => by rw [hcb'F] at h; cases h⟩
        · rw [hlpT, hrestNil]; simp [cursorPlan, hcb'F]
        · rw [hlpT]; simp [cursorIndex, hcb'F]
        · rw [hage', hlpT]; rfl
        · rw [hcb'F, hdoneT]; rfl
      · -- `c.pc ≠ 103#8`: `c'.busy = true`, `done = false`!
        have h103b : (c.pc == 103#8) = false := beq_false_of_ne h103
        have hcb'T : c'.busy = true := by rw [hcb', h103b]; rfl
        have hdoneF : done = false := by rw [hdone103, h103b]
        have hpcLt103 : c.pc.toNat < 103 := by
          have : c.pc.toNat ≠ 103 := fun h => h103 (BitVec.eq_of_toNat_eq h)
          omega
        by_cases h89 : c.pc = 89#8
        · -- (ii) `pc = 89`: end of `tpLayer ell pos`! (`bi = 44`, so `(tpLayer ell pos).drop 43 = []`!)
          have h89b : (c.pc == 89#8) = true := by rw [h89]; rfl
          have h89n : (89#8).toNat = 89 := rfl
          have hbi89 : pcBlockIdx 89 = 44 := rfl
          have hrest89 : rest = tpLayers (4 - c.ell.toNat) c.pos.toNat ++
              tpPlan (c.pos.toNat + 1) (c.lastQ.toNat - c.pos.toNat) := by
            rw [hrestEq]
            have h1 : cursorPlan c = pcBlock 89 c.ell.toNat c.pos.toNat c.lastQ.toNat ::
                ((tpLayer c.ell.toNat c.pos.toNat).drop 43 ++ tpLayers (4 - c.ell.toNat) c.pos.toNat ++
                  tpPlan (c.pos.toNat + 1) (c.lastQ.toNat - c.pos.toNat)) := by
              unfold cursorPlan pcBlock
              simp only [hbusy, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h89, h89n, hbi89,
                show ¬ (89 < 2) by omega, show (89 < 90) by omega]
              have h42 : 42 < (tpLayer c.ell.toNat c.pos.toNat).length := by rw [tpLayer_length]; omega
              rw [List.drop_eq_getElem_cons h42, List.cons_append, List.cons_append]
              simp [List.getD, h42]
            rw [h89, h89n] at hplanEq
            have htl := congrArg List.tail (hplanEq.symm.trans h1)
            have hdrop43 : (tpLayer c.ell.toNat c.pos.toNat).drop 43 = [] := by
              rw [List.drop_eq_nil_iff, tpLayer_length]; omega
            simpa [hdrop43, List.append_assoc] using htl
          by_cases hell4 : c.ell < 4#3
          · -- (ii-a) `ell < 4`: `ell' = ell + 1`, `pc' = 2`, `pos' = pos`!
            have hellLt4 : c.ell.toNat < 4 := BitVec.lt_def.mp hell4
            have hellAdd : (c.ell + 1#3).toNat = c.ell.toNat + 1 := by
              rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : c.ell.toNat + 1 < 8)]
            have hpc'2 : c'.pc = 2#8 := by rw [hpc', h103b, h89]; simp [hell4]
            have hpos'Eq : c'.pos = c.pos := by rw [hpos', h89b]; simp [hell4]
            have hell'Eq : c'.ell = c.ell + 1#3 := by rw [hell', h89b]; simp [hell4]
            have h2n : (2#8).toNat = 2 := rfl
            have hbi2 : pcBlockIdx 2 = 2 := rfl
            refine ⟨?_, hfinalEq, hdoneEq, ?_, ?_, ?_, ?_⟩
            · refine ⟨hcf', by rw [hpc'2]; decide, by rw [hell'Eq, hellAdd]; omega,
                by rw [hii', hpc'2]; decide, by rw [hjj', hpc'2]; simp [pcNj], by rw [hkk', hpc'2]; decide,
                by rw [hage', hpc'2]; decide, fun _ => ⟨hlenPos, hlenLe, by rw [hlq']; exact hlqEq,
                  by rw [hpos'Eq, hlq']; exact hposLe, fun h => by rw [hpc'2] at h; simp at h,
                  fun h => by rw [hpc'2] at h; simp at h⟩⟩
            · rw [hlpT, hrest89, tpLayers_succ c.ell.toNat c.pos.toNat hellLt4]
              simp only [Bool.and_true, ↓reduceIte, cursorPlan, hcb'T, Bool.not_true, Bool.false_eq_true,
                hpc'2, h2n, hbi2, hpos'Eq, hlq', hell'Eq, hellAdd,
                show ¬ (2 < 2) by omega, show (2 < 90) by omega, Nat.sub_self, List.drop_zero, List.append_assoc]
            · rw [hlpT]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact mkIdx0 (fun _ => by rw [hpc'2]; rfl)
            · rw [hage', hlpT]; rfl
            · rw [hcb'T, hdoneF]; rfl
          · -- `ell = 4`: `tpLayers 0 pos = []`!
            have hellEq4 : c.ell.toNat = 4 := by
              have : ¬ (c.ell.toNat < 4) := fun h => hell4 (BitVec.lt_def.mpr h)
              omega
            by_cases hposL : c.pos < c.lastQ
            · -- (ii-b) `pos < lastQ`: `pos' = pos + 1`, `ell' = 0`, `pc' = 0`!
              have hposLtQ : c.pos.toNat < c.lastQ.toNat := BitVec.lt_def.mp hposL
              have hposAdd : (c.pos + 1#7).toNat = c.pos.toNat + 1 := by
                rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : c.pos.toNat + 1 < 128)]
              have hpc'0 : c'.pc = 0#8 := by rw [hpc', h103b, h89]; simp [hell4, hposL]
              have hpos'Eq : c'.pos = c.pos + 1#7 := by rw [hpos', h89b]; simp [hell4, hposL]
              have hell'Eq : c'.ell = 0#3 := by rw [hell', h89b]; simp [hell4]
              have h0n : (0#8).toNat = 0 := rfl
              have hbi0 : pcBlockIdx 0 = 0 := rfl
              refine ⟨?_, hfinalEq, hdoneEq, ?_, ?_, ?_, ?_⟩
              · refine ⟨hcf', by rw [hpc'0]; decide, by rw [hell'Eq]; decide,
                  by rw [hii', hpc'0]; decide, by rw [hjj', hpc'0]; simp [pcNj], by rw [hkk', hpc'0]; decide,
                  by rw [hage', hpc'0]; decide, fun _ => ⟨hlenPos, hlenLe, by rw [hlq']; exact hlqEq,
                    by rw [hpos'Eq, hlq', hposAdd]; omega, fun _ => hell'Eq,
                    fun h => by rw [hpc'0] at h; simp at h⟩⟩
              · rw [hlpT, hrest89, hellEq4, tpPlan_step c.pos.toNat c.lastQ.toNat hposLtQ]
                simp only [Bool.and_true, ↓reduceIte, Nat.sub_self, tpLayers, List.nil_append,
                  cursorPlan, hcb'T, Bool.not_true, Bool.false_eq_true, hpc'0, h0n, hbi0, hpos'Eq, hlq',
                  hposAdd, show (0 < 2) by omega, List.drop_zero]
              · rw [hlpT]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                exact mkIdx0 (fun _ => by rw [hpc'0]; rfl)
              · rw [hage', hlpT]; rfl
              · rw [hcb'T, hdoneF]; rfl
            · -- (ii-c) `pos = lastQ`: enter `tpHead lastQ` (`pc' = 90`, `ell' = 0`, `pos' = pos = lastQ`)!
              have hposEqQ : c.pos.toNat = c.lastQ.toNat := by
                have : ¬ (c.pos.toNat < c.lastQ.toNat) := fun h => hposL (BitVec.lt_def.mpr h)
                omega
              have hpc'90 : c'.pc = 90#8 := by rw [hpc', h103b, h89]; simp [hell4, hposL]
              have hpos'Eq : c'.pos = c.pos := by rw [hpos', h89b]; simp [hell4, hposL]
              have hell'Eq : c'.ell = 0#3 := by rw [hell', h89b]; simp [hell4]
              have h90n : (90#8).toNat = 90 := rfl
              have hbi90 : pcBlockIdx 90 = 45 := rfl
              refine ⟨?_, hfinalEq, hdoneEq, ?_, ?_, ?_, ?_⟩
              · refine ⟨hcf', by rw [hpc'90]; decide, by rw [hell'Eq]; decide,
                  by rw [hii', hpc'90]; decide, by rw [hjj', hpc'90]; simp [pcNj], by rw [hkk', hpc'90]; decide,
                  by rw [hage', hpc'90]; decide, fun _ => ⟨hlenPos, hlenLe, by rw [hlq']; exact hlqEq,
                    by rw [hpos'Eq, hlq']; exact hposLe, fun h => by rw [hpc'90] at h; simp at h,
                    fun _ => ⟨hell'Eq, by rw [hpos'Eq, hlq']; exact BitVec.eq_of_toNat_eq hposEqQ⟩⟩⟩
              · rw [hlpT, hrest89, hellEq4, hposEqQ]
                simp only [Bool.and_true, ↓reduceIte, Nat.sub_self, tpLayers, List.nil_append, tpPlan_end,
                  cursorPlan, hcb'T, Bool.not_true, Bool.false_eq_true, hpc'90, h90n, hbi90, hlq',
                  show ¬ (90 < 2) by omega, show ¬ (90 < 90) by omega, List.drop_zero]
              · rw [hlpT]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                exact mkIdx0 (fun _ => by rw [hpc'90]; rfl)
              · rw [hage', hlpT]; rfl
              · rw [hcb'T, hdoneF]; rfl
        · -- (iii) `pc ≠ 89, pc ≠ 103`: `pc' = pc + 1`, `pos'/ell'` unchanged, next block in same list (or `pc = 1 → pc = 2`)!
          have h89b : (c.pc == 89#8) = false := beq_false_of_ne h89
          have hpc'Eq : c'.pc = c.pc + 1#8 := by rw [hpc', h103b]; simp [bne, h89b]
          have hpos'Eq : c'.pos = c.pos := by rw [hpos', h89b]; simp
          have hell'Eq : c'.ell = c.ell := by rw [hell', h89b]; simp
          have hpcAdd : (c.pc + 1#8).toNat = c.pc.toNat + 1 := by
            rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : c.pc.toNat + 1 < 256)]
          have hblT := hblTrue hbl hpcLt103
          have hbv' : BitVec.ofNat 8 (c.pc.toNat + 1) = c.pc + 1#8 := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hpcAdd, Nat.mod_eq_of_lt (by omega)]
          have hsp' := pcBlock_spec (c.pc.toNat + 1) c.ell.toNat c.pos.toNat c.lastQ.toNat (by omega)
          rw [hbv', hbvPos] at hsp'
          have hslotPos : 0 < pcSlot c'.pc := by unfold pcSlot; split <;> omega
          have hpcNe89 : c.pc.toNat ≠ 89 := fun h => h89 (BitVec.eq_of_toNat_eq h)
          refine ⟨?_, hfinalEq, hdoneEq, ?_, ?_, ?_, ?_⟩
          · refine ⟨hcf', by rw [hpc'Eq, hpcAdd]; omega, by rw [hell'Eq]; exact hell,
              by rw [hii', hpc'Eq]; exact hsp'.2.2.2.2.2.2.2.2.1,
              by rw [hjj', hpc'Eq, hpos'Eq]; exact hsp'.2.2.2.2.2.2.2.2.2.1,
              by rw [hkk', hpc'Eq]; exact hsp'.2.2.2.2.2.2.2.2.2.2.1,
              by rw [hage']; simp [hslotPos], fun _ => ?_⟩
            refine ⟨hlenPos, hlenLe, by rw [hlq']; exact hlqEq, by rw [hpos'Eq, hlq']; exact hposLe,
              fun h => by rw [hell'Eq]; exact hlt2 (by rw [hpc'Eq, hpcAdd] at h; omega),
              fun h => by rw [hell'Eq, hpos'Eq, hlq']; exact hge90 (by rw [hpc'Eq, hpcAdd] at h; omega)⟩
          · rw [hlpT]; simp only [Bool.and_true, ↓reduceIte]
            dsimp only [rest]
            unfold cursorPlan
            simp only [hcb'T, hbusy, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpc'Eq, hpos'Eq, hlq', hell'Eq, hpcAdd, hblT.1]
            by_cases h0 : c.pc.toNat = 0
            · simp [h0, pcBlockIdx, tpPosition]
            · by_cases h1 : c.pc.toNat = 1
              · -- `pc = 1 → pc' = 2`: `((tpPosition pos).drop 1).tail = (tpPosition pos).drop 2 = tpLayer 0 pos ++ tpLayers 4 pos`!
                have hell0 : c.ell.toNat = 0 := by rw [hlt2 (by omega)]; rfl
                simp [h1, pcBlockIdx, hell0, tpPosition, tpLayers, List.append_assoc]
              · by_cases hlt90 : c.pc.toNat < 90
                · have hge2 : ¬ (c.pc.toNat < 2) := by omega
                  have hge2' : ¬ (c.pc.toNat + 1 < 2) := by omega
                  have hlt90' : c.pc.toNat + 1 < 90 := by omega
                  have hpcLt88 : c.pc.toNat < 88 := by
                    by_cases h88 : c.pc.toNat < 88
                    · exact h88
                    · have h88eq : c.pc = 88#8 := BitVec.eq_of_toNat_eq (by simp; omega)
                      rw [h88eq] at hbl; simp [pcBlockLast] at hbl
                  have hbi : 2 ≤ pcBlockIdx c.pc.toNat ∧ pcBlockIdx c.pc.toNat < 44 :=
                    ⟨(hmeta.2.2.2.2.2.2.2.2.2.2.1 (by omega) hlt90).1,
                     hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) hpcLt88⟩
                  have hlen : pcBlockIdx c.pc.toNat - 2 < (tpLayer c.ell.toNat c.pos.toNat).length := by
                    rw [tpLayer_length]; omega
                  simp only [hge2, hge2', hlt90, hlt90', ↓reduceIte]
                  rw [List.drop_eq_getElem_cons hlen, List.cons_append, List.cons_append, List.tail_cons]
                  have hsub : pcBlockIdx c.pc.toNat + 1 - 2 = pcBlockIdx c.pc.toNat - 2 + 1 := by omega
                  rw [hsub]
                · have hge2 : ¬ (c.pc.toNat < 2) := by omega
                  have hge2' : ¬ (c.pc.toNat + 1 < 2) := by omega
                  have hge90' : ¬ (c.pc.toNat + 1 < 90) := by omega
                  have hpcLt102 : c.pc.toNat < 102 := by
                    by_cases h102 : c.pc.toNat < 102
                    · exact h102
                    · have h102eq : c.pc = 102#8 := BitVec.eq_of_toNat_eq (by simp; omega)
                      rw [h102eq] at hbl; simp [pcBlockLast] at hbl
                  have hbi : 45 ≤ pcBlockIdx c.pc.toNat ∧ pcBlockIdx c.pc.toNat < 52 :=
                    ⟨(hmeta.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)).1,
                     hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) hpcLt102⟩
                  have hlen : pcBlockIdx c.pc.toNat - 45 < (tpHead c.lastQ.toNat).length := by
                    rw [tpHead_length]; omega
                  simp only [hge2, hge2', hlt90, hge90', ↓reduceIte]
                  rw [List.drop_eq_getElem_cons hlen, List.tail_cons]
                  have hsub : pcBlockIdx c.pc.toNat + 1 - 45 = pcBlockIdx c.pc.toNat - 45 + 1 := by omega
                  rw [hsub]
          · rw [hlpT]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact mkIdx0 (fun _ => by rw [hpc'Eq, hpcAdd, ← hbv', hblT.2])
          · rw [hage', hlpT]; rfl
          · rw [hcb'T, hdoneF]; rfl

end Stories260k.Proof.CorePlan
