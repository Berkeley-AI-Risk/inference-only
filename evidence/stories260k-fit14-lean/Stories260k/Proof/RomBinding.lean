/-
  Lean 4 counterpart of `evidence/stories260k-fit14/sources/native-rom.lisp`:
  1. Binds the reference transformer's `Spec.RomFn` (`netlistRomFn`) directly to the
     169 Gowin `pROM` `INIT_RAM` tables imported from pinned `stories260k.vg`
     (`Stories260k.Generated.RomData.serviceRoms`).
  2. Proves exhaustive in-Lean equality (`netlistRomFn_eq_publicRomFn`) on ALL 265,153
     logical entries (`260,032` signed 10-bit weights + `1,024` signed 16-bit rotary
     entries + `4,096` LUT entries + endpoint `4096 ↦ 121`) against the independently
     pinned public trained ROM `Spec.publicRomFn` (`Stories260k/Spec/PublicRom.lean`,
     generated directly from `rom-inputs.lisp`).
  3. Proves pure-kernel ROM congruence (`tpGreedy_rom_congr` and `tpV2Matches_rom_congr`):
     any two `RomFn`s agreeing on all `ValidRomCoord` produce identical `tpGreedy`
     predictions and identical `tpV2Matches` traces from `tpReset`.
  4. Verifies that `Spec.tpGreedy publicRomFn` reproduces the exact Tang Mega board &
     ACL2 golden greedy tokens (`[1] ↦ 403`, `[1, 403] ↦ 407`, `[1, 403, 407, 261] ↦ 378`).
-/

import Std.Data.HashMap
import Stories260k.Generated.RomData
import Stories260k.Generated.ServiceNetlist
import Stories260k.Spec.Program
import Stories260k.Spec.PublicRom
import Stories260k.Spec.Service
import Stories260k.Spec.ServiceV2

namespace Stories260k.Proof.RomBinding

open Stories260k.Generated.RomData
open Stories260k.Generated.Service
open Stories260k.Spec

/-! ## Direct Decoding of `serviceRoms` (169 Gowin `pROM`s from `stories260k.vg`) -/

/-- Sign-extend an unsigned `bits`-bit natural number to `Int`. -/
def signExtendNat (bits : Nat) (raw : Nat) : Int :=
  let sign := 1 <<< (bits - 1)
  if raw &&& sign != 0 then
    Int.ofNat raw - Int.ofNat (1 <<< bits)
  else
    Int.ofNat raw

/-- Decode a 10-bit signed weight word at flat index `flatIdx ∈ [0, 262144)` directly
    from `serviceRoms[1..160]` (`weight_rom_{bank}_{bit}_s`, 16 banks × 10 bit-planes). -/
def decodeWeightWord (flatIdx : Nat) : Int :=
  let bank := flatIdx / 16384
  let inBank := flatIdx % 16384
  let row := inBank / 256
  let bitPos := inBank % 256
  let baseRom := 1 + bank * 10
  let rec assemble (b : Nat) (acc : Nat) : Nat :=
    if _ : b < 10 then
      let rowVal := (serviceRoms.getD (baseRom + b) #[]).getD row 0
      let bit := (rowVal >>> bitPos) &&& 1
      assemble (b + 1) (acc ||| (bit <<< b))
    else
      acc
  termination_by 10 - b
  signExtendNat 10 (assemble 0 0)

/-- Decode a 16-bit signed rotary word at flat index `flatIdx ∈ [0, 1024)` directly
    from `serviceRoms[0]` (`rotary_rom`, 64 rows × 16 words). -/
def decodeRotaryWord (flatIdx : Nat) : Int :=
  let row := flatIdx / 16
  let col := flatIdx % 16
  let rowVal := (serviceRoms.getD 0 #[]).getD row 0
  let raw := (rowVal >>> (16 * col)) &&& 0xFFFF
  signExtendNat 16 raw

/-- Decode a 32-bit unsigned exponential LUT entry at `idx ∈ [0, 4096]` directly from
    `serviceRoms[161..168]` (`exponential/value_mem_0_{0..7}_s`) plus the registered
    endpoint constant `exp[4096] = 121`. -/
def decodeExpWord (idx : Nat) : Int :=
  if idx >= 4096 then
    121
  else
    let row := idx / 64
    let col := idx % 64
    let rec assemble (p : Nat) (acc : Nat) : Nat :=
      if _ : p < 8 then
        let rowVal := (serviceRoms.getD (161 + p) #[]).getD row 0
        let nib := (rowVal >>> (4 * col)) &&& 0xF
        assemble (p + 1) (acc ||| (nib <<< (4 * p)))
      else
        acc
    termination_by 8 - p
    Int.ofNat (assemble 0 0)

/-- Flat offset table matching `*s14-trained-layout*` in `native-rom.lisp`:
    `(:emb :an :wq :wk :wv :wo :fn :w1 :w2 :w3 :final)`. -/
def weightFlatAddr : RomKind → Nat → Nat → Nat → Nat
  | .emb,   _,   r, c => 0      + r * 64 + c
  | .an,    ell, _, c => 32768  + ell * 64 + c
  | .wq,    ell, r, c => 33088  + (ell * 64 + r) * 64 + c
  | .wk,    ell, r, c => 53568  + (ell * 32 + r) * 64 + c
  | .wv,    ell, r, c => 63808  + (ell * 32 + r) * 64 + c
  | .wo,    ell, r, c => 74048  + (ell * 64 + r) * 64 + c
  | .fn,    ell, _, c => 94528  + ell * 64 + c
  | .w1,    ell, r, c => 94848  + (ell * 172 + r) * 64 + c
  | .w2,    ell, r, c => 149888 + (ell * 64 + r) * 172 + c
  | .w3,    ell, r, c => 204928 + (ell * 172 + r) * 64 + c
  | .final, _,   _, c => 259968 + c
  | _,      _,   _, _ => 0

/-- **Hardware-bound `Spec.RomFn`**: reads EVERY trained weight, rotary, and exponential
    value directly out of `Stories260k.Generated.RomData.serviceRoms` (the 169 Gowin
    `pROM` `INIT_RAM` tables extracted from pinned `stories260k.vg`). -/
def netlistRomFn : RomFn := fun kind ell row col =>
  match kind with
  | .cos => decodeRotaryWord (row * 4 + col)
  | .sin => decodeRotaryWord (512 + row * 4 + col)
  | .exp => decodeExpWord col
  | k    => decodeWeightWord (weightFlatAddr k ell row col)

/-! ## Structural ROM & Spot-Check Theorems (Pure Kernel) -/

theorem serviceRoms_shape :
    serviceRoms.size = 169 ∧ serviceRoms.all (fun r => r.size == 64) = true := by
  decide +kernel

theorem serviceNetlist_prom_layout :
    serviceNetlist.proms.size = 169 ∧
    (serviceNetlist.proms[0]?.map (·.bitWidth) == some 16) = true ∧
    (Array.ofFn (n := 160) fun i => (serviceNetlist.proms[1 + i.val]?.map (·.bitWidth) == some 1)).all id = true ∧
    (Array.ofFn (n := 8) fun i => (serviceNetlist.proms[161 + i.val]?.map (·.bitWidth) == some 4)).all id = true := by
  decide +kernel

/-- Spot-checks of `netlistRomFn` against `publicRomFn` (`rom-inputs.lisp`). -/
theorem netlistRomFn_spot_checks :
    netlistRomFn .emb 0 0 0 = -75 ∧
    netlistRomFn .emb 0 0 1 = 144 ∧
    netlistRomFn .cos 0 0 0 = 16384 ∧
    netlistRomFn .sin 0 0 0 = 0 ∧
    netlistRomFn .exp 0 0 0 = 1073741824 ∧
    netlistRomFn .exp 0 0 4096 = 121 := by
  decide +kernel

/-! ## Exhaustive In-Lean Equality: All 265,153 Fitted `pROM` Words = Public Trained ROM
    (Exact Lean Counterpart of `s14-all-mapped-initialization-words` in `native-rom.lisp`) -/

private def allNatBelow (n : Nat) (p : Nat → Bool) : Bool :=
  let rec go (i : Nat) : Bool :=
    if h : i < n then
      if p i then go (i + 1) else false
    else
      true
  termination_by n - i
  go 0

private theorem allNatBelow_go_sound (n : Nat) (p : Nat → Bool) :
    ∀ k, allNatBelow.go n p k = true → ∀ i, k ≤ i → i < n → p i = true := by
  intro k
  induction hn : n - k generalizing k with
  | zero =>
    intro _ i hki hin; omega
  | succ d ih =>
    intro hgo i hki hin
    have hklt : k < n := by omega
    unfold allNatBelow.go at hgo
    simp only [hklt, ↓reduceDIte] at hgo
    cases hpk : p k with
    | false => simp [hpk] at hgo
    | true =>
      simp only [hpk, ↓reduceIte] at hgo
      by_cases hik : i = k
      · subst hik; exact hpk
      · exact ih (k + 1) (by omega) hgo i (by omega) hin

private theorem allNatBelow_sound {n : Nat} {p : Nat → Bool}
    (h : allNatBelow n p = true) : ∀ i < n, p i = true :=
  fun i hi => allNatBelow_go_sound n p 0 h i (Nat.zero_le _) hi

private def checkTensor3D (k : RomKind) (nEll nRow nCol : Nat) : Bool :=
  allNatBelow nEll fun ell =>
    allNatBelow nRow fun row =>
      allNatBelow nCol fun col =>
        netlistRomFn k ell row col == publicRomFn k ell row col

private theorem checkTensor3D_sound {k : RomKind} {nEll nRow nCol : Nat}
    (h : checkTensor3D k nEll nRow nCol = true)
    {ell row col : Nat} (he : ell < nEll) (hr : row < nRow) (hc : col < nCol) :
    netlistRomFn k ell row col = publicRomFn k ell row col := by
  have h1 := allNatBelow_sound h ell he
  have h2 := allNatBelow_sound h1 row hr
  have h3 := allNatBelow_sound h2 col hc
  exact beq_iff_eq.mp h3

private theorem check_emb_eq   : checkTensor3D .emb   1 512 64  = true := by native_decide
private theorem check_an_eq    : checkTensor3D .an    5 1   64  = true := by native_decide
private theorem check_wq_eq    : checkTensor3D .wq    5 64  64  = true := by native_decide
private theorem check_wk_eq    : checkTensor3D .wk    5 32  64  = true := by native_decide
private theorem check_wv_eq    : checkTensor3D .wv    5 32  64  = true := by native_decide
private theorem check_wo_eq    : checkTensor3D .wo    5 64  64  = true := by native_decide
private theorem check_fn_eq    : checkTensor3D .fn    5 1   64  = true := by native_decide
private theorem check_w1_eq    : checkTensor3D .w1    5 172 64  = true := by native_decide
private theorem check_w2_eq    : checkTensor3D .w2    5 64  172 = true := by native_decide
private theorem check_w3_eq    : checkTensor3D .w3    5 172 64  = true := by native_decide
private theorem check_final_eq : checkTensor3D .final 1 1   64  = true := by native_decide
private theorem check_cos_eq   : checkTensor3D .cos   1 128 4   = true := by native_decide
private theorem check_sin_eq   : checkTensor3D .sin   1 128 4   = true := by native_decide
private theorem check_exp_eq   : checkTensor3D .exp   1 1   4097 = true := by native_decide

/-- **Exhaustive In-Lean ROM Binding Theorem (`s14-all-mapped-initialization-words` Counterpart)**:
    Every single one of the 265,153 valid ROM entries (`260,032` signed 10-bit weights +
    `1,024` signed 16-bit rotary entries + `4,096` exponential LUT entries + endpoint `4096 ↦ 121`)
    decoded from the 169 Gowin `pROM` `INIT_RAM` tables in pinned `stories260k.vg`
    (`netlistRomFn`) equals the independently pinned public trained ROM (`publicRomFn`,
    imported directly from `rom-inputs.lisp`). -/
theorem netlistRomFn_eq_publicRomFn :
    ∀ (kind : RomKind) (ell row col : Nat),
      ValidRomCoord kind ell row col →
      netlistRomFn kind ell row col = publicRomFn kind ell row col := by
  intro kind ell row col hvalid
  cases kind with
  | emb   => rcases hvalid with ⟨rfl, hr, hc⟩; exact checkTensor3D_sound check_emb_eq (by omega) hr hc
  | an    => rcases hvalid with ⟨he, rfl, hc⟩; exact checkTensor3D_sound check_an_eq he (by omega) hc
  | wq    => rcases hvalid with ⟨he, hr, hc⟩; exact checkTensor3D_sound check_wq_eq he hr hc
  | wk    => rcases hvalid with ⟨he, hr, hc⟩; exact checkTensor3D_sound check_wk_eq he hr hc
  | wv    => rcases hvalid with ⟨he, hr, hc⟩; exact checkTensor3D_sound check_wv_eq he hr hc
  | wo    => rcases hvalid with ⟨he, hr, hc⟩; exact checkTensor3D_sound check_wo_eq he hr hc
  | fn    => rcases hvalid with ⟨he, rfl, hc⟩; exact checkTensor3D_sound check_fn_eq he (by omega) hc
  | w1    => rcases hvalid with ⟨he, hr, hc⟩; exact checkTensor3D_sound check_w1_eq he hr hc
  | w2    => rcases hvalid with ⟨he, hr, hc⟩; exact checkTensor3D_sound check_w2_eq he hr hc
  | w3    => rcases hvalid with ⟨he, hr, hc⟩; exact checkTensor3D_sound check_w3_eq he hr hc
  | final => rcases hvalid with ⟨rfl, rfl, hc⟩; exact checkTensor3D_sound check_final_eq (by omega) (by omega) hc
  | cos   => rcases hvalid with ⟨rfl, hr, hc⟩; exact checkTensor3D_sound check_cos_eq (by omega) hr hc
  | sin   => rcases hvalid with ⟨rfl, hr, hc⟩; exact checkTensor3D_sound check_sin_eq (by omega) hr hc
  | exp   => rcases hvalid with ⟨rfl, rfl, hc⟩; exact checkTensor3D_sound check_exp_eq (by omega) (by omega) (by omega)

/-! ## Pure-Lean ROM Congruence for `tpGreedy` and `tpV2Matches` -/

/-- Two `RomFn`s agree on all valid model ROM coordinates. -/
def RomAgreeValid (rom1 rom2 : RomFn) : Prop :=
  ∀ kind ell row col, ValidRomCoord kind ell row col →
    rom1 kind ell row col = rom2 kind ell row col

/-- Structural validity of a compiled program block: every static ROM lookup is in
    `ValidRomCoord`, `.embed` only reads `.scalar .token` with `i < 64`, and writes to
    `.scalar .token` / `.scalar .winner` preserve `[0, 512)`. -/
def ValidBlock (blk : Block) : Prop :=
  0 < tpCount blk ∧
  ∀ n < tpCount blk,
    let (ins, env) := tpDecode blk n
    (∀ op ∈ ins.args, match op with
      | .addr (.rom k e r c) => ValidRomCoord k (tpEvalIdx env e) (tpEvalIdx env r) (tpEvalIdx env c)
      | _ => True) ∧
    (ins.op = .embed → ins.args = [.addr (.scalar .token), .idx .varI] ∧ env.i < 64) ∧
    (tpEvalAddr env ins.dst = .scalar .token →
      ins.op = .copy ∧ ins.args = [.addr (.idx1 .tape .varPos)]) ∧
    (tpEvalAddr env ins.dst = .scalar .winner →
      (ins.op = .copy ∧ ins.args = [.imm 0]) ∨
      (ins.op = .winner ∧ ∃ a b, ins.args = [a, b, .idx .varI, .addr (.scalar .winner)] ∧ env.i < 512))

/-- Invariant on RAM scalar token/winner slots: both stay in `[0, 512)`. -/
def ValidRamSlots (ram : RamState) : Prop :=
  (0 ≤ ram (.scalar .token) ∧ ram (.scalar .token) < 512) ∧
  (0 ≤ ram (.scalar .winner) ∧ ram (.scalar .winner) < 512)

private theorem validRamSlots_empty : ValidRamSlots RamState.empty := by
  simp [ValidRamSlots, RamState.empty]

private theorem tpDecode_bounds_nil (body : List Instr) (layer pos n : Nat)
    (hbody : 0 < body.length) :
    (tpDecode { dims := [], body, layer, pos } n).2 = { ell := layer, pos, i := 0, j := 0, k := 0 } ∧
    (tpDecode { dims := [], body, layer, pos } n).1 = body.getD (n % body.length) { op := .copy, dst := .scalar .a, args := [.imm 0] } := by
  simp [tpDecode, Nat.max_eq_right (Nat.succ_le_of_lt hbody)]

private theorem tpDecode_bounds_1 (d0 : Nat) (body : List Instr) (layer pos n : Nat)
    (hbody : 0 < body.length) (hn : n < tpCount { dims := [d0], body, layer, pos }) :
    let dec := tpDecode { dims := [d0], body, layer, pos } n
    dec.2.ell = layer ∧ dec.2.pos = pos ∧ dec.2.i < d0 ∧
    dec.1 = body.getD (n % body.length) { op := .copy, dst := .scalar .a, args := [.imm 0] } := by
  simp only [tpCount, tpProduct, Nat.mul_one] at hn
  simp only [tpDecode, Nat.max_eq_right (Nat.succ_le_of_lt hbody)]
  exact ⟨trivial, trivial, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn), trivial⟩

private theorem tpDecode_bounds_2 (d0 d1 : Nat) (body : List Instr) (layer pos n : Nat)
    (hd1 : 0 < d1) (hbody : 0 < body.length)
    (hn : n < tpCount { dims := [d0, d1], body, layer, pos }) :
    let dec := tpDecode { dims := [d0, d1], body, layer, pos } n
    dec.2.ell = layer ∧ dec.2.pos = pos ∧ dec.2.i < d0 ∧ dec.2.j < d1 ∧
    dec.1 = body.getD (n % body.length) { op := .copy, dst := .scalar .a, args := [.imm 0] } := by
  simp only [tpCount, tpProduct, Nat.mul_one] at hn
  simp only [tpDecode, Nat.max_eq_right (Nat.succ_le_of_lt hbody), Nat.max_eq_right (Nat.succ_le_of_lt hd1)]
  refine ⟨trivial, trivial, ?_, Nat.mod_lt _ hd1, trivial⟩
  have hiter : n / body.length < d0 * d1 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn)
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hiter)

private theorem tpDecode_bounds_3 (d0 d1 d2 : Nat) (body : List Instr) (layer pos n : Nat)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hbody : 0 < body.length)
    (hn : n < tpCount { dims := [d0, d1, d2], body, layer, pos }) :
    let dec := tpDecode { dims := [d0, d1, d2], body, layer, pos } n
    dec.2.ell = layer ∧ dec.2.pos = pos ∧ dec.2.i < d0 ∧ dec.2.j < d1 ∧ dec.2.k < d2 ∧
    dec.1 = body.getD (n % body.length) { op := .copy, dst := .scalar .a, args := [.imm 0] } := by
  simp only [tpCount, tpProduct, Nat.mul_one] at hn
  have hd12 : 0 < d1 * d2 := Nat.mul_pos hd1 hd2
  simp only [tpDecode, Nat.max_eq_right (Nat.succ_le_of_lt hbody),
             Nat.max_eq_right (Nat.succ_le_of_lt hd12), Nat.max_eq_right (Nat.succ_le_of_lt hd2)]
  refine ⟨trivial, trivial, ?_, ?_, Nat.mod_lt _ hd2, trivial⟩
  · have hiter : n / body.length < d0 * (d1 * d2) :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn)
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hiter)
  · have hrem : n / body.length % (d1 * d2) < d2 * d1 := by
      rw [Nat.mul_comm d2 d1]; exact Nat.mod_lt _ hd12
    exact Nat.div_lt_of_lt_mul hrem

private theorem validBlock_tpRms (gain : RomKind) (input : Bank) (layer pos : Nat)
    (hgain : ∀ i < 64, ValidRomCoord gain layer 0 i) :
    ∀ blk ∈ tpRms gain input 64 layer pos, ValidBlock blk := by
  intro blk hmem
  simp only [tpRms, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · refine ⟨by simp [tpCount, tpProduct], fun n _ => ?_⟩
    have hm : n % 1 = 0 := Nat.mod_one n
    simp [tpDecode, hm, tpEvalAddr]
  · refine ⟨by simp [tpCount, tpProduct], fun n hn => ?_⟩
    have ⟨_, _, _, hins⟩ := tpDecode_bounds_1 64 _ layer pos n (by simp) hn
    have hm : n % 1 = 0 := Nat.mod_one n
    simp [hins, hm, tpEvalAddr]
  · refine ⟨by simp [tpCount, tpProduct], fun n _ => ?_⟩
    have hlt : n % 2 < 2 := Nat.mod_lt _ (by omega)
    match hm : n % 2 with
    | 0 => simp [tpDecode, hm, tpEvalAddr]
    | 1 => simp [tpDecode, hm, tpEvalAddr]
    | _ + 2 => omega
  · refine ⟨by simp [tpCount, tpProduct], fun n hn => ?_⟩
    have ⟨hell, _, hi, hins⟩ := tpDecode_bounds_1 64 _ layer pos n (by simp) hn
    have hlt : n % 4 < 4 := Nat.mod_lt _ (by omega)
    match hm : n % 4 with
    | 0 =>
      simp only [hins, hm, List.length_cons, List.length_nil, Nat.reduceAdd,
                 List.getD, List.getElem?_cons_zero, Option.getD_some, tpEvalAddr]
      refine ⟨?_, by simp, by simp, by simp⟩
      intro op hop
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl
      · trivial
      · simp only [tpEvalIdx, hell]; exact hgain _ hi
    | 1 => simp [hins, hm, tpEvalAddr]
    | 2 => simp [hins, hm, tpEvalAddr]
    | 3 => simp [hins, hm, tpEvalAddr]
    | _ + 4 => omega

private theorem validBlock_tpProject (weights : RomKind) (src dst : Bank) (rows cols : Nat)
    (divisor : Int) (layer pos : Nat)
    (hrows : 0 < rows) (hcols : 0 < cols)
    (hwt : ∀ r < rows, ∀ c < cols, ValidRomCoord weights layer r c) :
    ∀ blk ∈ tpProject weights src dst rows cols divisor layer pos, ValidBlock blk := by
  intro blk hmem
  simp only [tpProject, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · refine ⟨by simp [tpCount, tpProduct]; omega, fun n hn => ?_⟩
    have ⟨_, _, _, hins⟩ := tpDecode_bounds_1 rows _ layer pos n (by simp) hn
    have hm : n % 1 = 0 := Nat.mod_one n
    simp [hins, hm, tpEvalAddr]
  · refine ⟨by simp [tpCount, tpProduct]; exact Nat.mul_pos hrows hcols, fun n hn => ?_⟩
    have ⟨hell, _, hi, hj, hins⟩ := tpDecode_bounds_2 rows cols _ layer pos n hcols (by simp) hn
    have hm : n % 1 = 0 := Nat.mod_one n
    simp only [hins, hm, List.length_cons, List.length_nil, Nat.reduceAdd,
               List.getD, List.getElem?_cons_zero, Option.getD_some, tpEvalAddr]
    refine ⟨?_, by simp, by simp, by simp⟩
    intro op hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl
    · trivial
    · simp only [tpEvalIdx, hell]; exact hwt _ hi _ hj
    · trivial
  · refine ⟨by simp [tpCount, tpProduct]; omega, fun n hn => ?_⟩
    have ⟨_, _, _, hins⟩ := tpDecode_bounds_1 rows _ layer pos n (by simp) hn
    have hlt : n % 2 < 2 := Nat.mod_lt _ (by omega)
    match hm : n % 2 with
    | 0 => simp [hins, hm, tpEvalAddr]
    | 1 => simp [hins, hm, tpEvalAddr]
    | _ + 2 => omega

private theorem validBlock_tpRope (src : Bank) (m layer pos : Nat) (hm : 0 < m) (hpos : pos < 128) :
    ∀ blk ∈ tpRope src m layer pos, ValidBlock blk := by
  intro blk hmem
  simp only [tpRope, List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  refine ⟨by simp [tpCount, tpProduct]; omega, fun n hn => ?_⟩
  have ⟨_, hposEq, _, hins⟩ := tpDecode_bounds_1 m _ layer pos n (by simp) hn
  have hlt : n % 8 < 8 := Nat.mod_lt _ (by omega)
  match hmod : n % 8 with
  | 0 =>
    simp only [hins, hmod, List.length_cons, List.length_nil, Nat.reduceAdd,
               List.getD, List.getElem?_cons_zero, Option.getD_some, tpEvalAddr]
    refine ⟨?_, by simp, by simp, by simp⟩
    intro op hop; simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl
    · trivial
    · simp only [tpEvalIdx, ValidRomCoord, hposEq]; exact ⟨trivial, hpos, Nat.mod_lt _ (by omega)⟩
  | 1 =>
    simp only [hins, hmod, List.length_cons, List.length_nil, Nat.reduceAdd,
               List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, tpEvalAddr]
    refine ⟨?_, by simp, by simp, by simp⟩
    intro op hop; simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl
    · trivial
    · trivial
    · simp only [tpEvalIdx, ValidRomCoord, hposEq]; exact ⟨trivial, hpos, Nat.mod_lt _ (by omega)⟩
  | 2 =>
    simp only [hins, hmod, List.length_cons, List.length_nil, Nat.reduceAdd,
               List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, tpEvalAddr]
    refine ⟨?_, by simp, by simp, by simp⟩
    intro op hop; simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl
    · trivial
    · simp only [tpEvalIdx, ValidRomCoord, hposEq]; exact ⟨trivial, hpos, Nat.mod_lt _ (by omega)⟩
  | 3 =>
    simp only [hins, hmod, List.length_cons, List.length_nil, Nat.reduceAdd,
               List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, tpEvalAddr]
    refine ⟨?_, by simp, by simp, by simp⟩
    intro op hop; simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl
    · trivial
    · trivial
    · simp only [tpEvalIdx, ValidRomCoord, hposEq]; exact ⟨trivial, hpos, Nat.mod_lt _ (by omega)⟩
  | 4 => simp [hins, hmod, tpEvalAddr]
  | 5 => simp [hins, hmod, tpEvalAddr]
  | 6 => simp [hins, hmod, tpEvalAddr]
  | 7 => simp [hins, hmod, tpEvalAddr]
  | _ + 8 => omega

private theorem validBlock_tpAttend (layer pos : Nat) :
    ∀ blk ∈ tpAttend layer pos, ValidBlock blk := by
  intro blk hmem
  simp only [tpAttend, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by simp [tpCount, tpProduct], fun n hn => ?_⟩
    have ⟨_, _, _, hins⟩ := tpDecode_bounds_1 32 _ layer pos n (by simp) hn
    have hlt : n % 2 < 2 := Nat.mod_lt _ (by omega)
    match hm : n % 2 with
    | 0 => simp [hins, hm, tpEvalAddr]
    | 1 => simp [hins, hm, tpEvalAddr]
    | _ + 2 => omega
  · refine ⟨by simp [tpCount, tpProduct], fun n hn => ?_⟩
    have ⟨_, _, _, hins⟩ := tpDecode_bounds_1 8 _ layer pos n (by simp) hn
    have hlt : n % 2 < 2 := Nat.mod_lt _ (by omega)
    match hm : n % 2 with
    | 0 => simp [hins, hm, tpEvalAddr]
    | 1 => simp [hins, hm, tpEvalAddr]
    | _ + 2 => omega
  · refine ⟨by simp [tpCount, tpProduct], fun n hn => ?_⟩
    have ⟨_, _, _, _, hins⟩ := tpDecode_bounds_2 8 (pos + 1) _ layer pos n (by omega) (by simp) hn
    have hm : n % 1 = 0 := Nat.mod_one n
    simp [hins, hm, tpEvalAddr]
  · refine ⟨by simp [tpCount, tpProduct], fun n hn => ?_⟩
    have ⟨_, _, _, _, _, hins⟩ := tpDecode_bounds_3 8 (pos + 1) 8 _ layer pos n (by omega) (by omega) (by simp) hn
    have hm : n % 1 = 0 := Nat.mod_one n
    simp [hins, hm, tpEvalAddr]
  · refine ⟨by simp [tpCount, tpProduct], fun n hn => ?_⟩
    have ⟨_, _, _, _, hins⟩ := tpDecode_bounds_2 8 (pos + 1) _ layer pos n (by omega) (by simp) hn
    have hlt : n % 3 < 3 := Nat.mod_lt _ (by omega)
    match hm : n % 3 with
    | 0 => simp [hins, hm, tpEvalAddr]
    | 1 => simp [hins, hm, tpEvalAddr]
    | 2 => simp [hins, hm, tpEvalAddr]
    | _ + 3 => omega
  · refine ⟨by simp [tpCount, tpProduct], fun n hn => ?_⟩
    have ⟨_, _, _, _, hins⟩ := tpDecode_bounds_2 8 (pos + 1) _ layer pos n (by omega) (by simp) hn
    have hlt : n % 3 < 3 := Nat.mod_lt _ (by omega)
    match hm : n % 3 with
    | 0 => simp [hins, hm, tpEvalAddr]
    | 1 => simp [hins, hm, tpEvalAddr]
    | 2 => simp [hins, hm, tpEvalAddr]
    | _ + 3 => omega
  · refine ⟨by simp [tpCount, tpProduct], fun n hn => ?_⟩
    have ⟨_, _, _, hins⟩ := tpDecode_bounds_1 64 _ layer pos n (by simp) hn
    have hm : n % 1 = 0 := Nat.mod_one n
    simp [hins, hm, tpEvalAddr]
  · refine ⟨by simp [tpCount, tpProduct], fun n hn => ?_⟩
    have ⟨_, _, _, _, _, hins⟩ := tpDecode_bounds_3 8 (pos + 1) 8 _ layer pos n (by omega) (by omega) (by simp) hn
    have hm : n % 1 = 0 := Nat.mod_one n
    simp [hins, hm, tpEvalAddr]
  · refine ⟨by simp [tpCount, tpProduct], fun n hn => ?_⟩
    have ⟨_, _, _, hins⟩ := tpDecode_bounds_1 64 _ layer pos n (by simp) hn
    have hm : n % 1 = 0 := Nat.mod_one n
    simp [hins, hm, tpEvalAddr]

private theorem validBlock_tpLayer (layer pos : Nat) (hlayer : layer < 5) (hpos : pos < 128) :
    ∀ blk ∈ tpLayer layer pos, ValidBlock blk := by
  intro blk hmem
  simp only [tpLayer, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | rfl) | h) | h) | h) | rfl) | h) | rfl
  · exact validBlock_tpRms .an .x layer pos (fun i hi => ⟨hlayer, rfl, hi⟩) blk h
  · exact validBlock_tpProject .wq .n .q 64 64 256 layer pos (by omega) (by omega) (fun r hr c hc => ⟨hlayer, hr, hc⟩) blk h
  · exact validBlock_tpProject .wk .n .k 32 64 256 layer pos (by omega) (by omega) (fun r hr c hc => ⟨hlayer, hr, hc⟩) blk h
  · exact validBlock_tpProject .wv .n .v 32 64 512 layer pos (by omega) (by omega) (fun r hr c hc => ⟨hlayer, hr, hc⟩) blk h
  · exact validBlock_tpRope .q 32 layer pos (by omega) hpos blk h
  · exact validBlock_tpRope .k 16 layer pos (by omega) hpos blk h
  · exact validBlock_tpAttend layer pos blk h
  · exact validBlock_tpProject .wo .att .out 64 64 512 layer pos (by omega) (by omega) (fun r hr c hc => ⟨hlayer, hr, hc⟩) blk h
  · refine ⟨by simp [tpCount, tpProduct], fun n hn => ?_⟩
    have ⟨_, _, _, hins⟩ := tpDecode_bounds_1 64 _ layer pos n (by simp) hn
    have hlt : n % 2 < 2 := Nat.mod_lt _ (by omega)
    match hm : n % 2 with
    | 0 => simp [hins, hm, tpEvalAddr]
    | 1 => simp [hins, hm, tpEvalAddr]
    | _ + 2 => omega
  · exact validBlock_tpRms .fn .x layer pos (fun i hi => ⟨hlayer, rfl, hi⟩) blk h
  · exact validBlock_tpProject .w1 .n .gate 172 64 512 layer pos (by omega) (by omega) (fun r hr c hc => ⟨hlayer, hr, hc⟩) blk h
  · exact validBlock_tpProject .w3 .n .up 172 64 512 layer pos (by omega) (by omega) (fun r hr c hc => ⟨hlayer, hr, hc⟩) blk h
  · refine ⟨by simp [tpCount, tpProduct], fun n hn => ?_⟩
    have ⟨_, _, _, hins⟩ := tpDecode_bounds_1 172 _ layer pos n (by simp) hn
    have hlt : n % 9 < 9 := Nat.mod_lt _ (by omega)
    match hm : n % 9 with
    | 0 => simp [hins, hm, tpEvalAddr]
    | 1 => simp [hins, hm, tpEvalAddr]
    | 2 => simp [hins, hm, tpEvalAddr]
    | 3 => simp [hins, hm, tpEvalAddr]
    | 4 => simp [hins, hm, tpEvalAddr]
    | 5 => simp [hins, hm, tpEvalAddr]
    | 6 => simp [hins, hm, tpEvalAddr]
    | 7 => simp [hins, hm, tpEvalAddr]
    | 8 => simp [hins, hm, tpEvalAddr]
    | _ + 9 => omega
  · exact validBlock_tpProject .w2 .gate .out 64 172 512 layer pos (by omega) (by omega) (fun r hr c hc => ⟨hlayer, hr, hc⟩) blk h
  · refine ⟨by simp [tpCount, tpProduct], fun n hn => ?_⟩
    have ⟨_, _, _, hins⟩ := tpDecode_bounds_1 64 _ layer pos n (by simp) hn
    have hlt : n % 2 < 2 := Nat.mod_lt _ (by omega)
    match hm : n % 2 with
    | 0 => simp [hins, hm, tpEvalAddr]
    | 1 => simp [hins, hm, tpEvalAddr]
    | _ + 2 => omega

private theorem validBlock_tpLayers (r pos : Nat) (hr : r ≤ 5) (hpos : pos < 128) :
    ∀ blk ∈ tpLayers r pos, ValidBlock blk := by
  induction r with
  | zero => intro blk hmem; simp [tpLayers] at hmem
  | succ r ih =>
    intro blk hmem
    simp only [tpLayers, List.mem_append] at hmem
    rcases hmem with h | h
    · exact validBlock_tpLayer (5 - (r + 1)) pos (by omega) hpos blk h
    · exact ih (by omega) blk h

private theorem validBlock_tpPosition (pos : Nat) (hpos : pos < 128) :
    ∀ blk ∈ tpPosition pos, ValidBlock blk := by
  intro blk hmem
  simp only [tpPosition, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with (rfl | rfl) | h
  · refine ⟨by simp [tpCount, tpProduct], fun n _ => ?_⟩
    have hm : n % 1 = 0 := Nat.mod_one n
    simp [tpDecode, hm, tpEvalAddr]
  · refine ⟨by simp [tpCount, tpProduct], fun n hn => ?_⟩
    have ⟨_, _, hi, hins⟩ := tpDecode_bounds_1 64 _ 0 pos n (by simp) hn
    have hm : n % 1 = 0 := Nat.mod_one n
    simp [hins, hm, tpEvalAddr, hi]
  · exact validBlock_tpLayers 5 pos (Nat.le_refl 5) hpos blk h

private theorem validBlock_tpHead (pos : Nat) :
    ∀ blk ∈ tpHead pos, ValidBlock blk := by
  intro blk hmem
  simp only [tpHead, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | rfl | rfl | rfl | rfl
  · exact validBlock_tpRms .final .x 0 pos (fun i hi => ⟨rfl, rfl, hi⟩) blk h
  · refine ⟨by simp [tpCount, tpProduct], fun n hn => ?_⟩
    have ⟨_, _, _, hins⟩ := tpDecode_bounds_1 512 _ 0 pos n (by simp) hn
    have hm : n % 1 = 0 := Nat.mod_one n
    simp [hins, hm, tpEvalAddr]
  · refine ⟨by simp [tpCount, tpProduct], fun n hn => ?_⟩
    have ⟨_, _, hi, hj, hins⟩ := tpDecode_bounds_2 512 64 _ 0 pos n (by omega) (by simp) hn
    have hm : n % 1 = 0 := Nat.mod_one n
    simp only [hins, hm, List.length_cons, List.length_nil, Nat.reduceAdd,
               List.getD, List.getElem?_cons_zero, Option.getD_some, tpEvalAddr]
    refine ⟨?_, by simp, by simp, by simp⟩
    intro op hop; simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl
    · trivial
    · simp only [tpEvalIdx, ValidRomCoord]; exact ⟨trivial, hi, hj⟩
    · trivial
  · refine ⟨by simp [tpCount, tpProduct], fun n _ => ?_⟩
    have hlt : n % 2 < 2 := Nat.mod_lt _ (by omega)
    match hm : n % 2 with
    | 0 => simp [tpDecode, hm, tpEvalAddr]
    | 1 => simp [tpDecode, hm, tpEvalAddr]
    | _ + 2 => omega
  · refine ⟨by simp [tpCount, tpProduct], fun n hn => ?_⟩
    have ⟨_, _, hi, hins⟩ := tpDecode_bounds_1 512 _ 0 pos n (by simp) hn
    have hlt : n % 2 < 2 := Nat.mod_lt _ (by omega)
    match hm : n % 2 with
    | 0 =>
      simp only [hins, hm, List.length_cons, List.length_nil, Nat.reduceAdd,
                 List.getD, List.getElem?_cons_zero, Option.getD_some, tpEvalAddr]
      refine ⟨by simp, by simp, by simp, fun _ => Or.inr ⟨trivial, _, _, rfl, hi⟩⟩
    | 1 => simp [hins, hm, tpEvalAddr]
    | _ + 2 => omega

private theorem validBlock_tpPlan (start rem : Nat) (hbound : start + rem ≤ 128) :
    ∀ blk ∈ tpPlan start rem, ValidBlock blk := by
  induction rem generalizing start with
  | zero => exact validBlock_tpHead (start - 1)
  | succ rem ih =>
    intro blk hmem
    simp only [tpPlan, List.mem_append] at hmem
    rcases hmem with h | h
    · exact validBlock_tpPosition start (by omega) blk h
    · exact ih (start + 1) (by omega) blk h

private theorem romKind_beq_eq' {r1 r2 : RomKind} : instBEqRomKind.beq r1 r2 = true ↔ r1 = r2 := by
  cases r1 <;> cases r2 <;> decide

private theorem bank_beq_eq' {bk1 bk2 : Bank} : instBEqBank.beq bk1 bk2 = true ↔ bk1 = bk2 := by
  cases bk1 <;> cases bk2 <;> decide

private theorem addr_beq_eq' {a1 a2 : Addr} : (a1 == a2) = true ↔ a1 = a2 := by
  cases a1 <;> cases a2 <;> simp [BEq.beq, instBEqAddr.beq, romKind_beq_eq', bank_beq_eq']

private theorem tpTransaction_rom_congr_and_slots
    {rom1 rom2 : RomFn} (hrom : RomAgreeValid rom1 rom2)
    {blk : Block} (hblk : ValidBlock blk) {n : Nat} (hn : n < tpCount blk)
    {ram : RamState} (hram : ValidRamSlots ram)
    {tape : List Nat} (htape : ∀ t ∈ tape, t < 512) :
    let tx1 := tpTransaction (tpDecode blk n) ram rom1 tape
    let tx2 := tpTransaction (tpDecode blk n) ram rom2 tape
    tx1 = tx2 ∧ ValidRamSlots (ram.write tx1.dst tx1.val) := by
  rcases hblk with ⟨_, hdec⟩
  have hdecN := hdec n hn
  generalize hdecEq : tpDecode blk n = dec at hdecN ⊢
  rcases dec with ⟨ins, env⟩
  rcases hdecN with ⟨hargsValid, hembed, htokDst, hwinDst⟩
  have hevalArgs : tpEvalArgs ins.args env ram rom1 tape = tpEvalArgs ins.args env ram rom2 tape := by
    unfold tpEvalArgs
    apply List.map_congr_left
    intro op hop
    have hv := hargsValid op hop
    cases op with
    | imm v => rfl
    | idx e => rfl
    | addr ae =>
      cases ae with
      | rom k e r c =>
        simp only [tpEvalAddr, tpRead]
        exact congrArg (some (Addr.rom k (tpEvalIdx env e) (tpEvalIdx env r) (tpEvalIdx env c)), ·)
          (hrom k (tpEvalIdx env e) (tpEvalIdx env r) (tpEvalIdx env c) hv)
      | scalar _ => rfl
      | idx1 bk _ => cases bk <;> rfl
      | idx2 _ _ _ => rfl
      | idx3 _ _ _ _ => rfl
  have htxEq : tpTransaction (ins, env) ram rom1 tape = tpTransaction (ins, env) ram rom2 tape := by
    unfold tpTransaction
    dsimp only
    rw [hevalArgs]
    cases hop : ins.op with
    | embed =>
      have ⟨hargsEq, hi⟩ := hembed hop
      have htok : (tpEvalArgs ins.args env ram rom2 tape).getD 0 (none, 0) =
                  (some (.scalar .token), ram (.scalar .token)) := by
        simp [hargsEq, tpEvalArgs, tpEvalAddr, tpRead]
      have hcol : (tpEvalArgs ins.args env ram rom2 tape).getD 1 (none, 0) =
                  (none, Int.ofNat env.i) := by
        simp [hargsEq, tpEvalArgs, tpEvalIdx]
      simp only [htok, hcol, tpRead]
      have htokNat : (ram (.scalar .token)).toNat < 512 := by
        have := hram.1; omega
      have hcolNat : (Int.ofNat env.i).toNat = env.i := rfl
      rw [hcolNat]
      have hromEq := hrom .emb 0 (ram (.scalar .token)).toNat env.i ⟨rfl, htokNat, hi⟩
      rw [hromEq]
    | lut =>
      simp only [tpRead]
      let idx := (max 0 (min 4096 ((tpEvalArgs ins.args env ram rom2 tape).getD 0 (none, 0)).2)).toNat
      have hle : idx ≤ 4096 := by omega
      have hromEq := hrom .exp 0 0 idx ⟨rfl, rfl, hle⟩
      exact congrArg (fun v => { op := Op.lut, args := tpEvalArgs ins.args env ram rom2 tape ++ [(some (Addr.rom RomKind.exp 0 0 idx), v)], dst := tpEvalAddr env ins.dst, val := v : Transaction }) hromEq
    | _ => rfl
  refine ⟨htxEq, ?_⟩
  let tx := tpTransaction (ins, env) ram rom1 tape
  have hdstEq : tx.dst = tpEvalAddr env ins.dst := by
    change (tpTransaction (ins, env) ram rom1 tape).dst = tpEvalAddr env ins.dst
    unfold tpTransaction; dsimp only; cases ins.op <;> rfl
  constructor
  · -- token slot preserved
    by_cases htok : tpEvalAddr env ins.dst = .scalar .token
    · have ⟨hop, hargsEq⟩ := htokDst htok
      have hval : tx.val = Int.ofNat (tape.getD env.pos 0) := by
        change (tpTransaction (ins, env) ram rom1 tape).val = _
        simp [tpTransaction, hop, hargsEq, tpEvalArgs, tpEvalAddr, tpRead, tpValue, tpEvalIdx]
      have hwrite : ram.write tx.dst tx.val (.scalar .token) = tx.val := by
        simp [RamState.write, hdstEq, htok, addr_beq_eq']
      rw [hwrite, hval]
      have hget : tape.getD env.pos 0 < 512 := by
        unfold List.getD
        cases hgetOpt : tape[env.pos]? with
        | none => decide
        | some v => exact htape v (List.mem_of_getElem? hgetOpt)
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hget⟩
    · have hne : ((.scalar .token : Addr) == tx.dst) = false := by
        rw [hdstEq]
        cases hbeq : ((.scalar .token : Addr) == tpEvalAddr env ins.dst)
        · rfl
        · exfalso; exact htok (addr_beq_eq'.mp hbeq).symm
      have hpres : ram.write tx.dst tx.val (.scalar .token) = ram (.scalar .token) := by
        simp [RamState.write, hne]
      rw [hpres]; exact hram.1
  · -- winner slot preserved
    by_cases hwin : tpEvalAddr env ins.dst = .scalar .winner
    · have hwrite : ram.write tx.dst tx.val (.scalar .winner) = tx.val := by
        simp [RamState.write, hdstEq, hwin, addr_beq_eq']
      rw [hwrite]
      rcases hwinDst hwin with ⟨hop, hargsEq⟩ | ⟨hop, a, b, hargsEq, hi⟩
      · have hval : tx.val = 0 := by
          change (tpTransaction (ins, env) ram rom1 tape).val = 0
          simp [tpTransaction, hop, hargsEq, tpEvalArgs, tpValue]
        rw [hval]; omega
      · have hval : tx.val =
            if ((tpEvalArgs [a, b, .idx .varI, .addr (.scalar .winner)] env ram rom1 tape).getD 0 (none, 0)).2 >
               ((tpEvalArgs [a, b, .idx .varI, .addr (.scalar .winner)] env ram rom1 tape).getD 1 (none, 0)).2
            then Int.ofNat env.i
            else ram (.scalar .winner) := by
          change (tpTransaction (ins, env) ram rom1 tape).val = _
          simp [tpTransaction, hop, hargsEq, tpValue, tpEvalArgs, tpEvalIdx, tpEvalAddr, tpRead]
        rw [hval]
        split
        · exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hi⟩
        · exact hram.2
    · have hne : ((.scalar .winner : Addr) == tx.dst) = false := by
        rw [hdstEq]
        cases hbeq : ((.scalar .winner : Addr) == tpEvalAddr env ins.dst)
        · rfl
        · exfalso; exact hwin (addr_beq_eq'.mp hbeq).symm
      have hpres : ram.write tx.dst tx.val (.scalar .winner) = ram (.scalar .winner) := by
        simp [RamState.write, hne]
      rw [hpres]; exact hram.2

private theorem tpRunBlockAux_rom_congr
    {rom1 rom2 : RomFn} (hrom : RomAgreeValid rom1 rom2)
    {blk : Block} (hblk : ValidBlock blk)
    {tape : List Nat} (htape : ∀ t ∈ tape, t < 512)
    (rem : Nat) (hrem : rem ≤ tpCount blk)
    {ram : RamState} (hram : ValidRamSlots ram) :
    tpRunBlockAux blk rom1 tape rem ram = tpRunBlockAux blk rom2 tape rem ram ∧
    ValidRamSlots (tpRunBlockAux blk rom1 tape rem ram) := by
  induction rem generalizing ram with
  | zero => exact ⟨rfl, hram⟩
  | succ rem ih =>
    have hn : tpCount blk - (rem + 1) < tpCount blk := by omega
    have ⟨htxEq, hram'⟩ := tpTransaction_rom_congr_and_slots hrom hblk hn hram htape
    simp only [tpRunBlockAux]
    have ⟨heq, hslots⟩ := ih (by omega) hram'
    rw [← htxEq]
    exact ⟨heq, hslots⟩

private theorem tpRunPlan_rom_congr
    {rom1 rom2 : RomFn} (hrom : RomAgreeValid rom1 rom2)
    {plan : List Block} (hplan : ∀ blk ∈ plan, ValidBlock blk)
    {tape : List Nat} (htape : ∀ t ∈ tape, t < 512)
    {ram : RamState} (hram : ValidRamSlots ram) :
    tpRunPlan plan ram rom1 tape = tpRunPlan plan ram rom2 tape ∧
    ValidRamSlots (tpRunPlan plan ram rom1 tape) := by
  induction plan generalizing ram with
  | nil => exact ⟨rfl, hram⟩
  | cons blk rest ih =>
    have hblk := hplan blk (by simp)
    have hrest : ∀ b ∈ rest, ValidBlock b := fun b hb => hplan b (by simp [hb])
    have ⟨hblkEq, hram'⟩ := tpRunBlockAux_rom_congr hrom hblk htape (tpCount blk) (Nat.le_refl _) hram
    simp only [tpRunPlan, List.foldl]
    have ⟨heq, hslots⟩ := ih hrest hram'
    rw [← hblkEq]
    exact ⟨heq, hslots⟩

/-- **Pure-Lean ROM Congruence for `tpGreedy`**:
    Any two `RomFn`s agreeing on all `ValidRomCoord` produce identical greedy next-token
    predictions for every legal prompt (`tape.length ≤ 128`, every token `< 512`). -/
theorem tpGreedy_rom_congr {rom1 rom2 : RomFn} (hrom : RomAgreeValid rom1 rom2)
    {tape : List Nat} (hlen : tape.length ≤ tpContext) (htape : ∀ t ∈ tape, t < 512) :
    tpGreedy rom1 tape = tpGreedy rom2 tape := by
  have hplan := validBlock_tpPlan 0 tape.length (by simp [tpContext] at hlen; omega)
  have ⟨hrun, _⟩ := tpRunPlan_rom_congr hrom hplan htape validRamSlots_empty
  unfold tpGreedy tpRead
  rw [hrun]

/-- Reachable service invariant for pure-Lean ROM congruence along `tpCycle`. -/
private structure ValidSvc (s : ServiceState) : Prop where
  planTapeLen : s.plan ≠ [] → s.tape.length ≤ tpContext
  tapeToks    : ∀ t ∈ s.tape, t < 512
  cachedLe    : s.cached ≤ s.tape.length
  ramSlots    : ValidRamSlots s.ram
  planValid   : ∀ blk ∈ s.plan, ValidBlock blk
  idxLt       : ∀ blk rest, s.plan = blk :: rest → s.index < tpCount blk
  txnValid    : ∀ blk rest, s.plan = blk :: rest → s.age ≠ 0 →
                  ∃ tx, s.txn = some tx ∧ ValidRamSlots (s.ram.write tx.dst tx.val)

private theorem validSvc_tpReset : ValidSvc tpReset :=
  { planTapeLen := by simp [tpReset]
    tapeToks    := by simp [tpReset]
    cachedLe    := by decide
    ramSlots    := validRamSlots_empty
    planValid   := by simp [tpReset]
    idxLt       := by simp [tpReset]
    txnValid    := by simp [tpReset] }

private theorem tpEngine_rom_congr {rom1 rom2 : RomFn} (hrom : RomAgreeValid rom1 rom2)
    {s : ServiceState} (hs : ValidSvc s) :
    tpEngine rom1 s = tpEngine rom2 s ∧
    ValidSvc (tpEngine rom1 s).1 ∧
    (∀ tape ans, (tpEngine rom1 s).2.2 = some (tape, ans) →
      tape.length ≤ tpContext ∧ ∀ t ∈ tape, t < 512) := by
  cases hplan : s.plan with
  | nil =>
    refine ⟨by simp [tpEngine, hplan], ?_, by simp [tpEngine, hplan]⟩
    simpa [tpEngine, hplan] using hs
  | cons blk rest =>
    have hneNil : s.plan ≠ [] := by simp [hplan]
    have htapeLen : s.tape.length ≤ tpContext := hs.planTapeLen hneNil
    have hblk := hs.planValid blk (by simp [hplan])
    have hrestValid : ∀ b ∈ rest, ValidBlock b := fun b hb => hs.planValid b (by simp [hplan, hb])
    have hidx := hs.idxLt blk rest hplan
    have htxEqAndSlots :
        (if s.age == 0 then tpTransaction (tpDecode blk s.index) s.ram rom1 s.tape
         else s.txn.getD { op := .copy, args := [], dst := .scalar .a, val := 0 }) =
        (if s.age == 0 then tpTransaction (tpDecode blk s.index) s.ram rom2 s.tape
         else s.txn.getD { op := .copy, args := [], dst := .scalar .a, val := 0 }) ∧
        ValidRamSlots (s.ram.write
          (if s.age == 0 then tpTransaction (tpDecode blk s.index) s.ram rom1 s.tape
           else s.txn.getD { op := .copy, args := [], dst := .scalar .a, val := 0 }).dst
          (if s.age == 0 then tpTransaction (tpDecode blk s.index) s.ram rom1 s.tape
           else s.txn.getD { op := .copy, args := [], dst := .scalar .a, val := 0 }).val) := by
      by_cases hage : s.age == 0
      · simp only [hage, ↓reduceIte]
        exact tpTransaction_rom_congr_and_slots hrom hblk hidx hs.ramSlots hs.tapeToks
      · simp only [hage, Bool.false_eq_true, ↓reduceIte]
        have hne : s.age ≠ 0 := by simpa using hage
        rcases hs.txnValid blk rest hplan hne with ⟨tx, htxSome, htxSlots⟩
        simp [htxSome, htxSlots]
    rcases htxEqAndSlots with ⟨htxEq, hram'⟩
    have hengEq : tpEngine rom1 s = tpEngine rom2 s := by
      unfold tpEngine
      rw [hplan]
      dsimp only
      rw [htxEq]
      simp [tpRead]
    refine ⟨hengEq, ?_, ?_⟩
    · unfold tpEngine
      rw [hplan]
      dsimp only
      generalize htxDef : (if s.age == 0 then tpTransaction (tpDecode blk s.index) s.ram rom1 s.tape
                           else s.txn.getD { op := .copy, args := [], dst := .scalar .a, val := 0 }) = tx at hram' ⊢
      by_cases hlast : (s.age == tpSlot tx.op - 1) = true
      · simp only [hlast, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hdone : (true && (s.index + 1 == tpCount blk) && rest.isEmpty) = true
        · simp only [hdone, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hrestEmpty : rest = [] := by
            have : rest.isEmpty = true := by revert hdone; cases rest <;> simp
            cases rest <;> simp at this ⊢
          have hendT : (s.index + 1 == tpCount blk) = true := by
            revert hdone; cases (s.index + 1 == tpCount blk) <;> simp
          have hwinLt : (tpRead (.scalar .winner) (s.ram.write tx.dst tx.val) rom1 s.tape).toNat < 512 := by
            simp only [tpRead]; have := hram'.2; omega
          refine
            { planTapeLen := by simp [tpReply, hendT, hrestEmpty]
              tapeToks    := by
                intro t ht
                simp only [tpReply, List.mem_append, List.mem_singleton] at ht
                rcases ht with h | rfl
                · exact hs.tapeToks t h
                · exact hwinLt
              cachedLe    := by simp [tpReply]
              ramSlots    := hram'
              planValid   := by simp [tpReply, hendT, hrestEmpty]
              idxLt       := by simp [tpReply, hendT, hrestEmpty]
              txnValid    := by simp [tpReply, hendT, hrestEmpty] }
        · simp only [hdone, Bool.not_false, ↓reduceIte]
          refine
            { planTapeLen := fun _ => by by_cases hage0 : s.age == 0 <;> simp [hage0, htapeLen]
              tapeToks    := by
                by_cases hage0 : s.age == 0
                · simp only [hage0, ↓reduceIte]; exact hs.tapeToks
                · simp only [hage0, Bool.false_eq_true, ↓reduceIte]; exact hs.tapeToks
              cachedLe    := by by_cases hage0 : s.age == 0 <;> simp [hage0, hs.cachedLe]
              ramSlots    := hram'
              planValid   := by
                intro b hb
                by_cases hend : (s.index + 1 == tpCount blk) = true
                · simp only [hend, ↓reduceIte] at hb; exact hrestValid b hb
                · simp only [hend, Bool.false_eq_true, ↓reduceIte] at hb
                  exact hs.planValid b (by rw [hplan]; exact hb)
              idxLt       := by
                intro b rs hrs
                by_cases hend : (s.index + 1 == tpCount blk) = true
                · simp only [hend, ↓reduceIte] at hrs ⊢
                  subst hrs; exact (hrestValid b (by simp)).1
                · simp only [hend, Bool.false_eq_true, ↓reduceIte] at hrs ⊢
                  injection hrs with h1 h2; subst h1; subst h2
                  have hne : s.index + 1 ≠ tpCount blk := by simpa using hend
                  omega
              txnValid    := by intro _ _ _ hne; exact absurd rfl hne }
      · simp only [hlast, Bool.not_false, ↓reduceIte]
        by_cases hage0 : s.age == 0
        · simp only [hage0, ↓reduceIte]
          refine
            { planTapeLen := fun _ => htapeLen
              tapeToks    := hs.tapeToks
              cachedLe    := hs.cachedLe
              ramSlots    := hs.ramSlots
              planValid   := fun b hb => hs.planValid b (by rw [hplan]; exact hb)
              idxLt       := fun b rs hrs => by
                dsimp only at hrs
                injection hrs with h1 h2; subst h1; subst h2; exact hidx
              txnValid    := fun _ _ _ _ => ⟨tx, rfl, hram'⟩ }
        · simp only [hage0, Bool.false_eq_true, ↓reduceIte]
          have hne : s.age ≠ 0 := by simpa using hage0
          rcases hs.txnValid blk rest hplan hne with ⟨tx0, htx0, hslots0⟩
          refine
            { planTapeLen := fun _ => htapeLen
              tapeToks    := hs.tapeToks
              cachedLe    := hs.cachedLe
              ramSlots    := hs.ramSlots
              planValid   := fun b hb => hs.planValid b hb
              idxLt       := fun b rs hrs => by
                dsimp only at hrs
                rw [hplan] at hrs
                injection hrs with h1 h2; subst h1; subst h2; exact hidx
              txnValid    := fun _ _ _ _ => ⟨tx0, htx0, hslots0⟩ }
    · intro tape ans hcom
      unfold tpEngine at hcom
      rw [hplan] at hcom
      dsimp only at hcom
      generalize (if s.age == 0 then tpTransaction (tpDecode blk s.index) s.ram rom1 s.tape
                  else s.txn.getD { op := .copy, args := [], dst := .scalar .a, val := 0 }) = tx at hcom
      by_cases hlast : (s.age == tpSlot tx.op - 1) = true
      · simp only [hlast, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcom
        by_cases hdone : (true && (s.index + 1 == tpCount blk) && rest.isEmpty) = true
        · simp only [hdone, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcom
          injection hcom with hpair
          injection hpair with h1 _
          subst h1
          exact ⟨htapeLen, hs.tapeToks⟩
        · simp only [hdone, Bool.not_false, ↓reduceIte] at hcom
          cases hcom
      · simp only [hlast, Bool.not_false, ↓reduceIte] at hcom
        cases hcom

private theorem tpDispatch_rom_congr {rom1 rom2 : RomFn} (hrom : RomAgreeValid rom1 rom2)
    (packet : Option (List Nat)) (edge : Nat) {s : ServiceState} (hs : ValidSvc s) :
    tpDispatch rom1 packet edge s = tpDispatch rom2 packet edge s ∧
    ValidSvc (tpDispatch rom1 packet edge s).1 ∧
    (∀ tape ans, (tpDispatch rom1 packet edge s).2.2 = some (tape, ans) →
      tape.length ≤ tpContext ∧ ∀ t ∈ tape, t < 512) := by
  unfold tpDispatch
  dsimp only
  have hvalidReply : ∀ k tok (st : ServiceState), ValidSvc st → ValidSvc (tpReply k tok st) := by
    intro k tok st hst
    exact { planTapeLen := hst.planTapeLen, tapeToks := hst.tapeToks, cachedLe := hst.cachedLe,
            ramSlots := hst.ramSlots, planValid := hst.planValid, idxLt := hst.idxLt, txnValid := hst.txnValid }
  cases hop : tpKind packet with
  | some cmd =>
    cases cmd with
    | clear =>
      by_cases htok : (tpToken packet == 0) = true
      · simp only [htok, ↓reduceIte]
        refine ⟨trivial, hvalidReply _ _ _ ?_, by simp⟩
        exact { planTapeLen := by simp [tpReset], tapeToks := by simp [tpReset], cachedLe := by simp [tpReset],
                ramSlots := validRamSlots_empty, planValid := by simp [tpReset],
                idxLt := by simp [tpReset], txnValid := by simp [tpReset] }
      · simp only [htok, Bool.false_eq_true, ↓reduceIte]
        by_cases hbusy : (!s.plan.isEmpty) = true
        · simp only [hbusy, ↓reduceIte]; exact tpEngine_rom_congr hrom hs
        · simp only [hbusy, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, hvalidReply _ _ _ hs, by simp⟩
    | malformed =>
      by_cases hbusy : (!s.plan.isEmpty) = true
      · simp only [hbusy, ↓reduceIte]; exact tpEngine_rom_congr hrom hs
      · simp only [hbusy, Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, hvalidReply _ _ _ hs, by simp⟩
    | append =>
      by_cases hbusy : (!s.plan.isEmpty) = true
      · simp only [hbusy, ↓reduceIte]; exact tpEngine_rom_congr hrom hs
      · simp only [hbusy, Bool.false_eq_true, ↓reduceIte]
        by_cases hok : tpToken packet < 512 ∧ s.tape.length < tpContext
        · have hcond : (decide (tpToken packet < 512) && decide (s.tape.length < tpContext)) = true := by
            simp [hok.1, hok.2]
          simp only [hcond, ↓reduceIte]
          have hplanEmpty : s.plan = [] := by
            cases hp : s.plan with | nil => rfl | cons _ _ => simp [hp] at hbusy
          refine ⟨trivial, hvalidReply _ _ _ ?_, by simp⟩
          exact
            { planTapeLen := by simp [hplanEmpty]
              tapeToks    := by
                intro t ht; simp only [List.mem_append, List.mem_singleton] at ht
                rcases ht with h | rfl
                · exact hs.tapeToks t h
                · exact hok.1
              cachedLe    := by simp; have := hs.cachedLe; omega
              ramSlots    := hs.ramSlots
              planValid   := by simp [hplanEmpty]
              idxLt       := by simp [hplanEmpty]
              txnValid    := by simp [hplanEmpty] }
        · have hcond : (decide (tpToken packet < 512) && decide (s.tape.length < tpContext)) = false := by
            cases hc : (decide (tpToken packet < 512) && decide (s.tape.length < tpContext))
            · rfl
            · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hok hc
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, hvalidReply _ _ _ hs, by simp⟩
    | step =>
      by_cases hbusy : (!s.plan.isEmpty) = true
      · simp only [hbusy, ↓reduceIte]; exact tpEngine_rom_congr hrom hs
      · simp only [hbusy, Bool.false_eq_true, ↓reduceIte]
        by_cases hok : (tpToken packet == 0) = true ∧ (!s.tape.isEmpty) = true ∧ s.tape.length ≤ tpContext
        · have hcond : (tpToken packet == 0 && !s.tape.isEmpty && decide (s.tape.length ≤ tpContext)) = true := by
            simp [hok.1, hok.2.1, hok.2.2]
          simp only [hcond, ↓reduceIte]
          have hlenLe : s.tape.length ≤ tpContext := hok.2.2
          have hstartLe : s.cached ≤ s.tape.length := hs.cachedLe
          have hplanV : ∀ blk ∈ tpPlan s.cached (s.tape.length - s.cached), ValidBlock blk :=
            validBlock_tpPlan s.cached (s.tape.length - s.cached) (by simp [tpContext] at hlenLe; omega)
          refine ⟨trivial, ?_, by simp⟩
          exact
            { planTapeLen := fun _ => hlenLe
              tapeToks    := hs.tapeToks
              cachedLe    := hs.cachedLe
              ramSlots    := hs.ramSlots
              planValid   := hplanV
              idxLt       := fun blk rest h => by dsimp only at h; exact (hplanV blk (by rw [h]; exact List.mem_cons_self)).1
              txnValid    := fun _ _ _ hne => absurd rfl hne }
        · have hcond : (tpToken packet == 0 && !s.tape.isEmpty && decide (s.tape.length ≤ tpContext)) = false := by
            cases hc : (tpToken packet == 0 && !s.tape.isEmpty && decide (s.tape.length ≤ tpContext))
            · rfl
            · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              exact hok ⟨hc.1.1, hc.1.2, hc.2⟩
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, hvalidReply _ _ _ hs, by simp⟩
  | none =>
    by_cases hbusy : (!s.plan.isEmpty) = true
    · simp only [hbusy, ↓reduceIte]; exact tpEngine_rom_congr hrom hs
    · simp only [hbusy, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, hs, by simp⟩

private theorem tpCycle_rom_congr {rom1 rom2 : RomFn} (hrom : RomAgreeValid rom1 rom2)
    (pins : Bool × Bool) (edge : Nat) {s : ServiceState} (hs : ValidSvc s) :
    tpCycle pins edge rom1 s = tpCycle pins edge rom2 s ∧
    ValidSvc (tpCycle pins edge rom1 s).1 ∧
    (∀ tape ans, (tpCycle pins edge rom1 s).2.2 = some (tape, ans) →
      tape.length ≤ tpContext ∧ ∀ t ∈ tape, t < 512) := by
  unfold tpCycle
  by_cases hrst : (!pins.1) = true
  · simp only [hrst, ↓reduceIte]
    exact ⟨trivial, validSvc_tpReset, by simp⟩
  · simp only [hrst, Bool.false_eq_true, ↓reduceIte]
    by_cases htx : s.tx.isSome = true
    · simp only [htx, ↓reduceIte]
      refine ⟨trivial, ?_, by simp⟩
      exact { planTapeLen := hs.planTapeLen, tapeToks := hs.tapeToks, cachedLe := hs.cachedLe,
              ramSlots := hs.ramSlots, planValid := hs.planValid, idxLt := hs.idxLt, txnValid := hs.txnValid }
    · simp only [htx, Bool.false_eq_true, ↓reduceIte]
      have hs1 : ValidSvc { s with rx := tpRx pins.2 s.rx,
                                   partial_ := (tpPacket s.rx.byte s.partial_).2 } :=
        { planTapeLen := hs.planTapeLen, tapeToks := hs.tapeToks, cachedLe := hs.cachedLe,
          ramSlots := hs.ramSlots, planValid := hs.planValid, idxLt := hs.idxLt, txnValid := hs.txnValid }
      exact tpDispatch_rom_congr hrom (tpPacket s.rx.byte s.partial_).1 edge hs1

private theorem tpV2Matches_rom_congr_aux {rom1 rom2 : RomFn} (hrom : RomAgreeValid rom1 rom2)
    (pins : List (Bool × Bool)) (recs : List EdgeRecord) (edge : Nat)
    {s : ServiceState} (hs : ValidSvc s)
    (hm : tpV2Matches pins recs edge rom1 s) :
    tpV2Matches pins recs edge rom2 s := by
  induction pins generalizing recs edge s with
  | nil => exact hm
  | cons p rest ih =>
    have ⟨hcycEq, hs', hcomBounds⟩ := tpCycle_rom_congr hrom p edge hs
    unfold tpV2Matches at hm ⊢
    cases recs with
    | nil => exact hm
    | cons r rs =>
      dsimp only at hm ⊢
      rw [← hcycEq]
      rcases hm with ⟨htx, heff, hcom, htail⟩
      refine ⟨htx, heff, ?_, ih rs (edge + 1) hs' htail⟩
      cases hc : (tpCycle p edge rom1 s).2.2 with
      | none => trivial
      | some pair =>
        rcases pair with ⟨tape, ans⟩
        rw [hc] at hcom
        dsimp only at hcom ⊢
        have ⟨hlen, htoks⟩ := hcomBounds tape ans hc
        rw [← tpGreedy_rom_congr hrom hlen htoks]
        exact hcom

/-- **Pure-Lean ROM Congruence for `tpV2Matches`**:
    Any two `RomFn`s agreeing on all `ValidRomCoord` satisfy the exact same `tpV2Matches`
    predicate starting from `tpReset`. Uses ONLY standard Lean axioms. -/
theorem tpV2Matches_rom_congr {rom1 rom2 : RomFn} (hrom : RomAgreeValid rom1 rom2)
    (pins : List (Bool × Bool)) (recs : List EdgeRecord) (edge : Nat)
    (hm : tpV2Matches pins recs edge rom1 tpReset) :
    tpV2Matches pins recs edge rom2 tpReset :=
  tpV2Matches_rom_congr_aux hrom pins recs edge validSvc_tpReset hm

/-- **Transfer from Fitted-Netlist ROM to Independently Pinned Public Trained ROM**:
    Composes `netlistRomFn_eq_publicRomFn` (all 265,153 entries) with pure-Lean
    `tpV2Matches_rom_congr`. -/
theorem tpV2Matches_netlist_to_public
    (pins : List (Bool × Bool)) (recs : List EdgeRecord) (edge : Nat)
    (hm : tpV2Matches pins recs edge netlistRomFn tpReset) :
    tpV2Matches pins recs edge publicRomFn tpReset :=
  tpV2Matches_rom_congr netlistRomFn_eq_publicRomFn pins recs edge hm

/-! ## Verified HashMap-Accelerated Evaluator for `Spec.tpGreedy` -/

private def romKindTag : RomKind → UInt64
  | .emb => 0 | .an => 1 | .wq => 2 | .wk => 3 | .wv => 4 | .wo => 5
  | .fn => 6 | .w1 => 7 | .w2 => 8 | .w3 => 9 | .final => 10
  | .cos => 11 | .sin => 12 | .exp => 13

private def bankTag : Bank → UInt64
  | .token => 0 | .ss => 1 | .den => 2 | .a => 3 | .b => 4 | .c => 5 | .e => 6
  | .best => 7 | .winner => 8 | .x => 9 | .n => 10 | .q => 11 | .k => 12
  | .v => 13 | .out => 14 | .gate => 15 | .up => 16 | .att => 17 | .max => 18
  | .sum => 19 | .logit => 20 | .score => 21 | .prob => 22 | .kc => 23
  | .vc => 24 | .tape => 25

instance : Hashable Addr where
  hash
    | .rom k e r c => mixHash 1 (mixHash (romKindTag k) (mixHash (hash e) (mixHash (hash r) (hash c))))
    | .scalar bk => mixHash 2 (bankTag bk)
    | .idx1 bk i => mixHash 3 (mixHash (bankTag bk) (hash i))
    | .idx2 bk i j => mixHash 4 (mixHash (bankTag bk) (mixHash (hash i) (hash j)))
    | .idx3 bk e p i => mixHash 5 (mixHash (bankTag bk) (mixHash (hash e) (mixHash (hash p) (hash i))))

instance : LawfulBEq RomKind where
  eq_of_beq {r1 r2} h := by cases r1 <;> cases r2 <;> first | rfl | cases h
  rfl {r1} := by cases r1 <;> rfl

instance : LawfulBEq Bank where
  eq_of_beq {bk1 bk2} h := by cases bk1 <;> cases bk2 <;> first | rfl | cases h
  rfl {bk1} := by cases bk1 <;> rfl

private theorem romKind_beq_eq {r1 r2 : RomKind} : instBEqRomKind.beq r1 r2 = true ↔ r1 = r2 := by
  cases r1 <;> cases r2 <;> decide

private theorem bank_beq_eq {bk1 bk2 : Bank} : instBEqBank.beq bk1 bk2 = true ↔ bk1 = bk2 := by
  cases bk1 <;> cases bk2 <;> decide

instance : LawfulBEq Addr where
  eq_of_beq {a1 a2} h := by
    cases a1 <;> cases a2 <;> simp_all [BEq.beq, instBEqAddr.beq, romKind_beq_eq, bank_beq_eq]
  rfl {a1} := by
    cases a1 <;> simp [BEq.beq, instBEqAddr.beq, romKind_beq_eq, bank_beq_eq]

/-- Represent a `RamState` backed by a `Std.HashMap Addr Int`. -/
def mapToRam (m : Std.HashMap Addr Int) : RamState :=
  fun a => m.getD a 0

theorem mapToRam_empty : mapToRam (∅ : Std.HashMap Addr Int) = RamState.empty := by
  funext a
  simp [mapToRam, RamState.empty]

theorem mapToRam_insert (m : Std.HashMap Addr Int) (a : Addr) (v : Int) :
    mapToRam (m.insert a v) = (mapToRam m).write a v := by
  funext x
  simp only [mapToRam, RamState.write, Std.HashMap.getD_insert]
  by_cases h : a == x
  · have h' : x == a := by
      have := eq_of_beq h
      subst this; exact beq_self_eq_true _
    simp [h, h']
  · have h' : (x == a) = false := by
      cases hx : (x == a)
      · rfl
      · exfalso; apply h
        have := eq_of_beq hx
        subst this; exact beq_self_eq_true _
    simp [h, h']

def tpRunBlockFastAux (block : Block) (rom : RomFn) (tape : List Nat) :
    Nat → Std.HashMap Addr Int → Std.HashMap Addr Int
  | 0, m => m
  | rem + 1, m =>
    let tx := tpTransaction (tpDecode block (tpCount block - (rem + 1))) (mapToRam m) rom tape
    tpRunBlockFastAux block rom tape rem (m.insert tx.dst tx.val)

theorem tpRunBlockFastAux_eq (block : Block) (rom : RomFn) (tape : List Nat)
    (rem : Nat) (m : Std.HashMap Addr Int) :
    mapToRam (tpRunBlockFastAux block rom tape rem m) =
    tpRunBlockAux block rom tape rem (mapToRam m) := by
  induction rem generalizing m with
  | zero => rfl
  | succ rem ih =>
    simp only [tpRunBlockFastAux, tpRunBlockAux]
    rw [ih, mapToRam_insert]

def tpRunPlanFast (plan : List Block) (m : Std.HashMap Addr Int) (rom : RomFn) (tape : List Nat) :
    Std.HashMap Addr Int :=
  plan.foldl (fun acc b => tpRunBlockFastAux b rom tape (tpCount b) acc) m

theorem tpRunPlanFast_eq (plan : List Block) (m : Std.HashMap Addr Int) (rom : RomFn) (tape : List Nat) :
    mapToRam (tpRunPlanFast plan m rom tape) = tpRunPlan plan (mapToRam m) rom tape := by
  induction plan generalizing m with
  | nil => rfl
  | cons blk bs ih =>
    change mapToRam (tpRunPlanFast bs (tpRunBlockFastAux blk rom tape (tpCount blk) m) rom tape) =
           tpRunPlan bs (tpRunBlockAux blk rom tape (tpCount blk) (mapToRam m)) rom tape
    rw [ih, tpRunBlockFastAux_eq]

def tpGreedyFast (rom : RomFn) (tape : List Nat) : Nat :=
  let m := tpRunPlanFast (tpPlan 0 tape.length) ∅ rom tape
  (m.getD (.scalar .winner) 0).toNat

theorem tpGreedyFast_eq_tpGreedy (rom : RomFn) (tape : List Nat) :
    tpGreedyFast rom tape = tpGreedy rom tape := by
  unfold tpGreedyFast tpGreedy tpRead
  have h := congrFun (tpRunPlanFast_eq (tpPlan 0 tape.length) ∅ rom tape) (.scalar .winner)
  rw [mapToRam_empty] at h
  simpa [mapToRam] using congrArg Int.toNat h

/-- **End-to-End Public-ROM Golden Token Verification**:
    Evaluating the exact Lean reference transformer `Spec.tpGreedy` directly on
    `publicRomFn` (independently pinned from `rom-inputs.lisp`) reproduces the exact
    golden tokens verified on the Tang Mega FPGA and in ACL2! -/
theorem tpGreedy_publicRomFn_golden_tokens :
    tpGreedy publicRomFn [1] = 403 ∧
    tpGreedy publicRomFn [1, 403] = 407 ∧
    tpGreedy publicRomFn [1, 403, 407, 261] = 378 := by
  rw [← tpGreedyFast_eq_tpGreedy, ← tpGreedyFast_eq_tpGreedy, ← tpGreedyFast_eq_tpGreedy]
  native_decide

/-- **End-to-End Hardware-ROM Golden Token Verification**:
    Follows immediately from `tpGreedy_publicRomFn_golden_tokens` and `tpGreedy_rom_congr`
    + `netlistRomFn_eq_publicRomFn`! -/
theorem tpGreedy_netlistRomFn_golden_tokens :
    tpGreedy netlistRomFn [1] = 403 ∧
    tpGreedy netlistRomFn [1, 403] = 407 ∧
    tpGreedy netlistRomFn [1, 403, 407, 261] = 378 := by
  have h1 := tpGreedy_rom_congr netlistRomFn_eq_publicRomFn (tape := [1]) (by decide) (by decide)
  have h2 := tpGreedy_rom_congr netlistRomFn_eq_publicRomFn (tape := [1, 403]) (by decide) (by decide)
  have h3 := tpGreedy_rom_congr netlistRomFn_eq_publicRomFn (tape := [1, 403, 407, 261]) (by decide) (by decide)
  rw [h1, h2, h3]
  exact tpGreedy_publicRomFn_golden_tokens

end Stories260k.Proof.RomBinding
