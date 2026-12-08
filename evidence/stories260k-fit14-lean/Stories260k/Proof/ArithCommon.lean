/-
  Shared hardware status helpers for the 4 arithmetic submodule proofs
  (`RootUnit`, `MulUnit`, `ExpUnit`, `DivUnit`) directly inside `serviceNetlist`.
-/

import Stories260k.Proof.ConeEngine

namespace Stories260k.Proof.ArithCommon

open Stories260k Stories260k.Netlist Stories260k.Generated.Service Stories260k.Proof.ConeEngine

/-- Core controller status registers read by the arithmetic submodules (`busy`, `fault`, `pc`, `age`). -/
abbrev ctrl_busy_dff  : Nat := 1228
abbrev ctrl_fault_dff : Nat := 1229
abbrev ctrl_pc_dffs   : Array Nat := #[1237, 1236, 1235, 1234, 1233, 1232, 1231, 1230]
abbrev ctrl_age_dffs  : Array Nat := #[1287, 1243, 1242, 1241, 1240, 1239, 1238]

def coreStatusDffs : Array DffPinSpec := #[
  { idx := 1228, kind := .dffre, q := 93,   d := 94,   ce := 1193, ctrl := 56 },
  { idx := 1229, kind := .dffre, q := 2541, d := 5637, ce := 5216, ctrl := 56 },
  { idx := 1237, kind := .dffre, q := 1182, d := 2133, ce := 1188, ctrl := 56 },
  { idx := 1236, kind := .dffre, q := 2240, d := 2137, ce := 1188, ctrl := 56 },
  { idx := 1235, kind := .dffre, q := 1181, d := 2140, ce := 1188, ctrl := 56 },
  { idx := 1234, kind := .dffre, q := 2241, d := 2143, ce := 1188, ctrl := 56 },
  { idx := 1233, kind := .dffre, q := 2148, d := 2146, ce := 1188, ctrl := 56 },
  { idx := 1232, kind := .dffre, q := 2151, d := 2149, ce := 1188, ctrl := 56 },
  { idx := 1231, kind := .dffre, q := 2154, d := 2152, ce := 1188, ctrl := 56 },
  { idx := 1230, kind := .dffre, q := 2157, d := 2155, ce := 1188, ctrl := 56 },
  { idx := 1287, kind := .dffre, q := 768,  d := 5393, ce := 5637, ctrl := 56 },
  { idx := 1243, kind := .dffre, q := 769,  d := 2091, ce := 5394, ctrl := 56 },
  { idx := 1242, kind := .dffre, q := 2093, d := 2092, ce := 5394, ctrl := 56 },
  { idx := 1241, kind := .dffre, q := 2097, d := 2094, ce := 5394, ctrl := 56 },
  { idx := 1240, kind := .dffre, q := 2099, d := 2098, ce := 5394, ctrl := 56 },
  { idx := 1239, kind := .dffre, q := 2102, d := 2101, ce := 5394, ctrl := 56 },
  { idx := 1238, kind := .dffre, q := 2105, d := 2103, ce := 5394, ctrl := 56 },
]

theorem coreStatusDffs_valid : checkDffSpecs serviceNetlist coreStatusDffs = true := by native_decide

/-- Wire 278 (`n6_6`, async clear) is comb cell 33 = `.inv 278 1` (`!service_rst_n = rst`). -/
def wire278ConeIndices : Array Nat := #[33]
def wire278ConeCells : Array CombCell := #[.inv 278 1]
theorem wire278ConeValid : checkConeCells serviceNetlist wire278ConeIndices wire278ConeCells = true := by
  native_decide

theorem wire278_eq (st : CircuitState) (hsh : StateShape serviceNetlist st) (rstN rx : Bool) :
    (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rstN rx))).getD 278 .x =
      Bit4.ofBool (!rstN) := by
  have hw_1 := (service_seed_wires st hsh rstN rx).2.1
  have hCells := checkConeCells_sound serviceNetlist wire278ConeIndices wire278ConeCells
    serviceNetlist_ssa wire278ConeValid st (seedAll serviceNetlist st (svcInputs rstN rx))
    (seedAll_size _ _ _)
  unroll_cone_2state hCells
  exact hw_278

/-- Core status tuple needed by all 4 arithmetic units. -/
structure CoreStatus where
  busy  : Bool
  fault : Bool
  pc    : BitVec 8
  age   : BitVec 7
  deriving DecidableEq, Repr

def CoreStatusHw (st : CircuitState) (c : CoreStatus) : Prop :=
  st.dffs.getD ctrl_busy_dff .x = Bit4.ofBool c.busy ∧
  st.dffs.getD ctrl_fault_dff .x = Bit4.ofBool c.fault ∧
  dffBitsEq st ctrl_pc_dffs c.pc ∧
  dffBitsEq st ctrl_age_dffs c.age

/-- Exact PC membership predicates matching `schedule.svh`. -/
abbrev isRootPc (pc : BitVec 8) : Bool :=
  pc == 5#8 || pc == 62#8 || pc == 93#8

abbrev isLutPc (pc : BitVec 8) : Bool :=
  pc == 48#8 || pc == 76#8

abbrev isDivPc (pc : BitVec 8) : Bool :=
  pc == 8#8 || pc == 12#8 || pc == 16#8 || pc == 20#8 ||
  pc == 26#8 || pc == 27#8 || pc == 34#8 || pc == 35#8 ||
  pc == 45#8 || pc == 52#8 || pc == 55#8 || pc == 65#8 ||
  pc == 69#8 || pc == 73#8 || pc == 82#8 || pc == 86#8 || pc == 96#8

abbrev isMsubPc (pc : BitVec 8) : Bool :=
  pc == 23#8 || pc == 31#8

abbrev isMulPc (pc : BitVec 8) : Bool :=
  pc == 6#8 || pc == 7#8 || pc == 22#8 || pc == 24#8 ||
  pc == 30#8 || pc == 32#8 || pc == 44#8 || pc == 63#8 ||
  pc == 64#8 || pc == 78#8 || pc == 79#8 || pc == 81#8 ||
  pc == 94#8 || pc == 95#8

abbrev isMacPc (pc : BitVec 8) : Bool :=
  pc == 3#8 || pc == 4#8 || pc == 11#8 || pc == 15#8 ||
  pc == 19#8 || pc == 25#8 || pc == 33#8 || pc == 43#8 ||
  pc == 51#8 || pc == 54#8 || pc == 60#8 || pc == 61#8 ||
  pc == 68#8 || pc == 72#8 || pc == 85#8 || pc == 91#8 ||
  pc == 92#8 || pc == 99#8

abbrev isW10Pc (pc : BitVec 8) : Bool :=
  pc == 11#8 || pc == 15#8 || pc == 19#8 || pc == 54#8 ||
  pc == 68#8 || pc == 72#8 || pc == 85#8 || pc == 99#8

abbrev isMultiplyPc (pc : BitVec 8) : Bool :=
  isMulPc pc || isMacPc pc || isMsubPc pc

end Stories260k.Proof.ArithCommon
