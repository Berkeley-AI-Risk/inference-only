/-
  Same-edge nonblocking-assignment (NBA) regression theorem, analogous to
  `evidence/stories260k-fit14/replay/nonblocking-check/check.lsp`.

  Constructs a small structural `Netlist` containing:
  1. A two-stage shift register `a <= d; b <= a;` (two `DFFRE`s on `core_clk`),
  2. An incrementing write pointer `idx <= idx + 1` writing `val = 2` into
     `RAM16SDP4` at pre-edge address `idx = 0` (`mem[idx] <= 2`).

  On one rising edge from `(a=0, b=0, idx=0, mem[0]=0, mem[1]=4)` with `d=1`:
  - Correct Verilog NBA semantics (and our Lean `Netlist.evalObservedRise`) yield
    `(b = 0, mem[0] = 2)` (matching patched ACL2 8.7 `(0 2)` and Icarus Verilog).
  - Buggy blocking-assignment translation (stock ACL2 8.7 VL) collapsed the shift
    register and incremented `idx` before writing, yielding `(1, 4)`.
-/

import Stories260k.Netlist

namespace Stories260k.Proof.NonblockingRegression

open Stories260k
open Stories260k.Netlist

/-- Wire indices:
    0: d, 1: vcc, 2: gnd,
    3: a_q, 4: b_q,
    5: idx_q, 6: idx_next (= ~idx_q),
    7..10: ram_do[0..3],
    11: val0 (=0), 12: val1 (=1)  => di = 4'b0010 = 2. -/
def nbaRegressionNetlist : Netlist :=
  { numWires := 13
    inputWires := #[("d", 0)]
    combCells := #[
      .vcc 1,
      .gnd 2,
      .inv 6 5,             -- idx_next = ~idx_q (0 -> 1)
      .ram16Rd 0 #[7, 8, 9, 10] #[2, 2, 2, 2]  -- combinational read at RAD = 0
    ]
    dffs := #[
      { name := "a",   kind := .dffre, initVal := false, q := 3, d := 0, ce := 1, ctrl := 2 },
      { name := "b",   kind := .dffre, initVal := false, q := 4, d := 3, ce := 1, ctrl := 2 },
      { name := "idx", kind := .dffre, initVal := false, q := 5, d := 6, ce := 1, ctrl := 2 }
    ]
    ram16s := #[
      -- Write di = 4'b0010 (= 2) at WAD = {0, 0, 0, idx_q}
      { name := "mem", wre := 1, wad := #[5, 2, 2, 2], di := #[2, 1, 2, 2] }
    ]
    proms := #[]
    sdpbs := #[]
    sdpx9bs := #[]
    dsps := #[] }

/-- Initial state: a=0, b=0, idx=0, mem[0]=0, mem[1]=4 (all other words 0). -/
def nbaInitState : CircuitState :=
  let mem0 := Array.replicate 64 Bit4.zero
  -- Set mem[1] = 4'b0100 (bit 2 of entry 1 => index 4*1 + 2 = 6)
  let mem1 := mem0.set! 6 Bit4.one
  { dffs := #[.zero, .zero, .zero]
    ram16s := #[mem1]
    promBps := #[]
    sdpbs := #[]
    sdpx9bs := #[]
    dsps := #[] }

/-- On one rising edge with `d = 1`:
    - `a` captures `1`,
    - `b` captures pre-edge `a = 0` (NOT post-edge `a = 1`!),
    - `idx` updates to `1`,
    - `mem` writes `2` to pre-edge `WAD = 0` (so `mem[0] = 2`, `mem[1]` remains `4`). -/
theorem nba_same_edge_preserves_pre_edge_values :
    let (st1, _preW, postW) := evalObservedRise nbaRegressionNetlist #[] nbaInitState #[(0, .one)]
    postW.getD 3 .x = .one ∧                                             -- a_q = 1
    postW.getD 4 .x = .zero ∧                                            -- b_q = 0 (NOT 1!)
    postW.getD 5 .x = .one ∧                                             -- idx_q = 1
    Bit4.bitsToOptionNat #[postW.getD 7 .x, postW.getD 8 .x, postW.getD 9 .x, postW.getD 10 .x] = some 2 ∧ -- mem[0] = 2
    Bit4.bitsToOptionNat (Primitives.ram16Read (st1.ram16s.getD 0 #[]) #[.one, .zero, .zero, .zero]) = some 4 := by
  decide +kernel

end Stories260k.Proof.NonblockingRegression
