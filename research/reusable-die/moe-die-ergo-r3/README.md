# Ergo decode die, revision 3

This synthesizable SystemVerilog die produces a share of one Ergo decode stream. Ergo has hidden width 8,192 and 64 layers. In a mixture-of-experts layer its router selects eight of 256 candidates. Eight tensor-parallel ranks hold rows of the matrix multiplications, so a selected expert uses all eight dies. The design also computes the shared expert. Each rank checks sealed weight pages, maintains its part of the encrypted attention key/value cache and exchanges authenticated collective records around the ring. The [card guide](../ergo-card/README.md) shows where these interfaces connect.

The [architecture guide](DESIGN.md) maps the decode stages to their RTL modules.

## Simulation and speed

**[M]** is a measurement in the stated simulation or tool flow. **[D]** is calculated from other quantities. **[G]** is an engineering assumption. Each row concerns one active decode stream.

| Configuration | Result | Evidence and scope |
|---|---:|---|
| [M] 16-bit non-expert rows, position 0, 64 layers | 2,186,754 clocks, token 85542 | One complete die with seven reference peers, 128 memory lanes, AP=2 attention records per clock (the RTL default is 16), 16 link units, [modeled memory](DESIGN.md#what-the-tests-observe) accruing 1.04 read credits per lane per clock and returning at most one beat per lane per clock. All 1,650 collective payloads matched by identifier, including 882 that arrived in a different order from the reference index. The [per-layer counts](evidence/bf16-word-counts.md) cover all 242,207 word comparisons. Layers 2–63 reuse layer 1's weights. |
| [D] 16-bit single-stream decode | 0.4573 tokens/s/MHz, or 258.4 tokens/s at 565 MHz | One million or 565 million clocks/s divided by 2,186,754 clocks. Applies to the one-real-die simulation under the peer and memory assumptions. |
| [M] Integrated die regression | 0 of 14,826 received words differed in each run | Both clean and early-token scenarios matched two expected tokens and issued zero memory requests before run permission. The full-depth run used the preceding counter implementation. Induction established the updated counters follow the same sequence after reset, including wrap. |
| [M] Earlier 8-bit non-expert-row simulations | 1,942,906 clocks in the datapath bench, 1,927,549 in the whole-die bench | The benches model memory differently. Both predate the release handshake. Adding its one clock per layer to the datapath count gives 1,942,970 clocks [D], approximately 291 tokens/s at the assumed clock. The final 8-bit rate awaits a full rerun. |
| [M] Longer context, 16-bit | 16,768 extra clocks, +0.76% at position 4,095 | Earlier datapath bench, from 2,199,954 to 2,216,722 clocks. Long-context measurements of attention and K/V have different coverage from a whole-die run. |

## Physical assumptions

The longest measured path in the 16-lane integrated timing configuration was **1,233.88 ps** against a **1,239 ps** cell-delay budget [M], from Yosys/ABC on ASAP7. The nominal **565 MHz** assigns 70% of the clock period to logic [G]. The 128-lane row release is estimated at 1,000–1,090 ps, and the attention clear/abort path at up to 1,180 ps. Both are models. SRAM placement, clock distribution, routing and physical HBM timing are outside this flow. The estimated die area of **244–288 mm²** combines synthesized logic and assumed memory and physical costs [D from M and G]. Higher-clock design work is in progress. FPGA emulation and silicon measurements remain future work.

## Checking the design

The [control inventory](CONTROLS.md) gives the C1–C19 conditions, including admission, weight-page opening, link traffic, release and revocation. The [K/V record specification](KV-RECORD.md) describes the writable memory path. The historical [control summary](evidence/controls-summary.txt) includes tests designed to fail when a control is removed. Run the portable checks from the repository root using an empty build directory outside the checkout.

```sh
cd research/reusable-die/moe-die-ergo-r3
python3 -B sim/check_no_weight_write.py rtl
sh sim/run_controls.sh /tmp/ergo-build /tmp/ergo-results
```

The structural check needs Python 3. The simulation suite uses Verilator, a C++ compiler, make and the Python generation tools. The [complete limitations](LIMITS.md) retain the historical test names. The [first revision](../moe-die-ergo/README.md) and [second revision](../moe-die-ergo-r2/README.md) preserve the preceding die RTL. This release omits raw tool logs, cluster launchers, proprietary tool outputs, downloaded weights and tensors derived from those weights. A numerical rerun requires the reader's own copy of the Ergo checkpoint.

The [numerical replay instructions](REPLAY.md) cover the golden stream, image preparation, die harness and eight-real-die harness. All [48 control tests](evidence/controls-release-replay.txt) produced their expected outcomes in a fresh release-tree build.

## Simulation input identity

The [fixture identity check](../moe-die-ergo-r3/IDENTITY.md) binds the
indexed rank images and numerical layout before page sealing. Earlier
timings used fixed test labels. The ordinary build still trusts the sealer
to select approved bytes. The admission roots in the functional simulation
are synthetic.
