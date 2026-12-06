# stories260K on Tang Mega with temperature-one sampling

This hardwired-weight inference-only design keeps all 260,032 trained
stories260K weights in on-chip read-only memory. The host can append tokens,
generate one token, or clear the 128-position tape. On an empty tape it
can also set the public 128-bit seed. The temperature is fixed at 1.

[Fit03 RTL project](rtl/) · [Exact synthesis netlist](netlist/stories260k.vg) ·
[Proof sources](proof/) · [Replay instructions](#check-the-acl2-proof)

## What ACL2 proved

Starting with the modeled configuration state, the first core-clock edge
runs the circuit's internal reset and produces the idle UART transmit bit.
Given **any finite sequence of binary reset and UART input pairs** after
that edge, the modeled fit03 Verilog circuit produces the same transmit
bit on every rising edge as the reference program. The sequence may hold
external reset inactive throughout, reset midway through a request, send
malformed frames, cancel a request with CLEAR, or make repeated requests.

The [reference](proof/fitted-trained-service-vocabulary-and-wire-model.lisp)
specifies the bit-level UART protocol and the trained fixed-point inference
program. Its token choice depends on the model scores and the public
pseudorandom seed and state. An uncanceled inference STEP commits one
reference sample and advances the generator once. CLEAR empties the
tape, cancels any pending inference and rewinds to the configured seed.
Reset restores the default seed. The [sample-commit theorem](proof/fitted-trained-accepted-live-arithmetic-complete.lisp)
ties the token and generator update to the live computation. The top-level
observable theorem compares the transmit trace.

The exact ACL2 event is
[`ts-sampled-configured-fit03-obeys-the-fixed-temperature-one-inference-service`](proof/fitted-trained-service-configured-inference-only.lisp).
It is about the digital circuit described by the **fit03 post-synthesis
Verilog netlist**. ACL2's VL and SV libraries elaborate the netlist and
derive its clocked logic using the modeled Gowin primitives. The proof
uses the modeled configuration state, settled digital inputs and clock
edges. The physical board qualification is reported separately below.

The netlist SHA-256 is
`aaf25d2b1725743742035d20daa80d8540b840515b7a71cf379322cffbbfc25f`.
The [historical readback receipt](replay/verification.json) identifies the
exact top-level event and checked sources. Its theorem book certified in
a fresh process. A separate ACL2 process checked 306 exact event sets. For this release,
we repeated those statement checks using the published files and the
existing certificates. We also rebuilt the ten sampled books through
fitted startup using the public fit14 prerequisites.

### The temperature-one rule

For each of the 512 signed Q16 scores, subtract the score from the
maximum, then shift the difference right by eight. The resulting index
reads the fixed Q30 exponential table at positions 0 through 4095.
Larger indices give zero mass. The maximal row has mass 2³⁰. With total
mass `S` and 64-bit xoroshiro128++ output `u`, return the first row whose
running mass exceeds `floor(u*S/2^64)`. A seed of all zeros initializes
the generator words to `(1, 0)`. A given seed and input history reproduce
the same choices. [Executable sampler](proof/sampled-reference/sampled/sampler.lisp)

APPEND, STEP and CLEAR retain the greedy variant's five-byte command and
reply format. The 20-byte SETTINGS packet contains `A5 03 02`, 16 seed bytes in
little-endian order, then CRC-8 with polynomial `0x07` and initial value
zero. The accepted reply is opcode `83` with payload `2`. From the
edge after the last score write, the sampler takes 3,138 clocks and
commits the token and generator state on the last edge.
[UART and sampler RTL](rtl/service.sv) · [Fixed-point sampler circuit](rtl/sampler.sv)

## Check the ACL2 proof

Run the commands from this evidence directory with Python 3.10 or later.
Use separate space-free paths for the scratch directories. The first
command checks the packaged netlist, sources, certification order, and
the 27 direct bindings to the public fit14 dependency graph.

```sh
python3 -B replay/rebuild.py --check
```

Follow the [public fit14 replay guide](../stories260k-fit14/replay/README.md)
through **Rebuild the certificates**. It gives the exact Gowin Standard
EDA 1.9.12.04 GW5A `prim_sim.v` digest and the pinned Sipeed PLL sources,
and documents the ACL2 8.7 Community Books correction and CaDiCaL 3.0.0.
The Gowin primitive library is obtained from Gowin. Use Yosys and Icarus
Verilog on PATH for the fit03 startup and elaboration checks. Reuse the
same corrected `ACL2_SYSTEM_BOOKS` and the fit14 rebuild directory, which
contains `certified.jsonl` and `books/`.

```sh
export ACL2_SYSTEM_BOOKS=/path/to/corrected/books
export SBCL_USER_ARGS='--control-stack-size 2048 --dynamic-space-size 12288'
python3 -B replay/rebuild.py \
  --acl2 "$ACL2" --primitives "$GOWIN_PRIMITIVES" \
  --fit14-build "$WORK/certification" --work "$WORK/fit03"
```

The runner authenticates the library and exact netlist, checks the
startup boundary with an independent elaboration and simulation, and
compares the original and parameter-lowered Verilog hierarchies with
Yosys. It regenerates the fitted input books and certifies the books in
the [published order](replay/plan.json). The final process reloads
the theorem, compares the admitted statements against the readback files
and checks the loaded project and system source identities and trust
annotations.
The expected final marker in `readback.log` is
`:SAMPLED-FITTED-TRAINED-SERVICE-CONFIGURED-INFERENCE-ONLY-EVENTS-MATCH`.
Both certificate builds are long-running. Reuse the same fit03 directory
with `--resume` after an interruption. For the input-generation checks
alone, use `--prepare-only` with `--primitives` and a fresh `--work`
directory. Proof replay uses the supplied netlist and requires no FPGA.

## Reproduce the RTL and recorded board workload

The [fit03 source manifest](rtl/inputs.json) identifies the source files
used for synthesis. The RTL, constraints, fitter script, ROM contents
and simulation overlay are included. The staging helper expands the
compressed weight tables and checks the original hashes. To stage the board
project, use the pinned Sipeed examples documented in the fit14 guide.

```sh
python3 -B replay/prepare_rtl.py --board-examples "$SIPEED_EXAMPLES" \
  --output "$WORK/fit03-board"
(cd "$WORK/fit03-board" && "$GOWIN_GW_SH" run.tcl)
```

To check the trained-model vectors, obtain the
[pinned upstream checkpoint](https://huggingface.co/karpathy/tinyllamas/resolve/0bd21da7698eaf29a0d7de3992de8a46ef624add/stories260K/stories260K.bin).
The numerical check authenticates the checkpoint and recomputes the
fixed-point logits, sampled tokens and generator successors. It then
certifies the vectors in ACL2. This command also needs NumPy.

```sh
python3.11 -B replay/check.py "$CHECKPOINT" "$WORK/vectors" --acl2 "$ACL2"
python3 -B replay/check_board.py "$WORK/vectors/uart.txt"
python3 -B replay/prepare_rtl.py --output "$WORK/simulation"
bench="$PWD/rtl/simulation/uart_test.cpp"
(cd "$WORK/simulation" && verilator --cc --exe --build -j 2 -CFLAGS -std=c++17 \
  -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC --top-module stories260k_service \
  -f sources.f "$bench" \
  && ./obj_dir/Vstories260k_service < "$WORK/vectors/uart.txt")
```

The Tang Mega at 26.923 MHz returned all 53 expected UART replies
on the directed workload, including 18 sampled tokens. In the
discriminating seed case, the board emitted 410, 447, and 416, then
emitted 410 again after CLEAR and a fresh APPEND. The workload also
exercised startup with the reset button untouched, rejected malformed
settings, and interrupted an in-flight request.
[Board UART capture](board/wire.json) · [Recorded workload](board/uart.txt) ·
[Timing and image identity](board/qualified.json)

### Common FPGA speed benchmark

At 26.923 MHz, fit03 measured **6.77 cached tokens/s** at temperature 1.
Each trial started with CLEAR and the single BOS token `1`. Both used
public seed `0x99aabbccddeeff001122334455667788` and matched all 128 token
IDs against the fixed-point reference, continuing through end markers.
The FPGA appended each sampled token to its tape. The host measured from
the first validated reply to the last in each trial. The intervals were
18.750378 and 18.783627 seconds. The rate pools 254 cached outputs across
the two intervals. First STEP latencies were 118.73 and 119.28 ms.
[Common protocol](../../docs/benchmarks/FPGA-SPEED-BENCHMARK.md) ·
[Paired UART capture](board/COMMON-SPEED.json) ·
[Reference tokens and logit digests](board/common-speed-reference.json)

From this directory, run the first command to check the image, seed,
request and reply frames, timestamps and README rate. The second command
also recomputes the 128 outputs from the pinned checkpoint using NumPy.

```sh
python3 -I -S -B check-board-speed.py
python3 -B check-board-speed.py --checkpoint "$CHECKPOINT"
```

## Provenance

The netlist is the original output of GowinSynthesis with the
synthesis header and fixed ROM data preserved. The [project license](../../LICENSE-SCOPE.md)
covers project-owned RTL and proof sources. The numerical tables derive
from the [MIT-licensed TinyLlamas checkpoint](../stories260k-fit14/replay/TinyLlamas-MIT.txt).
The [Gowin and ACL2 notices](../stories260k-fit14/replay/NOTICES.md)
also apply to their use in this package.
