# A machine-checked inference-only theorem for the greedy stories260K netlist

We ran a fixed-weight stories260K language model on a Sipeed Tang Mega 138K FPGA. ACL2 proves that the digital circuit described by the **fit14 post-synthesis Verilog netlist** follows a program that specifies the circuit’s behavior. That program is the *reference service*. It specifies both what answer to give and what work the circuit may do to produce it. [Verilog netlist used in the proof](netlist/stories260k.vg)

A Lean 4 proof establishes the same inference-only guarantee for this greedy fitted netlist. Its guide pairs the Lean and ACL2 statements and explains how to replay the Lean proof and verify its circuit inputs. [Lean proof and replay](../stories260k-fit14-lean/README.md)

## What was proved

Consider the digital model of the fit14 netlist at its configured initial state. Even if the reset-button input stays inactive and the serial input stays low, the modeled serial output is high (idle) before the first rising core-clock edge. If no rising edge occurs, the output stays idle and the model produces no sampled service records. If the clock runs, the modeled startup logic **holds internal reset asserted on the first two rising edges**. The power-up theorem states the first-edge result. The startup lemma `s14-pu-second-rise-also-samples-reset` establishes the second. The proof covers either initial clock phase and every binary history of the reset-button, serial-input and PLL status signals, including histories in which the PLL never reports lock. [Startup logic extracted from the netlist](sources/powerup-boundary.lisp)

From the **first rising edge**, on every finite input history, the netlist model produces the serial output specified by the reference service. Its monitored reads, arithmetic operations and writes match the service’s schedule under the read-sharing rule below. If the circuit commits a token, that token is exactly the one obtained by running the fixed-point model afresh on the full token sequence and choosing the highest-scoring next token. Ties go to the lowest token ID. This holds for arbitrary modeled initial contents of the service registers. [Power-up theorem](sources/fit14-inference-from-powerup.lisp) · [Comparison rules](sources/service-v2.lisp)

**Where “power-up” begins.** The model starts with the startup registers at the initialization values specified by fit14. The service registers may contain arbitrary binary values. The model starts with settled bits, so this initial-state quantification does not test Verilog X or Z propagation. The service samples settled inputs held over each modeled low/high clock pair and assumes clean alternating clock edges. After clocking begins, ACL2 compares output and monitored work at the sampled rising edges. [Verified startup readback](startup-readback.txt)

This includes malformed messages, resets during a calculation, cancellation, and a history that stops one clock before an answer. Two chips could give the same answer to a prompt while doing different work along the way. The theorem would detect, for example, an extra monitored arithmetic operation on a canceled request, even if the host never saw a token from it. When an instruction needs the **same read** twice in one group of reads on a single clock, the hardware may fetch the value once and reuse it. The read must already have matched its address, value and owner on that clock. [Circuit observations](sources/native-history.lisp) · [Matching rules](sources/service-v2.lisp)

## How to read the ACL2 theorem

The conclusion of `stories260k-inference-only-from-configured-powerup` ends with `(tp-v2-matches pins records 0 (stories260k-fixed-rom) (tp-reset))`. [Exact ACL2 statement](startup-readback.txt)

1. **Where do the pins come from?** The hypothesis `s14-pu-rows-p` allows any finite history of four binary inputs (reset button, two PLL status bits and serial input). From that history and the initial clock phase, the startup circuit derives `pins`, the reset and receive bits sampled at each rising edge. The first two clauses of the conclusion say that transmit is idle before the first rise and that the first sampled reset bit, if present, is 0 (asserted). [Startup circuit and pin definitions](sources/powerup-boundary.lisp)
2. **What is being compared?** `stories260k-run-from-configured-powerup` runs the fitted service model on those pins. Its `records` contain the transmit bit and monitored work for each rising edge. The reference starts at edge 0 in `tp-reset` with the fixed ROM. On each edge, `tp-v2-matches` calls `tp-cycle` on the same input pair and checks the circuit record against the expected transmit bit and ordered effects. Only a repeated identical read in the same read group can share an earlier fetch on that edge. [Circuit records](sources/native-history.lisp#L5-L13) · [Per-edge comparison](sources/service-v2.lisp#L7-L34)
3. **Where is token correctness?** On a commit, the reference emits a write of the chosen token to the tape. The circuit record must match that write, and `tp-v2-matches` also requires the token to equal `tp-greedy` evaluated afresh on the full pre-commit tape. The recursion consumes one record per input pair and requires an empty record list when the inputs end. That is why the comparison also covers a request interrupted before any token is written. [Commit and tape write](sources/service.lisp#L100-L107) · [Fresh greedy evaluation](sources/program.lisp#L215-L216)

## How the reference service works

The service keeps an ordered list of tokens, called the **tape**. Each token is an integer from 0 to 511. A host communicates through a serial port using three commands. [Command and serial protocol](sources/service.lisp)

| Command | What happens |
| --- | --- |
| `APPEND(token)` | Adds an input token when the tape has fewer than 128 tokens and the service can accept the command. |
| `STEP` | On a tape of 1 through 128 tokens, an accepted request runs the model, appends its chosen token and sends it back. A STEP at length 128 uses one extra output slot. At length 129, further APPEND and STEP requests are refused. |
| `CLEAR` | A valid, decoded CLEAR discards the logical tape, invalidates the cached model state and cancels any computation in progress. The chip can reuse the memory. Old bits can remain in it. |

For STEP, the service evaluates the five-layer model with 260,032 trained weights held in on-chip read-only memory. It uses 10-bit quantized weights and 16-bit activations. It computes a score for each of the 512 possible next tokens. The chip can reuse attention keys and values from earlier positions. Comparing every committed token with a fresh evaluation checks that the cache gives the right answer. [Executable integer model](sources/program.lisp) · [Binding the trained weights to the mapped ROMs](sources/native-rom.lisp) · [Upstream checkpoint](https://huggingface.co/karpathy/tinyllamas/tree/0bd21da7698eaf29a0d7de3992de8a46ef624add/stories260K)

## How the proof reaches the circuit

GowinSynthesis produced the mapped Verilog netlist for fit14. The circuit side of the theorem advances the digital logic equations derived from that netlist. On each edge it reads signals for the serial transmitter, operand fetches, arithmetic and memory writes. The reference side independently advances the command parser and integer model. The original induction proves agreement after a qualified reset. The startup proof derives that reset from the netlist’s reset logic and allows either value of the first serial-input bit. A low first bit can change one saved copy of the input. The clock equations show that the next common sample gives identical state and observations for either saved value. A fresh translation of the authenticated hardware inputs reproduced the saved machine used in the proof. The translation reported 10,436 compiled equations. [Circuit translation](sources/native-machine.lisp) · [Induction over inputs](sources/native-joint-v2-all-pin-history.lisp) · [Top proof](sources/fit14-inference-only.lisp) · [Translation check output](machine-check.txt)

On December 4, 2026, the proof host rebuilt both theorems from the public sources, starting with zero project certificates and the corrected ACL2 8.7 system books. The run certified all 1,190 project book instances. Two fresh ACL2 processes then checked the exact theorem statements, rule classes, trust annotations and loaded-book sets. The post-reset theorem loaded 1,186 project instances and the configured-power-up theorem loaded 1,190. [Clean rebuild and replay instructions](replay/README.md#evidence-and-limits) · [Fresh readback results](replay/clean-rebuild/readback.json)

### What the inference-only claim covers

The serial output is compared directly with the reference at each sampled rising edge. The internal-work claim covers **47 observation lanes** selected from signals in the mapped netlist. A separate Yosys-based check matches the mapped enables of all 279 memory instances and the captures of all three clocked DSP multipliers to the proof signals. A fourth multiplier is combinational with a fixed coefficient. The checker also reconstructs the 690 ROM and RAM bindings used in the translation. The theorem permits identical reads to be shared within one group on one clock. [Observer lanes](sources/observer-lanes.lisp) · [Payload observer](sources/payload-observer.lisp) · [Read matching](sources/service-v2.lisp) · [Independent binding and coverage checks](replay/README.md#audit-the-service-bindings-and-primitive-coverage)

The theorem concerns the post-synthesis digital model. The board startup logic uses a separate ACL2 model of seven registers, with connections and initialization values extracted from the netlist. That model takes the PLL status signals as arbitrary binary inputs and supplies the reset and serial input for the service model at each rising edge. Applying the theorem to a physical Tang Mega assumes that the correct bitstream loads, implements the mapped logic after place and route, and meets timing. The release records the hash of the tested bitstream. Repeating the hardware trial requires that image, which is unpublished. [Startup model](sources/powerup-boundary.lisp) · [Image identity](verification.json) · [Timing report](board-timing.json)

The proof compares the circuit with the executable **fixed-point** model and its fixed ROM. Conversion and quantization from the floating-point checkpoint are checked by scripts and hashes outside ACL2. Readers can reproduce the ROM book from the pinned checkpoint and cross-check the startup table using an independent Yosys elaboration. [ROM and startup checks](replay/README.md#check-the-generated-rom-and-startup-tables)

Work to extend this approach to SimpleStories-V2-5M is in progress. [Existing SimpleStories ACL2 results](../../demos/simplestories-v2-5m/FORMAL-STATUS.md#acl2-results)

## Why we used ACL2

The difficult part was connecting a mathematical description of inference to the circuit that the FPGA tools produced. ACL2’s hardware libraries gave us a path from the mapped Verilog netlist to equations for how signals and registers change on a clock edge. For example, we could identify the address, value and enable signals of a memory port and ask whether the circuit actually read the authorized operand on that clock. The proof trusts the Verilog-to-logic translation, including the project’s correction to ACL2’s VL front end, the preprocessing of Verilog parameters, and the digital models of the Gowin primitives. The published regression exercises the nonblocking-assignment correction. An independent Icarus check covers the startup slice. The replay guide also includes an Icarus comparison of selected probes of the fitted service against ACL2 on directed inputs. [Machine construction](sources/native-machine.lisp) · [ACL2 hardware library](https://github.com/acl2/acl2/tree/8.7/books/centaur/sv) · [Service comparison](replay/README.md#compare-the-full-service-with-icarus-verilog)

We could then run the integer specification on examples, use symbolic hardware reasoning and checked SAT results for bit-level facts, and use induction to show those facts continue to hold for input histories of any length. We could also reuse three arithmetic proof files from the earlier SimpleStories work. The later Lean proof uses circuit equations exported by ACL2 from this post-synthesis netlist. Lean proves that a machine accepted by its checker gives the same observations as its verified circuit model, and the replay runs that checker on the actual export. [Lean proof and circuit binding](../stories260k-fit14-lean/README.md#how-the-proof-binds-to-fit14)

## What the physical board did

We loaded fit14 into volatile FPGA memory and recorded 217 entries in the host’s serial journal. The board test sampled particular prompts and error cases. The fitter reported a 26.923 MHz core clock, with minimum setup and hold slack of +0.142 ns and +0.146 ns. The host’s programming record identifies the tested image by SHA-256 in the evidence record. [Serial journal](board-wire.json) · [Fit and timing report summary](board-timing.json) · [Image identity](verification.json)

| Board case | Observed token IDs or behavior |
| --- | --- |
| Beginning-of-sequence token alone | 403, 407, 261, 378 |
| CLEAR during a STEP, then a fresh input token 27 | 419, 426 |
| 64-token prompt | 429, 260, 418, 265 |
| 128-token prompt | 260 in the extra slot. Both overflow commands were refused. |

For example, the first generated reply in the journal is `5a819301d9`. Its two token bytes, `93 01`, encode 403 in little-endian order. From STEP to the first generated token, the one-token prompt took about 0.119 seconds, the 64-token prompt took 7.242 seconds, and the 128-token prompt took 16.319 seconds. The 128-token test used the single extra output slot. The historical timing record includes short STEP diagnostics. [Host timing record](verification.json)

### Common FPGA speed benchmark

The same 26.923 MHz fit14 image measured **6.77 cached tokens/s**. The host cleared the tape, appended the single beginning-of-sequence token and checked all 128 greedy outputs against the fixed-point reference in each of two trials. The chip appended each output to its tape. The host benchmark requests 128 outputs regardless of end markers. The host timed from the first to the last validated reply in each run. The two intervals were 18.766846 and 18.749850 seconds. Dividing 254 cached outputs by their sum gives the reported rate. The first STEP took 118.89 ms and 118.98 ms. [Common protocol](../../docs/benchmarks/FPGA-SPEED-BENCHMARK.md) · [Paired capture](board-common-speed.json) · [Trial 1 frames](board-common-speed-trial-1-wire.json) · [Trial 2 frames](board-common-speed-trial-2-wire.json)

## Checks you can run

From this directory, run `python3 -I -B check-board-speed.py` in the public checkout to validate the request and reply bytes, timestamps and the recorded bitstream identity. It uses the repository’s common FPGA benchmark checker to recompute the pooled rate.

From this evidence directory, verify the included source and evidence files against their SHA-256 digests. With ACL2 8.7 on your path you can also certify the executable reference specification and the startup logic extracted from the netlist, including the idle output and automatic reset at the first two rising edges.

```sh
shasum -a 256 -c SHA256SUMS
sh check-spec.sh
```

The second command writes fresh certificates for the three specification books and the two startup proof books to a temporary directory and loads them in a new ACL2 process. Set `ACL2` to the path of your executable if needed. The [proof replay guide](replay/README.md) lists the 977 distinct project sources identified in the accepted certificates, their build contexts, and all 34 HDL inputs read during certification. The [exact fit14 netlist](netlist/stories260k.vg) is included. The guide gives the versions of ACL2, the SAT solver, Gowin’s simulation library and the Sipeed board files used to verify it. Only the separate physical board trial needs the unpublished programmed image.

The specification check uses stock [ACL2 8.7](https://www.cs.utexas.edu/~moore/acl2/v8-7/HTML/installation/installation.html). For the hardware run we used `stories260K.bin` from the pinned model revision and `IDE/simlib/gw5a/prim_sim.v` from Gowin EDA Standard 1.9.12.04. The recorded digests identify the original model, vendor library, post-synthesis netlist, bitstream and corrected front end. [Model files](https://huggingface.co/karpathy/tinyllamas/tree/0bd21da7698eaf29a0d7de3992de8a46ef624add/stories260K) · [Gowin EDA downloads](https://www.gowinsemi.com/en/support/download_eda/) · [Recorded digests](verification.json)
