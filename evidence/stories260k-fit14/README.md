# A machine-checked inference theorem for stories260K

We ran a fixed-weight stories260K language model on a Sipeed Tang Mega 138K FPGA. We also proved in ACL2 that the fitted digital circuit for this configuration, called **fit14**, follows a program that spells out exactly how the chip should behave. That program is the *reference service*. It specifies both what answer to give and what work the chip may do to produce it.

## What was proved

You can power up the board with the reset button untouched and the serial input held low. Once the FPGA has loaded the fit14 image and its digital signals have settled, the serial output is high (idle) before the first rising core-clock edge. If the clock stays stopped there, the output stays idle and there are zero sampled service records. If the clock runs, the **first two rising edges both see the internal reset asserted**. The circuit supplies this reset itself. The proof allows either initial clock phase and every binary history of the button, serial input and modeled PLL status signals. It needs no promise that the PLL will lock. [Fitted startup logic](sources/powerup-boundary.lisp)

From the **first rising edge**, on every finite input history, the fitted circuit produces the serial output specified by the reference service. Its monitored reads, arithmetic operations and writes match the service’s schedule under the read-sharing rule below. If the circuit commits a token, that token is exactly the one obtained by running the fixed-point model afresh on the full token sequence and choosing the highest-scoring next token. Ties go to the lowest token ID. This holds for arbitrary modeled initial contents of the service registers. [Power-up theorem](sources/fit14-inference-from-powerup.lisp) · [Comparison rules](sources/service-v2.lisp)

**Where “power-up” begins.** The theorem assumes successful loading of the identified fit14 configuration, its register initialization values taking effect, settled binary levels, and clean alternating digital clock edges whenever the clock runs. It makes no timing claim from the instant power is applied, during programming, or during an analog or malformed clock transition. After clocking begins the theorem compares output and monitored work at the sampled rising edges. [Verified startup readback](startup-readback.txt)

This includes malformed messages, resets during a calculation, cancellation, and a history that stops one clock before an answer. Two chips could give the same answer to a prompt while doing different work along the way. The theorem would detect, for example, an extra monitored arithmetic operation on a canceled request, even if the host never saw a token from it. When an instruction needs the **same read** twice in one group of reads on a single clock, the hardware may fetch the value once and reuse it. The read must already have matched its address, value and owner on that clock. [Circuit observations](sources/native-history.lisp) · [Matching rules](sources/service-v2.lisp)

## How the reference service works

The service keeps an ordered list of tokens, called the **tape**. Each token is an integer from 0 to 511. A host communicates through a serial port using three commands. [Command and serial protocol](sources/service.lisp)

| Command | What happens |
| --- | --- |
| `APPEND(token)` | Adds an input token when the tape has fewer than 128 tokens and the service can accept the command. |
| `STEP` | On a tape of 1 through 128 tokens, an accepted request runs the model, appends its chosen token and sends it back. A STEP at length 128 uses one extra output slot. At length 129, further APPEND and STEP requests are refused. |
| `CLEAR` | A valid, decoded CLEAR discards the logical tape, invalidates the cached model state and cancels any computation in progress. The chip can reuse the memory. Old bits can remain in it. |

For STEP, the service evaluates the five-layer model with 260,032 trained weights held in on-chip read-only memory. It uses 10-bit quantized weights and 16-bit activations. It computes a score for each of the 512 possible next tokens. The chip can reuse attention keys and values from earlier positions. Comparing every committed token with a fresh evaluation checks that the cache gives the right answer. [Executable integer model](sources/program.lisp) · [Binding the trained weights to the fitted ROM](sources/native-rom.lisp) · [Upstream checkpoint](https://huggingface.co/karpathy/tinyllamas/tree/0bd21da7698eaf29a0d7de3992de8a46ef624add/stories260K)

## How the proof reaches the circuit

The circuit side of the theorem advances the logic equations obtained from the fitted design. On each edge it reads signals for the serial transmitter, operand fetches, arithmetic and memory writes. The reference side independently advances the command parser and integer model. The original induction proves agreement after a qualified reset. The startup proof derives that reset from the fitted board logic and connects the first real serial bit to the same induction. A low first bit can change one saved copy of the input. The fitted equations show that the next common clock sample gives identical state and observations for either saved value. A fresh translation of the authenticated hardware inputs reproduced the saved machine used in the proof. The translation reported 10,436 compiled equations. [Circuit translation](sources/native-machine.lisp) · [Induction over inputs](sources/native-joint-v2-all-pin-history.lisp) · [Top proof](sources/fit14-inference-only.lisp) · [Translation check output](machine-check.txt)

ACL2 8.7 certified both the original `STORIES260K-INFERENCE-ONLY` theorem and the stronger `STORIES260K-INFERENCE-ONLY-FROM-CONFIGURED-POWERUP`. Fresh ACL2 processes on the proof host reloaded their certificates and checked both admitted statements and rule classes. An independent audit on that host also re-certified all 973 distinct project sources behind the first theorem and the four additional power-up sources. In those individual runs the dependencies came from existing certificates. The replay guide distinguishes that evidence from a build that starts with zero project certificates. [Post-reset readback](theorem-readback.txt) · [Power-up readback](startup-readback.txt) · [Replay evidence](replay/README.md)

### What the inference-only claim covers

The serial output is compared directly with the reference at each sampled rising edge. The internal-work claim covers **47 observation lanes** selected from the fitted signals. A claim that those lanes cover every physical memory port would require a separate coverage argument. The theorem permits identical reads to be shared within one group on one clock. [Observer lanes](sources/observer-lanes.lisp) · [Payload observer](sources/payload-observer.lisp) · [Read matching](sources/service-v2.lisp)

The FPGA can be reprogrammed. The theorem applies while the identified fit14 configuration stays loaded, after the configured initialization values have taken effect. The digital model assumes a clean clock and settled binary inputs. It uses the fitted netlist, models of the Gowin primitives, and an extracted model of the board’s startup registers. Applying the result to the board relies on the vendor tools implementing that netlist in the programmed bitstream and meeting timing. The checkpoint-to-ROM conversion and quantization are bound by scripts and hashes outside ACL2. Readers can reproduce the ROM book from the upstream checkpoint and cross-check the startup table against an independent Yosys elaboration. The reference used inside the theorem is the executable integer model with its fixed ROM. [Fit, ROM and bitstream identities](verification.json) · [Startup model](sources/powerup-boundary.lisp) · [Timing report](board-timing.json) · [ROM and startup table checks](replay/README.md#check-the-generated-rom-and-startup-tables)

Work to extend this approach to SimpleStories-V2-5M is in progress. [Existing SimpleStories ACL2 results](../../demos/simplestories-v2-5m/FORMAL-STATUS.md#acl2-results)

## Why we used ACL2

The difficult part was connecting a mathematical description of inference to the circuit that the FPGA tools produced. ACL2’s hardware libraries gave us a path from the fitted Verilog to equations for how signals and registers change on a clock edge. For example, we could identify the address, value and enable signals of a memory port and ask whether the circuit actually read the authorized operand on that clock. The project used a corrected SystemVerilog front end and modeled the device primitives used by the fit. [Machine construction](sources/native-machine.lisp) · [ACL2 hardware library](https://github.com/acl2/acl2/tree/8.7/books/centaur/sv)

We could then run the integer specification on examples, use symbolic hardware reasoning and checked SAT results for bit-level facts, and use induction to show those facts continue to hold for input histories of any length. We could also reuse three arithmetic proof files from the earlier SimpleStories work. The statement could be expressed in Lean or Isabelle. A comparable proof there would still need a checked connection between its circuit model and this fitted design.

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

From this directory, run `python3 -I -B check-board-speed.py` in the public checkout to validate the request and reply bytes, timestamps and fitted image identity. It uses the repository’s common FPGA benchmark checker to recompute the pooled rate.

From this evidence directory, verify the included source and evidence files against their SHA-256 digests. With ACL2 8.7 on your path you can also certify the executable reference specification and the fitted startup logic, including the idle output and automatic reset at the first two rising edges.

```sh
shasum -a 256 -c SHA256SUMS
sh check-spec.sh
```

The second command writes fresh certificates for the three specification books and the two fitted startup books to a temporary directory and loads them in a new ACL2 process. Set `ACL2` to the path of your executable if needed. The [proof replay guide](replay/README.md) lists the 977 distinct project sources identified in the accepted certificates, their build contexts, and all 34 HDL inputs read during certification. The [exact fit14 netlist](netlist/stories260k.vg) is included. The guide gives the versions of ACL2, the SAT solver, Gowin’s simulation library and the Sipeed board files used to verify it. Only the separate physical board trial needs the unpublished programmed image.

The specification check uses stock [ACL2 8.7](https://www.cs.utexas.edu/~moore/acl2/v8-7/HTML/installation/installation.html). For the hardware run we used `stories260K.bin` from the pinned model revision and `IDE/simlib/gw5a/prim_sim.v` from Gowin EDA Standard 1.9.12.04. The recorded digests identify the original model, vendor library, fitted netlist, bitstream and corrected front end. [Model files](https://huggingface.co/karpathy/tinyllamas/tree/0bd21da7698eaf29a0d7de3992de8a46ef624add/stories260K) · [Gowin EDA downloads](https://www.gowinsemi.com/en/support/download_eda/) · [Recorded digests](verification.json)
