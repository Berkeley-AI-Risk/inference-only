# A Lean inference-only theorem for the greedy stories260K fitted netlist

For every finite history of binary board inputs, the digital fit14 circuit sends the serial bits and performs the monitored work specified by the fixed-point reference service. Whenever it commits a token, the token equals a fresh greedy evaluation on the entire pre-commit tape using the released ROM. The claim also covers a malformed request, reset, or CLEAR command that interrupts a STEP before it returns a token. The Lean and ACL2 statements concern the same post-synthesis design. [Lean theorem](Stories260k/Proof/SvexTransfer.lean#L196-L219) · [ACL2 theorem](../stories260k-fit14/sources/fit14-inference-from-powerup.lisp#L106-L121) · [Source RTL theorem in ACL2](../stories260k-fit14-rtl/README.md)

## How to read the theorem

1. **Start at the board pins.** In `stories260k_inference_only_from_checked_svex_machine`, `rows` is an arbitrary finite sequence of button, PLL lock, PLL calibration inhibit, and UART RX samples. The fitted reset circuit derives the service reset from those inputs. Either initial clock phase is allowed. The external UART TX pad is idle before the first rise, and the first two rising edges, if present, sample asserted reset. The first edge establishes the state relation from every power-up assignment admitted by ACL2. [Board initialization](Stories260k/SvexSem.lean#L1603-L1670) · [Reset-entry theorem](Stories260k/Proof/SvexTransfer.lean#L137-L177)
2. **Read one observed edge.** The circuit model evaluates a low and a high half-clock. Its observer uses pre-edge and post-edge contacts to record TX, operand reads, arithmetic issues and writes across 47 monitored lanes. Lean proves that the circuit models give the same records on every reachable step. The V2 matching rule permits a repeated identical operand use to share a read already matched in the same group on that edge. [Step and history proof](Stories260k/Proof/SvexTransfer.lean#L72-L118) · [Lean V2 predicate](Stories260k/Spec/ServiceV2.lean) · [ACL2 V2 predicate](../stories260k-fit14/sources/service-v2.lisp)
3. **Follow a token commit.** The conclusion applies `tpV2Matches` to the complete pin and record histories, starting in reset. Its commit clause requires the answer to equal `tpGreedy publicRomFn tape`. The replay checks all 265,153 logical ROM words against the public tables. [Fresh greedy evaluation](Stories260k/Spec/Program.lean) · [ROM binding](Stories260k/Proof/RomBinding.lean) · [ACL2 walkthrough](../stories260k-fit14/README.md#how-to-read-the-acl2-theorem)

### How the proof binds to fit14

The theorem takes a machine `m` and the hypothesis `checkSvexMachine m = .ok ()`. Lean proves the checker sound. A separate executable, built from this checkout, authenticates the fitted files, parses the circuit equations exported from ACL2, and runs that checker on the concrete machine. The export contains 92,611 expression nodes and uses 18 SVEX operators. The verifier also checks the flattened fitted Verilog against the Lean netlist and runs the complementary checker on all 25 fitted Gowin primitive kinds. [Checker soundness](Stories260k/Proof/SvexVerifySound.lean#L1971-L2053) · [Artifact verifier](Stories260k/VerifyInputs.lean) · [Verilog transfer](Stories260k/Proof/VerilogTransfer.lean)

The connection to the released circuit relies on the ACL2 VL/SV elaboration, the exporter, the fidelity of the Lean transcriptions of the evaluator, observer and reference service, and execution of the verifier on the pinned bytes. The full theorem uses Lean's compiler for native decisions and bit-vector certificate checks. The SVEX checker soundness and reachable observer transfer proofs use only the standard Lean axioms listed in the axiom audit. The digital board model assumes configuration has settled, global reset has been released, and inputs obey the modeled clock sampling. Applying the result to a physical device also assumes correspondence of the placed-and-routed bitstream to the released netlist. [Proof map and axiom audit](PROOF-REFERENCE.md) · [Board model and physical evidence](../stories260k-fit14/README.md)

## Full replay

Use a fresh checkout, Linux containers in Docker, Bash, Python 3.10 or later, and Icarus Verilog (`iverilog` and `vvp` on PATH). Obtain the GW5A simulation library from Gowin EDA 1.9.12.04. Prepare ACL2 8.7 with the fit14 nonblocking-assignment patch and certified Community Books as described in the public ACL2 replay. Docker uses a fixed Ubuntu 24.04 image and package snapshot. It checks the SHA-256 of the [Lean 4.36.0 archive](https://github.com/leanprover/lean4/releases/tag/v4.36.0) for Linux x86-64 or Arm64 before unpacking it. The replay uses the active Docker context, two CPUs and a 21 GiB container limit by default. Allow the Docker VM enough memory for that limit. [ACL2 system setup](../stories260k-fit14/replay/README.md) · [Docker image](Dockerfile)

From the repository root, replace the three installation paths below. Choose a fresh work directory **outside** the checkout. Docker must be able to bind-mount the checkout, work directory and Gowin file. All Lean and Lake commands run in the container.

```bash
export ACL2=/absolute/path/to/acl2-8.7/saved_acl2
export ACL2_SYSTEM_BOOKS=/absolute/path/to/patched-and-certified/books
export GOWIN_PRIM_SIM=/absolute/path/to/Gowin/IDE/simlib/gw5a/prim_sim.v
export FIT14_WORK="$(mktemp -d "$HOME/fit14-replay.XXXXXX")"
cd evidence/stories260k-fit14-lean
./replay.sh
```

The script prepares `mapped.v` and `native-primitives.sv` from the pinned netlist and vendor library, copies `sources/native-machine-inputs.lisp` from the adjacent public ACL2 evidence directory, and runs the ACL2 exporter in that prepared directory. It records the export log and generated circuit and trace under `FIT14_WORK`. The two largest proof targets build in separate Lake invocations before the full build. [Replay script](replay.sh) · [Hardware preparation](../stories260k-fit14/replay/prepare-hardware.py)

A successful full run authenticates **19 inputs**, checks the 97-theorem axiom report during the build, runs the circuit and primitive checks including negative mutations, compares **113,040** four-state values with ACL2, cross-checks the ROM words, and runs the Icarus comparisons including **60,920** service rising edges. The last line reads `Full fit14 Lean proof, artifact checks and differential replays passed.` The finite traces exercise the evaluator implementations. The all-history guarantee follows from the Lean proofs. [Axiom declarations](Stories260k/Proof/AxiomAudit.lean) · [ACL2 trace comparison](tools/CheckSvexTrace.lean) · [Icarus comparison](tools/validate_icarus.py)

To rebuild just the Lean theorem files and inspect their axiom dependencies using the active Docker context, run these commands in this directory.

```bash
docker build -t lean4-stories260k:v4.36.0 .
./docker-lean.sh lake build Stories260k.Proof.SvexStepFacts
./docker-lean.sh lake build Stories260k.Proof.SvexVerifySound
./docker-lean.sh lake build
```

## Provenance

The Lean proof and replay code use the repository's project license. The generated ROM tables retain the provenance and MIT notice of the pinned TinyLlamas stories260K checkpoint. Generated netlist and contact tables describe the released fit14 synthesis output. The Gowin library is supplied separately under its own terms. The replay creates the vendor-dependent HDL, SVEX export and reference trace locally. [Fit14 provenance and notices](../stories260k-fit14/replay/NOTICES.md) · [TinyLlamas MIT notice](../stories260k-fit14/replay/TinyLlamas-MIT.txt) · [Project license scope](../../LICENSE-SCOPE.md)
