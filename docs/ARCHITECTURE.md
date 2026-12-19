# Architecture and evidence

The hardware accepts token commands and runs a fixed language-model datapath.
It owns layer sequencing, tensor addresses, intermediate state and token
publication. Authenticated-weight designs (AWICs) check model weights against a
hardware approval policy; hardwired-weight designs (HWICs) encode the weights
in the circuit.

The [evidence assessment](EVIDENCE.md) connects the stories260K hardwired
proofs, measured FPGA designs and simulated Qwen and Ergo cards to the
claims each can support.

The [FPGA results](../README.md#the-demonstrated-designs-and-measurements) list the
board-tested models and measured speeds. The [configurations below](#configurations)
link each design to its hardware and evidence, including the HWIC work in RTL
and physical design.

## Computation and trust boundaries

The application supplies tokens to APPEND, requests a token with STEP, and
invalidates logical context with CLEAR. Hardware owns the model schedule,
tensor addresses, intermediate operands and publication of results. Each
demonstrated FPGA design operates on one logical tape; prompt evaluation
processes positions through the fixed model.

```mermaid
flowchart LR
    H["Token commands and allowed settings"] --> T["Tape and command controller"]
    T --> S["Fixed model schedule"]
    S --> D["Numerical datapath"]
    D --> O["Owned token publication"]
    O --> T
    A["AWIC commitment or signed admission"] --> V["Verify model pages"]
    M["External model memory"] --> V
    V --> B["Retained checked copies"]
    B --> D
    R["HWIC fixed weights alternative"] --> D
    D --> K["Owned K/V and workspace"]
    K --> D
    P["Optional current home permission"] -. gates operation .-> S
    P -. gates publication .-> O
```

The diagram shows how commands, weights and working state meet in the
datapath. The [evidence map](#evidence-and-open-joins) identifies which of these
connections have proofs and which still need to be composed.

The public surface also includes configuration-specific provisioning and
observations. Seeded sampling accepts settings only on an empty, idle tape.
Plain Tang S-AWIC reads a signed admission package from its private flash boot
path, installed through a separate programming workflow. Periodic
reauthorization adds UART challenge/grant traffic. Qwen includes a
restricted startup loader, status registers and a management display.
These surfaces belong in the security contract alongside token commands.

CLEAR revokes logical state authority and coordinates cancellation or draining
of accepted work. It is not RAM zeroization, a hard reset, or permission to
forget an outstanding memory transaction. External memory trust is
configuration-specific: the unprotected K/V variants do not establish correct
inference under arbitrary hostile K/V changes.

| Platform | Arithmetic contract | Clock and memory organization |
| --- | --- | --- |
| SimpleStories on Tang Mega | Fixed W10/A16/KV16 BFP-v5 operators; greedy selection or the specified seeded sampler | 25 MHz core, 100 MHz DDR application, 400 MHz memory PLL and 12.5 MHz trusted domain; boot/admission clocking is configuration-specific; external model and K/V regions |
| Qwen on AWS F2 | Fixed int8-weight, integer/FP32/BF16 operations and rounding; model-specific geometry | 100 MHz core, 125 MHz memory interface and 250 MHz host domain; HBM plus private verified-page storage |
| HWIC research | Named checkpoint preserves its selected fixed numerical contract | RTL memory services and block implementation studies; no qualified whole-chip memory, clock or token rate |

The [SimpleStories hardware guide](../demos/simplestories-v2-5m/HARDWARE.md)
and [Qwen hardware guide](../demos/qwen3-1.7b/HARDWARE.md) contain detailed
datapath diagrams and implementation boundaries. Their numerical references
specify the implemented function; agreement with that function is distinct
from measuring model-quality loss relative to the original floating-point model.

On Tang, the trusted divider supplies reset and flash-side transport. The
signed-update admission/readback hashing and LMS verifier, and the home
permission logic and timers, run in the 25 MHz core domain. The selected top
connections and constraints determine each variant's actual clock boundaries.

## Configurations

**F-AWIC** fixes the accepted model commitment in hardware. **S-AWIC** admits
compatible weights under a fixed signature policy. **HWIC** fixes the weights
in the circuit. The FPGA implementations are assessed under a frozen
configuration assumption: their bitstream or AWS FPGA image, fixed constants
and trusted on-chip state form part of the root of trust.

### Measured FPGA images

The table covers the [benchmark selection](../benchmarks/fpga-speed/selection.json),
the two supplemental SimpleStories F2 captures in the [results](../benchmarks/fpga-speed/results.json)
and the earlier protected greedy Tang image for comparison. Each rate pools
254 cached intervals from two 128-output board trials. The greedy F2 S-AWIC
uses UTC timestamps before reference comparison. See the [benchmark protocol](benchmarks/FPGA-SPEED-BENCHMARK.md)
for timing boundaries. MHz denotes the configured inference clock. The F2
SDK did not provide a physical clock readback.

<!-- MEASURED-IMAGES:START -->
| Model · board | Configuration | K/V | MHz | Cached tokens/s | Image or evidence | Proof and timing scope |
| --- | --- | --- | --- | --- | --- | --- |
| SimpleStories · Tang | F-AWIC baseline | Unverified external DDR | 25 | 10.04 | `01b040cb830c` · [Runnable release](../demos/simplestories-v2-5m/PROGRAMMING.md) | Baseline component proofs, DDR signoff open |
| SimpleStories · Tang | F-AWIC protected K/V, reset-guarded greedy | Authenticated in external DDR | 25 | 7.05 | `0e9a17722a3e` · [Runnable release](../demos/simplestories-v2-5m/prebuilt/kv-protected-reset-guarded/README.md) | Reset simulation and board tests, DDR violations |
| SimpleStories · Tang | F-AWIC protected K/V, original greedy (historical) | Authenticated in external DDR | 25 | 7.03 | `90ac68150d0c` · [Earlier bitstream and capture](../demos/simplestories-v2-5m/benchmarks/fpga-speed/captures/protected-common-speed-20261026-r1/FINISHED.json) | Cache component proofs, DDR violations |
| SimpleStories · Tang | F-AWIC encrypted memory | Authenticated and encrypted in external DDR | 25 | 6.04 | `cfc8a3d8832b` · [Runnable release](../demos/simplestories-v2-5m/ENCRYPTED-MEMORY.md#install-or-restore) · public demonstration keys | Attention bridge only, DDR signoff open |
| SimpleStories · Tang | F-AWIC seeded, temperature 1 | Unverified external DDR | 25 | 9.93 | `d271626a7fb9` · [Runnable release](../demos/simplestories-v2-5m/STOCHASTIC-GENERATION.md#load-and-check-the-seeded-image) | Sampler component proofs, DDR signoff open |
| SimpleStories · Tang | F-AWIC protected K/V and seeded, temperature 1 | Authenticated in external DDR | 25 | 7.03 | `490a58526e6a` · [Runnable release](../demos/simplestories-v2-5m/prebuilt/protected-seeded-sampling/README.md) | Board tests, DDR violations |
| SimpleStories · Tang | S-AWIC signed updates | Unverified external DDR | 25 | 10.10 | `8472e592c68a` · [Runnable release](../demos/simplestories-v2-5m/variants/signed-update/tang/README.md) · public demonstration keys | Boot component proofs, DDR signoff open |
| SimpleStories · Tang | S-AWIC periodic reauthorization | Unverified external DDR | 25 | 7.64 | `92b334d6f160` · [Runnable token-ID demonstration](../demos/simplestories-v2-5m/variants/home-authorization/INSTALL.md) · public demonstration keys | Permission component proofs, timing violations |
| SimpleStories · F2 | S-AWIC periodic reauthorization, greedy (UTC) | Protected K/V | 75 | 10.83 | [Board measured](../evidence/simplestories-combined-sawic-f2/README.md#cached-generation-on-aws-f2) · private FPGA image | Board tests, routed clocks |
| SimpleStories · F2 | S-AWIC periodic reauthorization, guarded seeded, temperature 1 | Protected K/V | 75 | 10.79 | [Board measured](../evidence/simplestories-guarded-seeded-sawic-f2/README.md) · private FPGA image | Board tests, routed clocks |
| TLM26 · Tang | F-AWIC original schedule | On-chip scratch RAM | 12.5 | 1.61 | `87af51485847` · Buildable source and board records | Board tests, DDR signoff open |
| TLM26 · Tang | F-AWIC overlapped schedule | On-chip scratch RAM | 12.5 | 3.10 | `aeccf667a14c` · Source delta and board records | Board tests, DDR signoff open |
| TLM26 · Tang | F-AWIC overlapped schedule | On-chip scratch RAM | 50 | 9.08 | `4da8188c7c27` · [Runnable release](../demos/tlm26-moe/prebuilt/overlap-r2-50mhz/README.md) | Board tests, DDR signoff open |
| TLM26 · Tang | F-AWIC protected K/V, zero hold | Authenticated in external DDR (all five layers) | 50 | 10.71 | `08734ca67fd9` · [Runnable release](../demos/tlm26-moe/prebuilt/five-external-kv-zero-hold-50mhz/README.md) · [Held control](../demos/tlm26-moe/prebuilt/five-external-kv-zero-hold-50mhz/README.md#older-held-control) | Board tests, DDR signoff open |
| Qwen3-1.7B · F2 | F-AWIC | Unverified external K/V | 100 | 9.01 | [Runnable release](../demos/qwen3-1.7b/INSTALL.md) · public AWS FPGA image | Reported component proofs, routed clocks |
| Qwen3-1.7B · F2 | F-AWIC protected K/V | Authenticated external K/V | 100 | 7.19 | [Board measured](../demos/qwen3-1.7b/evidence/protected-common-speed-2026-11-25/capture.json) · private AWS FPGA image | Board tests, routed clocks |
| Qwen3-8B · F2 | F-AWIC | Unverified external K/V | 100 | 1.12 | [Runnable release](../demos/qwen3-8b/INSTALL.md) · public AWS FPGA image | Board tests, routed clocks |
<!-- MEASURED-IMAGES:END -->

Tang hashes identify individual bitstreams. A component proof covers the
named RTL and assumptions. A board test covers only the recorded workloads.
Neither establishes complete timing closure or a whole-image proof.

- **SimpleStories on Tang.** The [build inventory](../demos/simplestories-v2-5m/REPRODUCE.md#configuration-and-build-authority)
  distinguishes seven selected images and the older protected greedy image.
  See [K/V integrity](../demos/simplestories-v2-5m/KV-PROTECTION.md),
  [encryption](../demos/simplestories-v2-5m/ENCRYPTED-MEMORY.md),
  [seeded sampling](../demos/simplestories-v2-5m/STOCHASTIC-GENERATION.md),
  [signed boot](../demos/simplestories-v2-5m/variants/signed-update/tang/HARDWARE.md)
  and [periodic permission](../demos/simplestories-v2-5m/variants/home-authorization/HARDWARE.md).
- **TLM26.** A private digest ROM authenticates DDR weight pages.
  The [on-chip schedules](../demos/tlm26-moe/README.md#faster-measured-schedule)
  retain a 20 ms diagnostic hold. The five-layer external K/V image removes
  it. Use the linked held control to separate that change from the change
  in K/V storage. [Validation](../demos/tlm26-moe/VALIDATION.md) and
  [formal scope](../demos/tlm26-moe/FORMAL-STATUS.md) describe the limits.
- **Qwen3.** The public [1.7B](../demos/qwen3-1.7b/HARDWARE.md) and
  [8B](../demos/qwen3-8b/HARDWARE.md) images use private checked copies of
  HBM weight pages and plain K/V. The protected 1.7B board result uses
  a different, private image. Its published capture supports the recorded
  rate. The public image's source and proof claims stay with that image.

### Separate research configurations

| Configuration | Model admission | Mutable inference memory | Implementation and evidence |
| --- | --- | --- | --- |
| Qwen3-8B on four dies (RTL simulation) | Fixed image, independent page digests, time-limited grant | Authenticated K/V records checked against on-die commitments | [Card guide](../research/reusable-die/hbm-qwen-w4/protected/README.md), [tests and assumptions](../research/reusable-die/hbm-qwen-w4/protected/CONTROLS.md) |
| SimpleStories HWIC research | Fixed ROM baseline and separately identified spatial implementations | Private dynamic K/V requiring a physical memory implementation | [Runnable RTL checkpoint](../research/hwic/simplestories-2026-10-27/README.md), [integrated regression](../research/hwic/PROGRESS-2026-11-04.md), [memory and performance assessment](../research/hwic/PROGRESS-2026-11-05-FEASIBILITY.md) |

The separate [Qwen3-1.7B protected K/V simulation](../demos/qwen3-1.7b/variants/protected-kv-simulation/README.md)
compares the plain and authenticated stores at the attention input and checks how
each handles a corrupted K or V value. The simulation and both board captures are separate evidence.

The separate [Qwen3-8B protected K/V component](../demos/qwen3-8b/variants/protected-kv-simulation/README.md)
checks the first attention grouped-query pair at position zero across all 36
layer identities, with separate K/V corruption controls and transport bounds.
It has recorded same-clock simulation evidence; the measured 8B F2 image uses
plain K/V. Full-model and physical implementation qualification remain open.

The [four-die Qwen3-8B card](../research/reusable-die/hbm-qwen-w4/protected/README.md)
runs all 36 layers in RTL simulation. Each die independently checks weight and
embedding pages, K/V history and authenticated peer results. All four dies must agree before a token
can be released. The [memory model](../research/reusable-die/hbm-qwen-w4/protected/sim/q533_hbm.hpp)
supplies timing for the HBM and resident ciphertext. The demonstration keys are public.
See [what the controller enforces](../research/reusable-die/hbm-qwen-w4/protected/CONTROLS.md).

The [combined SimpleStories target](../demos/simplestories-v2-5m/variants/combined-security-simulation/README.md) supplies full-datapath RTL simulation evidence, with an [eleven-case validation record](../demos/simplestories-v2-5m/variants/combined-security-simulation/VALIDATION.json).

The [Qwen3-8B board measurements](../demos/qwen3-8b/measurements.json) provide a measured baseline for the [proposed reusable-die architecture](PROPOSED-REUSABLE-AWIC.md), whose Llama 8B and 405B deployments are proposals.

The runnable HWIC ROM checkpoint and the later spatial regression are different
RTL selections. Matching test-corpus counts do not transfer qualification
between them.

For the signed SimpleStories images, model admission
and permission to continue running are separate mechanisms. In the
reauthorization design, withholding renewal or losing access to home base
expires permission; offline rollback prevention independent of home policy is
not supplied. Its public test keys and entropy qualification limits are stated
in the [variant guide](../demos/simplestories-v2-5m/variants/home-authorization/README.md).

## Evidence and open joins

The end-to-end objective is that accepted operations implement the prescribed
model on their authorized logical state, and that usable computation and
observations remain confined to the specified service. Determinism alone does
not establish this. Token-value safety, authorization, session isolation,
completion under service assumptions, and physical implementation are distinct
obligations. The [formal argument and dependency map](FORMAL-ARGUMENT.md)
state the target and the provider-to-consumer obligations in more detail.

Read the evidence by scope: **proved** results apply to the source and
assumptions named in their theorem; **tested** results are finite simulation or
board observations; **open** obligations are not yet established. The linked
statements specify cryptographic, configuration and vendor assumptions.

| Obligation | Established evidence | Remaining join or condition |
| --- | --- | --- |
| Fixed model and checked-copy use | **Proved in named SimpleStories scopes:** native SHA compression/chaining, admission, sealed-copy ownership and selected consumption in [authentication and access](../demos/simplestories-v2-5m/formal/authentication-access/README.md); model-write exclusion in [implementation assurance](../demos/simplestories-v2-5m/formal/implementation-assurance/README.md) | Cryptographic resistance is assumed; complete startup-to-every-numerical-consumer composition and physical correspondence remain open |
| Baseline numerical meaning | **Proved segment:** [model reads](../demos/simplestories-v2-5m/formal/upstream-model-values/THEOREM.md), [Q computation](../demos/simplestories-v2-5m/formal/q-operator/THEOREM.md), and [RMSNorm through Q and query RAM](../demos/simplestories-v2-5m/formal/rms-q-segment/THEOREM.md) | Earlier activation meaning, remaining operators, graph sequencing and final token-publication joins remain open |
| Baseline command to token message | **Proved:** Under an accepted STEP, the shell can commit one candidate. An accepted CLEAR before bridge capture cancels it. Once the bridge captures the token, it fixes all five reply bytes. [Control-ownership theorem](../demos/simplestories-v2-5m/formal/public-control-ownership/THEOREM.md) | Open: which current-STEP head rows produced the candidate, their model-logit values, UART pin delivery and guaranteed completion. The candidate is arbitrary at the numerical-core boundary. |
| Working-state ownership and CLEAR | **Proved component scopes:** [session and cancellation histories](../demos/simplestories-v2-5m/formal/session-isolation/README.md), [protected K/V checks](../demos/simplestories-v2-5m/formal/authentication-access/README.md) and [CLEAR epoch](../demos/simplestories-v2-5m/formal/kv-clear-epoch/README.md) | Accepted K/V record → checked message → numerical consumer composition remains open. Checked-copy/capture facts do not establish the writer's numerical meaning or whole-device post-CLEAR isolation |
| Signed admission and permission | **Proved components:** Tang boot-page consistency and stream assembly; home permission/reset/startup controls. **Tested:** admission and permission campaigns. [Signed-update formal status](../demos/simplestories-v2-5m/variants/signed-update/tang/FORMAL-STATUS.md), [reauthorization formal status](../demos/simplestories-v2-5m/variants/home-authorization/FORMAL-STATUS.md) and their validation records | Complete cryptographic authorization and numerical composition, production key/entropy assumptions and physical implementation remain separate |
| Qwen authentication and computation | **1.7B component results reported:** [formal status](../demos/qwen3-1.7b/FORMAL-STATUS.md) connects authentication and reader/queue properties to the token-machine model input; both models have finite reference/FPGA comparisons | The 1.7B development solver bundle is not included. Complete operand admission/use, numerical refinement and whole-device composition remain open; [8B has no supplied proof suite](../demos/qwen3-8b/FORMAL-STATUS.md) |
| Physical behavior | **Tested:** selected FPGA campaigns and native implementation reports; **HWIC research:** finite RTL and separately identified block studies | Full timing/reset/CDC, RTL-to-image equivalence and physical security are not established by component proofs or successful tokens |
| Residual training capacity | [Methodology](analysis/RESIDUAL-TRAINING-METHODOLOGY.md) separates demonstrated access, proved bounds, conditional allowances and unresolved channels | No certified residual training fraction; permitted token-oracle use and physical access require their own analysis |

The [SimpleStories formal-status guide](../demos/simplestories-v2-5m/FORMAL-STATUS.md)
is the detailed index for its proof scopes. Overlapping assertion counts are
not additive progress measures. A safety proof that permits waiting or
fail-closed termination does not establish liveness, timing noninterference,
or that every failure decision is authorized.

## Source and build authority

A supported configuration is determined by its selected top, source contents,
compile order, parameters/defines, model assets, constraints and tool inputs.
Names such as `candidate`, `probe` or a historical board number do not determine
whether a file participates in the current circuit.

For Tang, follow the selected qualification record and
[build authority](../demos/simplestories-v2-5m/REPRODUCE.md#configuration-and-build-authority)
and [source-selection check](../demos/simplestories-v2-5m/REPRODUCE.md#source-selection-check).
The native project and Tcl settings select the physical build, including top,
constraints and options. An inherited source list may describe only members
or a base subset; matching member order alone is not a complete build recipe.
The home-authorization project
also includes its authorization and entropy sources. Separately acquired
vendor inputs are pinned by the build inventory.

For Qwen, each demo's `SOURCE-INPUTS.json`, implementation inventory and
`tools/prepare_hardware.py` identify and stage its selected source build.
`hardware/build/scripts/qwen_sources.tcl` and its synthesis consumer select
the compilation order, includes, defines and top. The
[1.7B](../demos/qwen3-1.7b/HARDWARE.md#configuration-and-build-authority) and
[8B](../demos/qwen3-8b/HARDWARE.md#configuration-and-build-authority) recipes
have distinct source and qualification records. Their finite source checks
are documented for [1.7B](../demos/qwen3-1.7b/REPRODUCE.md#source-selection-check)
and [8B](../demos/qwen3-8b/REPRODUCE.md#source-selection-check).
The [model-size reuse example](MODEL-SIZE-REUSE.md) shows what can be shared.
One generator derives the model address decoder from the tensor layout. It
reproduces the released 8B RTL byte for byte. For 1.7B, an induction proof
shows that every decoder output matches the release on every cycle after reset.

For a larger Qwen model, put layer count, dimensions and weight layout in the
build profile. Choose memory banking, pipeline depth and the execution schedule
from the required weight bandwidth, K/V traffic and cycles per token at the
target clock. A weight reader can serve several schedules if its interface
specifies when verified bytes become available and when a buffer can be reused
after CLEAR.

For the HWIC checkpoint, use its
[configuration and evidence map](../research/hwic/simplestories-2026-10-27/README.md#configuration-and-evidence),
which distinguishes the public ROM baseline from the later spatial, split K/V
and attention-reuse selections.

Frozen proof bundles, source snapshots and failed experiments preserve the
meaning of earlier results. They are not alternate current build targets.
New shared modules or changed source require explicit configuration bindings
and appropriate validation; renaming files or updating hashes cannot confer
the previous image's qualification on a successor.

## Reproduce representative results

Start from a clean release with Python 3.12. These root-level commands inspect
the delivered inventory and recompute the recorded benchmark:

```sh
python3.12 -I -S -B tools/verify_release.py --strict
python3.12 -I -S -B tools/fpga_speed_benchmark.py --check
python3.12 -I -S -B tools/check_measured_inventory.py
python3.12 -I -S -B -m unittest discover -s tools -p test_measured_inventory.py -v
```

The [inventory check](../tools/check_measured_inventory.py) compares the
measured-image tables here and in the SimpleStories reproduction and greedy
qualification guides with the benchmark records and the historical greedy
capture. Use `--show` to print the expected Markdown. The benchmark checker
independently recomputes the selected rates. Proof and timing summaries
require review against the linked guides when an image changes.

Strict checking rejects extra files. Keep environments and generated output
outside the release; on a working tree, follow the documented non-strict mode
instead of deleting local work.

| What to reproduce | Entry point | What the result establishes |
| --- | --- | --- |
| Recorded proof and board evidence | [SimpleStories reproduction](../demos/simplestories-v2-5m/REPRODUCE.md) and [CI](../.github/workflows/offline-checks.yml) | Integrity, recorded outcomes and the stated helper/fixture checks; a recorded-only command does not rerun a solver or FPGA |
| Tang command and memory proofs | [STEP, commit and reply ownership](../demos/simplestories-v2-5m/formal/public-control-ownership/README.md) and [K/V CLEAR epoch](../demos/simplestories-v2-5m/formal/kv-clear-epoch/LINUX-REPLAY.md) ([strict replay example](../demos/simplestories-v2-5m/formal/kv-clear-epoch/REPLAY-EXAMPLE.md)) | Fresh RTL compilation and solver checks for baseline token publication and the protected K/V epoch invariant, each on its own configuration |
| Qwen model-size reuse | [Run the address decoder comparison](MODEL-SIZE-REUSE.md#run-the-example) | Reproduce the 8B decoder source and prove that the generated 1.7B decoder matches every released module output after reset |
| Fresh RTL components | [Tang loader and Qwen command checks](RTL-CI.md) | Digital lint, elaboration and behavior of two production interfaces across eight configurations; full-chip and physical timing qualification remain separate |
| Numerical and hardware reproduction | [SimpleStories](../demos/simplestories-v2-5m/REPRODUCE.md), [Qwen 1.7B](../demos/qwen3-1.7b/REPRODUCE.md), [Qwen 8B](../demos/qwen3-8b/REPRODUCE.md) | Named reference, simulation or board checks; asset/tool and hardware prerequisites differ |
| HWIC full-model RTL | [Checkpoint replay](../research/hwic/simplestories-2026-10-27/README.md#reproduce) | Finite tensor/token comparisons against the independent reference, with a separate changed-weight rejection check |

## Engineering priorities

The current architecture preserves the public interfaces and numerical
contracts while the following work proceeds:

1. **Configuration and evidence consistency.** Keep one checked route from
   each supported configuration to its actual build and results. Consolidate
   development modules incrementally while retaining immutable release evidence.
2. **Proof composition.** Discharge the missing provider-to-consumer joins in
   the fixed-model argument; keep each assumption and open obligation visible.
3. **Physical closure.** Disposition clock-crossing and reset findings against
   actual netlists. Qwen already applies targeted Gray-bus and first-stage
   constraints; full qualification remains open. Broad exceptions can hide the
   paths that require validation.
4. **Measured scheduling improvements.** Profile compute, memory,
   authentication and stalls before widening hardware. Evaluate chunked prefill
   while preserving command semantics; batching independent tapes requires an
   explicit isolation and resource-policy design.
5. **HWIC memory feasibility.** Bind immutable weights, K/V SRAM and logic to
   compatible characterized implementations before pursuing whole-chip
   physical optimization.

The [common FPGA benchmark](benchmarks/FPGA-SPEED-BENCHMARK.md) measures
single-stream host-observed generation. The
[GPU references](benchmarks/H100-BENCHMARK.md) use their stated numerical,
batch and timing boundaries. These measurements cannot by themselves identify
the intrinsic cost of inference-only enforcement or predict a batched ASIC.
