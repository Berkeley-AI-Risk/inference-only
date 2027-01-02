# Architecture and evidence

The hardware accepts token commands and runs a fixed language-model datapath.
It owns layer sequencing, tensor addresses, intermediate state and token
publication. Authenticated-weight designs (AWICs) check model weights against a
hardware approval policy; hardwired-weight designs (HWICs) encode the weights
in the circuit.

The [evidence assessment](EVIDENCE.md) connects the stories260K hardwired
proofs, measured FPGA designs and the simulated Ergo die to the
claims each can support.

The [configurations](#configurations) below identify the measured images
and their [source and build records](#source-and-build-authority).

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
    K --> G["Check external K/V before use"] --> D
    K -->|On-chip data| D
    P["Optional current home permission"] -. gates operation .-> S
    P -. gates publication .-> O
```

The diagram shows how commands, weights and working state meet in the
datapath. The [evidence map](#evidence-and-open-joins) identifies which of these
connections have proofs and which still need to be composed.

The public surface also includes configuration-specific provisioning and
observations. Seeded sampling accepts settings only on an empty, idle tape.
SimpleStories on F2 checks signed model admission and periodic authorization.
The Qwen design has a restricted model loader, status registers and a
[management display](../demos/qwen3-1.7b/README.md#management-display).
The host and platform have capabilities outside the inference command set.

## Configurations

**F-AWIC** fixes the accepted model commitment in hardware. **S-AWIC** admits
compatible weights under a fixed signature policy. **HWIC** fixes the weights
in the circuit. The FPGA implementations are assessed under a frozen
configuration assumption: their bitstream or AWS FPGA image, fixed constants
and trusted on-chip state form part of the root of trust.

### Measured FPGA images

The table covers the [benchmark selection](../benchmarks/fpga-speed/selection.json)
and the two supplemental SimpleStories F2 captures in the
[results](../benchmarks/fpga-speed/results.json). Each rate pools
254 cached intervals from two 128-output board trials. The greedy F2 S-AWIC
uses UTC timestamps before reference comparison. See the [benchmark protocol](benchmarks/FPGA-SPEED-BENCHMARK.md)
for timing boundaries. MHz denotes the configured inference clock. The F2
SDK did not provide a physical clock readback.

<!-- MEASURED-IMAGES:START -->
| Model · board | Configuration | K/V | MHz | Cached tokens/s | Image or evidence | Proof and timing scope |
| --- | --- | --- | --- | --- | --- | --- |
| SimpleStories · Tang | F-AWIC, reset-guarded greedy | External memory, checked | 25 | 7.05 | `0e9a17722a3e` · [Runnable release](../demos/simplestories-v2-5m/prebuilt/kv-protected-reset-guarded/README.md) | Reset simulation and board tests, DDR violations |
| SimpleStories · Tang | F-AWIC encrypted memory | External memory, checked and encrypted | 25 | 6.04 | `cfc8a3d8832b` · [Runnable release](../demos/simplestories-v2-5m/ENCRYPTED-MEMORY.md#install-or-restore) · public demonstration keys | Attention bridge only, DDR signoff open |
| SimpleStories · Tang | F-AWIC seeded, temperature 1 | External memory, checked | 25 | 7.03 | `490a58526e6a` · [Runnable release](../demos/simplestories-v2-5m/prebuilt/protected-seeded-sampling/README.md) | Board tests, DDR violations |
| SimpleStories · F2 | S-AWIC periodic reauthorization, greedy (UTC) | External memory, checked and encrypted | 75 | 10.83 | [Board measured](../evidence/simplestories-combined-sawic-f2/README.md#cached-generation-on-aws-f2) · private FPGA image | Board tests, private image |
| SimpleStories · F2 | S-AWIC periodic reauthorization, guarded seeded, temperature 1 | External memory, checked and encrypted | 75 | 10.79 | [Board measured](../evidence/simplestories-guarded-seeded-sawic-f2/README.md) · private FPGA image | Board tests, private image |
| TLM26 · Tang | F-AWIC original schedule | On-chip | 12.5 | 1.61 | `87af51485847` · Buildable source and board records | Board tests, DDR signoff open |
| TLM26 · Tang | F-AWIC overlapped schedule | On-chip | 12.5 | 3.10 | `aeccf667a14c` · Source delta and board records | Board tests, DDR signoff open |
| TLM26 · Tang | F-AWIC overlapped schedule | On-chip | 50 | 9.08 | `4da8188c7c27` · [Runnable release](../demos/tlm26-moe/prebuilt/overlap-r2-50mhz/README.md) | Board tests, DDR signoff open |
| TLM26 · Tang | F-AWIC, zero hold | External memory, checked | 50 | 10.71 | `08734ca67fd9` · [Runnable release](../demos/tlm26-moe/prebuilt/five-external-kv-zero-hold-50mhz/README.md) | Board tests, DDR signoff open |
| Qwen3-1.7B · F2 | F-AWIC | External memory, checked | 100 | 7.19 | [Runnable release](../demos/qwen3-1.7b/INSTALL.md) · [Board measured](../demos/qwen3-1.7b/evidence/protected-common-speed-2026-11-25/capture.json) | Board tests |
<!-- MEASURED-IMAGES:END -->

Tang hashes identify individual bitstreams. A component proof covers the
named RTL and assumptions. A board test covers only the recorded workloads.
Neither establishes complete timing closure or a whole-image proof.

- **SimpleStories on Tang.** The [build inventory](../demos/simplestories-v2-5m/REPRODUCE.md#configuration-and-build-authority)
  covers [reset-guarded greedy](../demos/simplestories-v2-5m/KV-PROTECTION.md),
  [encrypted memory](../demos/simplestories-v2-5m/ENCRYPTED-MEMORY.md) and
  [protected seeded sampling](../demos/simplestories-v2-5m/STOCHASTIC-GENERATION.md).
- **SimpleStories on F2.** The [greedy](../evidence/simplestories-combined-sawic-f2/README.md)
  and [seeded](../evidence/simplestories-guarded-seeded-sawic-f2/README.md)
  designs use signed admission and renewable permission. Both images are private.
- **TLM26.** A private digest ROM authenticates DDR weight pages.
  The [on-chip schedules](../demos/tlm26-moe/README.md#on-chip-kv-schedules)
  retain a 20 ms diagnostic hold. The five-layer external K/V image removes
  it. Use [Comparison with a 20 ms pause](../demos/tlm26-moe/prebuilt/five-external-kv-zero-hold-50mhz/README.md#older-held-control) to separate that change from the change
  in K/V storage. [Validation](../demos/tlm26-moe/VALIDATION.md) and
  [formal scope](../demos/tlm26-moe/FORMAL-STATUS.md) describe the limits.
- **Qwen3-1.7B.** The [protected board design](../demos/qwen3-1.7b/HARDWARE.md)
  checks weights and external K/V in HBM. The [prebuilt image](../demos/qwen3-1.7b/INSTALL.md) runs on AWS F2.
- **stories260K.** The [greedy](../evidence/stories260k-fit14/README.md) and
  [temperature-one](../evidence/stories260k-fit03/README.md) HWICs use
  on-chip weights and memory. Their board trials and proofs have separate scopes.

### Separate research configurations

| Configuration | Model admission | Mutable inference memory | Implementation and evidence |
| --- | --- | --- | --- |
| Released Ergo die (RTL simulation) | Each page checked against a built-in fingerprint before storage. The weight key enters unencrypted | Attention rows checked against a hash of their history kept on the die. Their encryption uses a test key in this release | [Die guide](../research/reusable-die/ergo-die/README.md), [limits](../research/reusable-die/ergo-die/LIMITS.md) |
| SimpleStories HWIC research | Fixed ROM baseline and separately identified spatial implementations | Private dynamic K/V requiring a physical memory implementation | [Runnable RTL checkpoint](../research/hwic/simplestories-2026-10-27/README.md), [integrated regression](../research/hwic/PROGRESS-2026-11-04.md), [memory and performance assessment](../research/hwic/PROGRESS-2026-11-05-FEASIBILITY.md) |

The [Ergo die](../research/reusable-die/ergo-die/README.md) is designed for a model with 1.1 trillion
parameters, split over eight dies. In the [card simulation](../research/reusable-die/ergo-card/README.md)
all eight dies matched the software model for two tokens with the first two of
the 64 layers. In two more tests, [one complete die with seven stand-ins](../research/reusable-die/ergo-die/LIMITS.md#what-has-been-tested)
ran these two layers and all 64 layers. None of these tests establishes hardware speed.

The [protected Qwen simulation](../demos/qwen3-1.7b/variants/protected-kv-simulation/README.md)
compares protected readers. The [SimpleStories P16 experiment](../demos/simplestories-v2-5m/simulation/protected-two-tape-p16/README.md)
compares schedules for two logical tapes. The
[combined SimpleStories simulation](../demos/simplestories-v2-5m/variants/combined-security-simulation/README.md)
checks model admission, renewal, replacement and cache handling. Its inputs
are independent of the F2 images.

## Evidence and open joins

The [whole-device argument](FORMAL-ARGUMENT.md) and
[SimpleStories replay records](PROOF-REPLAYS.md#simplestories) cover
[flash sampling and loader order](../evidence/simplestories-four-bank-boot/README.md),
the [first-token value range in the numerical reference](../evidence/simplestories-first-v-profile/README.md),
a [successful STEP](../evidence/simplestories-g50-history/README.md) and
[cancellation of one isolated, timely read](../evidence/simplestories-g50-clear/README.md),
alongside the [CLEAR epoch](../demos/simplestories-v2-5m/formal/kv-clear-epoch/README.md)
and [encrypted guard](../demos/simplestories-v2-5m/formal/kv-return/README.md)
checks. It remains to connect the first value to the circuit write and prove
the numerical winner. Connecting approved weights, authenticated K/V and model
arithmetic across every execution, including cancelled requests without a
reply, also remains open.

## Source and build authority

The Tang [configuration checker](../demos/simplestories-v2-5m/tools/check_configuration_sources.py)
checks the guarded recipe and encrypted project against the pinned inputs.
The protected seeded image supplies input hashes and a bitstream. The
[Qwen checker](../demos/qwen3-1.7b/tools/check_configuration.py) follows the
synthesis list for the protected board design. The [HWIC evidence map](../research/hwic/simplestories-2026-10-27/README.md#configuration-and-evidence)
identifies its separate builds.

## Reproduce representative results

From a clean checkout, run these offline checks.

```sh
python3.12 -I -S -B tools/verify_release.py --strict
python3.12 -I -S -B tools/fpga_speed_benchmark.py --check
python3.12 -I -S -B tools/check_measured_inventory.py
python3.12 -I -S -B tools/check_qwen_package.py
python3.12 -I -S -B demos/simplestories-v2-5m/tools/check_timing_disclosure.py
```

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
