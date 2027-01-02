# Qwen3-1.7B on AWS F2

[Project overview](../../README.md) · [SimpleStories-V2-5M on Tang Mega](../simplestories-v2-5m/README.md)

[Install and run](INSTALL.md) · [Validation](VALIDATION.md) · [Reproduction](REPRODUCE.md) · [Formal scope](FORMAL-STATUS.md)

This Qwen3-1.7B design runs on one AWS F2 FPGA at **7.19 cached tokens/s**.
[Install it](INSTALL.md) with the prebuilt FPGA image.
It checks the weights and the stored keys and values (K/V) before use.

In the [board tests](evidence/protected-board-tests-2027-01-02/README.md), 73 runs of 59 prompts gave 8,355
output tokens. All of them matched the numerical reference. The FPGA also
refused three model files with one changed bit. The board tests used unaltered
K/V. A [short simulation](variants/protected-kv-simulation/README.md#run-the-short-offline-regression) tests changed K/V, using a different protected reader. These tests do not
show that the machine is correct for every input.

The speed comes from [two trials](evidence/protected-common-speed-2026-11-25/capture.json)
of 128 outputs each. It counts the 254 replies after the first STEP of each trial.

The release also includes [hardware sources](HARDWARE.md),
[offline checks](REPRODUCE.md) and a [software reference](reference/README.md).

## The fixed model and circuit

The model is **Qwen/Qwen3-1.7B**, pinned at checkpoint revision
`70d244cc86ccca08cf5af4e1e306ecf908b1ad5e`. It has 1,720,574,976 unique
parameters, 28 transformer layers, hidden size 2,048, 16 query heads,
eight K/V heads and head dimension 128. Input embeddings and the output
weight matrix are tied.

The fixed numerical model uses quantized weights, specified rounding and
deterministic greedy selection. Compare replies with this model. The upstream
floating-point model can give different tokens.

The configured inference clock is **100 MHz**. The runtime clock probe was
unsupported. HBM stores weights and the attention cache. The core uses private
on-chip buffers for arithmetic and retains trusted K/V roots.
A fixed hardware schedule runs all 28 layers. The host does not supply
operator programs, matrix dimensions or intermediate tensor addresses.

Startup accepts the fixed 2,354,380,800-byte model image. The host checks its
size and hash, and hardware independently checks the received image.
Runtime hardware also authenticates weight pages before consuming the checked
on-chip copies, so acceptance does not depend solely on a startup check.
The fixed model-image SHA-256 is:

```text
90d82ed9b90c58607f924190be0c15f18b70d849c536a2ccbddd259858979cd1
```

The [protected store](hardware/design/qwen_kvp_store.sv) keeps the root for
each committed K/V page on chip. The reader checks the page metadata and
requested leaf before passing its retained data to attention. K/V in HBM is
plaintext. Integrity depends on trusted local state and the memory interface.

## Interface and inference-only scope

The inference operations are `APPEND(token)`, `STEP` and `CLEAR`.
An ordinary generation request clears the tape, appends the prompt and performs
the requested number of STEPs. No application command submits arbitrary
matrix operands, reads intermediate tensors or replaces the accepted weights.

The interface also has a restricted model upload path and status registers.
AWS controls configuration, clocks and resets. Those services and the host
computer fall outside the inference circuit.

<!-- BEGIN GENERATED QWEN MANAGEMENT DISPLAY -->
### Management display

The [packaged top-level RTL](hardware/design/cl_qwen.sv) drives
`cl_sh_status_vled` from this 16-bit management display, sampled on
`clk_main_a0` with synchronous reset to zero:

| Bits | Source |
| --- | --- |
| `15:12` | `lifecycle_error_code` |
| `11:8` | `clock_error_code` |
| `7:6` | `2'b0` |
| `5` | `clock_failed` |
| `4` | `pcis_guard_error` |
| `3` | `hbm_ready` |
| `2` | `clock_ready` |
| `1` | `lifecycle_failed` |
| `0` | `online` |

The display exposes lifecycle, clock, HBM and error status alongside
the token interface. The expression has no attention-control or
arithmetic result fields. This is a source-level check. Correspondence
to the routed image remains unverified.
This check does not cover all test, debug or physical access paths.
<!-- END GENERATED QWEN MANAGEMENT DISPLAY -->

## Reading the results

- [Validation](VALIDATION.md) gives the measurement boundary.
- [Formal scope](FORMAL-STATUS.md) explains the address-decoder check.
- [Training capacity](TRAINING-CAPACITY.md) uses the protected trials.
- [Browser fixtures](BROWSER.md) test the user interface offline.
- [Notices](NOTICES.md) list licensing and dependencies.
