# SimpleStories-V2-5M on Tang Mega

SimpleStories-V2-5M is a small language model that writes short stories. This
guide covers three designs that run it on a Tang Mega FPGA board. The FPGA runs
the model and picks each next token. The host computer turns text into tokens
and displays the replies.

Each design is a Fixed-Commitment AWIC (F-AWIC) that accepts one fixed model.
The weights and the model's memory of the conversation, its keys and values
(K/V), sit in external memory. The FPGA checks both before use.

The board tests cover selected prompts and used unaltered memory. Rejection of changed or out-of-date K/V was tested in a [simulation of the K/V guard](simulation/kv-protected/README.md). No proof covers the whole device. In all
three images, some paths in the FPGA vendor's memory controller miss their
timing targets, so a memory reply could be wrong. See [Validation](VALIDATION.md).

Run the commands in this guide from the demonstration directory.

```sh
cd inference-only/demos/simplestories-v2-5m
```

## Supplied configurations

| Tang Mega image | Cached tokens/s | External storage |
| --- | ---: | --- |
| [Reset-guarded greedy](prebuilt/kv-protected-reset-guarded/README.md) | 7.05 | Plaintext with integrity checks |
| [Encrypted memory](ENCRYPTED-MEMORY.md) | 6.04 | Ciphertext with public demonstration keys |
| [Protected seeded sampling](prebuilt/protected-seeded-sampling/README.md) | 7.03 | Plaintext with integrity checks |

The encrypted image shows how encryption would work. Its keys are published, so it keeps nothing secret.

The [common benchmark](../../docs/benchmarks/FPGA-SPEED-BENCHMARK.md)
pools two 128-output trials, excluding the first reply of each. The
[seeded run](STOCHASTIC-GENERATION.md) uses temperature 1.

## Run the web demonstration

For the reset-guarded protected greedy configuration, follow the
[SRAM installation and browser qualification](prebuilt/kv-protected-reset-guarded/README.md).

Read [PROGRAMMING.md](PROGRAMMING.md) completely for the supported board,
matching model/image installation and guarded backup/restoration. Then follow
the [host application guide](host-app/README.md) to qualify the loaded
image, launch the local web interface, connect USB and generate a story.
Changing designs requires the matching FPGA configuration; encrypted memory
also requires the matching ciphertext flash payload. The web app does not
reprogram the board or select a different model.

## Implementation and evidence

- [Hardware architecture](HARDWARE.md), [K/V protection](KV-PROTECTION.md) and
  [encrypted memory](ENCRYPTED-MEMORY.md).
- [Protected two-tape P16 simulation](simulation/protected-two-tape-p16/README.md) compares serial and paired decoding on independent histories and checks four targeted CLEAR cases.
- [Validation](VALIDATION.md) and [source and image inventory](REPRODUCE.md#configuration-and-build-authority).
- [Proof scope](FORMAL-STATUS.md) and [the argument across components](../../docs/FORMAL-ARGUMENT.md).
- [Numerical reference](reference/reference/model.py) and [seeded software fixtures](reference/seeded-sampling/README.md).

## Analysis

The [inference-only assessment](INFERENCE-ONLY.md) describes the access and
security assumptions. The [training-capacity assessment](TRAINING-CAPACITY.md)
and [shared methodology](../../docs/analysis/RESIDUAL-TRAINING-METHODOLOGY.md)
state the conditional arithmetic scenarios and their limits.

## Signed model updates

The [greedy](../../evidence/simplestories-combined-sawic-f2/README.md) and
[reset-guarded seeded](../../evidence/simplestories-guarded-seeded-sawic-f2/README.md)
Signed-Update AWICs (S-AWICs) ran on AWS F2. Both check the model package,
require periodic reauthorization and protect K/V. Both images are private. The board runs admitted one signed model and renewed its permission. Model replacement, refusal and expired permission were tested in the combined simulation.
Until a protected signed-update image is public, there is no signed-update design that people can run themselves.
The [combined simulation](variants/combined-security-simulation/README.md) can be replayed without a board.

## Combined security simulation

The [simulation](variants/combined-security-simulation/README.md) joins signed
model admission, periodic reauthorization, encrypted memory and K/V checks.
The [shared K/V engine experiment](../../evidence/simplestories-combined-shared-kv/README.md)
covers two approved model domains. These simulation results have separate
inputs and do not qualify a board image.
