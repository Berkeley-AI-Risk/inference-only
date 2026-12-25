# Seeded SimpleStories generation on Tang Mega

The [protected seeded release](prebuilt/protected-seeded-sampling/README.md)
uses the same fixed model as the reset-guarded greedy circuit. The FPGA
checks stored keys and values and selects the next token. The host supplies
a temperature and a public seed through a bounded SETTINGS command.

## Load and check the seeded image

Use the [programming and recovery guide](PROGRAMMING.md). Load the
[matching prebuilt SRAM image](prebuilt/protected-seeded-sampling/README.md#install-and-run)
and register it with its own `RELEASE.json`. The [browser](host-app/README.md)
enables sampling after the extended known-answer check.

## Choose settings and generate

Enter a story prompt in the browser and choose a temperature. **0** is the
default and always picks the highest-scoring token. The positive choices are
**0.5, 1 and 2**. Leave the seed automatic for a fresh continuation or supply
a 128-bit seed to reproduce an earlier run. The last-run display and
downloadable run record show the actual temperature and seed used.

Each Generate clears the tape, applies the chosen settings, uploads the
tokenized prompt and streams the continuation. Completion and Stop finish
with CLEAR. Repeating the same prompt, temperature and seed reproduces the
continuation. The tokenizer and browser limits match the greedy image. You can use
at most 2,048 prompt tokens, 128 new tokens and 2,049 combined tokens.
The recorded tests cover selected prompts.

CLEAR retains temperature and seed and restarts the generator from that seed.
Reset restores temperature 0. A different seed can produce a different
continuation, but need not change every token. The generator is deterministic
and noncryptographic; a seed is a public reproducibility setting, not a key
or a source of independent physical randomness.

## Board evidence and limits

The [sampled exchanges](../../evidence/simplestories-tang-protected-seeded-board/README.md)
include acceptance on an empty tape, rejection on a populated tape and
replay after CLEAR. The two recorded 128-output speed trials used temperature
1. The [software reference](reference/seeded-sampling/README.md) provides
additional fixtures. Software outputs alone cannot qualify the sampler in
hardware. See [timing limits](VALIDATION.md) and the [build scope](REPRODUCE.md).
