# SimpleStories S-AWIC inference on AWS F2

On one physical F2 boot, the chip admitted signed SimpleStories-V2-5M model A
and returned token 108 after the host appended token 1. This image uses greedy
decoding. Each STEP returns the highest-scoring token. The host then ran six
prompts twice. **All 1,026 generated tokens matched the reference**, excluding
the initial 108. Both passes returned token 15 after the full 512-token prefix.
[Recorded inputs and outputs](two-pass-wire-summary.json)

| Prompt | Input tokens per pass | Matching outputs in pass 1 | Matching outputs in pass 2 |
| --- | ---: | ---: | ---: |
| around128 | 1 | 128 | 128 |
| fox128 | 8 | 128 | 128 |
| help64 | 7 | 64 | 64 |
| moon64 | 9 | 64 | 64 |
| prefix128 | 128 | 128 | 128 |
| prefix512 | 512 | 1 | 1 |

The board acknowledged CLEAR before each prompt. The host read 2,370 successful
command replies across the trial, including the initial APPEND and STEP. By
the end of the second pass, the board had verified 51 authorization grants for
model A. This physical trial exercised signed admission, ordinary inference
with protected K/V, CLEAR, and renewal. The chip encrypts K/V with AES-SIV before
they leave it for the card's memory, and checks them when they return. The keys are
public demonstration keys, and the board trial used unaltered memory. Signed model replacement, denial and
stale K/V handling have separate [simulation evidence](../../demos/simplestories-v2-5m/variants/combined-security-simulation/README.md).

The board and the simulation use different Home signing keys. The board's
[recorded build](two-pass-wire-summary.json) used an LMS tree of height 10
for Home. Its signer reserved 51 distinct leaves, numbered 0 through 50,
under a trial limit of 96 signatures. The
[simulation verifier](../../demos/simplestories-v2-5m/variants/combined-security-simulation/inputs/components/swic/su_lms_verify.sv)
uses height 5. Each signature needs a fresh leaf, including a renewal.
A height-10 key can sign at most 1,024 messages over its lifetime. A
height-5 key can sign at most 32. Rebooting the board does not replenish a key.
The signer's record establishes which leaves it reserved. The board's
counter records how many grants it verified.

The private FPGA image met its routed 75 MHz inference and 250 MHz host clock
constraints. Worst setup slack was +0.071 ns and worst hold slack was +0.010 ns.
All 201,385 routable nets routed. Four critical clock crossings matched the
static shell reference and zero unresolved critical crossings remained in
project logic. The guest SDK did not provide a physical clock readback.

### Cached generation on AWS F2

The F2 board measured **10.8 cached tokens/s** on the two `around128`
trials above. Each started with CLEAR and prompt token 378 and returned all
128 expected tokens. From the first reply to the last, 127 cached intervals
took 11.726785 seconds in pass 1 and 11.719233 seconds in pass 2. Pooling them
gives 254 / 23.446018 seconds. This excludes the first token and includes
host work between replies. [Timestamps and token IDs](around128-reply-times.json)

The F2 host recorded UTC wall-clock timestamps after checking the command ID
and packed reply format, immediately before comparing the returned token with
the reference. The common benchmark uses a monotonic clock after validation.
The F2 rate therefore appears as a supplemental measurement in the
[benchmark results](../../benchmarks/fpga-speed/results.json).
Run `python3 -I -B tools/fpga_speed_benchmark.py --check` from the repository
root to reproduce it.

### A second board capture

A different private image completed five prompts on one boot and matched 512
outputs. Its signer reached a 25-grant cap before the host read the output for
the sixth prompt. [Second capture](wire-summary.json)

### Check the recorded tokens

From the repository root, compare both captures with the
[public reference sequences](../../demos/simplestories-v2-5m/tests/reference-cases.json).
The check runs offline.

```sh
python3 -I -B evidence/simplestories-combined-sawic-f2/check.py
```
