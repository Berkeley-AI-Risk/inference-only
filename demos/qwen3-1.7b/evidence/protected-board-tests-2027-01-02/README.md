# Board tests of Qwen3-1.7B on AWS F2

[Guide](../../README.md) · [Install and run](../../INSTALL.md) · [Validation](../../VALIDATION.md)

On January 2, 2027, we ran the prebuilt image `agfi-0ece678a652e7a332` on an
AWS F2 instance: 73 runs with 59 different prompts. **All 8,355 output tokens
matched the [numerical reference](../../reference/README.md).** Each run used the
released host program and the fixed model image.

| Runs | What they check |
| ---: | --- |
| 9 | The published speed test, twice, and seven published reference cases with prompts of up to 512 tokens |
| 50 | New prompts with 128 outputs each: stories, facts, code, lists and chat, in seven languages |
| 2 | New prompts of 1,024 and 2,048 tokens with 32 outputs each |
| 6 | An answer cut off after 3, 5 or 40 tokens, then another conversation at once |
| 5 | Earlier prompts again. They gave the same tokens |
| 1 | A prompt straight after the FPGA had refused a STEP on an empty tape |

[`cases.jsonl`](cases.jsonl) has the prompts and the reference's tokens, and
[`replies.jsonl`](replies.jsonl) has the FPGA's. To compare them:

```sh
python3.12 -I -S -B demos/qwen3-1.7b/evidence/protected-board-tests-2027-01-02/check.py
```

## Changed model files

We changed one bit of the model file: near the start, in the middle, or in the
last byte. The released host program refused all three files before sending
them. We then removed that check from a test copy of the program. This time the
FPGA itself refused each file and gave no token. With the unchanged file, the
same test copy loaded the model and passed the self-test.
[Record](altered-model-files.txt)

## Speed with longer texts

Each later step reuses the stored K/V of all earlier tokens, so it takes longer
as the text grows.

| Tokens on the tape | Time per step |
| ---: | ---: |
| about 70 | 139 ms |
| about 520 | 156 ms |
| about 1,040 | 178 ms |
| about 2,060 | 221 ms |

These are averages over the 15 or 31 steps after the first output.

## What this doesn't show

- **Changed K/V.** The FPGA used unaltered K/V in all runs.
- **Every input.** 59 prompts can't show that the circuit is always right, and
  no prompt was longer than 2,048 of the 32,768 possible tokens.
- **An independent test.** We ran it in the account that owns the image.
- **A reset in the middle of a step.** The host program waits for each token.
