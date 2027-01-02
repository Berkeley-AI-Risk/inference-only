# Qwen3-1.7B validation

[Guide](README.md) · [Install and run](INSTALL.md) · [Offline checks](REPRODUCE.md) · [Formal scope](FORMAL-STATUS.md)

The [protected capture](evidence/protected-common-speed-2026-11-25/capture.json)
records two trials of 128 outputs each for the same one-token prompt.
The [source review](evidence/protected-common-speed-2026-11-25/source-review.json)
pins the instrumented host files, raw logs, software oracle and image records.
The [measurement checker](../../tools/check_qwen_measurements.py) compares
the replies with the saved reference and pools the 254 cached intervals.
They give **7.19 tokens/s**. The interval includes host command and reply
time. It excludes the first STEP in each trial.

The [board tests](evidence/protected-board-tests-2027-01-02/README.md) cover more prompts on the same image: 73
runs of 59 prompts of 1 to 2,048 tokens. Every output token matched the
software reference. They also cover answers that were cut off, repeated
prompts and altered model files. Nobody outside the project has repeated them.
These results establish neither whole-machine correctness nor a timing or
clock-domain-crossing guarantee.

The [software records](evidence/reference/CHECKS.json) cover 507 loaded
tensors, a 15-token CPU smoke check and 435 tokens across seven prompts on
MPS. These are separate from the board trials and the
[protected prefetch simulation](variants/protected-kv-simulation/README.md).
