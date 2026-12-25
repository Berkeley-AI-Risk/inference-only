# Qwen3-1.7B validation

[Guide](README.md) · [Offline checks](REPRODUCE.md) · [Formal scope](FORMAL-STATUS.md)

The [protected capture](evidence/protected-common-speed-2026-11-25/capture.json)
records two trials of 128 outputs each for the same one-token prompt.
The [source review](evidence/protected-common-speed-2026-11-25/source-review.json)
pins the instrumented host files, raw logs, software oracle and image records.
The [measurement checker](../../tools/check_qwen_measurements.py) compares
the replies with the saved reference and pools the 254 cached intervals.
They give **7.19 tokens/s**. The interval includes host command and reply
time. It excludes the first STEP in each trial.

These trials check one prompt and one fixed image. The image is private.
There is no independent install test here. The host logs establish neither
whole-machine correctness nor a timing or clock-domain-crossing guarantee.

The [software records](evidence/reference/CHECKS.json) cover 507 loaded
tensors, a 15-token CPU smoke check and 435 tokens across seven prompts on
MPS. These are separate from the board trials and the
[protected prefetch simulation](variants/protected-kv-simulation/README.md).
