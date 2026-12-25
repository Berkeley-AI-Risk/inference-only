# Fixed numerical reference

[Qwen guide](../README.md) · [Model preparation](../INSTALL.md)

This software computes the same fixed numerical model used to check the FPGA.
It is a verification tool, not a software fallback for the browser app and not
a GPU-speed benchmark. It uses W8×A16 integer projections, specified FP32/BF16
rounding and reduction orders, and the circuit's fixed nonlinear tables.
It does not call a Transformers generation pipeline.

First reconstruct `model-memory.bin` using [the preparation guide](../INSTALL.md).
From the Qwen directory, with the model-preparation Python environment active:

```sh
python -B reference/run_reference.py --model-image /path/to/model-memory.bin \
  --campaign full-smoke --backend cpu --threads 8 --output reference-smoke.json
```

The smoke suite compares 15 output tokens. Use `--campaign all` for
the longer continuations in the seven-prompt software record. The runner
uses a fixed output length even after an end-of-response token.

An Apple Silicon computer may use `--backend mps`. The default memory fraction
is 0.2 of the Metal recommended working-set memory. CPU operation needs no GPU;
allow roughly 16 GB of available RAM for short-prompt reference runs. The full
suite is slower because the reference processes the 512-token prompt serially.
The runner refuses a mismatching model image and does not overwrite results.

The numerical operations and token-machine schedule were copied from the
reference used for hardware qualification. [SOURCE-BINDING.json](SOURCE-BINDING.json)
records the unchanged function bodies and source hashes. The packaging changes
replace private archive paths with a loader for the public fixed memory image.
That source comparison does not prove the new loader correct: loading and
end-to-end token regeneration are checked separately.

The [packaged checks](../evidence/reference/CHECKS.json) record equality of
all 507 loaded tensors (197 quantized matrices with their scales, and 113
normalization vectors) with the numerical reference. The CPU smoke check
regenerated 15 tokens. The MPS check regenerated 435 tokens. Both are
software results. The [package checker](../../../tools/check_qwen_package.py)
checks the saved numerical source identities and shared token prefixes.
The portable command above reads the packaged software fixtures. The
recorded driver hashes refer to the exact runs that produced the fixtures.
