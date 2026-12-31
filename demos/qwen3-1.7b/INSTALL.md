# Prepare Qwen3-1.7B locally

[Guide](README.md) · [Numerical reference](reference/README.md) · [Licenses](NOTICES.md)

The protected AWS F2 image is private. Readers cannot install that image.
These steps prepare the fixed model for the software reference and the RTL
simulation. No AWS instance is needed.

## Prepare the fixed model

From `demos/qwen3-1.7b`:

```sh
python3.12 -m venv .venv-model
.venv-model/bin/python -m pip install --require-hashes -r ../../tools/requirements/qwen-model.txt
.venv-model/bin/python tools/prepare_model.py \
  --source local/upstream --download --output local/model-memory.bin --threads 8
```

The explicit `--download` fetches the pinned public Qwen checkpoint and tokenizer,
not the current contents of a moving model branch. Omit it if `--source` already
contains the complete pinned snapshot. The preparer verifies the upstream files,
checks that the output head and embeddings agree, uses the specified quantization
and layout, and refuses to accept an output with any other hash.

The result must be **2,354,380,800 bytes**, with SHA-256:

```text
90d82ed9b90c58607f924190be0c15f18b70d849c536a2ccbddd259858979cd1
```

Keep the output outside version control. The [reference guide](reference/README.md)
explains how to compare tokens on a CPU. See [Reproduction](REPRODUCE.md)
for checks that use only the recorded files.
