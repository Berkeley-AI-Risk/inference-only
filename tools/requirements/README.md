# Python environments

Use a fresh virtual environment for each task. Run pip from the repository
root with the file in the table, for example
`python -m pip install --require-hashes -r tools/requirements/qwen-text.txt`.
Each file requires wheels with matching SHA-256 hashes. If a platform lacks
a matching wheel, installation stops.

| Task | Python | Install from |
| --- | --- | --- |
| SimpleStories and Qwen browser apps | 3.12 | [Shared browser packages](../../demos/simplestories-v2-5m/host-app/requirements.txt) |
| SimpleStories integer reference | 3.12 | [Reference](../../demos/simplestories-v2-5m/reference/requirements.txt) |
| SimpleStories UART and HWIC checks using NumPy alone | 3.12 | [NumPy](numpy.txt) |
| Qwen text conversion | 3.12 | [Tokenizer](qwen-text.txt) |
| Qwen model preparation | 3.12 | [Model tools](qwen-model.txt) |
| SimpleStories H100 benchmark | 3.10 on Linux x86-64 | [PyTorch for CUDA 12.6 and benchmark packages](h100-cu126.txt) |

Some evidence packages include their original requirements as inputs to a
recorded measurement or source inventory. Keep those files intact. Use the
files above for new environments.

The Python 3.12 files cover the direct packages and their dependencies.
To review an update, resolve the direct pins with
`uv pip compile --python-version 3.12 --universal --only-binary :all: --generate-hashes`
and check the wheel hashes and platform markers before replacing the list.
For the H100 use the [CUDA 12.6 index](https://download.pytorch.org/whl/cu126/torch/)
for the named Linux wheel and include its dependencies in the Python 3.10
resolution. Keep model downloads and board access separate from installation.
