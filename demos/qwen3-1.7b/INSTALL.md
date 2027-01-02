# Run Qwen3-1.7B on AWS F2

[Guide](README.md) · [Board tests](evidence/protected-board-tests-2027-01-02/README.md) · [Numerical reference](reference/README.md) · [Licenses](NOTICES.md)

The FPGA runs the model. A Linux host loads the fixed weights and sends tokens.
You don't need to build any hardware.

Without an FPGA, [prepare the model](#prepare-the-fixed-model) only. The
software reference and the RTL simulation use the same file.

## What you need

- An AWS F2 instance in `us-east-1`, where the image is. We used an
  `f2.6xlarge` with Ubuntu 24.04. AWS charges for it while it runs, and your
  account needs a quota for F2.
- Python 3.12, a C++17 compiler, `make` and the OpenSSL headers. On Ubuntu 24.04:
  `sudo apt install git build-essential python3.12-venv python3.12-dev libssl-dev`
- The [AWS FPGA SDK](https://awsdocs-fpga-f2.readthedocs-hosted.com/latest/sdk/README.html).
  The steps below install it.
- About 25 GB of free disk space for the model, its source files and the Python
  packages.

Clone both repositories on the instance:

```sh
git clone https://github.com/Berkeley-AI-Risk/inference-only.git
git clone https://github.com/aws/aws-fpga.git
git -C aws-fpga checkout b603a81f65666e0cf7a67ee5cf18b148eb6b08c3
```

## Prepare the fixed model

From `inference-only/demos/qwen3-1.7b`:

```sh
python3.12 -m venv .venv-model
.venv-model/bin/python -m pip install --require-hashes -r ../../tools/requirements/qwen-model.txt
.venv-model/bin/python tools/prepare_model.py \
  --source local/upstream --download --output local/model-memory.bin --threads 8
```

`--download` fetches the pinned Qwen checkpoint and tokenizer. Omit it if
`--source` already contains them. The program checks the files and refuses to
write a model with another hash. The result must be **2,354,380,800 bytes**,
with SHA-256:

```text
90d82ed9b90c58607f924190be0c15f18b70d849c536a2ccbddd259858979cd1
```

You can also prepare it on another computer and copy it to the instance. Keep
it outside version control.

## Load the FPGA image

The image is **`agfi-0ece678a652e7a332`** (`afi-0396dd81d974b34df` in `us-east-1`), for shell
`0x10212415`. Loading it clears whatever runs in slot 0.

```sh
cd /path/to/aws-fpga
source sdk_setup.sh
sudo fpga-clear-local-image -S 0
sudo fpga-load-local-image -S 0 -I agfi-0ece678a652e7a332
sudo fpga-describe-local-image -S 0
```

The last command must show this image ID, `loaded` and `ok`.

## Load the model and test it

In the same shell:

```sh
cd /path/to/inference-only/demos/qwen3-1.7b
make -C host
sudo host/qwen_host --slot 0 load local/model-memory.bin
sudo host/qwen_host --slot 0 self-test
sudo host/qwen_host --slot 0 clear
```

Loading takes a few minutes. The host program checks the file's hash, and the
FPGA checks what it receives. The self-test must return the tokens **25, 358
and 1184**. If anything fails, load the FPGA image again before you retry.

## Generate text

```sh
python3.12 -m venv .venv-text
.venv-text/bin/python -m pip install --require-hashes -r ../../tools/requirements/qwen-text.txt
sudo .venv-text/bin/python host/qwen_text.py --host-client "$PWD/host/qwen_host" \
  --prompt 'Explain what an FPGA is in two sentences.' --count 128 --stop-at-end
```

Each run starts a new conversation. Add `--raw` to continue a text instead of
answering it. Expect about seven tokens per second for short texts and
[fewer for long ones](evidence/protected-board-tests-2027-01-02/README.md#speed-with-longer-texts).
Reading the prompt takes as long per token as writing the answer.

**Stop the instance when you finish.** Closing the SSH session doesn't stop the
charges, and its disks cost money until you delete them.

## What we tested

We ran these steps on January 2, 2027, in the AWS account that owns the image,
with one difference. We downloaded the checkpoint with the shorter package list
`model/requirements.txt`. With the list above, we repeated only the packing. The
instance already had the AWS tools and the Ubuntu packages. We haven't tried a
new instance or a second account.
