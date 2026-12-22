# Checking the Qwen3-1.7B model-address decoder

The decoder translates the fixed sequencer’s tensor region, operation, layer
and tile, token or position index into a 32-bit byte offset and a length.
It returns an error for invalid requests.

The [generator](../tools/model_size_reuse/generate_model_address.py) uses
[geometry and layout routines](../tools/model_size_reuse/model_geometry.py)
to turn the [pinned configuration](../tools/model_size_reuse/SOURCE.json)
into constants in the circuit. Qwen3-1.7B has 28 layers, hidden width 2,048,
feed-forward width 6,144, 16 query heads, 8 K/V heads and tied embeddings.
The position-address range is 32,768. Other geometries need their own validation.

## Run the example

From the repository root, with Python 3.12 and Yosys installed:

```sh
python3.12 -I -S -B tools/model_size_reuse/run.py --output /tmp/qwen-decoder-reuse
```

Use a fresh output directory outside the repository. The runner copies the
released decoder into that directory and checks its original bytes before
and after the comparison. No model weights or vendor models are needed.

For the digest-pinned Linux tool installation used by the proof workflow:

```sh
MODEL_REUSE_WORK=$(mktemp -d)
python3.12 -I -S -B demos/simplestories-v2-5m/formal/kv-clear-epoch/install_linux.py --out "$MODEL_REUSE_WORK/tools"
python3.12 -I -S -B tools/model_size_reuse/run.py --tool-receipt "$MODEL_REUSE_WORK/tools/TOOLS.json" --output "$MODEL_REUSE_WORK/check"
```

The receipt selects Yosys by its installed path, executable digest and version.
Native runs record their actual tool identity. The installer downloads the
pinned tools; the example itself runs offline.

The [formal replay workflow](../.github/workflows/formal-replay.yml) runs this
example with the installed tools. Its artifact retains `RESULT.json`, the
induction log and the deliberate-defect counterexample.

## What the checks establish

For 1.7B, a Yosys miter compares every module output. The base case samples
`rst_n=0` initially; later inputs, including CLEAR, reset and backpressure,
are arbitrary. Both the base case and the temporal-induction step must pass.
See the [Yosys SAT command reference](https://yosyshq.readthedocs.io/projects/yosys/en/latest/cmd/index_formal.html).

A control flips byte-address bit 5 on accepted weight-code requests in a scratch
copy. It must compile and produce a reachable output mismatch after reset.
`RESULT.json` records the accepted request and mismatching addresses;
`mutant.log` and `counterexample.json` retain the actual witness. A timeout,
syntax error or missing counterexample fails the example.

This check covers one digital module. Model
packing correctness, authentication, scheduling, full-chip integration and
physical qualification have separate evidence. The demo build selects the
released source files.
