# Does a live grant renewal change Qwen3-8B generation?

**Both runs produced the same two token IDs, `[11, 358]`, from prompt
token `9707`.** All 151,936 BF16 vocabulary scores matched bit for bit on
each prediction. The controller renewed the grant while the second
prediction was running. Neither STEP took an extra clock.

| Prediction | Input | Uninterrupted | Renewed | STEP clocks in each run |
| --- | ---: | ---: | ---: | ---: |
| First | 9707 | 11 | 11 | 515,914 |
| Second | 11 | 358 | 358 | 515,790 |

The [native events and results](results.json) show session `88720001`
processing token 11 at position 1 when renewal was submitted at age
750,000. The new deadline was visible at age 750,027, still in layer 17
(numbered from zero). At the old deadline the card was in layer 21.
It delivered token 358 at age 1,031,706, **231,706 clocks beyond the
original deadline**. Both runs passed 288 layer comparisons against
the reference (36 layers × four dies × two predictions). The complete
residual and vocabulary byte streams agreed between runs.

## Experiment

The two runs use the same compiled four-die card, the same trained Qwen3-8B
image and the same greedy decoder. The image uses signed eight-bit projection
weights and BF16 embeddings. W4 is the name of this card design. The
[model and simulator pins](inputs.json) identify the exact variant.

Each process starts with empty history, admits a version 2 grant, appends
token 9707 once and requests two predictions. The controller feeds the first
winner back into the second STEP. The host supplies no second input token,
restored history, saved prediction or layer activation. The expected IDs in
the host are assertions checked after the card produces each result.

* **Uninterrupted.** The initial deadline is 2,000,000 active clocks.
* **Renewed.** The initial deadline is 800,000 active clocks. At age 750,000
  the host submits a single extension to 2,000,000 through the grant port.
  Verification runs while the second STEP is already processing the first
  prediction. Time continues to count against the original deadline.

The [grant generator](grants.cpp) makes deterministic AES-GCM test records
in advance. Separate simulated boot epochs keep the two admissions from
using the same nonce with different plaintexts. This changes session IDs
and traffic keys **between** runs. The [passive monitor](monitor.svh)
checks on every active clock that permission, session ID, traffic keys and
the running timer stay continuous **within** each run. It records handshakes,
the first observed new deadline and the crossing of the original deadline.
The monitor never writes the card or prints a key.

The [comparison](compare.py) pairs the native residual and score blocks by
STEP, rank and offset and compares their bytes directly. It also checks
the layer outputs and full vocabulary against the independently computed
[W8 reference](https://github.com/Berkeley-AI-Risk/inference-only/blob/e3d90e4a9dc1b0c5158c0ea3a63914795693c258/research/reusable-die/hbm-qwen-w4/card/oracle/short.json), and checks STEP clocks,
phase traces, per-rank counters and timing profiles against the original
[protected run](https://github.com/Berkeley-AI-Risk/inference-only/blob/e3d90e4a9dc1b0c5158c0ea3a63914795693c258/research/reusable-die/hbm-qwen-w4/protected/evidence/short.json). The [input check](paired.py)
verifies the original sealed shards, tables and 516 digest banks before and
after the runs. The original installation remains pinned to the original RTL.
This experiment binds its data to the separately staged renewable build.

## Check the recorded evidence

From this directory in the public checkout, use Python 3.12.

```sh
python3.12 -I -S -B compare.py
python3.12 -I -S -B test_record.py
```

These commands regenerate the simulator sources, check the compact record
and test rejection of corrupted records. The published hashes identify the
native logs and executable. Recomputing the raw byte comparisons requires
the trained run below. The residual digest covers the concatenated binary
SHA-256 digests of all 144 rank-zero residuals in execution order, after
checking agreement across the four dies. The comparison hashes every
score vector in rank order using the original little-endian BF16 bytes.

## Repeat both trained runs

Follow the [protected input instructions](https://github.com/Berkeley-AI-Risk/inference-only/blob/e3d90e4a9dc1b0c5158c0ea3a63914795693c258/research/reusable-die/hbm-qwen-w4/protected/inputs/README.md)
through the final verification. Set `data` to the absolute path of the
prepared scratch directory containing `image/`, `ref/` and `rom/`.
Use a little-endian machine, Verilator 5.050, make, C++17, OpenSSL 3 with
pkg-config and a Python 3.12 environment with cryptography. Keep all model
data, binaries and raw logs outside Git. Use a new output path without
spaces. Allow several hours.

```sh
set -eu
work=$(mktemp -d /tmp/qwen-pair.XXXXXXXX)
JOBS=3 python3.12 -I -S -B generate.py "$work/run"
python3.12 -B paired.py "$work/run" "$data"
python3.12 -I -S -B compare.py --collect "$work/run"
cat "$work/run/pair/results.json"
```

The default runs one simulation at a time. Append `--parallel` to the
`paired.py` invocation if the host can accommodate two four-thread runs.
A separate checkout of this experiment can use `--card` on each command
to point to the public `research/reusable-die/hbm-qwen-w4` directory.
The [public baseline](https://github.com/Berkeley-AI-Risk/inference-only/tree/e3d90e4a9dc1b0c5158c0ea3a63914795693c258/research/reusable-die/hbm-qwen-w4/) supplies those dependencies.
Host timing, log order and executable hashes can differ across builds.

## Independent calculation

For this comparison we also regenerated the two expected predictions directly
from the four-shard W8 model using the [reference decoder](https://github.com/Berkeley-AI-Risk/inference-only/blob/e3d90e4a9dc1b0c5158c0ea3a63914795693c258/research/reusable-die/hbm-qwen-w4/card/oracle/prepare.py).
We stopped after it wrote `short.json`, before the separate seeded trial.
The regenerated file matched the public reference byte for byte, including
the layer and vocabulary hashes. Its 1,302 intermediate checks cover the
software calculation. The RTL comparison uses the layer outputs and scores.
To regenerate the reference, follow the [reference preparation steps](https://github.com/Berkeley-AI-Risk/inference-only/blob/e3d90e4a9dc1b0c5158c0ea3a63914795693c258/research/reusable-die/hbm-qwen-w4/card/REPRODUCE.md#prepare-and-check-the-inputs).

The recorded build used Python 3.12.12, Verilator 5.050, Apple clang 15.0.0
and OpenSSL 3.6.3. The existing sealed input package was verified with
cryptography 48.0.1. The independent calculation used NumPy 1.26.4 and
cryptography 46.0.7.

## Scope

The four compute dies execute the trained network, including attention
over the first position. The [simulator](https://github.com/Berkeley-AI-Risk/inference-only/blob/e3d90e4a9dc1b0c5158c0ea3a63914795693c258/research/reusable-die/hbm-qwen-w4/protected/sim/README.md)
models memory service and provisioning. These fixtures exercise the
authenticated controller with public demonstration keys. They do not
validate a remote issuer, physical hardware or a deployment's key custody.
The comparison covers one prompt, two greedy predictions and one renewal
point. Other prompts, sampling policies and renewal schedules remain open.
