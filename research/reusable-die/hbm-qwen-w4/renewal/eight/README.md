# Four live renewals during eight Qwen3-8B predictions

**All eight token IDs matched.** From prompt token `9707` the uninterrupted
and renewed runs both generated `[11, 358, 2776, 4460, 311, 1477, 279, 897]`.
The two full-card simulations agreed byte for byte on all 1,215,488 BF16
vocabulary scores and every recorded intermediate residual. Each run
matched the independent W8 calculation at all 1,152 layer outputs
(36 layers × four dies × eight predictions).

| Prediction | Input ID | Uninterrupted ID | Renewed ID | STEP clocks in both runs |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 9707 | 11 | 11 | 515,914 |
| 2 | 11 | 358 | 358 | 515,790 |
| 3 | 358 | 2776 | 2776 | 515,866 |
| 4 | 2776 | 4460 | 4460 | 516,124 |
| 5 | 4460 | 311 | 311 | 516,054 |
| 6 | 311 | 1477 | 1477 | 516,030 |
| 7 | 1477 | 279 | 279 | 516,410 |
| 8 | 279 | 897 | 897 | 516,336 |

Each renewal took effect 27 clocks after submission, during the same
layer of the active prediction. Layer numbers start at zero. In the
[recorded events](results.json), the session ID stayed `88740001` and the
sequence advanced from 0 to 4. Renewal added no STEP clocks in this experiment.

| Prediction | Layer | Submitted | Effective | Old deadline | Reply age |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 17 | 750,000 | 750,027 | 800,000 | 1,031,706 |
| 4 | 15 | 1,750,000 | 1,750,027 | 1,800,000 | 2,063,698 |
| 6 | 12 | 2,750,000 | 2,750,027 | 2,800,000 | 3,095,784 |
| 8 | 10 | 3,750,000 | 3,750,027 | 3,800,000 | 4,128,532 |

The last reply arrived **328,532 active clocks beyond the fourth
superseded deadline**. The control delivered it at exactly the same age.

## What the comparison tests

The [two-step experiment](https://github.com/Berkeley-AI-Risk/inference-only/blob/1f2de331c87238fe5b7601cae2c5541468fe9425/research/reusable-die/hbm-qwen-w4/renewal/trained/README.md)
ended with the prediction that spanned its first renewal. This experiment
continues the same conversation for six more predictions. It tests whether
later attention can use the accumulated history across repeated renewals.

Each process starts with empty history, admits a version 2 grant, appends
prompt token `9707` once and requests eight greedy predictions. The controller
feeds each winner directly into the next STEP. The host reads the output
port and checks the token range. It supplies no later inputs, saved state
or expected predictions.

Both processes use the same compiled four-die simulator and the trained
Qwen3-8B W8 image with signed eight-bit projection weights and BF16 embeddings.
The [input record](inputs.json) binds the model, sealed installation, RTL,
staged sources, grant files and independent reference. Each run uses a
different simulated boot epoch so that admissions with different deadlines
have distinct AES-GCM nonces. Within each run the monitor checks permission,
age, session ID and all traffic keys on every active clock.

The uninterrupted control starts with 4,800,000 active clocks. The renewed
run starts with 800,000. Four authenticated records each add 1,000,000
clocks to the absolute deadline. Each arrives 50,000 clocks before the
previous deadline. Simulation time includes verification. Each affected
STEP must begin before submission and deliver its prediction after the
previous deadline. The monitor observes that crossing in both processes.
The final deadline is the same in both runs.

## What is compared

* The [independent calculation](reference_eight.py) runs the released W8
  decoder on the original four-shard model. It computes eight dependent
  outputs and compares 651 intermediate hashes at each position with the
  pre-existing [full-decoder trace](https://github.com/Berkeley-AI-Risk/inference-only/blob/1f2de331c87238fe5b7601cae2c5541468fe9425/research/qwen3-8b-cards/rtl/card/memory-fabric/validation/full-decoder/receipts/oracle.json.gz).
* The [native comparison](check_eight.py) checks every command, feedback
  token, reply, cycle count, authenticated deadline and sequence transition.
  It decodes each BF16 score vector to recompute the greedy winner. It
  compares the two native score and residual streams byte for byte in
  rank order, and compares each to the independent calculation by SHA-256.
  The four dies must agree at every recorded residual. The phase traces,
  timing profiles and traffic counters must also agree between runs.
* The [record](results.json) preserves the observed controller events and
  per-position results. A `LIVE` line begins with that literal prefix,
  followed by the fields listed in `event_fields`. Session IDs are hexadecimal.
  Ages count active clocks from admission. The simulation clock also includes
  4,124 startup clocks. Each STEP excludes the output handshake. The next
  STEP starts one clock after the preceding reply. A residual digest is the
  SHA-256 of 72 concatenated binary SHA-256 values, two residuals per layer
  in execution order, after checking agreement across dies.

## Check the recorded result

From this directory in a public checkout, run the following with Python 3.12.

```sh
python3.12 -I -S -B check_eight.py
python3.12 -I -S -B test_eight.py
```

These commands stage the simulator inputs, check the published events and
hashes against the independent trace, and exercise rejection of corrupted
records. No weights are required. Recomputing output bytes requires the
trained executions below.

## Repeat the trained runs

Use the [protected image setup](https://github.com/Berkeley-AI-Risk/inference-only/blob/1f2de331c87238fe5b7601cae2c5541468fe9425/research/reusable-die/hbm-qwen-w4/protected/inputs/README.md)
with the original four-shard W8 `MODEL`, the demonstration `IMAGE` that
contains `keys.hex` and the prepared directory `b` containing `image/`,
`rom/` and `ref/`. Use absolute paths and keep scratch space outside Git.
The recorded environment used Python 3.12.12, NumPy 1.26.4, cryptography
46.0.7, Verilator 5.050, Apple clang 15.0.0 and OpenSSL 3.6.3 on a
little-endian host. Use a Python environment with the pinned packages,
a C++17 compiler, make and pkg-config. Allow several hours.

```sh
set -eu
work=$(mktemp -d /tmp/qwen-eight.XXXXXXXX)
python3.12 -B reference_eight.py "$MODEL" "$IMAGE/keys.hex" "$work/ref"
JOBS=3 python3.12 -I -S -B experiment.py "$work/build"
python3.12 -B experiment.py "$work/build" --run "$b"
python3.12 -I -S -B check_eight.py --collect "$work/build" "$work/ref/eight.json"
cat "$work/build/pair/results.json"
```

By default the trials run in series. Append `--parallel` to the command
with `--run` to run two four-thread processes concurrently, as in the
published comparison. Build paths, log ordering and host timing can
change the executable and native log hashes. The [driver](experiment.py)
reuses the two-token harness in scratch. Its internal mode name `short`
denotes generation from an empty history. The checker requires eight
predictions in each run. When running this directory separately, append
`--card` with the path to the [public baseline directory](https://github.com/Berkeley-AI-Risk/inference-only/tree/1f2de331c87238fe5b7601cae2c5541468fe9425/research/reusable-die/hbm-qwen-w4)
to each Python command.

The four compute dies run the trained network in simulation. Provisioning,
memory service and grant delivery use public demonstration fixtures.
The records are prepared in advance for this test. A deployment needs
protected credentials, durable issuance state, trusted time and live
revocation. This comparison covers one greedy prompt and one schedule.
It establishes no guarantee for other prompts, sampling policies, renewal
times or physical hardware.
