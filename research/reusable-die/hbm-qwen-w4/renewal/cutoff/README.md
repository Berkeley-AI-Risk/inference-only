# Stopping a renewed Qwen3-8B session

**The card transferred five replies before expiry, five before revocation
during renewal and four when revocation coincided with a stalled reply.**
No further token transferred in any trial. The late extension was rejected.
In each case, a new grant admitted an empty session and a STEP without
a new prompt failed.

| Trained simulation | Last event under test | Token IDs transferred |
| --- | --- | --- |
| [Control with four renewals](../eight/README.md) | Reply 8 at age 4,128,532 | 11, 358, 2776, 4460, 311, 1477, 279, 897 |
| Withhold extension three | Expiry at 2,800,000 during STEP 6 | 11, 358, 2776, 4460, 311 |
| Revoke during extension three | Revoke at age 2,750,026 during STEP 6 | 11, 358, 2776, 4460, 311 |
| Revoke with reply five stalled | Revoke at age 2,579,785 | 11, 358, 2776, 4460 |

All three [recorded trials](results.json) computed the same first five
predictions. In each, all 759,680 vocabulary scores, all intermediate
residuals and the five STEP durations matched the uninterrupted control.
The two interrupted sixth predictions matched the control through the
last recorded residual, respectively 33 and 25 vectors per die. These
counts include the attention residual and the output of each full layer.
The two live renewals took effect during STEPs 2 and 4 at ages 750,027
and 1,750,027.

The test starts from the [eight-prediction comparison](../eight/README.md).
A four-die simulator runs the trained Qwen3-8B W8 model from a single
prompt token, `9707`. The card feeds each prediction into the next STEP.
After two successful extensions, the deadline is 2,800,000 active clocks.
In the control, extension three moves the deadline to 3,800,000 and the
sixth reply, `1477`, transfers at age 3,095,784.

## What the tests distinguish

* **Expire.** Withhold extension three. The old grant covers the edge
  with age 2,799,999. During the next 4,096 clocks the host keeps the
  receiver ready and waits for the grant channel to reopen. Present
  the original third extension at that first opportunity. A renewal
  belongs to the previous session. The controller rejected its header
  in two clocks. A new admission then required a second full scrub.
* **Verdict.** Submit extension three at age 2,750,000. Assert revoke
  at age 2,750,026, the edge on which a normal 27-clock verification
  would complete. The control first observes the updated sequence at
  age 2,750,027. The revoke signal also wipes the record engine.
* **Stall.** Hold the fifth prediction for 32 clocks. Assert revoke
  and receiver readiness together. The receiver can already see the
  token while it is valid and stalled. The test checks whether it
  transfers on the first ready edge. No mechanism can recall data the
  receiver has already observed.

A transfer requires `out_valid && out_ready` at a rising edge.
The [host](stop.inc) leaves readiness high through invalidation, a fresh
admission and an attempted STEP without a new prompt. The
[observer](observe.svh) checks the original session, age and traffic
keys while live, zeroed key outputs and key ladder registers immediately
after the stop, all 4,096 scrub addresses, fresh session state and the
absence of further output. It never drives the circuit. This checks the
erase address sequence and selected registers. It cannot establish
physical erasure of all memory.

## Reproduce

From this directory, use Python 3.12 in the public checkout. The offline
commands stage the simulation sources in scratch, check the recorded
events and run rejection tests. They need no model files.

```sh
python3.12 -I -S -B check_cutoff.py
python3.12 -I -S -B test_cutoff.py
python3.12 -I -S -B test_prefix.py
```

For a full replay, use the [protected image preparation](https://github.com/Berkeley-AI-Risk/inference-only/blob/ae9e344467b7daaf59cc9c5f57a32d015dfd43ec/research/reusable-die/hbm-qwen-w4/protected/inputs/README.md)
and set `b` to the absolute path containing `image/`, `ref/` and `rom/`.
Use a little-endian host with Python 3.12, cryptography, Verilator 5.050,
a C++17 compiler, OpenSSL 3, pkg-config and make. Allow several hours.

```sh
set -eu
work=$(mktemp -d /tmp/qwen-cutoff.XXXXXXXX)
JOBS=8 python3.12 -I -B experiment_cutoff.py "$work/build"
for mode in expire verdict stall
do
    python3.12 -I -B experiment_cutoff.py "$work/build" --run "$mode" --data "$b"
done
python3.12 -I -S -B check_cutoff.py --collect "$work/build" --output "$work/replay.json"
```

The three cases can also run in parallel as separate four-thread processes.
The [driver](experiment_cutoff.py) verifies the published eight-step build
before changing its observer, host schedule and simulated store. The
initial sample and first five sealed grant frames are identical to the
control. Later simulated samples change on each take, and two additional
initial grants cover generations two and three. These are deterministic
test credentials. Grant files are prepared in advance.

The [record](results.json) lists transfer events in the [eight-step
format](../eight/results.json). A `LIVE` record samples signals just
before the named rising edge. The stop edge is the final authorized
edge for expiry, and the first blocked edge for revocation. The next
sample names the new generation. The observer checks key clearing
without printing keys. The expiry trace
still shows the prior service registers at that sample. They are masked
and clear on the first edge without permission. `STOP` records give the
host clock at the named assertion. Simulation clock 4,124 is age zero.

The [collector](check_cutoff.py) requires matching input and executable
identities before and after each trial. It checks every transfer and
invalidation event. The [numerical checker](prefix.py) recomputes each
greedy winner from the BF16 scores and checks the vocabulary, residuals,
timing, computation trace and traffic against the control up to the stop.
To rederive the prefix checks from the [two native control logs](../eight/README.md#repeat-the-trained-runs),
run `python3.12 -I -S -B test_prefix.py --controls "$control_build/pair"`
after collecting that experiment. Keep native logs outside Git. Build
paths, timing diagnostics and interleaved displays can change the binary
and log hashes on another machine.

If checking this directory outside the public checkout, pass
`--card` with the absolute path to the [public card directory](https://github.com/Berkeley-AI-Risk/inference-only/tree/ae9e344467b7daaf59cc9c5f57a32d015dfd43ec/research/reusable-die/hbm-qwen-w4)
to `experiment_cutoff.py` and `check_cutoff.py`. Keep the adjacent
`eight/` directory with its published control record.

These trials use one prompt, one model image and three schedules in RTL
simulation. The clock measures running edges. A production design needs
trusted time, prompt revocation delivery, protected keys, a live issuer
and physical qualification.
