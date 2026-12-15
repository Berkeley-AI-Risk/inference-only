# Four-die Qwen3-8B measurements

## Single-stream decode

| Workload | Simulated core clocks | Tokens/s/MHz | Projected tokens/s at 1 GHz | Release or evidence |
| --- | ---: | ---: | ---: | --- |
| First prediction from a one-token prompt | 515,914 | 1.93831 | **1,938.31** | [First step](evidence/short.json) |
| Next prediction using the first output | 515,790 | 1.93877 | **1,938.77** | [Dependent step](evidence/short.json) |
| One step with 4,095 seeded history positions | 722,240 | 1.38458 | **1,384.58** | [Full context](evidence/long.json) |

The [short run](evidence/short.json) used a one-token prompt and two dependent predictions.
The [long run](evidence/long.json) restored a test checkpoint with 4,095 synthetic history
positions and their local commitments. Both used the same four-die executable, W8 weights,
4,096-beat buffers, modeled HBM and all four [protections](CONTROLS.md).
The seeded history interface exists only in the simulator.

Each STEP runs from the accepted command to the first valid output. Divide 1,000,000
by core clocks per STEP for tokens/s/MHz. Multiplying by 1,000 assumes a 1 GHz core
and the modeled amount of memory and link service per core clock. **There is no
measured full-card frequency.** The timing of arithmetic blocks and the physical
implementation of storage and links remain separate engineering questions.

These reciprocals describe individual predictions. With the reported first
two steps and the current memory model, four dependent predictions require
at least 2,017,720 clocks, exceeding the 2,000,000-clock fixture. The
[session experiment](session/README.md) tests expiry, stalled output and
readmission with modeled compute. Sustained service remains unmeasured.

## Time to first token

For one prompt token, APPEND takes one clock. The ready-card result is **515,915 clocks**
or **0.515915 ms** at 1 GHz. With 111,035 clocks of resident fill on all four dies in
parallel and 4,124 clocks to reset, scrub and admit the grant, the total is
**631,074 clocks** or **0.631074 ms**. Neither includes model installation or host I/O.

The time to process a fresh 4,096-token prompt remains unmeasured. The supplied
two-million-clock grant cannot cover it. A seeded full-context STEP measures the
cost of the next prediction once that history already exists.

## Clock accounting

Each rank reports a disjoint partition. The table gives die 0. A rank that finishes
a local operation early may spend longer waiting for its peers.

| Category | First | Dependent | Full context |
| --- | ---: | ---: | ---: |
| Matrix issue | 230,976 | 230,976 | 230,976 |
| Waiting for verified weights | 20,578 | 20,646 | 20,058 |
| Embedding | 1,162 | 1,188 | 1,294 |
| Exposed peer exchange and agreement | 84,016 | 84,016 | 101,355 |
| Attention including any visible history wait | 20,123 | 19,905 | 209,498 |
| Standalone vector operations | 119,980 | 119,980 | 119,980 |
| Other projection clocks | 24,325 | 24,325 | 24,325 |
| Gather and QKV copies | 14,752 | 14,752 | 14,752 |
| Command and commit | 2 | 2 | 2 |
| Final wait for other dies | 0 | 0 | 0 |
| **Total clocks** | **515,914** | **515,790** | **722,240** |

The [observer](sim/observe.svh) counts concurrent events separately. The first
rotation of a projection exchange can start before all rows finish. Only the
remaining wait after computation contributes to the peer row. Activation
writes can coincide with an issue from the verified prefix. The rank needs
the activation before a missing verified weight counts as a stall. These
concurrent events cannot be added to the clock totals.

Each die has 385,744,896 bytes of resident weights. The external traffic per die
includes 1,513,812,032 bytes of encrypted weights and tags, 46,080 bytes of
history writes, and 46,080 bytes of history reads per attended position.
The full-context total is 1,702,601,792 bytes. The [memory model](sim/q533_hbm.hpp)
has 128 channels per die. Each earns up to 37.5 bytes per core clock with a
120-clock eligibility delay, refresh and an 18-clock miss cost. The [queue
analysis](MEMORY.md) separates those constraints from arithmetic.

## Checking the results

[Reproduction instructions](REPRODUCE.md) cover the offline checks, fresh
simulation and [independent model reference](../card/oracle/). The checker
compares both residual checkpoints within each layer across dies and the
end-of-layer values and complete vocabulary with the reference. The released
records contain digests and timings. Fresh simulation generates the native
residual and vocabulary traces locally.
