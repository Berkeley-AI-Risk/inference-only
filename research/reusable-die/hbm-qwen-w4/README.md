# Four-layer Qwen3-8B scheduling benchmark

For the **[complete four-die card](protected/README.md)**, see the [36-layer results](protected/RESULTS.md) and [reproduction guide](protected/REPRODUCE.md). This page isolates scheduling changes on four layers. Its extrapolation excludes work measured in the complete design.

**Four dependent decoder layers took 62,147 simulated core clocks, down from 92,624.** At the same assumed clock this raises the projected rate for one four-die group by 47.6%. The numerical results matched bit for bit across seven schedules.

[Rebuild and replay](REPRODUCE.md) · [Check recorded results](report.py) · [What the experiment establishes](#inference-only-scope) · [Complete eight- and sixteen-die cards](../../qwen3-8b-cards/README.md)

<a href="four-die.svg#gh-light-mode-only"><img src="four-die.svg#gh-light-mode-only" alt="Each die owns eight query heads and two key/value heads. All four dies exchange completed rows. Green shows simulated RTL and blue shows operations modeled in software." width="1180"></a>
<a href="four-die-dark.svg#gh-dark-mode-only"><img src="four-die-dark.svg#gh-dark-mode-only" alt="Each die owns eight query heads and two key/value heads. All four dies exchange completed rows. Green shows simulated RTL and blue shows operations modeled in software." width="1180"></a>

## Results

The benchmark uses the signed eight-bit weights of the released Qwen3-8B image. It processes token 9707 at position 4,095, starting from the trained embedding. The previous 4,095 key/value positions are deterministic BF16 test data, seeded with 533. The current keys, values and queries come from the trained projections. Each layer consumes its predecessor’s computed output. The benchmark exercises long attention without first running a 4,095-token prompt.

| Schedule, in order of development | Four layers, clocks | Projected clocks/token | Tokens/s/MHz | Tokens/s at 1 GHz |
| --- | ---: | ---: | ---: | ---: |
| [Original](evidence/original.log) | 92,624 | 866,216.33 | 1.15445 | 1,154.45 |
| [Stream attention output and process two softmax scores per clock](evidence/dual.log) | 84,099 | 789,702.00 | 1.26630 | 1,266.30 |
| [Pair keys and values, prefetch more positions and retain some weights locally](evidence/paired.log) | 65,762 | 624,026.33 | 1.60250 | 1,602.50 |
| [Separate K/V banks and protect open weight rows](evidence/control.log) | 62,481 | 589,908.00 | 1.69518 | 1,695.18 |
| [Send completed rows early](evidence/early.log) | 62,412 | 589,348.33 | 1.69679 | 1,696.79 |
| [Prepare vectors as packets arrive](evidence/vector.log) | 62,332 | 588,415.00 | 1.69948 | 1,699.48 |
| [Read committed activation chunks while later chunks load](evidence/prefix.log) | **62,147** | **586,928.67** | **1.70378** | **1,703.78** |

Only the four-layer column is directly timed in the integrated simulation. The remaining columns are estimates. Some rows combine several changes, including more on-die storage. The gains describe the complete schedules, so the table cannot isolate each change’s contribution. Every run checked **155,648 integer projection sums, 16,384 BF16 attention words, activation codes, 589,824 bytes of collective payload and four [residual hashes](evidence/fixture.json)**. The [generator](fixture.py) computes the reference separately using NumPy and the public [fixed softmax](../../../demos/qwen3-1.7b/reference/fixed_softmax.py) and [attention arithmetic](../../../demos/qwen3-1.7b/reference/tree_attention.py).

### From clocks to tokens

Timing starts after reset and one-time configuration, with empty weight buffers. It includes the initial embedding exchange, activation and query loads, computation, memory stalls and inter-die transfers through the four final down-projection shards. The harness reads back the assembled residual for checking outside the timed interval.

For the fastest run, the four layer counts were 16,120, 15,474, 15,978 and 14,575. Retain the cold first layer, use the mean of the next three for the other 35 layers, then add the [vocabulary projection](evidence/head.json).

```text
Projected clocks/token = 16,120 + 35 × (15,474 + 15,978 + 14,575) / 3 + 33,827
                       = 586,928.67
Projected tokens/s/MHz = 1,000,000 / 586,928.67 = 1.70378
```

This assumes those three layers represent the rest, including memory contention near the end of the four-layer run. The separate vocabulary test uses a cold projection with activation already loaded and no competing attention traffic. The estimate excludes the final down-shard exchange, final normalization and quantization, head activation loading, distributed argmax and output publication. The optimized design has no end-to-end token measurement, physical clock result or board benchmark. Clock rates in this table only rescale the core cycles. Real memory and link latencies can vary with frequency.

This four-layer study extrapolated the work of a partial schedule. The [protected card table](../../../README.md#multi-die-performance) counts complete simulated decode steps.

The [complete card simulations](../../qwen3-8b-cards/README.md#8x8-full-card-position-1) time a second, short-context token in management clocks. Their numbers cannot be divided into these rates to infer a speedup.

### Why overlap gives a small final gain

In the [optimized trace](evidence/prefix.csv), the dies sent 1,464 of 2,304 packets during multiply-accumulate work. They performed arithmetic during 1,520 of 1,536 activation-write clocks. Each of the 16 segments requires one initial write before the first read.

| Elapsed clocks over four layers | Before overlap | After overlap | Change |
| --- | ---: | ---: | ---: |
| Collective waits | 5,376 | 4,969 | −407 |
| Vector work outside transfers and projection | 3,588 | 1,759 | −1,829 |
| Activation loading alone | 1,536 | 16 | −1,520 |
| Projection including waits | 27,238 | 30,735 | +3,497 |
| Attention | 24,743 | 24,668 | −75 |
| **Total** | **62,481** | **62,147** | **−334** |

Starting a projection sooner leaves less time to fetch and verify its weights. Of 3,756 clocks saved on transfers, vector work and loading, 3,497 reappear as projection waits. The down projection accounts for 4,932 of the 5,291 clocks beyond the projection arithmetic minimum in layers 1–3. The final three optimizations together add 0.51% projected throughput at a common clock. They need at least 99.49% of the previous frequency to break even with fixed service delays in cycles.

## What runs in RTL

The [C++ harness](sim/bench.cpp) clocks four instances of each compute block in Verilator. Each die owns a contiguous quarter of every projection’s output rows. The harness connects the compute blocks and reconstructs the full activations. There is no integrated four-die board top in this prototype.

| Component | Implementation and assumptions |
| --- | --- |
| [Projection](projection/overlap/hbm_die_stream.sv) | 128 lockstep lanes, each multiplying 64 W8 weights by 64 signed A16 activation codes per useful clock with a 40-bit accumulator. Each lane has a 2,048-beat buffer. [AES-256-GCM](projection/hbm_lane_rx_gcm.sv) checks each 4 KiB weight page before releasing it to the MACs. All benchmark builds explicitly select `REAL_GCM=1`. The optional XOR fold in the generic lane provides no cryptographic authentication. |
| [Attention](rank/paired/rank_attention.sv) | Four query-pair engines per die serve eight query heads and two K/V heads. The optimized rank scores the current key first, handles up to two positions per clock and preserves chronological FP32 value addition order. The [softmax](rank/paired/qwen_softmax.sv) and [paired accumulator](rank/paired/qwen_av128_pair.sv) use fixed arithmetic. The memory tiles have a [functional simulation model](rank/paired/ram_model.sv). |
| [Value buffering](sim/value_read_window.sv) and [activation loading](projection/activation_prefix.sv) | The paired value buffer has 256 slots of two positions per stream. The activation guard checks ascending addresses and bank identity, rejects malformed writes and allows only chunks committed on earlier clock edges. Retirement clears the count. This assumes simultaneous reads and writes to the current bank. |
| [HBM service](sim/bus.hpp) | C++ models one set of 128 pseudo-channels per die, equivalent to four stacks of 32. We assume 37.5 bytes per clock per channel, 120 clocks to eligibility, 117 refresh clocks per 3,900, 16 banks and an 18-clock row miss. Each weight or tag beat costs 64 bytes. Each K/V return costs 320 bytes including overhead. A physical HBM controller and PHY remain outside the design. |
| [Collectives](sim/collective.hpp) | A software network connects each die to the other three. Each die may send and receive one 256-byte packet per clock. A fixed rotating permutation avoids receive collisions. Delivery takes 300 clocks and data become usable the next clock. Local copies use a separate path. Four exchanges per layer still incur a final packet delay. |
| [Vector work](sim/schedule.inc) | Software performs BF16 rounding, FP32 row scaling, residual addition, normalization, rotary encoding, SiLU, product and activation quantization. The optimized schedule assumes an ordered 64-word scan per clock, four clocks per 128-word feed-forward product, and 200 clocks for Q/K preparation and the current K/V write. No separate write contends on HBM. Row scaling, inverse RMS and scaling between passes have no additional turnaround. These assumptions require hardware validation. |

The original schedule uses a 256-position credit limit per K/V stream. The paired schedule raises it to 512, prefetches values and retains 1,308 ciphertext beats per channel per layer on die. That is **10,715,136 bytes per die per layer** or about 386 MB per die for 36 layers, before other buffers. The simulation represents this storage as a local read source with a two-in-three-clock return limit. Every page still goes through weight authentication. The four optimized layers use 42,860,544 local weight bytes, 150,831,104 HBM weight and tag bytes and 20,971,520 HBM K/V bytes per die.

The [arbiter](sim/arbiter.hpp) normally alternates eligible K/V and weight reads. The bank-aware schedule separates streams across the existing banks and allows up to 32 consecutive weight grants to preserve an open row when a competing K/V read would evict it. [Build steps](sim/build.py) select the policy and the corresponding schedule.

## Inference-only scope

The optimized schedule performs the same fixed forward computation in this test. It adds no gradient calculation, optimizer or weight-update path. The weights are immutable during the run. These checks establish agreement on the benchmark inputs. They do **not** establish that every possible use of these components is inference-only.

The harness supplies configuration, demonstration keys, model and layout identifiers, activation words and memory responses. It can inspect intermediate row sums. Those ports are useful for testing and would have to remain internal to a trusted controller in a deployed card. In particular, the activation guard checks *when* a chunk is readable. It cannot establish *who produced* the chunk. The test assumes verified K/V returns and checks the link payloads against the reference in software. It does not implement link encryption or K/V authentication.

A complete design would need to enforce model admission, restrict external inputs and outputs, authenticate stored and transferred state, and handle reset, erasure and failure. The [fault controls](evidence/controls.log) exercise specific cases. The earlier cards’ security tests and the separate stories260K proofs do not cover this prototype.

## Sources and licenses

The build reuses the [public card arithmetic](../../qwen3-8b-cards/rtl/card-base/rtl/) and its [ROM](../../qwen3-8b-cards/inputs/c65-reference/runtime-on16/softmax-exp2.hex). The specialized [parallel adder](rank/paired/parallel_addRecFN.v) adapts Berkeley HardFloat and retains its license. See the [Qwen notices](../../../demos/qwen3-8b/NOTICES.md) and [license scope](../../../LICENSE-SCOPE.md). Obtain the model from the pinned upstream checkpoint as described in the [reproduction guide](REPRODUCE.md). The repository contains no trained weight image for this benchmark.
