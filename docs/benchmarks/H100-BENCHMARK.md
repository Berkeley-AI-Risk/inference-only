# H100 reference benchmark campaigns

This report describes single-H100 inference references for Qwen3-1.7B and SimpleStories-V2-5M. The shared benchmark uses Transformers 5.17.0 for both models. A SimpleStories benchmark using Transformers 4.48.3 has a different cache implementation and is reported separately.

- [October 25 shared-method campaign](#october-25-shared-method-campaign)
- [SimpleStories with Transformers 4.48.3](#historical-simplestories-campaign)

## October 25 shared-method campaign

On one H100 SXM 80 GB, the selected repeated FP16 reference scores are **61,656 fixed-context evaluations/s for Qwen3-1.7B** and **2,951,333/s for SimpleStories-V2-5M**, both at 128 input positions. The standardized Qwen one-token, 128-output continuation achieves **62,538 generated tokens/s in aggregate across 2,048 independent sequences**, or **219.7 tokens/s at batch one**.

<!-- capacity-comparison-summary:start -->
**FPGA board timings.** At 128 positions we pool the last STEP from two runs of each K/V-protected image.
SimpleStories on Tang Mega took 0.169938792 and 0.169980041 s (5.88376 evaluations/s).
Qwen3-1.7B on AWS F2 took 0.141284626 and 0.141336305 s (7.07662 evaluations/s).
One decode counts 801,272 dynamic operations for SimpleStories and 32,080,640 for Qwen.
Both counts include attention, feed-forward gate products and normalization squares.
Qwen’s count also includes normalization and projection output rescaling and softmax scaling.
Using the SimpleStories rule (attention, gate products and normalization squares, including the squares in Qwen’s query and key normalization), Qwen has 30,109,696 operations per decode.
<!-- capacity-comparison-summary:end -->

The H100 runs took place on October 25, 2026 Pacific (October 25–26 UTC). Their evidence archive contains **897 files**, verified against its SHA-256 inventory, with **32 passing and five failed benchmark cases** and the associated numerical diagnostics.

### Reference scores and workload

| Model | Context | Independent batch | Mode | Initial score | Fresh-process repeat used in calculations |
| --- | ---: | ---: | --- | ---: | ---: |
| Qwen3-1.7B | 128 | 512 | Compiled CUDA graph, FP16 reference policy | 61,634.506/s | 61,655.709/s |
| SimpleStories-V2-5M | 128 | 32,768 | Compiled CUDA graph, FP16 reference policy | 2,955,826.731/s | 2,951,332.875/s |

The Qwen repeat differs by 0.034%; the SimpleStories repeat differs by -0.152%. Each score is counted evaluations divided by the median of five host-wall samples. The configuration was selected from the initial sweep, then repeated in a fresh process with seed 20261026. The repeat supplies the reference score even when it is lower than the initial run.

Each fixed-context evaluation executes every layer, final normalization, the vocabulary head and greedy selection, using independently stored K/V for every sequence. It repeats the last input at position 127 with 127 cached predecessors. It is not a stream of distinct generated tokens. Loading, prefix construction, compilation, warmup, CPU token copying, text decoding and networking are outside cached timing. Host launches and synchronization are included; CUDA event spans are also retained.

The same shared cache/timing core, package stack and GPU were used for both models. The Llama-based SimpleStories adapter supplies its model geometry and loader, and translates the precomputed causal-mask API for the benchmark-owned cache. Independent uncached full forwards retain the original Llama mask factory. The adapter preserves all model layers and operations. Full-forward, changed-input, prefix-stability and captured-input replay checks pass. Profiled decode calls use native query/K/V head counts: Qwen 16/8 and SimpleStories 4/2, without software-level expansion of the whole K/V cache.

The [Transformers 4.48.3 SimpleStories benchmark](H100-BENCHMARK.md#historical-simplestories-campaign) measures 1,018,048 evaluations/s with a different cache implementation. Rates from the two implementations are reported with their software versions and numerical policies; bit-exact agreement between the backends is not established.

Strict-greedy graph-only references also pass: Qwen's repeated batch-2,048 score is 55,851.987/s; SimpleStories' batch-32,768 graph score is 2,258,270.700/s. Qwen graph throughput levels off at batch 2,816 (55,841.353/s). SimpleStories' larger batch 57,344 gives 2,235,059.323/s in graph mode and 2,928,107.987/s compiled, below its selected batch-32,768 scores. These are achieved scores and observed plateaus for these implementations, not proved hardware maxima or licensed ratings.

### Standardized generation

Qwen's primary continuation starts with the single token `[9707]` and produces all 128 outputs, including any outputs after an end marker. The 127 timed cached intervals consume input contexts 2 through 128. Each invocation uses true feedback from each newly selected token.

| Independent batch | Initial cached generated tokens/s | Fresh-process repeat |
| ---: | ---: | ---: |
| 1 | 219.682 | 219.743 |
| 2,048 | 62,531.214 | 62,538.360 |

At batch 2,048, the repeat supplies 30.536 tokens/s per sequence. Row zero uses `[9707]`; the other rows have independently generated one-token prompts and disjoint caches. All 262,144 primary output-token comparisons against eager execution agree in the aggregate repeat; the separate changed-prefix trajectory check also passes. The batch-one GPU first-output median is 19.8 ms and the full 128-output median is 0.597 s, with preloaded weights and no CPU token delivery.

The [protected FPGA benchmark](../../demos/qwen3-1.7b/evidence/protected-common-speed-2026-11-25/capture.json)
uses one token `[9707]`, 128 outputs and two trials. Its pooled host rate
is **7.19 cached tokens/s**. All 256 replies matched the independent CPU
reference for the fixed FPGA function. GPU and FPGA timing boundaries differ.

Longer-context graph panels pass separately: 24,676.920 evaluations/s at context 512/batch 512; 7,301.526/s at 2,048/batch 128; and 1,893.382/s at 8,192/batch 32. These GPU panels do not extend FPGA hardware qualification or establish a maximum over attacker workloads.

<a id="numerical-acceptance-and-retained-failures"></a>

### Numerical acceptance and diagnostics

The reference suite uses FP16. Cached/full diagnostics on two seeds show FP32 agreement within 0.000015, including changed-input/prefix checks, and FP16 maximum absolute logit difference 0.015625. The BF16 maximum difference is 0.1875 and exceeds the benchmark's logit tolerance.

Graph-only and continuation runs require exact greedy agreement. A separately selected compiled fixed-context FP16 policy retains all-logit `rtol=0.005, atol=0.05` and nonfinite rejection but reports greedy disagreements. In the selected repeated rating tapes, Qwen differs on **1/512** greedy choices and SimpleStories on **61/32,768**. Mutation-check disagreements and margins are retained too. These results are floating-point reference scores, not exact-token equivalence claims.

The compiled diagnostic reproduced a top-two FP16 tie on a Qwen changed-prefix row: eager scores 12.328125 and 12.3203125 became equal at 12.3203125 in the compiled result, changing argmax. FP32 preferred the eager winner on that inspected row. This explains that row; it is not a claim that every other disagreement has been individually explained. Cases that fail their stated acceptance policy contribute no accepted rate. Compiled Qwen batches 1,024 and 2,048 exceed the all-logit tolerance.

The evidence archive includes every benchmark outcome and setup diagnostic. The parent configuration permits 40,960 positions; the FPGA tape and benchmark admission limit are 32,768 positions.

The floating-point GPU parent and quantized FPGA use different numerical
functions. The H100 denominator is a parent-model proxy. The comparison
requires a separate equivalence argument for a licensed rating.

### Conditional capacity comparison

The [capacity comparison](../../TRAINING-CAPACITY.md#conditional-comparison)
uses the K/V-protected [SimpleStories](../../evidence/simplestories-tang-reset-guard/COMMON.json)
and [Qwen](../../demos/qwen3-1.7b/evidence/protected-common-speed-2026-11-25/capture.json)
trials above. For each model, divide two by the sum of its final STEP
intervals to get the board rate `F`. These rates differ from growing-context
averages. With the repeated H100 reference `R` and training
throughput `T`, the table gives `φ_proxy = T × R / (989 × 10¹² × F)`.
We use the H100 rating of 989 × 10¹² dense 16-bit operations per second
with 32-bit accumulation. A value of 0.01 would mean 1% of an H100’s
training arithmetic per H100’s worth of inference in that case.
The rows overlap. Do not add them.

<!-- capacity-comparison-table:start -->
#### What sending explicit matrices as tokens allows

| Access | SimpleStories `φ_proxy` | Qwen3-1.7B `φ_proxy` |
| --- | ---: | ---: |
| Send matrices as tokens and read their products back as tokens | 4.03 × 10⁻⁷ | 2.24 × 10⁻⁸ |

These limits grant correct products and count only the time needed to feed
the weights. Leaving out the vocabulary head and other step time makes them
2.6 times higher for Qwen and 3.9 times higher for SimpleStories than at the
measured 128-position step rates. They cover products of the matrices sent
on one tape at one 16-bit entry per token, with each product read back
separately. Squares and shared inputs are included. Sums of several
products and convolutions can reuse entries further and are not covered.
Nor are products of earlier outputs. These limits do not bound every
computation a prompt could express.

#### Hypothetical rates with no known method

We are not assuming that these cases are true. We know of no method that achieves these rates. They show what would be at stake if the protections failed. They are not estimates of what an owner can do, and not knowing a method does not prove that none exists.

| Hypothetical case | SimpleStories `φ_proxy` | Qwen3-1.7B `φ_proxy` |
| --- | ---: | ---: |
| Use every counted dynamic product in a normal 128-position decode for training (each model’s own count; not a maximum across contexts) | 0.00239 | 0.00200 |
| Get the chip to accept other weights and use all its scheduled matrix arithmetic for training | 0.0343 | 0.216 |
| One useful multiply–accumulate per clock on each block with signals on both inputs | 0.685 | — |
| One useful multiply–accumulate per clock on every counted block | 2.59 | 1.76 |

At a fixed arithmetic rate, a slower board gives a larger value.
The 1.76 and 2.59 figures therefore do not rank the designs.
The all-block per-clock rates are about
5 millionths (SimpleStories) and 2 ten-thousandths (Qwen) of one
H100’s arithmetic. The factors above are larger because they compare
against each board’s own inference rate, and these boards are slow.

SimpleStories has 102 blocks at 25 MHz. Of these, 27 have signals on both inputs
and 75 have at least one input tied to a constant. Some share operands.
Qwen has 1,000 blocks at 100 MHz. Its routed total does not tell us how
many have signals on both inputs, so we leave that cell blank.

Blocks also differ in how useful they could be. Of the 27, 16 compute
attention, where both inputs come from values computed as the chip runs.
Four multiply by model weights. As long as the chip accepts only approved
weights, those four can apply no others, which makes them much less useful
for training a different model. The other seven handle embedding,
normalization, scaling, an elementwise product and addressing. The Qwen
count cannot be split this way.

The first two rows of the table follow the same distinction. The first
counts only products of two values computed at run time. The second
includes products with model weights and requires the check on weights to
fail. Both rows evaluate one cached decode at 128 positions.

For both designs we grant two useful operations per counted block per clock,
even for blocks used as adders or as part of a wider product. We give no
extra credit for packed products or for multipliers in ordinary logic.
Block counts alone cannot establish control of operands or access to results.
<!-- capacity-comparison-table:end -->

For scheduled work, the number of operations per decode times `F` gives
`T`, so the board rate cancels. The per-clock cases grant two operations
per multiply–accumulate (MAC) at 25 MHz for
[SimpleStories](../../evidence/simplestories-g50-multiplier-inventory/README.md)
and 100 MHz for [Qwen](../../demos/qwen3-1.7b/TRAINING-CAPACITY.md#hypothetical-rates-with-no-known-method).
The token ceilings for [SimpleStories](../../demos/simplestories-v2-5m/TRAINING-CAPACITY.md#what-changes-with-access)
and [Qwen](../../demos/qwen3-1.7b/TRAINING-CAPACITY.md#ordinary-tokens) round up.
The [common rule](../../TRAINING-CAPACITY.md#how-the-token-limit-works) allows for the final output on the tape.
The GPU parents and FPGA numerical functions differ.

### Evidence and reproduction

Use Python 3.11 or later from the repository root:

```sh
python3 -I -S -B tools/qwen_h100_results.py --check
python3 -I -S -B tools/qwen_h100_results.py
```

The checker verifies the complete archive against its independently recorded remote SHA-256 and checks every payload against the remote inventory. It binds the selected cases to their source snapshots and recomputes rates from the retained token counts and wall times before deriving the table. The second command prints the protected calculations at full precision. It checks the reference summary by digest, reproduces it from the archive and compares the published tables with the protected calculations. It performs no model execution, network or hardware access.

[Selected cases](../../evidence/qwen-h100-2026-10-25/SELECTED-REFERENCES.json), [reference summary](../../benchmarks/h100/references.json), [verified raw archive](../../evidence/qwen-h100-2026-10-25/raw-evidence.tar.gz), [backup verification](../../evidence/qwen-h100-2026-10-25/BACKUP-VERIFIED.json), [precision diagnostic](../../evidence/qwen-h100-2026-10-25/cache-precision-diagnostic.json), and [compiled rounding diagnostic](../../evidence/qwen-h100-2026-10-25/compiled-rounding-diagnostic.json) retain successes and failures.

The archive excludes models, environments and compiler caches. It includes the pinned acquisition helpers, benchmark source snapshots for every case, setup/controller logs, wheel-install reports, GPU identity and profiler traces. To reproduce a selected case, extract its archived source snapshot, install the recorded stack in an isolated environment, acquire its pinned public safetensors, expose one whole H100, and use the case's recorded workload arguments with a fresh output directory. The H100 was 132-SM/80-GB/700-W, MIG disabled, driver 580.105.08; the stack used Python 3.10.12, torch 2.10.0+cu126 and Transformers 5.17.0.

A whole-system residual training bound additionally requires bounds across useful training channels and permitted executions, comparable licensed ratings, and physical/test/debug assessment, as described in the [methodology](../analysis/RESIDUAL-TRAINING-METHODOLOGY.md). The GPU measurements do not establish a training attack or a security certificate.

<a id="historical-simplestories-campaign"></a>

## SimpleStories with Transformers 4.48.3

On one **H100 SXM 80 GB**, the SimpleStories-V2-5M FP16 parent checkpoint
achieved approximately **1.02 million cached-decode token evaluations/s in
aggregate at 128 input positions**. A different-prompt repeat reproduced the
result within 0.02%. The batch-one compiled microbenchmark measured about
6,500 evaluations/s. These are different capacity/latency measurements, not
a claim that one chat produces a million tokens each second.

The current [training-capacity calculations](../../TRAINING-CAPACITY.md) use the selected
Transformers 5.17.0 result above, not this one.
This benchmark is **not bit-exact FPGA W10/A16/KV16 inference**, an end-to-end chat-service
benchmark, or a certified peak H100 rating. FPGA and host measurements are
documented in [VALIDATION.md](../../demos/simplestories-v2-5m/VALIDATION.md).

### Results

Measured September 16, 2026 Pacific (September 17 UTC), on GPU 0 of a rented
two-H100 instance. `CUDA_VISIBLE_DEVICES=0` exposed only one GPU; the benchmark
also rejected any run with more than one visible device. GPU 1 was not used.

The raw `nvidia-smi` inventory lists both GPUs installed in the server;
it does not describe CUDA visibility for the benchmark process. The
[runner](../../demos/simplestories-v2-5m/benchmarks/h100/benchmark.py) checks that `torch.cuda.device_count()`
is exactly one. The separate [replay record](../../demos/simplestories-v2-5m/evidence/h100/correctness/replay-compile-graph.json)
also records `cuda_visible_devices = "0"`.

| Implementation | Independent sequences | Aggregate evaluations/s | Acceptance |
| --- | ---: | ---: | --- |
| Compiled CUDA graph | 1 | 6,460 | Strict greedy agreement |
| Compiled CUDA graph, independent-prompt repeat | 1 | 6,513 | FP16 reference; no disagreement in this case |
| Uncompiled CUDA graph | 32,768 | 609,285 | Strict greedy agreement |
| Compiled CUDA graph | 8,192 | 996,875 | FP16 reference |
| Compiled CUDA graph | 32,768 | 1,017,925 | FP16 reference |
| Compiled CUDA graph, new-prompt repeat | 32,768 | **1,018,048** | FP16 reference |

The [selected repeat](../../demos/simplestories-v2-5m/evidence/h100/h100-compiled-fp16-repeat/ctx128-batch32768-float16-compile-graph.json)
used five approximately three-second trials. Its median rate was
1,018,047.545/s, with trial rates between 1,018,035 and 1,018,145/s. At that
batch size, a step took 32.19 ms: about **31.1 evaluations/s per sequence**.
The [initial large-batch result](../../demos/simplestories-v2-5m/evidence/h100/h100-compiled-fp16-reference/ctx128-batch32768-float16-compile-graph.json)
was 1,017,924.918/s. The large-batch compiled rate improved by only about 2.1%
from batch 8,192 to 32,768; that suggests a plateau for this implementation,
not a limit on all possible GPU implementations.

The saved evidence contains **six sweeps, 28 passing cases and two preserved
strict-acceptance failures**. Eager, CUDA-graph and compiled CUDA-graph modes
were tested. A separate eager natural-language test generated a 64-token
story at roughly 350–365 tokens/s after its first token; that slower baseline
is not used as the reference capacity.

### What the timing counts

The model is pinned to revision `c4b3a4bb81297f5316697098e1d4b65c1249daf8`,
with 5,354,496 parameters. All six checkpoint/tokenizer files were verified
against fixed sizes and SHA-256 digests before workers ran. No remote model
code was loaded.

Each batch row has an independently generated 128-token tape and its own
K/V cache, with no prefix sharing or padding. The first 127 positions are
precomputed; every timed invocation evaluates the final input position,
overwrites that cache position, executes all six layers and the vocabulary
head, and performs greedy argmax. The prefix does not advance.

Thus this is **repeated fixed-context decoding**, not different
autoregressively generated tokens or teacher-forced input tokens relabeled
as generated output. Changed-input tests check that replay really uses the
token and prefix buffers rather than returning a fixed result.

Rates use median host-wall duration, including GPU launches and final
synchronization. CUDA event spans are also recorded. Model loading,
prefix construction, compilation, warmup, returning tokens to the host,
text decoding and network handling are outside the timing. These boundaries
do not exactly match the FPGA's host/serial-inclusive step measurement.

### Numerical acceptance

The strict acceptance policy requires all logits to meet `rtol=0.005, atol=0.05`
relative to same-precision eager inference **and** every greedy token to
match. Compiled batches 256 and 1,024 passed the logit comparison but failed
the exact-token check. Their failed results and worker records are
in [the strict sweep](../../demos/simplestories-v2-5m/evidence/h100/h100-context128/summary.json).

The [rounding diagnostic](../../demos/simplestories-v2-5m/evidence/h100/correctness/compiled-rounding-batch1024.json)
found four different greedy tokens in batch 1,024, all near ties. Eager's
top-two gap was zero on three rows and 0.0078125 on the fourth. Compiled FP16
agreed with uncached FP32 on three of these rows; eager FP16 agreed on one.
This supports ordinary rounding as the explanation and shows why eager FP16
cannot simply be treated as an exact numerical oracle.

That diagnostic used seed `20260916`; the selected batch-32,768 repeat used
seed `20260918`. It does not individually diagnose the repeat's 54 disagreeing
rows. The saved diagnostic script reproduces the separate four-row case,
not a complete analysis of the selected reference run's disagreements.

The **separate FP16-reference sweep** retained the all-logit tolerances and
nonfinite-output rejection, but explicitly allowed and recorded greedy
rounding differences. At batch 32,768, the first run disagreed with eager on
64 rows (99.8047% agreement); the repeat disagreed on 54 rows (99.8352%).
The repeat's maximum absolute logit difference was 0.04296875 and RMS
difference 0.00362087. These checks do not prove identical story continuations
or exact FPGA-model equivalence.

No agreement statistic between this FP16 parent and the FPGA's W10/A16/KV16
integer model is included. The GPU implementation checks and the board's
integer-reference checks answer different questions; neither substitutes
for a cross-format comparison. A closer reference would benchmark the exact
integer model under matched timing boundaries, or quantify and justify an
explicit numerical-equivalence criterion.

The default benchmark policy is strict. The alternative needs
`--allow-greedy-rounding`, and the JSON records that choice. In this
campaign the compiled result was faster than the strict reference. The
training-capacity pages use the faster Transformers 5.17.0 shared-method
repeat instead.

Additional batch-16 GPU checks in both modes passed: changed tokens and
changed prompts agreed with uncached inference within tolerance and in
greedy choice; both K and V prefixes remained unchanged during repeated
steps; restoring inputs reproduced the baseline exactly. Source snapshots
also include the initial 13-test and expanded 16-test CPU/model suites.
Their test-run transcripts are not included in this package; the saved GPU
replay records above are separate checks.

### Environment and reproducibility

The GPU was an H100 SXM 80 GB, 132 SMs, compute capability 9.0, 700 W power
limit, with MIG disabled. The timing records identify Linux/Python 3.10.12,
driver 580.105.08, PyTorch 2.10.0+cu126, Transformers 4.48.3, tokenizers
0.21.4, safetensors 0.7.0 and NumPy 1.26.4. TF32 and reduced-precision GEMM
reduction were disabled. Cases ran sequentially in fresh processes, and the
records report eight CPU execution threads.

The [original setup notes](../../demos/simplestories-v2-5m/benchmarks/h100/source-versions/fp16-reference/README.txt)
identify Ubuntu 22.04, but the timing records do not save the OS release.
The worker launcher defaults to four compilation threads unless an existing
environment setting overrides it; the effective setting was not recorded
per case. The reproduction commands explicitly request four threads.

Each successful timing JSON records `environment.all_python_packages`, an
installed-distribution version inventory, as well as the main package
versions and GPU identity. A separate literal `pip freeze` file is unnecessary
to inspect that inventory, though it is not an archive of every wheel or
system library. Per-case records do not include the OS release or the
`CUDA_VISIBLE_DEVICES` value; separate replay checks record GPU visibility,
and the runner enforces one visible H100. The `nvidia-smi` clock readings are
snapshots outside the timed window, not clock/power telemetry throughout it.
These are reproducibility limits, not evidence of measured utilization.

[Benchmark instructions and scripts](../../demos/simplestories-v2-5m/benchmarks/h100/README.md) are included.
Model weights and GPU software are obtained separately under their own terms;
they are unnecessary for inspecting the recorded data or running the FPGA.

[`evidence/h100/IMPORT.json`](../../demos/simplestories-v2-5m/evidence/h100/IMPORT.json) binds the published
files to their original identities. Measurement JSON is unchanged. Worker
logs are included as `.txt` with only machine-local benchmark-directory paths
replaced where present; both original and released digests are recorded.
Exact source versions, including the original strict implementation, are
retained. Credentials, cloud connection details and environment installations
are not included. 
Offline verification requires only Python 3.12:

```sh
python3.12 -I -S -B demos/simplestories-v2-5m/tools/check_h100_reference.py
python3.12 -I -S -B demos/simplestories-v2-5m/tools/estimate_training_capacity.py --check
```

### Performance headroom

An achieved rate is evidence that this workload can run at least that fast,
and leaves the absolute maximum open. The
[capacity analysis](../../demos/simplestories-v2-5m/TRAINING-CAPACITY.md#what-changes-with-access)
uses measured reference scores.

Useful-work and minimum-traffic ratios to peak specifications are not
profiled arithmetic/bandwidth utilization. The saved matrix-multiplication
autotune logs likewise do not constitute an end-to-end kernel profile.
These measurements do not establish the performance of other cache or
decode implementations, the exact quantized FPGA function, or a licensed
inference rating.
