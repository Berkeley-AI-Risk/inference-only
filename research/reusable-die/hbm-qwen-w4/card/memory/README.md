# Four-die Qwen memory boundary

Each die has its own [RTL adapter](q533_hbm.sv). It accepts reads on 128 weight lanes and a separate ordered stream of 320-byte attention history reads and writes. Only the latter has a write port. In simulation every stream on a die shares the same bank timing and bandwidth in [the C++ controller](q533_hbm.hpp). The model supplies ciphertext. The RTL page and record openers decide whether to release plaintext.

## Memory contract

- A request transfers on a rising edge with both valid and ready high. The sender must hold the request stable when stalled. Each lane has 256 outstanding credits. The shared K/V port has its own 256 credits. The weight opener accepts every valid response. On the K/V port the respondent must hold a reply until ready. A successful write returns a zero-data acknowledgement.
- Weight payload addresses count 64-byte beats. Each layer contributes 5,888 beats per lane. The vocabulary projection adds 19,008, for 230,976 total. Tag addresses count groups of four 4 KiB pages. The final tag beat (index 902) contains one used tag. The layer-local prefix excludes tags and the vocabulary projection.
- During embedding fetch only lane 0 is active. For token t, the [embedding client](q533_embedding.sv) reads tag group 903 + floor(t/2), then its first 64 beats starting at 256 times the group index. It authenticates both halves under that rank's key and page identity 0x80000000 + floor(t/2). Only after verification can the selected 2,048-byte half reach the next stage. An invalid token, wrong beat type, extra response, failed authentication or loss of permission during fetch raises a fault. Wipe or reset clears both the visible shard and private selection buffer. The card sets WEIGHT_BEATS to 19,678,976 for this sparse read-only extension. The embedding sequencer generates only the used addresses. The memory backend must keep these separate from K/V storage.
- Each rank's K/V address is ((layer × 4 + stream) × 4096 + position). Streams 0–3 are K0, K1, V0, V1. Out-of-range requests, memory errors, an empty response queue or a type/address mismatch suppress transfers on the detecting edge and latch a fault until reset. Deasserting live discards pending identities. The adapter cannot detect substituted payloads with matching metadata. The authenticated openers check payloads against independently generated identities. External memories can deny service by withholding replies.

## Capacity and workload limits

The fixed decoder services one sequence of at most 4,096 positions. Four ranks split each of 36 layers and a 151,936-token vocabulary. Each rank has two key heads and two value heads. The packed external image omits holes in the sparse logical embedding address space.

| Storage | Bytes per die | Derivation |
| --- | ---: | --- |
| Matrix codes and grouped tags | 1,899,552,768 | 128 × (230,976 + 903) × 64 |
| Embedding shards and tags | 316,026,880 | 75,968 × 4,160 |
| Largest K/V history | 188,743,680 | 36 × 4 × 4,096 × 320 |
| **External total** | **2,404,323,328** | **9,617,293,312 bytes across four dies** |
| Additional resident ciphertext copy | 385,744,896 | 36 × 1,308 × 128 × 64 |

These counts exclude the fixed ROMs, shell, queues, activation and verification buffers, memory-controller overhead and spare capacity. A full sweep reads 1,513,812,032 bytes per die from HBM for nonresident weights, tags and one embedding. For a step at position p, the history client adds 46,080 × (p + 1) read bytes and 46,080 write bytes. At p = 4,095 the total HBM traffic is 1,702,601,792 bytes per die. These are workload counts derived from the fixed program.

The one-record-per-cycle port alone needs at least 589,968 issue clocks per die at that position, counting 589,824 reads and 144 writes. Even a fully pipelined opener would still be limited by this interface. At an assumed 1 GHz that lower bound rules out 2,228 single-stream tokens/s at maximum context on this port. The estimate ignores other serial work and makes no claim of physical feasibility. The embedding page address reveals the selected token pair to a memory observer. Address-pattern privacy is outside this experiment.

## Timing model

For each clock, call the model's drive method before low-phase evaluation and sample after that evaluation, before the rising edge. Each rank has a separate model and key. Each weight callback supplies 16 little-endian 32-bit words for a lane, tag selector and logical address. A local read may retire while HBM serves K/V. The two weight sources merge in request order. No K/V data bypasses the scheduler. Missing records produce an error. Writes become visible on transfer of the fifth beat, independently of acknowledgement delivery. Within a channel, K/V jobs execute in issue order. Across channels they can finish out of order and are retired in issue order.

The default policy follows the [four-layer arbitration study](../../README.md#what-runs-in-rtl). Each channel has a 37.5-byte/clock budget, a 120-clock eligibility delay, 117 refresh clocks every 3,900, 16 open-row slots and an 18-clock miss penalty. Each K/V operation occupies five nonpreemptible 64-byte beats. Positions are striped across the channels with a quarter-channel-count offset per stream. The two heads use opposite bank halves. Arbitration normally alternates, with up to 32 weight beats permitted to protect an open row on a contested bank. The model includes finite queues and turnaround at the record interface. It does not implement a physical PHY, JEDEC command timing, ECC or package timing.

### One-time local store fill

Each lane holds the first 1,308 ciphertext beats of each layer in the simulated on-die store. A rank contains 36 × 1,308 × 128 × 64 = **385,744,896 bytes** before other buffers. Calling preload() schedules these 6,027,264 reads in ascending order within each lane, one issue opportunity per clock, starting with closed rows. It uses the same refresh, miss and credit rules as decode, captures the returned ciphertext, and starts decode with cold HBM queues and counters. The result is **111,035 simulated startup clocks** per rank, concurrent across independent dies. This excludes initial provisioning and host-to-HBM loading. Local reads during decode have one-clock eligibility and two return slots per three clocks. Every local page still crosses the tag verifier.

The card harness calls preload(false) to model the same traffic and alias immutable local bytes to the model image, avoiding a duplicate 386 MB copy per rank. The test compares the clocks and startup traffic of both modes, and the materialized version rejects accidental HBM reads of a resident word in steady state. Without either preload call, a supplied callback represents an already populated local store. The cache arrays, preload sequencer and arbitration timing are simulated beyond the RTL memory boundary. The physical SRAM implementation and sustained rates remain assumptions.

## Reproduction

Use this repository as `PUBLIC` and a new scratch directory. From this directory, with Verilator 5.050, C++17, make, pkg-config, OpenSSL 3 development files and Yosys installed, run

```sh
sh run.sh "$PUBLIC" "$SCRATCH/memory"
```

[Recorded output](results.txt) covers Yosys structural checks, materialized and aliased startup, full-width reads including the embedding region and final head group, 4,096 contending record requests with stalls, 15 error cases and a canceled write. The separate OpenSSL-backed test exercises seven clean embedding fetches, 13 rejections and two cancellations. The mixed traffic test is synthetic and measures the adapter in isolation.
