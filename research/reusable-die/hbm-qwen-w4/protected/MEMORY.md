# Can more overlap alone reach 2,228 tokens/s?

At 1 GHz the target allows **448,833 clocks** per STEP. The answer is no for the current memory interface, independently of the arithmetic schedule. The [calculation](limits.py) uses the simulator's fixed address layout and service rules. A different controller could change these limits.

## Weight queue

Each die has 128 parallel channels. Consider just one channel. The RTL requests 230,976 different 64-byte payload beats in order and interleaves a tag beat before each group of up to 256 beats. For each of the 36 layers, the first 1,308 payload beats out of 5,888 come from on-die memory. Tags always come from HBM. The output projection after the layers has no resident weights.

The [unchanged controller](sim/q533_hbm.hpp) puts local and external requests in the same weight queue. It can return only the head. Three disjoint contributions give an optimistic lower bound.

| Required work in one channel | Minimum clocks |
| --- | ---: |
| 47,088 resident responses | 70,416 |
| Transfer credit for 184,791 external beats, including 903 tags | 315,204 |
| Opening compulsory weight rows | 107,388 |
| **Total** | **493,008** |

* Each contiguous run of `n` resident requests needs at least `n + floor((n−1)/2)` clocks from first to last reply, inclusive. Only two of every three clocks can return local data. There are 180 runs of 256 beats and 36 of 28. In these intervals no external weight request can take the head, even on a skipped local slot. The final local response also prevents external weight selection on that clock.
* Split the external requests at the local runs. Allow a full 128 half-bytes of credit at the start of **every** external run, including credit accumulated during local returns. A 64-byte transfer consumes 128 half-bytes. At most 75 accrue per clock, and at most one beat can return. A run therefore needs at least `max(n, ceil(128 × (n−1) / 75))` clocks that can earn credit. The external runs consist of 181 singletons, 35 runs of 4,598 and one of 23,680.
* Number physical beats in groups of 257 with the tag first. Integer division of each external beat address by 32 identifies a unique bank and row combination. The stream touches 5,982 combinations. Allow 16 already open. Each remaining first visit blocks that channel for 18 clocks without accruing credit. A missed weight holds the queue head through service. Refresh can overlap part of the miss so we add no separate refresh cost.

This gives at most **2,028.36 tokens/s** at 1 GHz, even if the computations and exchanges could all fit within that interval.

## Independent full-context constraint

Even if local fetches ran completely in parallel, a 4,096-position STEP would need **477,637 clocks** for external service at the existing layout and rates. This calculation starts over. Do not add it to the preceding result.

Each of the 36 layers has four key/value streams. Each channel reads 32 positions of each stream. The 4,608 reads cost five beats each. Together with external weights this requires at least 354,697 credit clocks, allowing a full initial credit. In a given layer and stream, those 32 positions occupy six different banks, with rows distinct from all other streams, layers and weights. Together there are at least 5,982 + 864 bank and row combinations. As before, allow 16 initially open. The compulsory misses add 122,940 clocks. This omits current writes, embedding traffic, refresh and contention costs.

The corresponding ceiling is **2,093.64 tokens/s**. At long context, separating resident service alone would still leave at least 28,804 clocks to remove from the memory path. Reducing traffic, improving row locality or changing service is necessary. The [compute schedule](RESULTS.md#clock-accounting) places another independent limit.

## Direct controller probe

[stream_probe.cpp](tests/stream_probe.cpp) uses the same `q533_hbm.hpp` as the full-card run. It saturates channel 0, checks each response against a synthetic address pattern, and counts clocks from the first request through the last response. It includes refresh and finite queues. It omits the weight consumer, history and other users of the channel.

| [Diagnostic run](evidence/stream.txt) | HBM beats | Local beats | Row misses | Clocks |
| --- | ---: | ---: | ---: | ---: |
| Original ordered stream | 184,791 | 47,088 | 5,982 | 506,244 |
| Omit all resident requests | 184,791 | 0 | 5,982 | 435,905 |

The difference of 70,339 clocks measures serialization in this isolated workload. A real separate path would still need to supply each resident beat, enforce ordering and preserve authentication and erase behavior. The full-card benchmarks include the ordered local and external weight stream.
