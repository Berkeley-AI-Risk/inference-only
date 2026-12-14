# Qwen3-8B full-card measurements

The retimed variant produced the two dependent predictions and matched all seeded long-context scores. At position 1 it needed **588,559 clocks**, a 29.3% throughput gain over serial authentication at the same clock. At position 4,095 it needed **886,524 clocks**, a 61.2% gain over the wide design without prefetch. The one-record-per-clock history port alone rules out 2,228 tokens/s at 1 GHz at position 4,095.

## Measured clocks and projections

| Design | Position | Input → output | STEP clocks | Tokens/s/MHz | At 1 GHz (tokens/s) | Share of 2,228 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Serial](evidence/p-short.json) | 0 | 9707 → 11 | 757,815 | 1.31958 | 1,319.58 | 59.2% |
| [Serial](evidence/p-short.json) | 1 | 11 → 358 | 761,063 | 1.31395 | 1,313.95 | 59.0% |
| [Wide](evidence/w-short.json) | 0 | 9707 → 11 | 653,743 | 1.52965 | 1,529.65 | 68.7% |
| [Wide](evidence/w-short.json) | 1 | 11 → 358 | 654,072 | 1.52888 | 1,528.88 | 68.6% |
| [Prefetch](evidence/f-short.json) | 0 | 9707 → 11 | 588,455 | 1.69937 | 1,699.37 | 76.3% |
| [Prefetch](evidence/f-short.json) | 1 | 11 → 358 | 588,559 | 1.69907 | 1,699.07 | 76.3% |
| [Retimed prefetch](evidence/r-short.json) | 0 | 9707 → 11 | 588,455 | 1.69937 | 1,699.37 | 76.3% |
| [Retimed prefetch](evidence/r-short.json) | 1 | 11 → 358 | 588,559 | 1.69907 | 1,699.07 | 76.3% |
| [Wide](evidence/w-long.json) | 4,095 | 9707 → 9707 | 1,428,999 | 0.69979 | 699.79 | 31.4% |
| [Prefetch](evidence/f-long.json) | 4,095 | 9707 → 9707 | 886,524 | 1.12800 | 1,128.00 | 50.6% |
| [Retimed prefetch](evidence/r-long.json) | 4,095 | 9707 → 9707 | 886,524 | 1.12800 | 1,128.00 | 50.6% |

## Changes at the same workload and clock

| Position | From → to | Clocks saved | Rate gain |
| ---: | --- | ---: | ---: |
| 1 | Serial → Wide | 106,991 | 16.36% |
| 1 | Wide → Prefetch | 65,513 | 11.13% |
| 1 | Serial → Retimed prefetch | 172,504 | 29.31% |
| 4,095 | Wide → Retimed prefetch | 542,475 | 61.19% |
| 1 | Prefetch → Retimed prefetch | 0 | 0.00% |
| 4,095 | Prefetch → Retimed prefetch | 0 | 0.00% |

## Where the retimed design spends its clocks

| Die 0 activity | Position 0 | Position 1 | Position 4,095 |
| --- | ---: | ---: | ---: |
| Matrix issue | 230,976 | 230,976 | 230,976 |
| Ready activation waiting on verified weights | 22,753 | 22,753 | 72,027 |
| Embedding | 302 | 445 | 355 |
| Collective exchange | 83,863 | 83,863 | 115,132 |
| Exposed attention | 23,455 | 23,416 | 240,928 |
| Vector command | 166,226 | 166,226 | 166,226 |
| Other projection work | 24,470 | 24,470 | 24,470 |
| Local movement | 36,408 | 36,408 | 36,408 |
| Command and commit | 2 | 2 | 2 |
| Wait for other dies | 0 | 0 | 0 |
| **Total** | **588,455** | **588,559** | **886,524** |

## Exposed attention interval on die 0

| Design at position 4,095 | First layer | Mean of layers 2 to 36 | All 36 |
| --- | ---: | ---: | ---: |
| Wide | 21,272 | 21,453.1 | 772,131 |
| Retimed prefetch | 18,429 | 6,357.1 | 240,928 |

The die spent 531,203 fewer clocks in the attention interval. That is most of the 542,475-clock net reduction. The difference outside this interval includes both gains from paired Q/K and costs of overlapping HBM traffic. Compared with the original prefetch build, the retimed version preserved every trace timestamp, residual, head score, clock count and memory counter. The short logs were identical. The long logs differed only in the order of four simultaneous per-rank profile lines.

## How to read the results

At positions 0 and 1 the host sends one APPEND for ID 9707 and two STEP commands. The first command queues the sole prompt token. The first STEP processes it and returns 11. The second uses the actual 11 and returns 358 with the previous K/V still in HBM. There is no host computation of a projection, normalization, attention output or winning token. At position 4,095 the harness initializes 4,095 positions of [synthetic encrypted history](oracle/README.md) and sets the count through a test-only hierarchy reference. The card computes, seals and reopens the new position. Seeded decode does not include the time to ingest a 4,095-token prompt. There is no sustained generation or multi-user rate here.

The interval runs from the rising edge accepting STEP through the rising edge after which the response first becomes valid, inclusive. Subsequent acceptance by the host takes a separate edge. Before the first command, the model schedules **111,035 fill clocks** on every die. These fills can proceed concurrently on separate memories. The controller simulation then uses **4,124 clocks** for initial reset, erasure and grant processing and one APPEND edge. The benchmark excludes all three startup components. The short first STEP gives first-token latency for that single prompt token on an admitted card.

The simulator uses one clock for four real RTL die instances and the package logic. The [HBM adapter](memory/README.md) is RTL. Its external timing model schedules weights, embeddings, resident ciphertext and 320-byte encrypted history transactions. The model represents bank conflicts, row misses, refresh, eligibility delay and finite queues. The package fabric models 300 clocks of link latency. No physical HBM controller, PHY, package wiring, final SRAM layout or measured board clock is included.

**Rate = 1,000,000 divided by measured core clocks** in tokens/s/MHz. The 1 GHz column scales this figure by 1,000. It is a common-clock projection. [Local routes](physical/README.md) and [vector timing](vector/timing/README.md) show that some paths miss 1 ns. Timing of a complete die is unknown.

## Scope of the comparisons

- **Serial** uses one record engine for history and one per link direction. **Wide** uses 27 history openers and four parallel link engines per direction. Both retain the first reset implementation for historical comparison.
- **Prefetch** adds the continuous erase address, explicit attention scrub, overlapping history reads, ordered retirement into a private banked buffer, paired Q/K normalization, the alternative ordered accumulator and quantizer, and a static resident-weight decoder. It keeps the same memory-service assumptions. The elapsed change is for the combination. The new buffer costs 4 MiB of data plus 128 KiB of parity per die. Each die also needs a 385,744,896-byte resident ciphertext copy, verification buffers, arithmetic state and ROMs. This is a substantial on-die memory assumption.
- **Retimed prefetch** differs from Prefetch in one raw source file. Two intermediate normalization values are registered during existing clocks. [The isolated path](vector/timing/README.md) improved from 2,946.30 to 1,371.66 ps under a single-cycle constraint. The original sum can be stable for more than one clock. Neither measurement applies a multicycle exception. The retiming still misses 1 ns. The selected ordered sum also needs 1,913.82 ps. The [protected read boundary](prefetch/timing/README.md) met 1 ns on the tested slice with 94.56 ps setup margin, excluding full bus loading and SRAM delay.
- The published [four-layer prototype](https://github.com/Berkeley-AI-Risk/inference-only/tree/aee77f737c1a6dbe83b2d6f71b5d1a3f955ba09b/research/reusable-die/hbm-qwen-w4) projected 1,703.78 tokens/s at 1 GHz from **4,096 positions**. Comparing that number with the similar short rate in this experiment would mix contexts. The complete seeded step includes operations that were previously scheduled in software, including authenticated link traffic, vector arithmetic and final release. It also uses different history traffic and HBM scheduling. No single difference explains the entire gap.
- The [released eight-die card](https://github.com/Berkeley-AI-Risk/inference-only/tree/aee77f737c1a6dbe83b2d6f71b5d1a3f955ba09b/research/qwen3-8b-cards#8x8-full-card-position-1) used 12,482,001 management ticks for the same dependent step. The two clock domains, memory systems and protection assumptions differ. Their count ratio does not establish a hardware speedup. Our design target of 2,228 tokens/s at an assumed 1 GHz allows about 448,833 clocks per token at 4,096 positions (1,000,000,000 ÷ 2,228).

## Clock accounting

The [non-driving monitor](sim/profile.svh) assigns every active clock to exactly one bucket. All ranks run concurrently. Do not sum their clocks. Matrix issue counts 230,976 clocks of useful projection data per lane. A wait for verified weights counts only when a ready activation cannot issue because one or more lanes have no verified beat. This includes memory service and authentication. The remaining projection clocks include input loading that has no simultaneous issue and scaling or vector tail work. The separate vector bucket covers standalone normalization, quantization and activation commands. Local movement includes gathers, constants, codes and output copies. The package adds one command edge, one retirement edge and any skew between ranks.

The attention interval starts when the die requests attention after QKV and ends at the next exchange. Older history can already have been read, authenticated and buffered during embedding, O, MLP and QKV. Time hidden by this overlap stays in the other buckets. The exchange interval can include waiting for another die that made slower progress on memory. No hidden work is added a second time. Per-rank differences appear in the individual receipts.

## Path toward 2,228 tokens/s

At position 4,095 the gap is **437,691 clocks** at an assumed 1 GHz. Each die reads 589,824 history records and writes 144. At one issue per clock even a perfectly overlapped history port caps generation at **1,695 tokens/s** at that clock. A schedule-only optimization cannot meet the target. A next experiment should support two authenticated record transfers per clock, with independent credits and a bank-aware arbitration test under the same aggregate HBM service. Count both the extra cryptography and the storage ports. This would remove that lower bound without guaranteeing the target.

The short dependent step is 139,726 clocks over budget. Matrix issue and standalone vector work already occupy 397,202 clocks. That would leave just 51,631 for all other work if those categories stayed serial. Shortening the vector path through bit-exact overlap and starting protected transfers as soon as a row is committed are the next priorities. Keep equal residual, vocabulary and control checks and rerun local timing before inferring a hardware gain.

## Rechecking

From the card directory, use the [full build guide](REPRODUCE.md) for fresh runs. The following lightweight commands require no model weights. They check the saved event schedules, numerical commitments, counters, clock partitions and cross-variant agreement. A fresh simulation is needed to verify the original computation independently.

```sh
python3 -B scripts/receipt.py verify --complete evidence/[pwfr]-*.json
python3 -B scripts/test_receipt.py
python3 -B scripts/report.py
```
