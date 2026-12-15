# Revision-3 Ergo decode architecture

The hardware boundary is `rtl/ergo_die_top.sv`. Eight ranks cooperate on one autoregressive stream. Each die holds 1,024 of the 8,192 hidden channels. A rank reads its local weight pages and attention records, computes its contribution, then exchanges collective payloads with the other ranks. The [card top](../ergo-card/rtl/ergo_card.sv) connects those interfaces in a ring.

| When | Which unit owns the work |
|---|---|
| Admission | `ergo_controls` manages authorization, key release, revocation and whether the datapath may run. The rank binding identifies the die on the link. |
| Matrix and vector work | `ergo_die_dp` connects the streaming lanes and `ergo_vec`. The schedule selects the region to read. Page openers validate authenticated pages before releasing operands. |
| Attention | Q/K preparation applies the positional rule for the layer. The attention unit consumes prior K/V records from the cache. The record path restricts external writes to the configured K/V range. |
| Expert selection | Each rank contributes 32 scores. After exchange, the router selects eight of 256 experts. The dies compute their own output rows of the selected experts and of the shared expert. |
| Collective exchange and output | Each rank exchanges word streams over authenticated links. The card's barrier coordinates collective commit. At the final head the candidate reduction produces the next token. |

## What the tests observe

The [single-die testbench](sim/tb_top3.cpp#L221-L247) adds 1.04 read credits per lane per clock with `--rate 1.04`. Each lane can bank up to two credits. Each clock, it can spend one credit to return **at most one beat** from the head of its queue if that request is ready. The [timing record](../ergo-card/timing/hbm.json#L91-L96) lists both limits. The full-depth run took 2,186,754 clocks under this model.

The full-depth word test checks one rank's output as received by seven reference peers. It compares the token separately. The [per-layer receipt](evidence/bf16-word-counts.md) gives transfer counts and flags out-of-index-order arrivals. The [eight-die test](../ergo-card/README.md) instead instantiates the RTL for all eight ranks. Neither measurement establishes a fabricated frequency, available memory bandwidth or multi-user throughput.

See the [timing and simulation table](README.md), [full test limitations](LIMITS.md), [C1–C19 control inventory](CONTROLS.md), [K/V interface](KV-RECORD.md) and [numerical replay](REPLAY.md).
