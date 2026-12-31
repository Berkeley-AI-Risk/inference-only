# How the Ergo die works

The top module is [`ergo_die_top`](rtl/ergo_die_top.sv). It joins four parts:

| Part | Job |
| --- | --- |
| [`ergo_controls`](rtl/ergo_controls.sv) | Checks the fingerprint table, handles keys and permission, and releases tokens |
| [`ergo_die_dp`](rtl/ergo_die_dp.sv) | Reads weights, does the arithmetic and runs attention |
| [`ergo_gather_seq`](rtl/ergo_gather_seq.sv) | Exchanges results with the other dies |
| [`ergo_layout_bind`](rtl/ergo_layout_bind.sv) | Confirms that the loaded layout is the approved one |

## 1. What one die holds

Ergo has 64 layers and a hidden width of 8,192. It has 64 query heads and eight K/V heads, each 128 wide. Layer 0 has a dense feed-forward block. In each of the other 63 layers a router picks eight of 256 experts, and one shared expert always runs. The vocabulary has 262,144 entries.

Each die computes one eighth of the output rows of each matrix multiplication. In the token embedding table each die stores 1,024 of the 8,192 values for every token. A die has 128 memory lanes. Each lane decrypts its own pages and multiplies them.

Every fourth layer attends to the whole context. The others attend to the last 512 positions.

## 2. One decode step

Every die needs the full input of the next multiplication. So each die sends its part to all the others. The numbers in the first column name these exchanges.

For each layer:

| Stage | Work |
| ---: | --- |
| 1 | Sum of squares for the first norm |
| 2 | Exchange the normalized vector, then compute queries, keys and values. The new K/V rows go to attention and to memory |
| 3 | Exchange the attention result and apply the output matrix |
| 4, 5 | Norms and the residual update |
| 6 | Exchange the input of the feed-forward block |

Layer 0 then runs its dense block (stages 7 to 9). The other layers run:

| Stage | Work |
| ---: | --- |
| 7 | Each die scores 32 experts. All dies exchange scores and pick the same eight |
| 8, 9 | The shared expert |
| 10 to 17 | First half of each chosen expert |
| 18 to 25 | Second half of each chosen expert and its norm |
| 26 | Weighted sum, final norm and residual update |

After the last layer:

| Stage | Work |
| ---: | --- |
| 1, 2 | Final norm and exchange |
| 3 | Each die sends its largest output score. Every die picks the same winner, with ties going to the lower index |

The token leaves only through the release gate in `ergo_controls`. The board then chooses which token to feed in next.

## 3. Numbers

Expert weights use 4 bits (FP4). Other matrices use BF16. Activations become 16-bit codes with one exponent for each block of 32 values. Each lane adds products in a 48-bit accumulator and then rounds. `BF_FORM` selects how BF16 products are rounded. The default is 2, rounding half up in two steps.

[`golden/die_model.py`](golden/die_model.py) computes the same arithmetic in software for all eight dies, and the simulation compares the circuit with it. **It models layers 0 and 1.** When it's asked for 64 layers, layers 2 to 63 reuse layer 1's weights. That gives the right amount of work, but not Ergo's tokens.

## 4. Attention cache

[`ergo_kv_path`](rtl/ergo_kv_path.sv) reads the K/V rows for a layer, opens and checks each record, and passes the rows to [`ergo_attention`](rtl/ergo_attention.sv). It also seals the new rows. The newest row goes to attention directly, so the die doesn't wait to read back what it just wrote.

A layer with a 512-position window reuses the oldest slot. Other layers keep every position up to the context limit. The default is 131,072 positions. The short whole-die test uses 4,096. When a session reaches the limit, the die takes no more tokens and keeps its keys.

[Attention cache](KV.md) describes the checks.

## 5. Memory layout

[`sim/token_shapes.py`](sim/token_shapes.py) computes the layout and [`sim/sched_rom.py`](sim/sched_rom.py) turns it into the schedule stored in the chip. A page is 68 beats of 64 bytes, or 4,352 bytes. All lanes read the same page numbers in the same order.

| Region kind | Contents |
| ---: | --- |
| 0 | INT8 weights |
| 1 | FP4 weights |
| 2 | Data that isn't multiplied, such as scales |
| 3 | K/V records |
| 4 | INT16 weights |
| 5 | BF16 weights |

## 6. Links between dies

The dies form a ring, and each has two lanes. In each die 16 units seal and open data frames in parallel. One more unit carries the commitments that let a die check data its neighbor passed on. Each frame carries its position, layer and stage, so it can't stand in for another. [Controls](CONTROLS.md#6-links-between-dies) describes the keys and checks.
