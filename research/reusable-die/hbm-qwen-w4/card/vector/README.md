# Fixed Qwen3-8B vector execution

[q533_vector](q533_vector.sv) converts the 128-lane projection results into the next decoder operands inside each die. Its command, buffer writes, raw sums, scales and readback are **internal**. The card must bind constants to the approved model and drive operand writes only from authenticated sources. The vector engine checks shape and presence. It cannot establish provenance on its own.

## Operation

Use 64 consecutive 16-bit elements per chunk, lowest index in bits 15 through 0. Input writes happen while idle, before a one-cycle start. Bank 0 holds a gathered operand, bank 1 holds the norm weights and banks 2 through 4 hold Q norm, K norm and the interleaved cosine/sine table. A fresh command consumes its required bank masks. The four ranks each own 1,024 output rows for O and down, 3,072 for gate and up, 1,024 for Q, 256 each for K and V, and 37,984 vocabulary rows.

| Op | Input | Result | Clocks after start in the component test |
|---|---|---|---:|
| 0 | Embedding, input norm | Seed residual and produce QKV codes | 1,848 |
| 1 | Gathered O or down, norm | Update residual and produce gate/up, QKV or final head codes | 1,848 |
| 2 | Attention output | 4,096 codes for O | 239 |
| 3 | Feed-forward product | 12,288 codes for down | 623 |
| 4 | 12 projection bursts, Q/K norms, rotary table | Eight query heads, two key heads and two value heads | 2,609 |
| 5 | Eight projection bursts | O shard | 135 |
| 6 | 48 projection bursts | SiLU(gate) times up | 779 |
| 7 | Eight projection bursts | Down shard | 135 |
| 8 | 297 projection bursts | Local greedy winner and BF16 score | 4,759 |

The component test supplies the first 128-row burst on the first clock after start and then one every 16 clocks. The 128 sums and 128 scales enter together. Eight parallel row scalers consume them over the next 16 clocks. Each row rounds the 40-bit integer to FP32, multiplies by its row scale and then the retained vector factor, and rounds the FP32 result to BF16. The head ignores the final 32 zero padding rows and breaks equal BF16 scores by smaller global token ID. The gate stage stores SiLU results until the corresponding up rows arrive.

The command table excludes incoming chunk writes. Slower bursts extend the row commands. The tail after accepting the last burst is 2,432 clocks for QKV, 26 for gate/up and 22 for O, down and head. The last burst itself occupies one extra clock. The die controller can read one output chunk by index while idle after completion. It must tie the residual test selector low on the deployed path.

## Arithmetic and timing

[The norm unit](q533_norm.sv) squares eight BF16 inputs in FP32 each clock and retains both the squares and the BF16 activations. The [ordered accumulator](q533_fp.sv) uses the fact that all squares are nonnegative. While the running FP32 sum stays within one exponent bin, the representable spacing stays constant. Each aligned square contributes an integer increment in units of that spacing. A halfway term needs the low bit of the running integer to round to even. The circuit propagates this parity in order and accepts only the longest prefix whose rounded sum stays in the bin. The regular FP32 adder handles a first term that crosses the boundary. There is no tree reassociation.

An unfinished visit to an octet either crosses an exponent boundary or stops just before one. A finite nonnegative binary32 sum has at most 253 effective exponent increases. The 512 octets therefore need at most 512 + 2 × 253 visits for a finite result. The hidden-vector schedule reserves 1,024 visits, with additional pipeline fill clocks. A 128-word head reserves 128 visits. The square root and reciprocal use fixed 28-clock retirement windows. Invalid arithmetic or an overrun latches a fault. These are local retirement rules. They do not establish constant timing for the card or protection against physical side channels.

The result of normalization rounds to BF16 before multiplication by the learned norm weight. Each rotary product and sum rounds to BF16. The vector peak determines the FP32 activation factor, with a factor of one for an all-zero vector. The 32 exact activation pipelines account for both the FP32 quotient rounding and integer ties to even.

## Checks and reproduction

Use the [four-layer benchmark](../../REPRODUCE.md) in this checkout, its regenerated four-layer fixture, Verilator 5.050, a C++17 compiler and Python with NumPy 1.26.4. [Source pins](release.sha256) cover the released arithmetic and SiLU table. Use paths without spaces and a fresh output directory.

```sh
python3 -B replay.py "$PUBLIC" "$FIXTURE" "$SCRATCH/check" --jobs 2
cmp evidence.log "$SCRATCH/check/evidence.log"
```

The [recorded replay](evidence.log) exercised 136 commands across all four ranks. The four trained layers used the public token 9707 fixture at position 4,095. It compared all A16 vectors, BF16 Q/K/V, O, feed-forward products, down shards and intermediate residuals. The isolated test injects the fixture's gathered results and projection sums. Its four extra vocabulary tests use synthetic rows and a reused norm weight to check negative logits, ties, padding and the final valid row. The complete trained head and card timing require the integrated test.

The [ordered-add test](test_ordered.cpp) compared 100,000 input groups against sequential binary32 operations, including halfway, subnormal, bin-crossing and overflow cases. [Controller tests](test_vector.cpp) exercised invalid starts, missing operands, out-of-range and duplicate writes, stray rows, nonfinite input, concurrent commands, revoked permission and a zero row scale. A separate Verilator memory test filled 13 mutable arrays, displaced both sweep pointers and found all 28,416 32-bit words cleared after 512 clocks for reset, CLEAR and loss of permission separately. The card must keep the erase hold active across the required device-wide interval. These tests cover the named memories and cases only.

[Physical timing](timing/README.md) reports the isolated register paths. [Vector alternatives](experimental/README.md) describes optional arithmetic changes and overlapping Q/K preparation with incoming projection results.
