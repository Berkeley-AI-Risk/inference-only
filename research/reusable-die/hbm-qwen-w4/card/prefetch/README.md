# Fetching authenticated history while the die works

The original [reader](../rtl/q533_history.sv) begins K/V traffic only after Q, K and V are ready. With a full context, a layer needs 16,384 protected reads and four protected writes per die. Even the wider configuration can issue at most one record per clock. The original reader also spends clocks delivering assembled pairs to attention.

The [prefetch version](q533_history.sv) starts reading older positions during the authenticated embedding load. After each successful attention operation it begins the next layer's older history during O, gate/up, down and the following QKV. There is one layer buffer. Layer zero has no earlier MLP to overlap with. The 300-clock link and the weight ports operate as before. Reads and writes still contend with the projection data in the same [HBM scheduler](../memory/README.md).

## Data dependencies

1. The die knows the authenticated session, rank, layer and context length before the query is ready. It requests K0, K1, V0, V1 for each previous position in chronological order. Its counter of completed layers supplies the expected layer. A different layer at the actual start of attention is an error.
2. The adapter checks each returned address and operation. A round-robin array of 27 openers checks the encrypted record against the expected identity. Retirement is ordered, including under backpressure. A response cannot supply its own expected identity. A rejected record prevents a successful result.
3. The controller waits for both the previous history and the current QKV computation. It seals and writes the four new records once, waits for acknowledgements, then reads and authenticates them through the same port. Every valid slot has been overwritten before an attention launch. Neither data from another layer nor an unwritten memory slot is a valid operand.
4. Each of the four streams has an even and an odd bank. Eight 2,048 × 2,112-bit banks store **4,194,304 bytes of data and 131,072 bytes of parity per die**. Each bank needs at most one access per edge. Bits are protected with one parity bit per 32-bit word inside the die. Parity detects odd errors in a word. It is not a second cryptographic authenticator.
5. Send the current key alone, then chronological key pairs. Send chronological value pairs, including the current value. Mask unused half-pairs. Hold the read data on stalls. The last partial pair and the first key are distinct cases. This keeps all ordered FP32 additions and BF16 rounding points intact.
6. Abort discards layer progress, request counts, selected rows and buffered outputs. Session wipe writes zero to all eight banks in parallel, with a 2,048-clock wrap. Recovery requires the package's entire 4,096-clock admission cooldown. External sealed records may remain. A new session changes their expected authentication identity.

The memory interface, four new writes and total number of reads stay fixed. The bandwidth floor at position 4,095 remains 589,968 clocks for the history port alone. Overlap can hide part of the cost, but at an assumed 1 GHz this port alone limits throughput to about 1,695 tokens/s. A wider interface would need new arbitration, authentication capacity and a new physical evaluation.

[Focused checks](tests/README.md) use test substitutes at the record and attention boundaries to stress scheduling, parity, interruptions and erasure. The integrated runs use the actual authentication and attention RTL. Physical SRAM access, parity fanout and full-chip routing are unverified.
