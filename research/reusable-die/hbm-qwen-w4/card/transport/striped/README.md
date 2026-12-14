# Pipelining protected collectives

[The striped endpoint](q533_exchange_striped.sv) keeps the same four-die protocol as [the original endpoint](../q533_exchange.sv). It can start a different row on a different AES-256-GCM engine while an earlier row is still in flight. Each die has N transmit engines and N receive engines. One input row and one remote frame can be accepted per clock. The [fabric](../q533_fabric.sv) is unchanged.

## Simulation results

The table gives measured clocks from the start edge to the assertion of done with four real endpoints, a 300-clock wire delay and no extra stalls. Every peer sends the specified number of rows to **each** of the three other dies. The rightmost columns sum these measurements across the current decoder schedule. Whole-card performance depends on the other stages and the clock frequency that the larger design can sustain.

| N | Record engines per die | 1 row | 8 rows | 24 rows | Sum for one token | Clocks saved |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 407 | 974 | 2,270 | 188,700 | 0 |
| 4 | 8 | 355 | 491 | 815 | 83,569 | 105,131 |
| 8 | 16 | 355 | 414 | 576 | 66,572 | 122,128 |
| 27 | 54 | 355 | 376 | 424 | 56,958 | 131,742 |

There are two single-row collectives for the input and output tokens, one eight-row embedding collective, and three eight-row and one 24-row collective in each of 36 layers. The sum excludes controller transitions. For P rows, the final zero-based ordinal is J = 3P − 1. The measured no-stall latency is 353 + 27 × floor(J / N) + (J mod N) clocks. At N = 27 the transmit side sustains one frame per clock for the 72-frame transfer. Moving from N = 8 to N = 27 saves an additional 9,614 clocks at the cost of 38 extra record engines on each die. The tests cover neither physical timing nor placement of these replicas.

## Order and error behavior

The two directions have independent issue and retirement counters and round-robin bank cursors. Each engine captures its expected identity at issue. Each cursor advances on its own handshake. The endpoint only emits the result in the oldest bank, so a stalled transmitter cannot send a later row first. The receiver holds a checked result until every earlier row has retired. A damaged control counter or failed authentication prevents completion.

An earlier valid row can be consumed before a later fault. At N = 27 all 24 packets of the eight-row operation can already be in flight when the first fault is detected. In four injected-failure trials the other three isolated peers completed while the faulty rank remained blocked. A complete card must propagate the fault and require unanimous agreement before publishing a token. The isolated bench checks the rejection at the affected rank and deliberately omits the shared abort so that healthy-peer behavior remains visible.

## Replay and integration

From this directory, use the [baseline prerequisites](../README.md#reproduction), Perl and a fresh absolute scratch path without spaces.

```sh
work=$(mktemp -d /tmp/q533-stripes.XXXXXXXX)
sh check.sh "$work/test" > "$work/report"
diff -u checked.txt "$work/report"
```

[The script](check.sh) lints the direct RTL at N = 4, builds the actual record engine as a Verilator library once and instantiates an independent copy in each transmit and receive lane. The generated DPI wrapper groups unrelated outputs and can create a conservative circular sensitivity warning. Only the modular build suppresses this warning. Yosys runs a separate structural check on the direct N = 27 source. Its array replacement warnings match the baseline.

For every width [the test](test.cpp) compares 2,124 wire records byte for byte against OpenSSL and checks each of the 2,124 remote rows. It exercises skewed starts, partial readiness, a full queue, held transmit data, corruption, replay, substitution of a later authenticated packet for the first one, rewritten headers, malformed commands, malformed route, reset, wipe and disable. The [results](checked.txt) contain the number of delayed quartets and SHA-256 values for the tested code.

To select this optional variant, compile the same shared AES and GCM packages, AES pipeline and [record RTL](../w4_record.sv) as the baseline. Include `q533_exchange_striped.sv` and use `q533_exchange_striped #(.PIPELINES(8)) peer(...)` at the exchange instance of each die. Preserve the same control, memory, packet and handshake connections. The combinational local row read must track the current issue index as it changes each clock, including while ciphertext is stalled at the output. Keep the service-wide fault trip and commit check.
