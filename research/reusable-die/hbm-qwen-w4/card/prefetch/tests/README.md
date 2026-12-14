# Banked history control test

This test instantiates the [prefetch controller](../q533_history.sv), including all eight 2,048-row banks and the parity logic. The [test doubles](stubs.sv) check a visible header in place of encryption and provide a stalled attention sink with a constant result. The [wrapper](observe.sv) exposes internal handshakes to the [scoreboard](check.cpp) and injects faults. These files belong only in this test. They do not establish cryptographic, attention arithmetic, full-card timing or physical erasure claims.

Use Verilator 5.050 and a C++17 compiler. From this directory run

```sh
set -eu
shasum -a 256 -c inputs.sha256
scratch=$(mktemp -d)
sh run.sh "$scratch" > "$scratch/observed.txt"
diff -u receipt.txt "$scratch/observed.txt"
```

Each worker count runs the same 54 successful layer operations. The input positions are 0–5, 7, 30–32, 127, 128, 255, 256, 2,047, 2,048, 4,094 and 4,095. Position 7 goes through all 36 layers without disabling the controller. The final position-3 operation checks recovery after the fault cases. The next layer starts fetching historical records before its new QKV is available in 35 transitions. Early and late start counts refer to the number of accepted historical read requests at the start pulse. Position zero has no historical requests and belongs to neither category.

The checker verifies requests, current writes, readbacks, query words, key ordering (current first), chronological values, tail zeros, independent two-head stalls and completion. It uses synthetic words that vary by stream, position, layer and run. Seeded stalls, a bounded return queue, and occasional 79-clock worker delays force backpressure. Traffic, transfer and stall counters include partial fault runs. The delays serve only to test scheduling.

Five cases must fault and withhold completion. They flip one payload bit or one parity bit of V1 at position 1 before use, return a stale session header, supply the wrong layer, or attempt a second start. Two more interrupt live reads and value delivery with a wipe. Cold initialization dirties every bank row, including parity. At position 4,095 every row must again be occupied. Each 4,096-clock wipe probes all eight bank rows at the current address on each edge, covering the 16,384 records twice, and checks the pending read registers, result and transaction outputs.
