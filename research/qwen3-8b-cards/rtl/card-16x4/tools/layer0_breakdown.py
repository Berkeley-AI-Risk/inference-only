"""Layer-0 clock breakdown from the stage-probe lines of a layer-0 stop run (layer0.log).

PROBE first CLOCK ISSUED FLITS WRITES READS W_RAW W_ROOT W_STORE W_LINK RAW_BANKS ROOT_BANKS LOADED0
(cumulative counts, then per 500-clock window: clocks with any payload read, any metadata read,
any K/V record bus or any link word active, and bank-clocks of payload and metadata reads).
Exchange boundaries are placed at the first window whose cumulative flit count passes the count
that completes the exchange, so they are resolved to one probe window (500 clocks).
usage: layer0_breakdown.py LOG RANKS
"""
import json
import sys

log, ranks = sys.argv[1], int(sys.argv[2])
rows = [list(map(int, l.split()[2:])) for l in open(log) if l.startswith("PROBE first ")]
window = rows[1][0] - rows[0][0]
stop = next(int(l.split()[7].rstrip(",")) for l in open(log) if l.startswith("first stopped after layer 0"))
embedding = next(int(l.split()[-1]) for l in open(log) if l.startswith("first verified"))
lanes = 2 * ranks
def frames(half):
    return sum(1 + min(1024, half - i) // 32 for i in range(0, half, 1024))
per_phase = [frames(8192 // lanes), frames(8192 // lanes), frames(24576 // lanes), frames(8192 // lanes)]
done = []
total = 0
for flits in per_phase:
    total += lanes * (ranks - 1) * flits
    done.append(total)
names = ["attention", "o_proj", "gate_product", "down_proj"]
out = dict(ranks=ranks, probe_window=window, stop_clock=stop, embedding_clock=embedding, exchanges={})
previous = 0
for name, goal in zip(names, done):
    first = next(r[0] - window for r in rows if r[2] > previous)
    last = next(r[0] for r in rows if r[2] >= goal)
    busy = sum(r[8] for r in rows if first < r[0] <= last)
    out["exchanges"][name] = dict(first_flit_window_start=first, complete_by=last, span=last - first,
                                  link_active_clocks=busy, flits=goal - previous)
    previous = goal
out["exchange_span_total"] = sum(e["span"] for e in out["exchanges"].values())
out["link_active_clocks"] = sum(r[8] for r in rows)
out["payload_active_clocks"] = sum(r[5] for r in rows)
out["metadata_active_clocks"] = sum(r[6] for r in rows)
out["payload_bank_clocks"] = sum(r[9] for r in rows)
out["metadata_bank_clocks"] = sum(r[10] for r in rows)
out["kv_bus_active_clocks"] = sum(r[7] for r in rows)
first_write = next((r[0] for r in rows if r[3] > 0), None)
all_written = next((r[0] for r in rows if r[3] >= ranks), None)
all_read = next((r[0] for r in rows if r[4] >= ranks), None)
out["kv"] = dict(first_write_by=first_write, all_written_by=all_written, all_read_by=all_read)
out["pages_issued_at_last_probe"] = rows[-1][1]
out["last_probe_clock"] = rows[-1][0]
print(json.dumps(out, indent=2))
