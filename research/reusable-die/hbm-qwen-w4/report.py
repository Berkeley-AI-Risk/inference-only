"""Check all captured traces and compute the conditional decoder rates offline."""
import csv
from hashlib import sha256
import json
from pathlib import Path
from statistics import mean

here = Path(__file__).resolve().parent
root = here / "evidence"
cases = {"original": 92624, "dual": 84099, "paired": 65762, "control": 62481,
         "early": 62412, "vector": 62332, "prefix": 62147}
modes = ("early", "vector", "prefix")
target = 2228
phases = ("gather", "vectors", "load", "projection", "attention")
keys = {(l, s) for l in range(4) for s in range(4)}


def check(value, reason):
    if not value:
        raise ValueError(reason)


def fields(line):
    words = line.split()
    check(len(words) % 2 == 0, line)
    return dict(zip(words[::2], map(int, words[1::2])))


def trace(folder, mode, layers, handoffs, totals):
    links, loads, kv, arb = {}, {}, {}, {}
    with (folder / (mode + ".csv")).open() as f:
        for row in csv.reader(f):
            if row[0] == "arb":
                rank, w, k, run, moved, skip, miss = map(int, row[1:])
                check(rank not in arb and 0 < run <= 32 and moved == skip == 0 and min(w, k, miss) > 0, row)
                arb[rank] = w + k
                continue
            table = {"load": loads, "link": links}.get(row[0], kv)
            l, s, *values = map(int, row if table is kv else row[1:])
            check((l, s) not in table, row)
            table[l, s] = values
    check(set(arb) == set(range(4)) and sum(arb.values()) == totals["contested_arbitrations"], "arbiter")
    check(set(links) == set(loads) == set(kv) == keys, "trace coverage")
    early = parallel = written = overlap = 0
    waits = [0, 0, 0, 0]
    t = 0
    for l, layer in enumerate(layers):
        start = t
        counters = dict.fromkeys(phases, 0)
        for s in range(4):
            first, last, drain, sent, during, mac, busy, scans = links[l, s]
            load, consume, end, count, concurrent = loads[l, s]
            if s == 1:
                ends = []
                for r in range(4):
                    request, key, value, tail, done, *peaks = kv[l, r]
                    check(request == t+330 and request < key < value < tail < done, (l, r))
                    check(peaks == [512]*4, peaks)
                    ends.append(done)
                h = handoffs[l]
                check((min(ends), max(ends)) == (h["first_rank"], h["last_rank"]), h)
                check(first == min(ends)+1 and last == max(ends)+324, h)
                check(h["first_o_mac"] == consume and h["gap"] == consume-max(ends), h)
                counters["attention"] = max(ends)+1-t-200
                counters["vectors"] += 200
                t = max(ends)+1
            elif l == s == 0:
                check(first == 0 and last == 323, "embedding timing")
            else:
                check(first < t and last == t+302+(4 if s == 3 else 0), (l, s, t, last))
            check(last >= first+300 and last >= t and last < drain <= load < consume < end, (l, s))
            check(sent == (288 if s == 3 else 96) and 0 <= mac <= during <= sent, (l, s))
            check(busy <= sent <= 4*busy and busy <= last-first-299, (l, s))
            check((scans > 0) == (s == 1 or mode != "early"), "scan mode")
            check(count == (192 if s == 3 else 64) and 0 <= concurrent < count, "writes")
            if mode != "prefix":
                check(concurrent == 0 and consume >= load+count, "whole-vector barrier")
            check(load-drain == ((192 if s != 1 else 0) if mode == "early"
                                 else (64 if s in (0, 2) else 0)), "vector pass")
            counters["gather"] += last+1-t
            counters["vectors"] += load-last-1
            loading = 1 if mode == "prefix" else count
            counters["load"] += loading
            projection = end-load-loading
            wait = projection - (12, 8, 48, 8)[s]*count
            check(wait >= 0 and consume >= load+loading, "projection length")
            if l:
                waits[s] += wait
            counters["projection"] += projection
            t = end
            early += during
            parallel += mac
            written += count
            overlap += concurrent
        check(t-start == layer["clocks"] and all(layer[k] == v for k, v in counters.items()), (l, counters))
    check(t == totals["clocks"] and 0 < parallel <= early < 2304 and written == 1536, "coverage")
    check((overlap > 0) == (mode == "prefix"), "write and MAC overlap")
    check(sum(waits) == sum(d["projection"] - 5888 for d in layers[1:]), "steady projection waits")
    print("  projection clocks above ideal across layers 1–3 (QKV, O, gate/up, down)", *waits)
    print(f"  {early}/2304 sends during producer phases, {parallel} on MAC clocks, "
          f"{overlap}/{written} write clocks with MACs")



def check_case(mode, fixture, head):
    lines = (root / (mode + ".log")).read_text().splitlines()
    layers, handoffs = [], []
    for i in range(4):
        if mode != "original":
            handoffs.append(fields(lines.pop(0)))
            check(handoffs[-1]["handoff"] == i, "handoff order")
        check(lines.pop(0) == f"residual {i} " + fixture["layers"][i]["residual_sha256"],
              f"residual mismatch in {mode} layer {i}")
        d = fields(lines.pop(0))
        check(d["layer"] == i and sum(d[k] for k in phases) == d["clocks"], "phase clocks")
        check(d["projection"] >= d["mac"] >= 5888 and
              d["projection"]-5888 <= d["starved"] <= d["projection"], "projection work")
        layers.append(d)
    if mode not in ("original", "dual"):
        check(lines.pop(0) == "per_die_bytes layers 4 resident 42860544 hbm_weight_and_tag 150831104 hbm_kv 20971520",
              "memory traffic")
    check(len(lines) == 1 and lines[0].startswith("PASS clocks "), "missing completion")
    totals = fields(lines[0][5:])
    check(totals["clocks"] == sum(d["clocks"] for d in layers) == cases[mode] and
          totals["checked_dots"] == 155648 and totals["checked_attention_words"] == 16384 and
          totals["collective_bytes"] == 589824, "coverage")
    if mode in modes:
        trace(root, mode, layers, handoffs, totals)
    elif mode in ("paired", "control"):
        rows = list(csv.reader((root / (mode + ".csv")).read_text().splitlines()))
        check(len(rows) == (20 if mode == "control" else 16), "profile size")
        kv = {(int(r[0]), int(r[1])): list(map(int, r[2:])) for r in rows[:16]}
        check(set(kv) == keys, "K/V coverage")
        for (layer, rank), row in kv.items():
            check(all(a < b for a, b in zip(row[:4], row[1:5])) and row[5:] == [512]*4,
                  "K/V timing and credits")
            h = handoffs[layer]
            check(h["first_rank"] <= row[4] <= h["last_rank"], "attention completion")
        if mode == "control":
            check(sum(int(r[2])+int(r[3]) for r in rows[16:] if r[0] == "arb") ==
                  totals["contested_arbitrations"], "HBM contention")
    clocks = layers[0]["clocks"] + 35*mean(d["clocks"] for d in layers[1:]) + head
    print(f"{mode:9s}  {totals['clocks']:,} clocks in four layers   {clocks:,.2f} projected clocks/token"
          f"   {1e6/clocks:.5f} tokens/s/MHz   {1e9/clocks:,.2f} tokens/s at 1 GHz")
    return 1e9 / clocks


def main():
    pins = json.loads((root / "sha256.json").read_text())
    check(set(pins) == {f.name for f in root.iterdir() if f.name != "sha256.json"}, "evidence inventory")
    for name, digest in pins.items():
        check(sha256((root / name).read_bytes()).hexdigest() == digest, name)
    hashes = json.loads((root / "fixture-hashes.json").read_text())
    check(len(hashes) == 199 and hashes["fixture.json"] == pins["fixture.json"], "reference binding")
    fixture = json.loads((root / "fixture.json").read_text())
    check(fixture["context"] == 4096 and fixture["embedding_token"] == 9707, "input")
    heads = json.loads((root / "head.json").read_text())
    check(len(heads) == 2, "head records")
    for h in heads:
        check(h["kind"] == 7 and h["slowest_rank_clocks"] == 33827, "head clocks")
        check(h["ranks"] == [dict(rank=i, rows=37984, mac=19008, clocks=33827,
                                  waiting_for_verified_data=14816) for i in range(4)], "head timing")
    rate = {m: check_case(m, fixture, heads[0]["slowest_rank_clocks"]) for m in cases}
    print(f"Overall rate change {100*(rate['prefix']/rate['original']-1):+.2f}%")
    controls = (root / "controls.log").read_text().splitlines()
    check(controls[0] == "guard PASS writes 1284 stalls 3834 malformed 10", "prefix checks")
    check(controls[1].startswith("premature ") and controls[1].endswith("reset") and
          controls[2].startswith("stale ") and controls[2].endswith("stale bank"), "mutation checks")
    check(controls[3:] == [f"{mode} {fault} exit 1 FAIL {reason}" for mode in modes
                           for fault, reason in (("bad-weight", "projection authentication fault"),
                                                 ("bad-link", "collective payload mismatch"))], "fault controls")


if __name__ == "__main__":
    main()
