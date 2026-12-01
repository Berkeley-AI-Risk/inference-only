"""Per-layer breakdown of two long encrypted runs (run_group.py runner.log), 8x8 against 16x4.

Clocks in the log are management ticks counted from the STEP command of each position. Layer n's
time is BOUNDARY n minus BOUNDARY n-1 (layer 0: from the command, embedding included); the last
row is layer 35 plus the vocabulary head and winner exchange (TOKEN visible minus BOUNDARY 34).
Die-0 clocks are 23/31 of the management ticks in both shapes (rank clock model of test_group.cpp).

usage: python3 long_breakdown.py RUNNER_8x8.log RUNNER_16x4.log OUT.json
"""
import json
import sys


def parse(path):
    positions = {}
    for line in open(path):
        w = line.split()
        if w and w[0] == "BOUNDARY":
            pos, layer, clock = map(int, w[1:4])
            positions.setdefault(pos, {"boundaries": {}})["boundaries"][layer] = clock
        elif w and w[0] == "TOKEN":
            pos, submitted, token, visible, finish = map(int, w[1:6])
            positions.setdefault(pos, {"boundaries": {}}).update(
                submitted=submitted, token=token, visible=visible, finish=finish, payload_bytes=int(w[7]), metadata_bytes=int(w[8]))
    for p in positions.values():
        b = p["boundaries"]
        layers = [b[0]] + [b[n] - b[n - 1] for n in range(1, len(b)) if n in b and n - 1 in b]
        p["layer_clocks"] = layers
        if "visible" in p and 34 in b:
            p["layer35_and_head"] = p["visible"] - b[34]
    return positions


def main(a, b, out):
    runs = {"8x8": parse(a), "16x4": parse(b)}
    rows = []
    for pos in sorted(set(runs["8x8"]) & set(runs["16x4"])):
        x, y = runs["8x8"][pos], runs["16x4"][pos]
        n = min(len(x["layer_clocks"]), len(y["layer_clocks"]))
        for layer in range(n):
            u, v = x["layer_clocks"][layer], y["layer_clocks"][layer]
            rows.append((pos, f"layer {layer}", u, v))
        if "layer35_and_head" in x and "layer35_and_head" in y:
            rows.append((pos, "layer 35 + head", x["layer35_and_head"], y["layer35_and_head"]))
            rows.append((pos, "token visible", x["visible"], y["visible"]))
    print("| position | span | 8x8 | 16x4 | difference | % |")
    print("|---|---|---:|---:|---:|---:|")
    for pos, name, u, v in rows:
        print(f"| {pos} | {name} | {u:,} | {v:,} | {v-u:+,} | {100*(v-u)/u:+.2f}% |")
    for pos in sorted(set(runs["8x8"]) & set(runs["16x4"])):
        x, y = runs["8x8"][pos], runs["16x4"][pos]
        mid = [(x["layer_clocks"][i], y["layer_clocks"][i]) for i in range(1, min(len(x["layer_clocks"]), len(y["layer_clocks"]), 35))]
        if mid:
            u, v = sum(m[0] for m in mid) / len(mid), sum(m[1] for m in mid) / len(mid)
            print(f"position {pos}: mean of layers 1..{len(mid)}: 8x8 {u:,.0f}, 16x4 {v:,.0f}, {v-u:+,.0f} ({100*(v-u)/u:+.2f}%)")
    json.dump(runs, open(out, "w"), indent=1)


if __name__ == "__main__":
    main(*sys.argv[1:4])
