#!/usr/bin/env python3
"""Check the recorded Qwen3-32B STEP and the separate four-tape estimate offline."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys


def require(condition, name):
    if not condition:
        raise ValueError(name)


def one(log, pattern):
    matches = re.findall("^" + pattern + "$", log, re.MULTILINE)
    require(len(matches) == 1, "expected one line matching " + pattern)
    return matches[0]


def hashes(path):
    result = {}
    for line in path.read_text().splitlines():
        value, name = line.split("  ", 1)
        require(name not in result and re.fullmatch("[0-9a-f]{64}", value), str(path))
        result[name] = value
    return result


def check_card(folder, ref, stage, fabric, start, previous):
    """Match the timestamps of the two clock domains and all per-rank digests."""
    k = stage["card"]
    first, last = stage["first_layer"], stage["last_layer"]
    card = (folder / f"card{k}.log").read_text()
    enabled, arm = map(int, one(fabric, rf"ENABLE card={k} edge=(\d+) local=(\d+)"))
    gate, elapsed = map(int, one(fabric, rf"GATE card={k} edge=(\d+) elapsed=(\d+)"))
    require(start == enabled and gate - start == elapsed > 0, f"card {k} timeline")
    admitted = int(one(fabric, rf"ADMITTED card={k} local=(\d+)"))
    bind = int(one(fabric, r"BIND_OK clocks=(\d+) linked=ffffffff control=0"))
    one(card, f"FABRIC_BOUND clocks {bind}")
    require(arm == admitted + bind + 1, f"card {k} setup")
    leases = re.findall(r"^PASS signed Home lease (\d+) at clock (\d+)$", card, re.M)
    require([int(r) for r, _ in leases] == list(range(8)) and
            all(int(t) < admitted for _, t in leases), f"card {k} signed permissions")
    one(card, rf"WEIGHT_KEYS \d+ 255 \d+")
    one(card, f"CARD_STAGE embedding {int(k == 0)} head {int(k == 3)}")
    one(card, f"ACTIVE global {start} local {arm}")
    one(card, f"COMMAND 0 9707 at {arm}")
    one(card, f"COMMAND 1 151935 at {arm + 1}")
    one(card, f"WORKER_OK {k} global {gate}")
    require(card.count("COMMAND ") == 2, f"card {k} command count")

    # The local harness starts its counter one edge before its STEP handshake.
    bounds = re.findall(r"^BOUNDARY 0 (\d+) (\d+)$", card, re.M)
    times = [int(t) for _, t in bounds]
    require([int(n) for n, _ in bounds] == list(range(last - first)) and
            0 < times[0] and times == sorted(set(times)) and times[-1] < elapsed,
            f"card {k} boundary order")
    expected = {f"layer-{i}-rank-{r}": stage["layer_output_sha256"][str(i)]
                for i in range(first, last) for r in range(8)}
    require(hashes(folder / f"c{k}/boundaries.sha256") == expected, f"card {k} residuals")
    wires = hashes(folder / f"c{k}/wire.sha256")
    if k:
        rx = int(one(fabric, rf"CUT_CONSUMED card={k} last_rx=(\d+) words=5120"))
        operands = int(one(card, r"PASS position 0 authenticated 5120 embedding components "
                           r"on all eight dies at (\d+) clocks"))
        require(start < rx == start + operands - 1 < start + times[0], f"card {k} receive")
        for r in range(8):
            require(wires[f"consumed-rank-{r}.bin"] == previous[f"stage-out-rank-{r}.bin"]
                    == stage["input_sha256"] == ref[k-1]["layer_output_sha256"][str(first-1)],
                    f"card {k} handoff rank {r}")
    record = dict(card=k, layers=[first, last], enable=start, gate=gate, active_clocks=elapsed,
                  boundary_clocks_from_append=times)
    if k < 3:
        tx, release, wait = map(int, one(fabric, rf"CUT_AUTH card={k} first_tx=(\d+) "
                                        r"all_available=(\d+) drain_wait=(\d+) frames=80 flits=2640"))
        require(start + times[-1] < tx < gate and gate + wait == release, f"cut {last}")
        final_tx = [int(one(card, rf"STAGE_OUT_RANK 0 {r} (\d+)")) for r in range(8)]
        for r, at in enumerate(final_tx):
            rate = 23 + r
            require(tx < start + at - 1 < gate and ((arm + at - 1) * rate + 3*r) % 31 < rate,
                    f"cut {last} rank {r} edge")
            require(wires[f"stage-out-rank-{r}.bin"] == stage["layer_output_sha256"][str(last)],
                    f"cut {last} rank {r} output")
        one(card, f"STAGE_OUT 0 {max(final_tx)+1} 10240")
        one(card, rf"STAGE_DONE 0 9707 {elapsed+1} .+")
        record.update(first_tx=tx, all_available=release, drain_wait=wait,
                      sha256=stage["layer_output_sha256"][str(last)])
    else:
        visible, done = map(int, one(card, r"TOKEN 0 9707 25 (\d+) (\d+) .+"))
        accepted = int(one(fabric, r"CARD3_ACCEPT token=25 edge=(\d+)"))
        require(visible + 18 == done == elapsed and start + visible - 1 + 17 == accepted,
                "card 3 winner and backpressure")
    return record, wires


def verify(folder):
    ref = json.loads((folder.parent / "real-weights-sim/REFERENCE.json").read_bytes())
    require(ref["model"] == "Qwen/Qwen3-32B" and ref["token"] == 9707, "model and prompt")
    stages = ref["cards"]
    require([(s["card"], s["first_layer"], s["last_layer"]) for s in stages] ==
            [(0, 0, 15), (1, 16, 31), (2, 32, 48), (3, 49, 63)], "partition")
    require(stages[3]["token_out"] == 25, "reference winner")
    run = folder / "connected"
    fabric = (run / "fabric.log").read_text()
    status = (run / "status.txt").read_text()
    one(status, "43282052[|]COMPLETED[|]0:0")
    one(status, "CONNECTED_JOB_OK")
    require(sorted(re.findall(r"^EXIT (\w+) (.*)$", status, re.M)) ==
            [(name, "0") for name in ["card0", "card1", "card2", "card3", "fabric"]], "process exits")
    one(fabric, "STEP_ACCEPT card=0 tape=0 position=0 edge=0")
    require(all(fabric.count(tag) == 1 for tag in ("STEP_ACCEPT ", "PUBLISH ", "CARD3_ACCEPT ")),
            "transaction count")
    prior, previous, cards = 0, {}, []
    for k, stage in enumerate(stages):
        one(status, f"IMAGE {k} {stage['stage_image_sha256']} {stage['layout_sha256']}")
        one(status, f"CARD_CHECK_OK {k} boundary_slices {8*(stage['last_layer']-stage['first_layer'])}")
        card, previous = check_card(run, stages, stage, fabric, prior, previous)
        cards.append(card)
        prior = card.get("all_available", card["gate"])

    accepted = int(one(fabric, r"CARD3_ACCEPT token=25 edge=(\d+)"))
    pub = int(one(fabric, r"PUBLISH card=0 tape=0 generation=0 position=0 token=25 edge=(\d+)"))
    returns = re.findall(r"^RETURN_AUTH rank=(\d+) token=(\d+) edge=(\d+)$", fabric, re.M)
    require(fabric.count("RETURN_AUTH ") == 8 and
            sorted(int(r) for r, _, _ in returns) == list(range(8)) and
            all(t == "25" and accepted < int(edge) == pub-1 for _, t, edge in returns),
            "eight authenticated returns before publication")
    one(fabric, f"CONNECTED_PUBLICATION_OK token=25 clocks={pub} lanes=8 publications=1 post_check=256")
    active = sum(c["active_clocks"] for c in cards)
    drain = sum(c.get("drain_wait", 0) for c in cards)
    require(active + drain == prior and accepted < prior < pub, "elapsed clocks")
    native = dict(token=25, step_edge=0, publication_edge=pub, clocks=pub,
                  token_accept_edge=accepted, tokens_per_s_per_MHz=1e6/pub,
                  returns=list(map(list, returns)), cards=cards)
    require(json.loads((run / "result.json").read_bytes()) == native, "native summary")
    one(status, rf"CONNECTED_OK token 25 clocks {pub} tokens/s/MHz {re.escape(str(1e6/pub))}")

    # Separate counters, including APPEND, only inform a hypothetical throughput estimate.
    lines = (folder / "isolated-stages.txt").read_text().splitlines()
    require(len(lines) == 4, "isolated stage count")
    counts = []
    for k, line in enumerate(lines):
        if k < 3:
            counts.append(int(one(line, r"STAGE_DONE 0 9707 (\d+) .+")))
        else:
            counts.append(int(one(line, r"TOKEN 0 9707 25 \d+ (\d+) .+")))
    measured = dict(position=0, prompt_token=9707, token=25, active_clocks=active,
                    drain_clocks=drain, remaining_return_clocks=pub-prior, return_clocks=pub-accepted,
                    step_to_publication_clocks=pub, reciprocal_latency_tokens_per_s_per_MHz=1e6/pub)
    estimate = dict(status="estimate", isolated_stage_clocks=counts, ideal_interval_clocks=max(counts),
                    tokens_per_s_per_MHz=1e6/max(counts))
    record = dict(schema="q32-token-rate-v3", model=ref["model"], measured_single_step=measured,
                  hypothetical_four_tapes=estimate)
    require(json.loads((folder / "TOKEN-RATE.json").read_bytes()) == record, "rate record")
    guide = (folder.parent.parent / "README.md").read_text().split("## Token rate\n", 1)[1].split("\n## ", 1)[0]
    require(all(v in guide for v in (f"{pub:,}", f"{1e6/pub:.7f}", f"{1e6/max(counts):.5f}",
                                     "Four-tape estimate")), "guide figures and estimate label")

    inventory = hashes(folder / "SHA256SUMS")
    files = [p for p in folder.rglob("*") if p.is_file() and p.name != "SHA256SUMS"]
    require({p.relative_to(folder).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
             for p in files} == inventory, "receipt inventory")
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--json", type=Path, required=True)
    args = parser.parse_args()
    try:
        report = {"result": "PASS", "figures": verify(args.folder)}
    except (OSError, ValueError, KeyError, IndexError, TypeError) as exc:
        report = {"result": "FAIL", "error": str(exc)}
    args.json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Q32_TOKEN_RATE CONNECTED", report["result"], report.get("error", ""))
    return int(report["result"] != "PASS")


if __name__ == "__main__":
    sys.exit(main())
