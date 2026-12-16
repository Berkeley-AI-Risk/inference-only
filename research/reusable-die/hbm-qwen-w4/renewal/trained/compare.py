"""Verify the published evidence, or collect both full-card simulator traces."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import generate
import paired
from paired import MODES, require, sha

FIELDS = "event clock age session sequence deadline position token processing layer valid reply".split()


def load(path):
    return json.loads(path.read_text())


def digest(value):
    require(isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value), "invalid digest")


def residuals(result):
    # The card checker has compared both residuals per layer across all four dies.
    hashes = result["rank0_residuals"]
    require(len(hashes) == 144, "residual count")
    return hashlib.sha256(b"".join(bytes.fromhex(h) for h in hashes)).hexdigest()


def check_events(lines, mode, steps):
    """Use the controller's actual session age, separately checked against simulation time."""
    renewed = mode == "renew"
    order = ["admit", "step", "reply", "step"]
    if renewed:
        order += ["submit", "commit"]
    order += ["past", "reply"]
    require(len(lines) == len(order), "missing or extra events")
    events = []
    for line, event in zip(lines, order):
        label, name, *values = line.split()
        require(label == "LIVE" and name == event, "controller event order")
        row = dict(zip(FIELDS[1:], (int(v, 16 if f == "session" else 10)
                       for f, v in zip(FIELDS[1:], values, strict=True)), strict=True))
        events.append(row)
        require(row["session"] == (0x88720001 if renewed else 0x88710001), "session change")
        age = row["age"]
        require(row["clock"] == 4124 + age, "age discontinuity")
        serial = int(renewed and age >= 750027)
        deadline = 800000 if renewed and not serial else 2000000
        require(row["sequence"] == serial and row["deadline"] == deadline and age < deadline,
                "unverified or late extension")
        require(row["valid"] == int(event == "reply"), "publication timing")
        if event != "reply":
            require(row["reply"] == 0, "unpublished prediction")
        if event in ("submit", "commit", "past"):
            require(row["processing"] == 1 and row["position"] == 1 and
                    row["token"] == steps[1]["input"], "lost in-flight work")
            require(age == {"submit": 750000, "commit": 750027, "past": 800000}[event],
                    "renewal or deadline edge")
            require(row["layer"] == (21 if event == "past" else 17), "unexpected live layer")
        else:
            require(row["processing"] == 0, "idle boundary")
    require(events[0]["age"] == events[0]["position"] == events[0]["token"] == 0, "admission")
    age = 1  # initial APPEND
    for i, (start, end) in enumerate(((events[1], events[2]), (events[3], events[-1]))):
        step = steps[i]
        require(start["age"] == age and start["position"] == i and
                start["token"] == step["input"], "step input")
        age += step["clocks"]
        require(end["age"] == age and end["position"] == i + 1 and
                end["token"] == end["reply"] == step["prediction"], "reply or feedback")
        age += 1
    require(events[3]["age"] < 750000 < 750027 < 800000 < events[-1]["age"], "vacuous renewal")


def verify(receipt, card):
    binding = load(HERE / "inputs.json")
    oracle = load(card / "card/oracle/short.json")
    original = load(card / "protected/evidence/short.json")
    require(binding["model"] == oracle["image"] and binding["installation"] == original["install_sha256"]
            and binding["sources"]["rtl"] == generate.RENEWABLE, "installation or model")
    require(receipt["binding"] == sha(HERE / "inputs.json"), "different input binding")
    digest(receipt["binary"])
    for i, ref in enumerate(oracle["steps"]):
        require(original["rank0_residuals"][72*i+1:72*(i+1):2] == ref["residual_sha256"],
                "original residuals differ from the model reference")
    require(receipt["event_fields"] == FIELDS and set(receipt["runs"]) == set(MODES), "run set")
    for mode in MODES:
        run = receipt["runs"][mode]
        digest(run["stdout"])
        digest(run["stderr"])
        steps = run["steps"]
        require(len(steps) == len(oracle["steps"]) == 2, "expected two dependent tokens")
        for i, (step, ref) in enumerate(zip(steps, oracle["steps"])):
            require(step == dict(input=ref["input"], prediction=ref["token"],
                                 clocks=original["tokens"][i]["clocks"],
                                 head_sha256=ref["head_sha256"]), "reference or timing mismatch")
        require(steps[0]["prediction"] == steps[1]["input"], "feedback")
        require(run["rank_layers_matched"] == 4 * 36 * 2 and
                run["scores_compared"] == 151936 * 2, "incomplete comparison")
        require(run["residuals_sha256"] == residuals(original), "changed residuals")
        check_events(run["events"], mode, steps)
    a, b = (receipt["runs"][name] for name in MODES)
    require(a["steps"] == b["steps"] and a["stdout"] != b["stdout"], "unpaired runs")


def observations(path):
    # Canonical order avoids relying on cross-die Verilator scheduling.
    # Keep the original bytes, not just their hashes, for the direct A/B check.
    blocks = {}
    step = 0
    counts = [0] * 4
    events = []
    with path.open() as f:
        for line in f:
            fields = line.split()
            if not fields:
                continue
            tag = fields[0]
            if tag == "LIVE":
                events.append(line.rstrip())
            elif tag == "TOKEN":
                step += 1
                counts = [0] * 4
            elif tag in ("RES", "SCORES"):
                rank, index = map(int, fields[1:3])
                require(0 <= rank < 4 and step < 2, "unexpected rank or step")
                if tag == "RES":
                    require(0 <= index < 64, "residual index")
                    index += counts[rank] * 64
                    if index % 64 == 63:
                        counts[rank] += 1
                key = (step, tag, rank, index)
                require(key not in blocks, "duplicate data")
                blocks[key] = bytes.fromhex(fields[3])[::-1]
    require(len(blocks) == 2 * 4 * (72 * 64 + 4748), "missing score or residual data")
    return blocks, events


def collect(folder, card):
    binding = paired.pinned(folder, card)
    out = folder / "pair"
    start = load(out / "start.json")
    require(start == load(out / "finish.json") and start["binary"] == sha(folder / paired.EXECUTABLE),
            "incomplete or different build")
    checker = generate.module(card / "card/scripts/check.py")
    original = load(card / "protected/evidence/short.json")
    runs = {}
    first = None
    for mode in MODES:
        log, err = out / (mode + ".log"), out / (mode + ".err")
        require(sha(folder / "issuer" / (mode + ".bin")) == binding["grants"][mode], "grant mismatch")
        require(err.read_text().splitlines()[-1] == "PASS short", "failed simulation")
        result = checker.check(log, "short", profile=True)
        for key in ("head_sha256", "rank0_residuals", "tokens", "profile", "counters", "trace"):
            require(result[key] == original[key], f"{mode} diverged from protected benchmark at {key}")
        blocks, events = observations(log)
        if first is None:
            first = blocks
        else:
            require(first == blocks, "different residual or score bytes across runs")
        steps = [dict(input=t["input"], prediction=t["prediction"], clocks=t["clocks"],
                      head_sha256=h) for t, h in zip(result["tokens"], result["head_sha256"], strict=True)]
        scores = sum(len(v) for k, v in blocks.items() if k[1] == "SCORES") // 2
        runs[mode] = dict(stdout=sha(log), stderr=sha(err), steps=steps, events=events,
                          rank_layers_matched=result["rank_layers_matched"], scores_compared=scores,
                          residuals_sha256=residuals(result))
    receipt = dict(**start, event_fields=FIELDS, runs=runs)
    verify(receipt, card)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--card", type=Path, default=HERE.parents[1])
    parser.add_argument("--collect", type=Path, help="read fresh simulator logs in this build directory")
    args = parser.parse_args()
    card = args.card.resolve()
    if args.collect:
        receipt = collect(args.collect.resolve(), card)
        with (args.collect / "pair/results.json").open("x") as f:
            f.write(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        print("PASS fresh full-card logs, paired residual and score bytes, independent reference")
    else:
        with TemporaryDirectory() as tmp:
            scratch = Path(tmp)
            generate.prepare(card, scratch)
            paired.pinned(scratch, card)
        verify(load(HERE / "results.json"), card)
        print("PASS recorded comparison and staged inputs (no model execution)")


if __name__ == "__main__":
    main()
