"""Validate the eight-step record, or collect it from both full-card executions."""
import argparse
from hashlib import sha256
import json
import math
from pathlib import Path
import re
import struct
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from experiment import CARD, MODES, LIMITS, SUBMIT, POSITIONS, helpers, stage
from reference_eight import reference

FIELDS = "event clock age session sequence deadline position token processing layer valid reply".split()
VOCAB = 151936


def require(ok, message):
    if not ok:
        raise ValueError(message)


def load(path):
    return json.loads(path.read_text())


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def hash_list(hashes):
    return sha256(b"".join(bytes.fromhex(h) for h in hashes)).hexdigest()


def live_events(lines, mode, steps):
    """Follow actual STEP inputs and reply handshakes. Do not infer them from the oracle."""
    events = iter(lines)
    renewed = mode == "renew"
    session = 0x88740001 if renewed else 0x88730001
    serial = 0
    timeline = []

    def take(name, age, position, token, busy=False):
        parts = next(events, "").split()
        require(len(parts) == len(FIELDS)+1 and parts[:2] == ["LIVE", name], f"expected {name}")
        values = [int(v, 16 if field == "session" else 10)
                  for field, v in zip(FIELDS[1:], parts[2:], strict=True)]
        clock, elapsed, sid, seq, deadline, pos, current, processing, layer, valid, reply = values
        require(clock == age+4124 and elapsed == age, f"wrong {name} edge")
        require(sid == session and seq == serial, "wrong session or sequence")
        limit = LIMITS[serial] if renewed else LIMITS[-1]
        require(deadline == limit and age < limit, "wrong or expired deadline")
        require(pos == position and current == token and processing == int(busy), "context changed")
        require(valid == int(name == "reply") and reply == (token if valid else 0), "reply mismatch")
        require(0 <= layer <= 35, "layer out of range")
        if name not in ("submit", "commit"):
            timeline.append((name, age, pos, current, layer, reply))
        return layer

    take("admit", 0, 0, 0)
    token, age = 9707, 1  # one APPEND
    for i, step in enumerate(steps):
        require(step["input"] == token, "lost feedback")
        take("step", age, i, token)
        clocks = step["clocks"]
        require(type(clocks) is int and 0 < clocks < 2000000, "invalid STEP duration")
        if i % 2:
            j = i // 2
            submit, old = SUBMIT[j], LIMITS[j]
            require(age < submit < submit+27 < old < age+clocks, "renewal did not span deadline")
            if renewed:
                layer = take("submit", submit, i, token, True)
                serial += 1
                require(take("commit", submit+27, i, token, True) == layer, "wrong commit layer")
            take("past", old, i, token, True)
        age += clocks
        token = step["prediction"]
        take("reply", age, i+1, token)
        age += 1  # output handshake
    require(next(events, None) is None, "extra events")
    return timeline


def verify(receipt, card):
    expected, residuals = reference(card)
    pins = load(HERE / "inputs.json")
    original = load(card / "protected/evidence/short.json")
    require(pins["model"] == expected["image"] and pins["installation"] == original["install_sha256"],
            "wrong installed data")
    require(receipt["binding"] == digest(HERE / "inputs.json"), "different input binding")
    require(receipt["reference"] == pins["reference"], "different reference")
    require(receipt["reference"] == sha256((json.dumps(expected, indent=2)+"\n").encode()).hexdigest(),
            "inconsistent W8 calculation")
    require(receipt["event_fields"] == FIELDS and set(receipt["runs"]) == set(MODES), "wrong trials")
    require(re.fullmatch("[0-9a-f]{64}", receipt["binary"]), "bad binary digest")
    timelines = []
    for mode in MODES:
        run = receipt["runs"][mode]
        for field in ("stdout", "stderr"):
            require(re.fullmatch("[0-9a-f]{64}", run[field]), "bad native digest")
        steps = run["steps"]
        require(len(steps) == POSITIONS and run["scores_compared"] == POSITIONS*VOCAB and
                run["rank_layers_matched"] == 4*36*POSITIONS, "incomplete comparison")
        for i, (step, ref) in enumerate(zip(steps, expected["steps"], strict=True)):
            require(step["input"] == ref["input"] and step["prediction"] == ref["token"],
                    f"token mismatch at position {i}")
            require(step["head_sha256"] == ref["head_sha256"] and
                    step["residuals_sha256"] == hash_list(residuals[72*i:72*(i+1)]),
                    f"score or residual mismatch at position {i}")
            if i < 2:
                require(step["clocks"] == original["tokens"][i]["clocks"], "changed prefix timing")
        timelines.append(live_events(run["events"], mode, steps))
    a, b = (receipt["runs"][mode] for mode in MODES)
    require(a["stdout"] != b["stdout"] and a["steps"] == b["steps"], "unpaired or unequal trials")
    require(timelines[0] == timelines[1], "different command or transfer timeline")


def winner(blob):
    require(len(blob) == VOCAB*2, "incomplete vocabulary")
    # BF16 is the top half of binary32. Keep the first maximum, as in the reference.
    best, index = -math.inf, None
    for i, (bits,) in enumerate(struct.iter_unpack("<H", blob)):
        value = struct.unpack("<f", struct.pack("<I", bits << 16))[0]
        require(math.isfinite(value), "non-finite score")
        if value > best:
            best, index = value, i
    return index


def observations(log):
    """Recover every byte in rank order, independent of cross-die log interleaving."""
    blocks = {tag: [bytearray() for _ in range(4)] for tag in ("SCORES", "RES")}
    steps, events = [], []
    with log.open() as f:
        for line in f:
            fields = line.split()
            if not fields:
                continue
            tag = fields[0]
            if tag == "LIVE":
                events.append(line.rstrip())
            elif tag in blocks:
                r, index = map(int, fields[1:3])
                require(0 <= r < 4, "invalid rank")
                buf = blocks[tag][r]
                raw = bytes.fromhex(fields[3])[::-1]
                size, count = (16, 4748) if tag == "SCORES" else (128, 64)
                require(len(raw) == size and index == (len(buf)//size) % count, "out of order block")
                buf.extend(raw)
            elif tag == "TOKEN":
                pos, prediction, clocks = map(int, fields[1:])
                require(pos == len(steps), "token order")
                for r in range(4):
                    require(len(blocks["SCORES"][r]) == VOCAB*2//4 and
                            len(blocks["RES"][r]) == 72*8192, "incomplete rank")
                scores = b"".join(blocks["SCORES"])
                require(winner(scores) == prediction, "greedy winner differs from wire token")
                steps.append((prediction, clocks, scores, b"".join(blocks["RES"])))
                for rows in blocks.values():
                    for buf in rows:
                        buf.clear()
    require(not any(buf for rows in blocks.values() for buf in rows), "trailing data")
    return steps, events


def collect(scratch, card, oracle):
    generate, paired = helpers(card)
    pins = paired.pinned(scratch, card)
    expected, residuals = reference(card)
    require(digest(oracle) == pins["reference"] and load(oracle) == expected, "wrong independent replay")
    require(oracle.name == "eight.json", "use eight.json from the reference calculation")
    out = scratch / "pair"
    start = load(out / "start.json")
    require(start == load(out / "finish.json") and start["binding"] == digest(HERE / "inputs.json")
            and start["binary"] == digest(scratch / paired.EXECUTABLE), "unfinished or changed trial")
    # Reuse the full card checker. It appends .json to its scenario argument.
    checker = generate.module(card / "card/scripts/check.py")
    runs = {}
    previous = None
    for mode in MODES:
        log, err = out / (mode + ".log"), out / (mode + ".err")
        require(digest(scratch / "issuer" / (mode + ".bin")) == pins["grants"][mode], "grant mismatch")
        require(err.read_text().splitlines()[-1] == "PASS short", "failed execution")
        native = checker.check(log, str(oracle.resolve().with_suffix("")), profile=True)
        require(native["rank0_residuals"] == residuals, "intermediate residual mismatch")
        outputs, events = observations(log)
        require(len(outputs) == POSITIONS, "expected eight predictions")
        # Cross-check the rank-zero monitor against the separate compute trace.
        for line in events:
            fields = line.split()
            if fields[1] in ("submit", "commit", "past"):
                prior = next(row for row in reversed(native["trace"]) if row[0] <= int(fields[2]))
                require(prior[1:3] == [int(fields[7]), int(fields[10])], "event outside active layer")
        comparison = (outputs, native["trace"], native["profile"], native["counters"])
        if previous is not None:
            require(previous == comparison, "differences in raw data, timing or memory traffic")
        previous = comparison
        steps = []
        for i, (prediction, clocks, scores, _) in enumerate(outputs):
            # Compare the native monitor's input with the actual preceding output in live_events.
            steps.append(dict(input=9707 if i == 0 else outputs[i-1][0],
                              prediction=prediction, clocks=clocks, head_sha256=sha256(scores).hexdigest(),
                              residuals_sha256=hash_list(native["rank0_residuals"][i*72:(i+1)*72])))
        runs[mode] = dict(stdout=digest(log), stderr=digest(err), steps=steps, events=events,
                          rank_layers_matched=native["rank_layers_matched"],
                          scores_compared=sum(len(s)//2 for _, _, s, _ in outputs))
    receipt = dict(**start, reference=digest(oracle), event_fields=FIELDS, runs=runs)
    verify(receipt, card)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--card", type=Path, default=CARD)
    parser.add_argument("--collect", type=Path, nargs=2, metavar=("BUILD", "EIGHT_JSON"))
    args = parser.parse_args()
    card = args.card.resolve()
    if args.collect:
        scratch, oracle = args.collect
        result = collect(scratch.resolve(), card, oracle)
        with (scratch / "pair/results.json").open("x") as f:
            f.write(json.dumps(result, indent=2, sort_keys=True) + "\n")
        print("PASS fresh executions, all eight winners, score and residual bytes, and four renewals")
    else:
        _, paired = helpers(card)
        with TemporaryDirectory() as tmp:
            stage(card, Path(tmp))
            paired.pinned(Path(tmp), card)
        verify(load(HERE / "results.json"), card)
        print("PASS eight-step evidence and staged simulator inputs (no model execution)")


if __name__ == "__main__":
    main()
