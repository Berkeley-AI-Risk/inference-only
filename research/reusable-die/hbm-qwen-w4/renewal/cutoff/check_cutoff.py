"""Check the published cutoff records or collect them from all three native runs."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from experiment_cutoff import MODES, setup, stage
from prefix import controls, expected_prefix, require, validate_prefix


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def load(path):
    def unique(items):
        obj = dict(items)
        require(len(obj) == len(items), "duplicate field")
        return obj
    return json.loads(path.read_text(), object_pairs_hook=unique)


def equal(left, right, reason):
    # Reject type changes too, including true for 1 and 0.0 for 0.
    require(json.dumps(left, sort_keys=True) == json.dumps(right, sort_keys=True), reason)


def expected_events(mode):
    """The control fixes all active edges through the first schedule difference."""
    run = controls()["renew"]
    cut, action, layer = {
        "expire": (2800000-1, "expire", 16),
        "verdict": (2750000+26, "revoke", 12),
        "stall": (2579753+32, "cancel", 35),
    }[mode]
    boundary = {"expire": 2750000, "verdict": 2750027, "stall": 2579753}[mode]
    events = [s for s in run["events"] if int(s.split()[3]) < boundary]
    t = 4124 + cut
    if mode == "stall":
        events.append(f"STOP stalled {t} 311")
    events.append(f"LIVE {action} {t} {cut} 88740001 2 2800000 5 311 {int(mode!='stall')} {layer} 0 0")
    # The old lease covers its last transfer edge. In the expiry case the
    # service sees loss of permission on the next edge. Revoke masks it now.
    retained = "5 311 1 16" if mode == "expire" else "0 0 0 0"
    events.append(f"LIVE purged {t+1} 0 88740002 0 0 {retained} 0 0")
    events.append(f"LIVE swept {t+4096} 0 88740002 0 0 0 0 0 0 0 0")
    ready = t+4097
    events.append(f"STOP ready {ready}")
    events.append(f"LIVE present {ready} 0 88740002 0 0 0 0 0 0 0 0")
    if mode == "expire":
        # The stale session header fails on receipt. The admission controller
        # observes the registered record failure on the next edge.
        rejected = ready+2
        events.append(f"STOP rejected {rejected}")
        ready = rejected+4096
        events.append(f"STOP ready {ready}")
        events.append(f"LIVE present {ready} 0 88740003 0 0 0 0 0 0 0 0")
    fresh = "88740003" if mode=="expire" else "88740002"
    events.append(f"LIVE empty {ready+27} 0 {fresh} 0 800000 0 0 0 0 0 0")
    events.append(f"STOP blocked {ready+27+65} {mode}")
    return events


def replies(events):
    return [int(row.split()[-1]) for row in events if row.startswith("LIVE reply ")]


def verify(record):
    require(set(record)=={"binary", "binding", "control", "runs"}, "record keys")
    require(record["binding"] == sha(HERE / "inputs.json"), "binding")
    require(record["control"] == sha(HERE.parent / "eight/results.json"), "control")
    require(set(record["runs"]) == set(MODES), "missing or extra case")
    hashes = [record["binary"]]
    for mode in MODES:
        run = record["runs"][mode]
        events = expected_events(mode)
        count = 4 if mode == "stall" else 5
        expected = dict(events=events, prefix=expected_prefix(mode),
                        transfers=expected_prefix(mode)["predictions"][:count],
                        log=run["log"], stderr=run["stderr"])
        hashes.extend((run["log"], run["stderr"]))
        equal(run, expected, f"{mode} record")
        equal(replies(run["events"]), run["transfers"], "transferred predictions")
    require(all(isinstance(h,str) and re.fullmatch("[0-9a-f]{64}",h) for h in hashes)
            and len(hashes) == len(set(hashes)), "malformed or duplicate hash")


def sources(card):
    _, _, paired = setup(card)
    with TemporaryDirectory() as directory:
        b = Path(directory)
        stage(card, b)
        equal(paired.sources(b, card), load(HERE / "inputs.json")["sources"], "source binding")


def collect(b):
    record = dict(binding=sha(HERE / "inputs.json"), control=sha(HERE.parent / "eight/results.json"),
                  runs={})
    for mode in MODES:
        folder = b / mode
        start = load(folder / "start.json")
        record.setdefault("binary", start["binary"])
        equal(start, dict(binding=record["binding"], binary=record["binary"]), "different input or build")
        equal(load(folder / "finish.json"), start, "incomplete run or input drift")
        log, err = folder / "native.log", folder / "native.err"
        with log.open(encoding="ascii") as f:
            rows = [line.rstrip("\n") for line in f if line.split(maxsplit=1)[0] in ("LIVE", "STOP")]
        equal(rows, expected_events(mode), f"wrong {mode} events")
        require(err.read_text().splitlines()[-1] == "PASS " + mode, "missing native PASS")
        record["runs"][mode] = dict(prefix=validate_prefix(log, mode), events=rows, transfers=replies(rows),
                                     log=sha(log), stderr=sha(err))
    verify(record)
    return record


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--card", type=Path, default=HERE.parents[1])
    p.add_argument("--collect", type=Path, help="build directory with completed trials")
    p.add_argument("--output", type=Path, help="new record path, only with --collect")
    args = p.parse_args()
    sources(args.card.resolve())
    if args.collect:
        record = collect(args.collect.resolve())
        if args.output:
            with args.output.open("x") as f:
                json.dump(record, f, indent=2, sort_keys=True)
                f.write("\n")
        else:
            equal(record, load(HERE / "results.json"), "different native receipt")
    else:
        if args.output:
            p.error("--output needs --collect")
        verify(load(HERE / "results.json"))
    print("PASS two accepted renewals in each case, 5/5/4 transfers, old context blocked")


if __name__ == "__main__":
    main()
