"""Test the numerical prefix checker, optionally using the eight-step native controls."""
import argparse
from hashlib import file_digest
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prefix import check_rows, controls, expected_prefix, require, residual_digest, winner, VECTOR, VOCAB


def rejects(reason, fn, *args):
    try:
        fn(*args)
    except ValueError as exc:
        require(reason in str(exc), f"expected {reason}, got {exc}")
        return
    raise ValueError(f"invalid prefix accepted ({reason})")


def test():
    runs = controls()
    require(runs["continuous"]["steps"] == runs["renew"]["steps"], "controls disagree")
    for mode, count in (("expire", 33), ("verdict", 25), ("stall", 0)):
        want = expected_prefix(mode)
        require(want["predictions"] == [11, 358, 2776, 4460, 311] and
                want["scores_compared"] == 759680 and want["complete_rank_layers"] == 720 and
                want["partial_vectors_per_rank"] == count, "wrong expected prefix")
    rejects("unknown cutoff", expected_prefix, "other")
    data = "00"*128
    for line, error in (
        ("TRACE 1 1 0 0 8\n", "wrong compute position"),
        ("TRIP\n", "unexpected native output"),
        ("TOKEN 5 1477 516030\n", "unexpected TOKEN position"),
        ("traffic 0 0 0 0 0 0 0\n", "unexpected counter"),
        ("SCORES 0 0 " + "00"*16 + "\n", "unexpected scores"),
        (f"RES -1 0 {data}\n", "invalid rank"),
        (f"RES 4 0 {data}\n", "invalid rank"),
        (f"RES 0 1 {data}\n", "block order"),
        (f"RES 3 0 {data}", "truncated row"),
        ("RES 0 0 00\n", "bad block width"),
        (f"RES 0 0 {data} extra\n", "malformed data block"),
    ):
        rejects(error, check_rows, [line], "expire")
    rejects("incomplete prediction", check_rows, [], "stall")
    rows = [bytes([i])*VECTOR for i in range(4)]
    rejects("disagree", residual_digest, rows, 1)
    rejects("incomplete", residual_digest, rows[:1]*4, 2)
    scores = bytearray(VOCAB*2)
    struct.pack_into("<HHH", scores, 2, 0xbf80, 0x3f80, 0x3f80)
    require(winner(scores) == 2, "BF16 signed comparison or first maximum")
    struct.pack_into("<H", scores, 0, 0x7fc0)
    rejects("nonfinite score", winner, scores)
    print("PASS control identity, arithmetic checks and malformed prefix rejection")


def from_controls(pair):
    # Support fresh executions checked by eight/check_eight.py --collect.
    # Interleaving of parallel displays can change the native file hashes.
    actual = json.loads((pair / "results.json").read_text())["runs"]
    cuts = {("reply", 2579753): "stall", ("past", 2800000): "expire"}
    for name, run in controls().items():
        log = pair / (name + ".log")
        for field in ("events", "steps", "rank_layers_matched", "scores_compared"):
            require(actual[name][field] == run[field], f"{name} {field} differs from control")
        with log.open("rb") as f:
            digest = file_digest(f, "sha256").hexdigest()
            require(digest == actual[name]["stdout"], "log differs from collected record")
        seen, rows = [], []
        with log.open(encoding="ascii") as lines:
            for line in lines:
                mode = None
                if line.startswith("LIVE "):
                    fields = line.split()
                    mode = cuts.get((fields[1], int(fields[3])))
                elif line == "AGREED 2754682 5\n":
                    # First compute display after the would-be verdict at clock 2754150.
                    mode = "verdict"
                if mode:
                    check_rows(rows, mode)
                    seen.append(mode)
                    if mode == "expire":
                        break
                rows.append(line)
        require(seen == ["stall", "verdict", "expire"], "missing cutoff markers")
        source = "original" if digest == run["stdout"] else "replayed"
        print(f"PASS {source} {name} native control, all three prefixes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", type=Path, help="pair directory from eight/check_eight.py --collect")
    args = parser.parse_args()
    test()
    if args.controls:
        from_controls(args.controls)
