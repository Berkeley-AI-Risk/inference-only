"""Compare the captured Tang Mega UART replies with the numerical test workload."""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def check(workload):
    before, after = workload.read_text().split("\nreset\n")
    ending = ["send a502000067", "expect 5a820000bd"]
    planned = []
    for phase, lines in (("configured startup", after.splitlines()),
                         ("seeded sessions", before.splitlines())):
        for line in lines + ending:
            op, data, *_ = line.split()
            planned.append((phase, op, data))
    observed = []
    replies = []
    for event in json.loads((ROOT / "board/wire.json").read_text()):
        phase, op = event["phase"], event["operation"]
        if op == "expect":
            data = event["rx"]
            if data != event["expected"]:
                raise ValueError(f"Unexpected reply in {phase}: {data}")
            replies.append(bytes.fromhex(data))
        elif op == "send":
            data = event["tx"]
        elif op == "idle":
            data = str(round(event["requested_seconds"] * 26_923_000))
        else:
            raise ValueError(f"Unknown board transcript event: {op}")
        observed.append((phase, op, data))
    if observed != planned:
        raise ValueError("Board transcript does not match the replayed workload")
    tokens = [int.from_bytes(frame[2:4], "little") for frame in replies if frame[1] == 0x81]
    if len(replies) != 53 or len(tokens) != 18:
        raise ValueError("Unexpected number of board replies")
    print(f"Matched {len(replies)} captured replies, including {len(tokens)} sampled tokens.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workload", type=Path, help="uart.txt produced by check.py")
    check(parser.parse_args().workload)
