"""Replay both stories260K board trials with the shared FPGA benchmark checker."""

import hashlib
import json
from pathlib import Path
import runpy


def packet(tag, operation, operand):
    data = bytes((tag, operation)) + operand.to_bytes(2, "little")
    crc = 0
    for byte in data:
        crc ^= byte
        for _ in range(8):
            crc = ((crc << 1) & 255) ^ (7 if crc & 128 else 0)
    return (data + bytes([crc])).hex()


def need(condition, message):
    if not condition:
        raise ValueError(message)


def replay_case(case, directory):
    name = case["name"]
    raw = (directory / f"board-common-speed-{name}-wire.json").read_bytes()
    need(hashlib.sha256(raw).hexdigest() == case["raw_capture_sha256"], f"{name} raw digest")
    rows = json.loads(raw)
    expected = case["expected_tokens"]
    need(len(expected) == 128 and case["prompt_tokens"] == [1], f"{name} workload")
    order = ["CLEAR", "APPEND"] + [f"STEP {i}" for i in range(1, 129)] + ["final CLEAR"]
    need([row["command"] for row in rows] == order, f"{name} command sequence")
    actions = [(2, 0, 0x82, 0), (0, 1, 0x80, 0)]
    actions.extend((1, 0, 0x81, token) for token in expected)
    actions.append((2, 0, 0x82, 0))
    previous = 0
    for row, (operation, operand, status, value) in zip(rows, actions):
        need(row["tx"] == packet(0xA5, operation, operand), f"{name} request")
        need(row["rx"] == packet(0x5A, status, value), f"{name} reply")
        need(previous <= row["start_ns"] < row["finish_ns"], f"{name} UART deadline order")
        previous = row.get("validated_reply_ns", row["finish_ns"])
        need(previous >= row["finish_ns"], f"{name} validated reply precedes receipt")
    steps = rows[2:-1]
    times = [row["validated_reply_ns"] for row in steps]
    delays = [(row["finish_ns"] - row["start_ns"]) / 1e9 for row in steps]
    need(case["reply_elapsed_seconds"] == [(t - times[0]) / 1e9 for t in times],
         f"{name} validated timestamps")
    need(case["first_step_seconds"] == delays[0] and case["cached_command_seconds"] == delays[1:],
         f"{name} command timing")


def main():
    directory = Path(__file__).resolve().parent
    checker = runpy.run_path(str(directory.parents[1] / "tools/fpga_speed_benchmark.py"))
    capture = json.loads((directory / "board-common-speed.json").read_bytes())
    fit = json.loads((directory / "verification.json").read_bytes())
    need(capture["schema"] == "fpga-common-speed-capture-v1"
         and capture["protocol"] == "greedy-one-token-128-host-v1", "Capture format")
    identity = capture["identity"]
    need(identity["bitstream_sha256"] == fit["board_trial"]["image_sha256"]
         and identity["checkpoint_sha256"] == fit["authenticated_inputs_sha256"]["trained_checkpoint"]
         and identity["core_mhz"] == 26.923, "Fitted image, checkpoint, or clock changed")
    cases = capture["cases"]
    need([case["name"] for case in cases] == ["trial-1", "trial-2"], "Two separate trials required")
    need(cases[0]["expected_tokens"] == cases[1]["expected_tokens"], "Greedy references differ")
    trials = []
    for case in cases:
        replay_case(case, directory)
        trials.append(checker["trial"](
            case["prompt_tokens"], case["generated_tokens"], case["expected_tokens"],
            case["reply_elapsed_seconds"], case["cached_command_seconds"], case["first_step_seconds"],
            identity, decoding=case["decoding"], temperature=case["temperature"],
            clear_before=case["clear_before"], stop_at_eos=case["stop_at_eos"],
            boundary=capture["timestamp_boundary"], feedback_dependent=case["feedback_dependent"],
            capture_sha256=case["raw_capture_sha256"],
        ))
    result = checker["pool"](trials)
    print(f"256 token IDs matched. Cached host rate: {result['cached_tokens_per_second']:.6f} tokens/s.")


if __name__ == "__main__":
    main()
