"""Replay the seeded fit03 benchmark capture and optionally recompute its tokens."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SEED = "0x99aabbccddeeff001122334455667788"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check_reference(reference, checkpoint):
    sys.path.insert(0, str(HERE / "replay"))
    from oracle import fresh_logits, initial, sample
    from reference import EXP_HASH, EXP_PATH, load_rom

    if reference["exp_table_sha256"] != EXP_HASH:
        raise ValueError("Wrong exponent table")
    rom = load_rom(checkpoint, EXP_PATH)
    state = initial(int(SEED, 16))
    tape = [1]
    for index, expected in enumerate(reference["generated_tokens"]):
        scores = fresh_logits(rom, tape)
        token, state = sample(scores, rom["exp"][0, 0], state)
        digest = sha(scores.astype("<i8").tobytes())
        if token != expected or digest != reference["logits_sha256"][index]:
            raise ValueError(f"Reference mismatch at output {index + 1}")
        tape.append(token)
    if [f"{word:016x}" for word in state] != reference["final_generator_words"]:
        raise ValueError("Wrong final generator state")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--checkpoint", type=Path, help="Recompute the full fixed-point reference with NumPy")
    args = cli.parse_args()
    common = runpy.run_path(str(ROOT / "tools/fpga_speed_benchmark.py"))
    need = common["need"]
    board = HERE / "board"
    capture = json.loads((board / "COMMON-SPEED.json").read_bytes())
    golden_bytes = (board / "common-speed-reference.json").read_bytes()
    reference = json.loads(golden_bytes)
    qualified = json.loads((board / "qualified.json").read_bytes())
    identity = capture["identity"]
    need(identity["model"] == "stories260K" and reference["seed"] == SEED
         and identity["reference_sha256"] == sha(golden_bytes),
         "Wrong stories260K reference or sampling seed")
    need(qualified["timing_closed"]
         and identity["fpga_image_sha256"] == qualified["bitstream_sha256"]
         and ["core26p923", "Generated", "37.143", str(identity["core_clock_mhz"])] in qualified["clocks"],
         "Wrong qualified fit03 image or clock")
    codec = ROOT / "demos/simplestories-v2-5m/host-app/sampling_protocol.py"
    # Authenticate the released client and compare its original import path to
    # the capture. The separately pinned codec has moved with the reference.
    current = codec.read_bytes()
    need(sha(current) == '8a68f65ed5ca4f5dec20425f7c024a99db69fafb87b14f62b0135d59527fcfc1', "Wrong UART client source")
    inputs = json.loads((ROOT / 'evidence/simplestories-tang-protected-seeded-board/IMAGE-SOURCE.json').read_bytes())
    original, = [p for p in inputs['public_inputs'] if p.endswith('/settings_codec.py')]
    path = 'reference/seeded-sampling/settings_codec.py'
    need(sha((codec.parent.parent / path).read_bytes()) == inputs['public_inputs'][original]['sha256'],
         "Sampling codec changed")
    need(sha(current.replace(path.encode(), original.split('/', 2)[2].encode())) ==
         identity["codec_client_sha256"], "Wrong recorded UART client source")
    for rows in capture["trials"].values():
        need(all(type(row["received_ns"]) is int and row["tx_ns"] < row["received_ns"] <= row["reply_ns"]
                 for row in rows), "Invalid frame-reception or validated-return timestamps")
    row = {
        "source": "capture",
        "reference_source": "reference",
        "identity": identity,
        "prompt_tokens": [1],
        "cases": ["trial_1", "trial_2"],
    }
    trials = common["seeded_uart_trials"](ROOT, row, {"capture": capture, "reference": reference})
    rate = common["pool"](trials)["cached_tokens_per_second"]
    readme = (ROOT / "README.md").read_text()
    table_row, = [line for line in readme.splitlines() if "| HWIC, seeded sampling (temperature 1) |" in line]
    need(f"| {identity['core_clock_mhz']:g} | {rate:.2f} | {rate / identity['core_clock_mhz']:.3g} |" in table_row,
         "README throughput differs from the paired capture")
    if args.checkpoint:
        check_reference(reference, args.checkpoint)
    print(f"256 token IDs matched. Cached host rate: {rate:.6f} tokens/s.")


if __name__ == "__main__":
    main()
