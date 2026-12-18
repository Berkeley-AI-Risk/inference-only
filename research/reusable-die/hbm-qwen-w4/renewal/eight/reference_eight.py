"""Regenerate the eight dependent W8 predictions using the released independent decoder."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

CARD = Path(__file__).resolve().parents[1]
ORACLE = "3f769b6a6263d37c1a7b874279c780682df2d59f5009488ad7999cbf4779e475"
DECODER = "0f4fe2dc7a7ef51e165c98a9a3c4a2180c58e7b506d5b3a7332041aafba53774"


def reference(card):
    """Derive all expected values from the separate, pre-existing full-decoder trace."""
    receipt = card.parents[1] / "qwen3-8b-cards/rtl/card/memory-fabric/validation/full-decoder/receipts"
    compressed = (receipt / "oracle.json.gz").read_bytes()
    if hashlib.sha256(compressed).hexdigest() != ORACLE:
        raise ValueError("unexpected decoder receipt")
    data = json.loads(gzip.decompress(compressed))
    if data["prompt"] != [9707] or len(data["steps"]) != 8:
        raise ValueError("wrong reference workload")
    short = json.loads((card / "card/oracle/short.json").read_text())
    steps, residuals = [], []
    token = data["prompt"][0]
    for pos, step in enumerate(data["steps"]):
        b = step["boundaries"]
        if len(b) != 651:
            raise ValueError("missing reference boundaries")
        pairs = [b[f"model.layers.{i}" + suffix] for i in range(36)
                 for suffix in (".attention_residual", "")]
        residuals.extend(pairs)
        steps.append(dict(position=pos, input=token, token=step["token"],
                          residual_sha256=pairs[1::2], head_sha256=b["lm_head"]))
        token = step["token"]
    if short["steps"] != steps[:2]:
        raise ValueError("original two-position reference changed")
    return dict(image=short["image"], layout=short["layout"], steps=steps,
                pinned_oracle_sha256=ORACLE, matched_boundaries=5208), residuals


def calculate(card, model, keys, out):
    # Leave the decoder, image checks, K/V cache and per-boundary checks intact.
    # Replace only the choice of workloads in a temporary copy.
    source = card / "card/oracle"
    raw = (source / "prepare.py").read_bytes()
    if hashlib.sha256(raw).hexdigest() != DECODER:
        raise ValueError("unexpected W8 reference source")
    prefix = raw.decode().split("    first = step(9707, 0)\n")[0]
    program = prefix + """
    steps = []
    token = 9707
    for position in range(8):
        steps.append(step(token, position))
        token = steps[-1]["token"]
    report("eight", steps, pinned_oracle_sha256=SHORT_GZ, matched_boundaries=5208)


if __name__ == "__main__":
    main()
"""
    with TemporaryDirectory() as folder:
        path = Path(folder) / "reference_run.py"
        path.write_text(program)
        shutil.copyfile(source / "history.py", path.parent / "history.py")
        env = dict(os.environ, OPENBLAS_NUM_THREADS="1", VECLIB_MAXIMUM_THREADS="1", OMP_NUM_THREADS="1")
        subprocess.run([sys.executable, "-B", path, card.parents[2], model, keys, out],
                       check=True, env=env)
    decoded = out / "eight.json"
    if json.loads(decoded.read_text()) != reference(card)[0]:
        raise ValueError("fresh reference differs from the independent trace")
    print("PASS eight steps and 5,208 boundaries", hashlib.sha256(decoded.read_bytes()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("keys", type=Path, help="original card image demonstration keys.hex")
    parser.add_argument("out", type=Path, help="new output directory")
    parser.add_argument("--card", type=Path, default=CARD)
    args = parser.parse_args()
    calculate(args.card.resolve(), args.model, args.keys, args.out)
