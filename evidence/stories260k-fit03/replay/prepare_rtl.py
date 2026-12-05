"""Stage the published fit03 board project or the matching simulation inputs."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[1]
RTL = ROOT / "rtl"
FIT14 = ROOT.parent / "stories260k-fit14/replay"
PLL_FILES = {"gowin_pll.v", "gowin_pll_mod.v", "pll_init.v"}
WEIGHT_FILES = {"weights-hi.hex", "weights-lo.hex", "weights.hex"}


def stage(args):
    board = args.pll_dir is not None or args.board_examples is not None
    overlay = RTL / "simulation"
    manifest = RTL / "inputs.json" if board else overlay / "inputs.json"
    inputs = json.loads(manifest.read_text())
    if board:
        prepare_pll = runpy.run_path(str(FIT14 / "prepare-ancestor-hardware.py"))["pll_source"]
        pll_manifest = json.loads((FIT14 / "ancestor-hardware.json").read_text())
    files = {}
    for name, expected in inputs.items():
        if Path(name).name != name:
            raise ValueError(f"Unexpected manifest path: {name}")
        source = RTL / name
        if not board and (overlay / name).is_file():
            source = overlay / name
        if board and name in PLL_FILES:
            data = prepare_pll(name, args, pll_manifest)
        elif name in WEIGHT_FILES:
            data = gzip.decompress(source.with_suffix(".hex.gz").read_bytes())
        else:
            data = source.read_bytes()
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError(f"Fit03 source digest mismatch: {name}")
        files[name] = data
    args.output.mkdir(parents=True, exist_ok=False)
    for name, data in files.items():
        (args.output / name).write_bytes(data)
    print(f"Staged {len(files)} verified fit03 {'board' if board else 'simulation'} inputs.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    sources = parser.add_mutually_exclusive_group()
    sources.add_argument("--board-examples", type=Path, help="prepare a board project from the pinned Sipeed examples")
    sources.add_argument("--pll-dir", type=Path, help="prepare a board project using the exact vendor PLL files")
    stage(parser.parse_args())
