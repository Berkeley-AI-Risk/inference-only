"""Reconstruct the 25 staged fit14 inputs and verify each against the qualified manifest."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
FIT14 = HERE.parent / "stories260k-fit14"
PROJECT = HERE / "project"


def rom_images():
    # The first defconst contains the logical tensors. The remaining constants
    # describe fitted ROM instances and are outside the source design.
    book = (FIT14 / "sources/rom-inputs.lisp").read_bytes()
    if hashlib.sha256(book).hexdigest() != "a025099f5f72e9c917c0b00e8275ea78a091ae4fa0481f0de31ebe4e74d887e2":
        raise ValueError("Unexpected fit14 ROM book")
    tensors = book.split(b"(defconst *s14-weight-rows*", 1)[0]
    fields = re.split(rb"^\(:(\w+) \. ", tensors, flags=re.MULTILINE)[1:]
    arrays = {name.decode(): list(map(int, re.findall(rb"-?\d+", values)))
              for name, values in zip(fields[::2], fields[1::2])}
    order = ("emb", "an", "wq", "wk", "wv", "wo", "fn", "w1", "w2", "w3", "final")
    weights = [word for name in order for word in arrays[name]]

    def hex_lines(values, bits):
        mask = (1 << bits) - 1
        digits = (bits + 3) // 4
        return "".join(f"{value & mask:0{digits}x}\n" for value in values).encode("ascii")

    return {
        "weights.hex": hex_lines(weights, 10),
        "weights-lo.hex": hex_lines(weights, 9),
        "weights-hi.hex": hex_lines((word >> 9 for word in weights), 1),
        "cos.hex": hex_lines(arrays["cos"], 16),
        "sin.hex": hex_lines(arrays["sin"], 16),
        "exp.hex": hex_lines(arrays["exp"], 32),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--board-examples", type=Path, required=True,
                        help="checkout of the pinned Sipeed TangMega-138K-example")
    parser.add_argument("--output", type=Path, required=True, help="new staged project directory")
    args = parser.parse_args()
    args.pll_dir = None  # Select the published board-example route in the shared PLL helper.
    scripts = FIT14 / "replay"
    manifest = (PROJECT / "inputs.json").read_bytes()
    if hashlib.sha256(manifest).hexdigest() != "c5a4317ded621a0ae2890e5cd618576f2315d12587a979a78b2c0f083f5e4f00":
        raise ValueError("Incorrect qualified fit14 source manifest")
    qualified = json.loads(manifest)
    hardware = json.loads((scripts / "ancestor-hardware.json").read_bytes())
    pll_source = runpy.run_path(str(scripts / "prepare-ancestor-hardware.py"))["pll_source"]
    files = rom_images()
    for name in hardware["board_examples"]["files"]:
        files[name] = pll_source(name, args, hardware)
    for name in qualified.keys() - files.keys():
        directory = PROJECT if (PROJECT / name).is_file() else scripts / "ancestor-rtl"
        files[name] = (directory / name).read_bytes()
    hashes = {name: hashlib.sha256(data).hexdigest() for name, data in files.items()}
    if hashes != qualified:
        raise ValueError(f"Qualified project mismatch: {sorted(hashes.items() ^ qualified.items())}")
    args.output.mkdir(parents=True, exist_ok=False)
    for name, data in files.items():
        (args.output / name).write_bytes(data)
    (args.output / "inputs.json").write_bytes(manifest)
    print(f"Reconstructed and verified all {len(files)} qualified fit14 project files.")


if __name__ == "__main__":
    main()
