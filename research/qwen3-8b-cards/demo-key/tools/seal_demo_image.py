#!/usr/bin/env python3
"""Seal the public Qwen3-8B card image under the PUBLIC DEMONSTRATION key.

This runs the card's sealing tool
(integrated/die/confidential/seal_sim_image.py, pinned by TOOL_SHA256 below; the export
renames its key file to card-key.bin) with one substitution: where that tool draws a random
key, it receives the public demonstration key from make_demo_key.py. Pages,
nonces, associated data, tag table and receipt are produced by the same code.
Nonces are page numbers, so the output is the same on every run.

usage: seal_demo_image.py ROOT ROM OUT
  ROOT  folder holding inputs/card-layout/{model.bin,layout.json}
        and the padded root table inputs/card-layout/metadata-padded.bin
  ROM   root-block-digests.hex (sha256 cd60b9ed...3197635f)
  OUT   new folder; receives weights.bin, roots-tags.bin, sealed.json, demo-key.bin
        and the link card-key.bin -> demo-key.bin (run_group.py opens SEALED/card-key.bin)
"""
import argparse
import hashlib
import importlib.util
import os
from pathlib import Path

from cryptography.hazmat.primitives.ciphers.aead import AESGCM

HERE = Path(__file__).resolve().parent
TOOL = HERE / "integrated/die/confidential/seal_sim_image.py"
TOOL_SHA256 = "cb3b987ea6ffe4368c6f61b99ee961e298dbc8c1f0b08912891c58b7407ba190"


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class DemoKeyAESGCM:
    """Stands in for AESGCM inside the lab tool: same cipher, fixed public key."""
    key = None

    @staticmethod
    def generate_key(bit_length):
        if bit_length != 256:
            raise ValueError("AES-256 only")
        return DemoKeyAESGCM.key

    def __new__(cls, key):
        return AESGCM(key)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("root", "rom", "out"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    if hashlib.sha256(TOOL.read_bytes()).hexdigest() != TOOL_SHA256:
        raise SystemExit("seal_sim_image.py differs from the lab tool")
    demo = load("make_demo_key", HERE / "make_demo_key.py")
    DemoKeyAESGCM.key = demo.KEY
    seal = load("seal_sim_image", TOOL)
    seal.AESGCM = DemoKeyAESGCM
    os.umask(0o022)
    seal.seal(args.root, args.rom, args.out)
    written = args.out / "card-key.bin"
    if written.read_bytes() != demo.KEY:
        raise SystemExit("tool did not use the demonstration key")
    written.rename(args.out / "demo-key.bin")
    (args.out / "card-key.bin").symlink_to("demo-key.bin")
    print((args.out / "sealed.json").read_text(), end="")


if __name__ == "__main__":
    main()
