"""Source enumeration for q533_vector. Use the public Qwen release die arithmetic."""
import argparse
from pathlib import Path
import hashlib

HERE = Path(__file__).resolve().parent


def source_dir(public):
    return Path(public).resolve() / "research/qwen3-8b-cards/rtl/die-source/source"


def sources(public):
    src = source_dir(public)
    files = []
    for line in (HERE / "release.sha256").read_text().splitlines():
        pin, name = line.split()
        p = src / name
        if hashlib.sha256(p.read_bytes()).hexdigest() != pin:
            raise ValueError("release source mismatch " + str(p))
        if p.suffix in (".v", ".sv"):
            files.append(p)
    return files + [HERE / name for name in ("q533_fp.sv", "q533_norm.sv", "q533_vector.sv")]


def args(public):
    src = source_dir(public)
    return [f"-I{src}", f'-GSILU_FILE="{src}/silu-bf16.hex"', *map(str, sources(public))]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("public", type=Path)
    print(*args(parser.parse_args().public), sep="\n")
