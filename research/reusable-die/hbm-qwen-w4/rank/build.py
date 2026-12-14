"""Build a Qwen3-8B rank against the public card's pinned HardFloat and ROM files."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess

here = Path(__file__).resolve().parent
card = here.parents[2] / "qwen3-8b-cards"


def build(out, variant):
    src = out / "source"
    src.mkdir(parents=True)
    for line in (here / "attention.sha256").read_text().splitlines():
        digest, rel = line.split()
        path = (card / "rtl/card-base/rtl" / Path(rel).name if rel.startswith("source/")
                else card / "inputs/c65-reference" / rel)
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Wrong card input {path}")
        (out / rel).parent.mkdir(exist_ok=True)
        shutil.copyfile(path, out / rel)
    shutil.copyfile(here / "qwen_qk_dot128.sv", src / "qwen_qk_dot128.sv")
    paired = variant == "paired"
    rtl = here / ("paired" if paired else "single")
    shutil.copyfile(rtl / "qwen_attention_pair.sv", src / "qwen_attention_pair.sv")
    if variant != "single":
        shutil.copyfile(here / variant / "qwen_softmax.sv", src / "qwen_softmax.sv")
    extra = (["qwen_av128_pair.sv", "parallel_addRecFN.v", "store.sv",
              "overlap_score_store.sv", "ram_model.sv"] if paired else ["qwen_av128.sv"])
    rom = out / "runtime-on16/softmax-exp2.hex"
    cmd = ["verilator", "--cc", "--build", "-j", os.environ.get("BUILD_JOBS", "2"),
           "-O2", "-Wno-fatal", "--top-module", "rank_attention", "--Mdir", out / "obj",
           f'-GEXP_ROM_FILE="{rom}"', f"-I{src}", "-GVALUE_LANES=128"]
    if paired:
        cmd.append("--assert")
    subprocess.run(cmd + [rtl / "rank_attention.sv"] + [rtl / name for name in extra]
                   + sorted(src.glob("*.sv")) + sorted(src.glob("*.v"))
                   + ["-CFLAGS", "-std=c++17 -fPIC"], check=True)
    (out / "attention-variant").write_text(("128-two-positions" if paired else "128") + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("variant", choices=("single", "dual", "paired"))
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    build(args.out.resolve(), args.variant)
