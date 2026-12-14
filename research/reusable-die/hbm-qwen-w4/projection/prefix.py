"""Stage the activation reader on the 128-lane specialization."""
from specialize import link
from pathlib import Path
import argparse
import shutil
import subprocess

here = Path(__file__).resolve().parent


def build(pod, dest):
    dest.mkdir()
    shutil.copyfile(here / "activation_prefix.sv", dest / "activation_prefix.sv")
    link(here / "overlap/hbm_die_stream.sv", dest / "linked_top.sv")
    subprocess.run(["verilator", "--cc", "--build", "-j", "1", "-O1", "-fno-inline",
                    "--top-module", "hbm_die_stream", "-GN_LANES=128", "-GREAL_GCM=1", "-GBUF_BEATS=2048",
                    "--Mdir", "obj", "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC", "-Wno-MULTIDRIVEN",
                    "-Wno-UNOPTFLAT", pod / "cell/compiled_lane.sv", "activation_prefix.sv",
                    "linked_top.sv", "-CFLAGS", "-O2 -std=c++17 -DQWEN_LANES=128"], cwd=dest, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pod", type=Path)
    parser.add_argument("dest", type=Path)
    args = parser.parse_args()
    build(args.pod.resolve(), args.dest.resolve())
