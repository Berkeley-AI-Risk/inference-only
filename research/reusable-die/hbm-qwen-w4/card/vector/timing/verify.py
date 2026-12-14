"""Check compact path records against current RTL and optional raw artifacts."""
from pathlib import Path
import argparse
import json
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from collect import require, sha, summary
from map import here, inputs


def verify(args, name, variant):
    source = name.removesuffix("_fast")
    folder = here/"results"/name
    receipt = json.loads((folder/"receipt.json").read_text())
    hashes = {f.name:sha(f) for f in inputs(args.public,source,variant)}
    require(hashes==json.loads((folder/"sources.json").read_text()),f"{name} source")
    require(receipt["target_ps"]==1000 and receipt["last_drc"]==0 and
            receipt["readback_setup_and_hold_identical"], f"{name} route")
    for filename,digest in receipt["published_sha256"].items():
        require(sha(folder/filename)==digest, f"{name} published {filename}")
    for filename,expected in receipt["paths"].items():
        actual = summary(folder/filename,{})
        require(expected["slack_ps"]==actual["slack_ps"], f"{name} {filename} slack")
        for field in ("startpoint","endpoint"):
            require(expected[field]["cell"]==actual[field]["cell"],
                    f"{name} {filename} {field}")
    if args.artifacts:
        raw = args.artifacts/name
        require(not re.search(r"^\s*(?:FAx1|HAxp5)_ASAP7_75t_R ", (raw/"mapped.v").read_text(), re.M),
                f"{name} adder library warning needs review")
        for filename,digest in receipt["raw_sha256"].items():
            require(sha(raw/filename)==digest, f"{name} original {filename}")
        for key in ("all","hold","feedback"):
            require(sha(raw/f"readback-{key}.rpt")==sha(raw/f"extracted-{key}.rpt"),
                    f"{name} {key} readback")
    setup = receipt["paths"]["extracted-all.rpt"]["slack_ps"]
    hold = receipt["paths"]["extracted-hold.rpt"]["slack_ps"]
    row = next(line for line in (here/"README.md").read_text().splitlines()
               if f"results/{name}/receipt.json" in line)
    period = receipt["target_ps"]-setup
    for value in (f"{setup:+,.2f}", f"{hold:+,.2f}", f"{period:,.2f}",
                  f"{1e6/period:,.2f}", f"{receipt['routed_area_um2']:,.0f}"):
        require(value in row.replace("−","-"), f"{name} table missing {value}")
    print(f"PASS {name} setup_ps={setup:+.2f} hold_ps={hold:+.2f} archives={bool(args.artifacts)}")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("public", type=Path)
    parser.add_argument("--artifacts", type=Path)
    args=parser.parse_args()
    with TemporaryDirectory() as work:
        alternate=Path(work)/"alt"
        subprocess.run([sys.executable,"-B",here.parent/"experimental/stage.py",alternate,
                        args.public],check=True)
        retimed=Path(work)/"mean"
        subprocess.run([sys.executable,"-B",here.parent/"experimental/retime.py",retimed],check=True)
        for name in ("ordered","ordered_fast","mean","mean_fast","scale","quant","quant_fast"):
            variant=retimed if name=="mean_fast" else alternate if name.endswith("_fast") else None
            verify(args,name,variant)


if __name__=="__main__":
    main()
