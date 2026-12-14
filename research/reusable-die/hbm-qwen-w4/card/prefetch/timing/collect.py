"""Collect or check the compact receipt and optional original route outputs."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil

import stage

REPORTS = ("all", "feedback", "hold", "transfer", "row", "bank", "peers")
KEPT = ("transfer-check.txt", "readback.log", "readback-annotation.rpt", "pins.tcl", "bits.tsv")
FILES = ("mapped.json", "mapped.v", "routed.odb", "extracted.spef", "layout.log", "synth.log")


def paths(where):
    labels = {}
    for line in (where/"bits.tsv").read_text().splitlines():
        reg, name, bit = line.split()
        labels.setdefault(reg, []).append(f"{name}[{bit}]")
    data = {}
    for name in REPORTS:
        text = (where/f"extracted-{name}.rpt").read_text()
        slack = float(re.search(r"([-0-9.]+)\s+slack \((?:MET|VIOLATED)\)",text)[1])
        start = re.search(r"Startpoint: (\S+)", text)[1]
        end = re.search(r"Endpoint: (\S+)", text)[1]
        data[name] = dict(startpoint=start, start=labels[start], endpoint=end,
                          end=labels[end], slack_ps=slack)
    return data


def bind(where):
    if (where/"transfer-check.txt").read_text().strip() != "PASS transfer 69672 vectors, including 4136 directed inputs":
        raise ValueError("missing mapped checks")
    if "AV_LANE_READBACK_COMPLETE" not in (where/"readback.log").read_text():
        raise ValueError("unverified readback")
    if "Found 0 partially unannotated drivers" not in (where/"readback-annotation.rpt").read_text():
        raise ValueError("incomplete extraction")
    return {name:stage.sha(where/name) for name in KEPT+tuple(f"extracted-{r}.rpt" for r in REPORTS)}


def check(receipt, results, route=None):
    src = receipt["sources"]
    for name, digest in receipt["scripts"].items():
        if stage.sha(stage.HERE/name) != digest:
            raise ValueError(f"script hash mismatch {name}")
    for source in (stage.SOURCE, stage.HERE/"read_boundary.in", stage.HERE/"paths.tcl",
                   *(stage.FLOW/name for name in ("layout.tcl","sta.tcl","readback.tcl",
                                                  "lib.sha256","tech.sha256"))):
        if stage.sha(source) != src[source.name]:
            raise ValueError(f"source hash mismatch {source}")
    if hashlib.sha256(stage.extract().encode()).hexdigest() != src["slice.sv"]:
        raise ValueError("generated slice hash mismatch")
    if receipt["paths"] != paths(results) or receipt["retained"] != bind(results):
        raise ValueError("retained timing path mismatch")
    if route:
        if receipt != summary(route):
            raise ValueError("route or readback mismatch")
    print("Verified", {name:p["slack_ps"] for name,p in receipt["paths"].items()})


def summary(route):
    for name in ("route.drc", "extracted-constraints.rpt", "readback-constraints.rpt"):
        if (route/name).stat().st_size:
            raise ValueError(name)
    if "AV_LANE_EXTRACTED_STA_COMPLETE" not in (route/"layout.log").read_text():
        raise ValueError("unfinished route")
    for name in REPORTS:
        if (route/f"extracted-{name}.rpt").read_bytes() != (route/f"readback-{name}.rpt").read_bytes():
            raise ValueError(f"readback mismatch {name}")
    return dict(clock_ps=1000, routing_violations=0, missing_constraints=0,
                scripts={f:stage.sha(stage.HERE/f) for f in
                         ("stage.py", "run.sh", "check_transfer.py", "collect.py")},
                sources=json.loads((route/"sources.json").read_text()),
                artifacts={f:dict(bytes=(route/f).stat().st_size,sha256=stage.sha(route/f))
                           for f in FILES}, retained=bind(route),
                readback_identical=True, paths=paths(route))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--collect", type=Path)
    mode.add_argument("--artifacts", type=Path)
    parser.add_argument("--results", type=Path, default=stage.HERE/"results")
    args = parser.parse_args()
    file = args.results/"receipt.json"
    if args.collect:
        receipt = summary(args.collect)
        args.results.mkdir()
        for name in receipt["retained"]:
            shutil.copyfile(args.collect/name, args.results/name)
        check(receipt, args.results)
        file.write_text(json.dumps(receipt, indent=2)+"\n")
    else:
        check(json.loads(file.read_text()), args.results, args.artifacts)


if __name__ == "__main__":
    main()
