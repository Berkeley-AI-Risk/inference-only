"""Verify routed readbacks and retain compact reports for the two control slices."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def collect(source, route, dest):
    dest.mkdir(parents=True, exist_ok=True)
    for name in ("mapped.v","pins.tcl"):
        if digest(source/name) != digest(route/name):
            raise ValueError(f"mismatched route input {name}")
    for name in ("route.drc", "extracted-constraints.rpt", "readback-constraints.rpt"):
        if (route/name).stat().st_size:
            raise ValueError(name)
    layout = (route/"layout.log").read_text()
    readback = (route/"readback.log").read_text()
    if "AV_LANE_EXTRACTED_STA_COMPLETE" not in layout or "AV_LANE_READBACK_COMPLETE" not in readback:
        raise ValueError("unfinished route or readback")
    labels = {}
    for line in (source/"bits.tsv").read_text().splitlines():
        reg, name, bit = line.split()
        labels.setdefault(reg, []).append(f"{name}[{bit}]")
    receipt = dict(clock_ps=1000, routing_violations=0, missing_constraints=0,
                   mapped_sha256=digest(source/"mapped.v"),
                   sources=json.loads((source/"sources.json").read_text()),
                   artifacts={f:dict(bytes=(route/f).stat().st_size,sha256=digest(route/f))
                              for f in ("routed.odb","extracted.spef","layout.log")},
                   readback_identical=True, paths={})
    reports = ["all", "feedback", "hold"]
    if (route/"extracted-address.rpt").exists():
        reports.append("address")
    for which in reports:
        r = route/f"extracted-{which}.rpt"
        if which != "address" and r.read_bytes() != (route/f"readback-{which}.rpt").read_bytes():
            raise ValueError(f"timing readback mismatch {which}")
        text = r.read_text()
        slack = float(re.search(r"([-0-9.]+)\s+slack \((?:MET|VIOLATED)\)",text)[1])
        start = re.search(r"Startpoint: (\S+)", text)[1]
        end = re.search(r"Endpoint: (\S+)", text)[1]
        receipt["paths"][which] = dict(startpoint=start, start=labels[start], endpoint=end,
                                       end=labels[end], slack_ps=slack)
        shutil.copyfile(r,dest/r.name)
    for f in ("readback.log", "readback-annotation.rpt", "pins.tcl"):
        shutil.copyfile(route/f, dest/f)
    (dest/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(dest.name, json.dumps(receipt["paths"]))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("source", "route", "dest"):
        p.add_argument(key, type=Path)
    a = p.parse_args()
    collect(a.source, a.route, a.dest)
