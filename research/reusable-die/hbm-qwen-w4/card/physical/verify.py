"""Rebind the compact receipts to the current sources and optional route archives."""
import argparse
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from map import HERE, generate


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("public", type=Path)
    p.add_argument("--artifacts", type=Path)
    a = p.parse_args()
    for name in ("project", "adapter", "window"):
        folder = HERE / "results" / name
        receipt = json.loads((folder / "receipt.json").read_text())
        with TemporaryDirectory() as tmp:
            stage = Path(tmp)
            generate(a.public, stage, name)
            if json.loads((stage/"sources.json").read_text()) != receipt["sources"]:
                raise ValueError(f"{name} source changed")
        if (receipt["clock_ps"] != 1000 or receipt["routing_violations"] or
                receipt["missing_constraints"] or not receipt["readback_identical"]):
            raise ValueError(f"{name} route status")
        for which in receipt["paths"]:
            raw = (folder/f"extracted-{which}.rpt").read_text()
            path = receipt["paths"][which]
            for field in ("Startpoint", "Endpoint"):
                if re.search(field+r": (\S+)", raw)[1] != path[field.lower()]:
                    raise ValueError(f"{name} {which} endpoint")
            if float(re.search(r"([-0-9.]+)\s+slack \(", raw)[1]) != path["slack_ps"]:
                raise ValueError(f"{name} {which} slack")
        if a.artifacts:
            work = a.artifacts / name
            if hashlib.sha256((work/"mapped.v").read_bytes()).hexdigest() != receipt["mapped_sha256"]:
                raise ValueError(f"{name} mapped netlist")
            for filename, record in receipt["artifacts"].items():
                data = (work / filename).read_bytes()
                if len(data) != record["bytes"] or hashlib.sha256(data).hexdigest() != record["sha256"]:
                    raise ValueError(f"{name} {filename}")
            for which in ("all", "feedback", "hold"):
                if (work/f"readback-{which}.rpt").read_bytes() != (folder/f"extracted-{which}.rpt").read_bytes():
                    raise ValueError(f"{name} {which} readback")
        print("PASS", name, "setup_ps", receipt["paths"]["all"]["slack_ps"],
              "hold_ps", receipt["paths"]["hold"]["slack_ps"],
              "archive_checked", bool(a.artifacts))


if __name__ == "__main__":
    main()
