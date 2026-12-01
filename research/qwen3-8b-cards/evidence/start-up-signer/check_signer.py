"""Regenerate and verify the eight fixed, public card start-up fixtures."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("treaty", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    ref, treaty, work = (p.resolve() for p in (args.reference, args.treaty, args.work))
    if digest(ref) != "a568a80976dd35a7d4143e714758fc44af0c19bf9a029f42baceb6779bb7bd1b":
        parser.error("Unexpected LMS reference digest")
    card_rtl = treaty.parents[1]
    pins = {row["path"]: row["sha256"] for row in
            json.loads((card_rtl / "SOURCES.json").read_text())["entries"]}
    if work.exists() and any(work.iterdir()):
        parser.error("Choose a new or empty output directory")
    work.mkdir(parents=True, exist_ok=True)
    for ranks, suffix in ((8, ""), (16, "-16")):
        env = dict(os.environ, QWEN_CARD_RANKS=str(ranks), PYTHONDONTWRITEBYTECODE="1")
        for script, folder, files in (
            ("make_fixtures.py", "fixtures", ("envelopes.hex", "fixture_params.svh")),
            ("make_home_fixtures.py", "home-fixtures", ("leases.hex", "home_params.svh")),
        ):
            if digest(treaty / script) != pins[(treaty / script).relative_to(card_rtl).as_posix()]:
                parser.error(f"Unexpected generator digest: {script}")
            subdir = folder + suffix
            subprocess.run([sys.executable, "-B", script, str(ref), str(work / subdir)],
                           cwd=treaty, env=env, check=True)
            for filename in files:
                rel = Path(subdir, filename)
                shipped = (treaty / rel).read_bytes()
                if (hashlib.sha256(shipped).hexdigest() != pins[(treaty / rel).relative_to(card_rtl).as_posix()]
                        or (work / rel).read_bytes() != shipped):
                    sys.exit(f"Fixture differs from release: {rel}")
                print(f"PASS {rel}")
    print("PASS: all eight fixed start-up fixtures reproduced byte for byte")


if __name__ == "__main__":
    main()
