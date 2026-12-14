"""Check the recorded card results and rebuild the four pinned RTL source lists."""
import contextlib
import io
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

# Even under Python -I, use only the sibling checkers and the standard library.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from receipt import HERE, PIN, digest, require
from report import ORDER, table

ROOT = HERE.parents[3]
EVIDENCE = HERE / "evidence"


def run(script, *args):
    subprocess.run([sys.executable, "-E", "-s", "-S", "-B", HERE / script, *args],
                   cwd=HERE, check=True)


def reports():
    run("scripts/receipt.py", "verify", "--complete", *(EVIDENCE / (k + ".json") for k in ORDER))
    run("scripts/test_receipt.py")
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        table(EVIDENCE)
    require(buf.getvalue() in (HERE / "RESULTS.md").read_text(), "stale performance tables")

    oracle = HERE / "oracle"
    expected = json.loads((oracle / "sha256.json").read_text())
    image = json.loads((EVIDENCE / "image.json").read_text())
    for scenario in ("short.json", "long.json"):
        require(digest(oracle / scenario) == expected[scenario], scenario)
        ref = json.loads((oracle / scenario).read_text())
        require((ref["image"], ref["layout"]) == (image["model"], image["layout"]), "model identity")
    faults = json.loads((EVIDENCE / "fault-logs.json").read_text())
    summary = EVIDENCE / "faults.txt"
    cases = [line.split()[1] for line in summary.read_text().splitlines() if line.startswith("PASS ")]
    require(len(cases) == len(set(cases)) == 10, "fault coverage")
    for build in ("f", "r"):
        record = faults[build]
        require(record["summary_sha256"] == digest(summary), "fault summary")
        require(set(record["tests"]) == set(cases), "fault cases")
        # Both retimed trials used the fault executable. Prefetch used a
        # separately linked correction to the fault driver (see REPRODUCE).
        if build == "f":
            require(record["binary_sha256"] ==
                    "6bd09e38f970a96f867356c619457fb35aa08c11475517afce6f174c3b049f76",
                    "prefetch fault driver")
            continue
        for trial in ("short", "long"):
            run_data = json.loads((EVIDENCE / f"{build}-{trial}.json").read_text())
            require(record["binary_sha256"] == run_data["binary_sha256"], "fault test binary")


def sources():
    wide = ["--stripes", "4", "--openers", "27"]
    prefetch = [*wide, "--prefetch", "--window", "--dual-qk"]
    options = {"p": ["--legacy"], "w": ["--legacy", *wide],
               "f": prefetch, "r": [*prefetch, "--retime"]}
    with TemporaryDirectory() as scratch:
        for design, flags in options.items():
            dest = Path(scratch) / design
            run("scripts/export.py", ROOT, dest, "--gate", *flags)
            manifest = dest / "sources.sha256"
            require(digest(manifest) == PIN[design], f"{design} RTL manifest")
            for row in manifest.read_text().splitlines():
                sha, name = row.split()
                require(digest(dest / name) == sha, name)
    for row in (HERE / "scrub/verification.sha256").read_text().splitlines():
        sha, name = row.split()
        require(digest(HERE / "scrub" / name) == sha, name)
    run("physical/verify.py", ROOT)
    run("vector/timing/verify.py", ROOT)
    run("prefetch/timing/collect.py")


if __name__ == "__main__":
    reports()
    sources()
    print("PASS recorded evidence, source exports and timing reports. No simulation or routing run.")
