"""Run the trained two-token comparison on a local prepared W8 image."""
import argparse
import concurrent.futures
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MODES = ("continuous", "renew")
EXECUTABLE = "sim/obj/Vq533_card"
SOURCES = ("sim", "sim-src/lane", "sim-src/vec", "sim-src/att", "sim-src/rec", "issuer")
DEPENDENCIES = ("card/oracle/short.json", "card/scripts/check.py", "protected/evidence/short.json",
                "protected/inputs/pins.json", "protected/inputs/check.py", "protected/inputs/seal.py",
                "protected/inputs/roots.py", "protected/sim/build.py", "renewal/stage.py")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def sources(scratch, card):
    listing = {}
    for folder in SOURCES:
        rows = []
        for path in sorted((scratch / folder).iterdir()):
            if path.is_dir() and path.name == "obj":
                continue
            if folder == "issuer" and path.name in ("fixture", "continuous.bin", "renew.bin"):
                continue
            require(path.is_file() and not path.is_symlink(), f"unexpected input {path}")
            rows.append(f"{sha(path)}  {path.name}\n")
        listing[folder] = hashlib.sha256("".join(rows).encode()).hexdigest()
    return dict(rtl=sha(scratch / "rtl/sources.sha256"), compiled_inputs=listing,
                dependencies={name: sha(card / name) for name in DEPENDENCIES})


def pinned(scratch, card):
    binding = json.loads((HERE / "inputs.json").read_text())
    require(sources(scratch, card) == binding["sources"], "changed simulation sources")
    return binding


def verify(scratch, card, data):
    binding = pinned(scratch, card)
    records = {mode: sha(scratch / "issuer" / (mode + ".bin")) for mode in MODES}
    require(records == binding["grants"], "grant file mismatch")
    # Verify the original installation, including the four sealed weight shards and ROM links.
    subprocess.run([sys.executable, "-B", card / "protected/inputs/check.py", data], check=True)
    install = data / "image/install.json"
    identity = json.loads(install.read_text())
    require(sha(install) == binding["installation"] and identity["model"] == binding["model"],
            "wrong protected image")
    return dict(binding=sha(HERE / "inputs.json"), binary=sha(scratch / EXECUTABLE))


def run(scratch, card, data, parallel):
    identity = verify(scratch, card, data)
    out = scratch / "pair"
    out.mkdir()
    (out / "start.json").write_text(json.dumps(identity) + "\n")

    def trial(mode):
        cmd = [scratch / EXECUTABLE, "short", scratch / "issuer" / (mode + ".bin"), data / "ref"]
        if mode == "renew":
            cmd.append("+renew")
        print("Starting", mode, flush=True)
        with (out / (mode + ".log")).open("xb") as log, (out / (mode + ".err")).open("xb") as err:
            subprocess.run(cmd, cwd=data / "image", stdout=log, stderr=err, check=True)
        print("Finished", mode, flush=True)

    with concurrent.futures.ThreadPoolExecutor(max_workers=2 if parallel else 1) as pool:
        list(pool.map(trial, MODES))
    require(identity == verify(scratch, card, data), "inputs or executable changed during replay")
    (out / "finish.json").write_text(json.dumps(identity) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("data", type=Path, help="output of protected/inputs/prepare.sh")
    parser.add_argument("--card", type=Path, default=HERE.parents[1])
    parser.add_argument("--parallel", action="store_true", help="run both cases concurrently")
    args = parser.parse_args()
    run(args.scratch.resolve(), args.card.resolve(), args.data.resolve(), args.parallel)
