"""Run a selected schedule and compare every trace against the reference run."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import subprocess

here = Path(__file__).resolve().parent
evidence = here / "evidence"
modes = ("original", "dual", "paired", "control", "early", "vector", "prefix")


def verify_fixture(folder):
    expected = json.loads((evidence / "fixture-hashes.json").read_text())
    if len(expected) != 199 or {f.name for f in folder.iterdir()} != set(expected):
        raise ValueError("Incomplete or unexpected fixture")
    for name, digest in expected.items():
        if hashlib.sha256((folder / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Fixture mismatch in {name}")
    print("Matched all 199 generated inputs", flush=True)


def replay(work, mode):
    build = {"early": "base", "vector": "base", "prefix": "stream"}.get(mode, mode)
    env = {k: v for k, v in os.environ.items() if not k.startswith("QWEN_")}
    narrow = mode in ("original", "dual")
    cmd = [work / build / "bench", work / "fixture", "continuous", "256" if narrow else "512", "none"]
    if mode != "original":
        cmd.append("stream-o")
    if not narrow:
        cmd += ["1308", "prefetch-v"]
        env["QWEN_PROFILE_KV"] = "1"
        if mode != "paired":
            env.update(QWEN_ARBITER="1-0-32", QWEN_ARBITER_STATS="1")
            if mode != "control":
                env["QWEN_HANDOFF"] = mode
    out = work / "results"
    out.mkdir(exist_ok=True)
    log, trace = out / (mode + ".log"), out / (mode + ".csv")
    print("Starting", mode, flush=True)
    with log.open("xb") as stdout, trace.open("xb") as stderr:
        subprocess.run(cmd, env=env, stdout=stdout, stderr=stderr, check=True)
    # The oldest run predates the additional handoff diagnostic rows.
    lines = log.read_bytes().splitlines(keepends=True)
    if mode == "original":
        lines = [line for line in lines if not line.startswith(b"handoff ")]
    if b"".join(lines) != (evidence / log.name).read_bytes():
        raise ValueError(f"Benchmark output differs in {log}")
    if trace.read_bytes() != (b"" if narrow else (evidence / trace.name).read_bytes()):
        raise ValueError(f"Unexpected profile in {trace}")
    print(mode, lines[-1].decode().strip(), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--cases", nargs="+", choices=modes, default=modes)
    parser.add_argument("--jobs", type=int, choices=range(1, 8), default=1)
    args = parser.parse_args()
    work = args.work.resolve()
    verify_fixture(work / "fixture")
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(lambda m: replay(work, m), args.cases))


if __name__ == "__main__":
    main()
