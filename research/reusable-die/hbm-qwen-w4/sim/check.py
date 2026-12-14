"""Test the reader with write stalls and run corrupted input controls."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parents[1] / "projection"


def rtl_test(tmp, name, source, success):
    rtl, binary = tmp / (name + ".sv"), tmp / name
    rtl.write_text(source)
    subprocess.run(["iverilog", "-g2012", "-s", "prefix_tb", "-o", binary, rtl, here / "prefix_tb.sv"], check=True)
    run = subprocess.run(["vvp", binary], text=True, capture_output=True)
    if success:
        stalls = sum(1 + i % 5 for length in (64, 192, 1, 1024) for i in range(length))
        if run.returncode or f"PASS writes 1284 stalls {stalls} malformed 10" not in run.stdout:
            raise ValueError((run.stdout, run.stderr))
    elif not run.returncode or "FATAL" not in run.stdout:
        raise ValueError((name, run.stdout, run.stderr))
    print(name, run.stdout.splitlines()[0].split("prefix_tb.sv:")[-1], flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("fixture", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        text = (here / "activation_prefix.sv").read_text()
        rtl_test(Path(d), "guard", text, True)
        rtl_test(Path(d), "premature", text.replace("chunk<written", "chunk<=written"), False)
        rtl_test(Path(d), "stale", text.replace("if(retire)", "if(1'b0)"), False)
    for mode in ("early", "vector", "prefix"):
        build = "stream" if mode == "prefix" else "base"
        env = dict(os.environ, QWEN_ARBITER="1-0-32", QWEN_HANDOFF=mode)
        for fault, reason in (("bad-weight", "projection authentication fault"),
                              ("bad-link", "collective payload mismatch")):
            cmd = [args.work / build / "bench", args.fixture, "continuous", "512",
                   fault, "stream-o", "1308", "prefetch-v"]
            run = subprocess.run(cmd, env=env, text=True, capture_output=True)
            if run.returncode != 1 or run.stdout or run.stderr.splitlines()[-1] != "FAIL " + reason:
                raise ValueError((mode, fault, run.returncode, run.stdout, run.stderr))
            print(mode, fault, "exit", run.returncode, run.stderr.splitlines()[-1], flush=True)


if __name__ == "__main__":
    main()
