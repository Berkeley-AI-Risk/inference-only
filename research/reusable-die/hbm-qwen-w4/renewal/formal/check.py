"""Replay the inductive proof and the independent simulation from reset."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
RTL = ("../q533_admission.sv", "../q533_service.sv")
PROOF = ("record_boundary.sv", "checks.sv", "proof.ys", "witness.sv")
SUCCESS = "SAT proof finished - no model found: SUCCESS!"
MODEL = "SAT solving finished - model found:"


def run(*args):
    result = subprocess.run(args, cwd=HERE, capture_output=True, text=True,
                            timeout=120)
    if result.returncode:
        raise SystemExit(result.stdout + result.stderr)
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log-dir", type=Path, help="new directory for full logs")
    args = parser.parse_args()
    inputs = "".join(f"{hashlib.sha256((HERE / name).read_bytes()).hexdigest()}  {name}\n"
                     for name in (*RTL, *PROOF))
    if inputs != (HERE / "INPUTS.sha256").read_text():
        raise SystemExit("Controller or formal inputs differ from the recorded proof")
    print(inputs, end="")
    print(run("yosys", "-V").strip())
    log = run("yosys", "-Q", "proof.ys")
    lines = log.splitlines()
    results = [line for line in lines if line.startswith(("SAT proof finished",
                                                          "SAT solving finished"))]
    if results != [SUCCESS] * 4 + [MODEL] * 3:
        raise SystemExit(log)
    for line in lines:
        if line.startswith(("Using SAT solver", "Final constraint equation:",
                            "Final proof equation:", "Solving problem with ",
                            "SAT proof finished", "SAT solving finished")):
            print(line)

    print(run("iverilog", "-V").splitlines()[0])
    with tempfile.TemporaryDirectory() as scratch:
        target = str(Path(scratch) / "run.vvp")
        run("iverilog", "-g2012", "-s", "witness", "-o", target,
            "record_boundary.sv", *RTL, "witness.sv")
        simulation = run("vvp", target)
    witnesses = [s for s in simulation.splitlines() if s.startswith("PASS ")]
    if len(witnesses) != 3:
        raise SystemExit(simulation)
    print(*witnesses, sep="\n")
    if args.log_dir:
        args.log_dir.mkdir()
        (args.log_dir / "yosys.log").write_text(log)
        (args.log_dir / "witness.log").write_text(simulation)


if __name__ == "__main__":
    main()
