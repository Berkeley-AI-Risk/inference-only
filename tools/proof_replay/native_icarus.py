"""Use the native simulation executable in the released Icarus comparison."""

from pathlib import Path
import importlib.util
import subprocess

LEAN = Path.cwd()


def simulate(args, extra_mounts=None):
    # Replace the container path of the caller's temporary service stimulus.
    if extra_mounts:
        (directory, guest), = extra_mounts
        if args[:2] != ["service", guest + "/service_stim.txt"]:
            raise ValueError("Unknown service stimulus")
        args = [args[0], str(Path(directory) / "service_stim.txt"), *args[2:]]
    result = subprocess.run([LEAN / ".lake/build/bin/stories260k-sim", *args],
                            cwd=LEAN, capture_output=True, text=True, check=True)
    return result.stdout


if __name__ == "__main__":
    path = LEAN / "tools/validate_icarus.py"
    spec = importlib.util.spec_from_file_location("validate_icarus", path)
    compare = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(compare)
    compare.run_lean_sim = simulate
    compare.main()
