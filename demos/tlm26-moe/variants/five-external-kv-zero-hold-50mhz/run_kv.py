"""Run the short TLM26 K/V simulation and its comparison control."""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
DEMO = HERE.parents[1]
TOOLCHAIN = DEMO.parents[1] / "tools/hardware_ci/toolchain.json"
GOOD = "PASS 40 genuine groups, 960 K/V operands, 2 commits"
REJECT = "PASS altered record refused before use"
EXPOSED = "ALTERED_RECORD_EXPOSED"


def run(args, cwd, log, marker=None, control=False):
    with log.open("x") as stream:
        result = subprocess.run(args, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT,
                                timeout=180)
    text = log.read_text()
    if control:
        ok = (result.returncode != 0 and EXPOSED in text and "%Fatal" in text
              and "PASS " not in text)
    else:
        ok = (result.returncode == 0 and "%Fatal" not in text and "%Error" not in text
              and (marker is None or text.splitlines().count(marker) == 1))
    if not ok:
        raise RuntimeError(f"Unexpected result for {log.name} ({result.returncode})\n{text[-2000:]}")
    print(log.name, "OK", marker or (EXPOSED if control else ""))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="new log directory")
    logs = parser.parse_args().output.resolve()
    version = subprocess.check_output(["verilator", "--version"], text=True)
    if version.split()[1] != json.loads(TOOLCHAIN.read_bytes())["verilator_version"]:
        raise ValueError("Use the Verilator version in tools/hardware_ci/toolchain.json")
    logs.mkdir()
    (logs / "version.log").write_text(version)
    product = HERE / "rtl/tlm_product.sv"
    core = DEMO / "rtl/moe_sha256_core.sv"
    # The control has the same source and test except for the final comparison.
    # It exists only inside the temporary simulator build directory.
    condition = b"!expected_valid || hashed!=expected"
    original = product.read_bytes()
    if original.count(condition) != 1:
        raise ValueError("Expected exactly one K/V tag comparison")
    with tempfile.TemporaryDirectory() as temp:
        for label in ("release", "control"):
            work = Path(temp) / label
            work.mkdir()
            source = product
            if label == "control":
                source = work / product.name
                source.write_bytes(original.replace(condition, b"!expected_valid"))
            run(["verilator", "--binary", "--timing", "-j", "1", "--top-module",
                 "test_layer_kv", HERE / "test_layer_kv.sv", source, core],
                work, logs / f"{label}-build.log")
            exe = work / "obj_dir/Vtest_layer_kv"
            run([exe], work, logs / f"{label}-genuine.log", GOOD)
            run([exe, "+alter"], work, logs / f"{label}-altered.log",
                REJECT if label == "release" else None, control=label == "control")


if __name__ == "__main__":
    main()
