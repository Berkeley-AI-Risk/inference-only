"""Run the protected service, grant, key ladder and one history row in RTL."""
import argparse
import hashlib
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import stage


def run(public_root, quick):
    if sys.byteorder != "little":
        raise RuntimeError("The C++ fixture expects a little-endian host")
    flags, libs = [shlex.split(subprocess.check_output(
        ["pkg-config", flag, "libcrypto"], text=True)) for flag in ("--cflags", "--libs")]
    with tempfile.TemporaryDirectory(prefix="w4-renew-") as tmp:
        work = Path(tmp) / "rtl"
        protected = stage.build(work, public_root)
        print("RTL manifest", hashlib.sha256((work / stage.MANIFEST).read_bytes()).hexdigest(),
              flush=True)
        for src in (protected / "inputs/oracle.hpp", protected.parent / "card/transport/gcm_reference.hpp",
                    HERE / "renewal_test.sv", HERE / "issuer.hpp", HERE / "test.cpp"):
            shutil.copyfile(src, work / src.name)
        rtl = ["qwen_aes256_math", "qwen_gcm_math", "kv_aes256_pipe", "w4_record",
               "w4_digest", "w4_keys", "w4_history_hash", "w4_history_guard",
               "q533_admission", "q533_service", "renewal_test"]
        cmd = ["verilator", "--cc", "--exe", "--build", "-j", "1", "-O1",
               "--top-module", "renewal_test", *[x + ".sv" for x in rtl], "test.cpp",
               "-CFLAGS", " ".join(["-std=c++17", *flags]), "-LDFLAGS", " ".join(libs)]
        build = subprocess.run(cmd, cwd=work, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True)
        if build.returncode:
            print(build.stdout, file=sys.stderr)
            build.check_returncode()
        extra = ["--quick"] if quick else []
        subprocess.run(["./obj_dir/Vrenewal_test", *extra], cwd=work, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--public-root", type=Path, help="public checkout when running privately")
    parser.add_argument("--quick", action="store_true", help="skip the two long controller schedules")
    args = parser.parse_args()
    run(args.public_root, args.quick)
