"""Run four short component tests and require their comparison controls to fail."""

import argparse
from collections import Counter
import importlib.util
import json
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
DEMOS = HERE.parents[2] / "demos"
TLM = DEMOS / "tlm26-moe"
STORIES = DEMOS / "simplestories-v2-5m"
COMBINED = STORIES / "variants/combined-security-simulation"
SWIC = COMBINED / "inputs/components/swic"
CASES = {
    # First source is the one changed in the temporary control build.
    "page": ([TLM / "rtl/authenticated_weight_page.sv", TLM / "rtl/moe_sha256_core.sv"],
             b"digest==expect_q", b"1'b1", "PAGE_ACCEPTED_ALTERED"),
    "opcode": ([TLM / "rtl/tlm_token_uart.sv", TLM / "shared-board/fixed_uart_rx.sv",
                TLM / "shared-board/fixed_uart_tx.sv"],
               b"op>2 || ", b"", "OPCODE_DISPATCHED"),
    "root": ([SWIC / "swic_boot_admission.sv", SWIC / "su_lms_verify.sv",
              SWIC / "su_sha256.sv", STORIES / "variants/encrypted-memory/hardware/project/sha.sv"],
             b"root_digest!=signed_root_q", b"1'b0", "ROOT_ACCEPTED_ALTERED"),
    "expiry": ([COMBINED / "rtl/combined_lease_guard.sv"],
               b"trusted_now_i>=deadline_q", b"1'b0", "EXPIRED_PERMISSION_LIVE"),
}


SUCCESS = {
    "page": {"genuine": "returned word zero", "altered": "refused changed final beat"},
    "opcode": {"genuine": "dispatched STEP and returned token 7",
               "altered": "refused 03 with a valid CRC"},
    "root": {"genuine": "admitted signed model A", "altered": "refused changed metadata"},
    "expiry": {"genuine": "permitted token one tick before deadline",
               "altered": "denied token and dropped return at deadline"},
}


def make_frame(work):
    # Same public demo model, metadata, signers and fixed leaves as model A
    # in the combined simulation. No deployment keys or persistent state.
    ref = COMBINED / "inputs/reference/signed_update.py"
    spec = importlib.util.spec_from_file_location("signed_update", ref)
    su = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(su)
    image = (STORIES / "assets/board1-real-semantic-image2048.bin").read_bytes()
    metadata = bytes.fromhex((COMBINED / "inputs/metadata192.memh").read_text())
    demo = [su.DemoAuthority(i) for i in range(3)]
    package = su.make_package(image, metadata, 1, demo[:2], [8, 8])
    info = su.verify_package(package, [a.public_key for a in demo])
    recorded = json.loads((COMBINED / "VALIDATION.json").read_bytes())["models"]["A"]
    if (info["model_root"] != recorded["model_commitment"]
            or info["image_sha256"] != recorded["image_sha256"]
            or info["boot_frame_bytes"] != 115396):
        raise ValueError("Unexpected combined demo model")
    frame = package[:-su.IMAGE_BYTES]
    (work / "A.hex").write_text("".join(f"{b:02x}\n" for b in frame))


def fixtures(work, case):
    if case == "root":
        make_frame(work)
    elif case == "page":
        model = (TLM / "prebuilt/overlap-r2-50mhz/model.bin").read_bytes()
        table = TLM / "variants/five-external-kv-zero-hold-50mhz/rtl/page_digest.hex"
        (work / table.name).write_bytes(table.read_bytes())
        (work / "page.hex").write_text("".join(
            model[i:i+32][::-1].hex() + "\n" for i in range(0, 4096, 32)))
    elif case == "opcode":
        codec = runpy.run_path(str(TLM / "scripts/uart_replay.py"))
        for name, frame in {
            "step": codec["request_frame"]("step", 0),
            "other": codec["frame"](0xa5, 3, 0),
            "reply": codec["response_frame"](0x81, 7),
            "error": codec["response_frame"](0xcf, 0),
        }.items():
            (work / f"{name}.hex").write_text("".join(f"{b:02x}\n" for b in frame))


def check_warnings(text, case):
    # Two existing instances of su_sha256 leave the optional shared compressor
    # pins open. Only these exact diagnostics are allowed on the root build.
    expected = Counter()
    if case == "root":
        for name in ("swic_boot_admission.sv", "su_lms_verify.sv"):
            for port in ("request_o", "block_o", "state_o", "accept_i", "done_i", "digest_i"):
                expected[(name, "shared_" + port)] += 1
    seen = Counter()
    for line in text.splitlines():
        if line.startswith("%Warning"):
            match = re.fullmatch(r"%Warning-PINMISSING: .*/([^/]+\.sv):\d+:\d+: "
                                 r"Instance has missing pin: '([^']+)'", line)
            if not match:
                raise ValueError(line)
            seen[match.groups()] += 1
    if seen != expected:
        raise ValueError(f"Unexpected diagnostics for {case}: {seen}")


def invoke(args, work, log):
    with log.open("x") as out:
        process = subprocess.run(args, cwd=work, stdout=out, stderr=subprocess.STDOUT,
                                 timeout=180)
    return process.returncode, log.read_text()


def test(case, temp, logs):
    sources, comparison, replacement, failure = CASES[case]
    source = sources[0].read_bytes()
    if source.count(comparison) != 1:
        raise ValueError(f"Expected exactly one {case} comparison")
    top = f"test_{case}"
    work = temp / case
    work.mkdir()
    fixtures(work, case)
    for build in ("release", "control"):
        prefix = f"{case}-{build}"
        obj = work / build
        tested = sources[0]
        if build == "control":
            tested = work / tested.name
            tested.write_bytes(source.replace(comparison, replacement))
        cmd = ["verilator", "--binary", "--timing", "-j", "1", "--top-module", top,
               "--Mdir", obj]
        if case == "root":
            cmd.append("-Wno-fatal")
        cmd.extend([HERE / f"{top}.sv", tested, *sources[1:]])
        code, text = invoke(cmd, work, logs / f"{prefix}-build.log")
        if code or "%Error" in text:
            raise RuntimeError(f"{prefix} failed to build\n{text[-1600:]}")
        check_warnings(text, case)

        for mode in ("genuine", "altered"):
            args = [obj / f"V{top}"]
            if mode == "altered":
                args.append("+alter")
            log = logs / f"{prefix}-{mode}.log"
            code, text = invoke(args, work, log)
            if build == "control" and mode == "altered":
                ok = (code != 0 and "PASS " not in text and
                      any("%Fatal" in line and line.endswith(": " + failure)
                          for line in text.splitlines()))
            else:
                expected = f"PASS {case} {SUCCESS[case][mode]}"
                ok = (code == 0 and "%Error" not in text and "%Fatal" not in text
                      and text.splitlines()[:1] == [expected])
            if not ok:
                raise RuntimeError(f"Unexpected {log.name} result ({code})\n{text[-1200:]}")
            print(log.name, text.splitlines()[0], flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="new log directory")
    parser.add_argument("--case", choices=CASES, help="run only this case")
    args = parser.parse_args()
    tool = subprocess.check_output(["verilator", "--version"], text=True)
    expected = json.loads((HERE.parent / "toolchain.json").read_bytes())["verilator_version"]
    if tool.split()[1] != expected:
        raise ValueError(f"Expected Verilator {expected}")
    logs = args.output.resolve()
    logs.mkdir()
    (logs / "version.log").write_text(tool)
    with tempfile.TemporaryDirectory() as temp:
        for name in ([args.case] if args.case else CASES):
            test(name, Path(temp), logs)


if __name__ == "__main__":
    main()
