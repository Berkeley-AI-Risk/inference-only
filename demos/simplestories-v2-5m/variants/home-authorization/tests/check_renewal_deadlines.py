"""Compare the Python lease and physical gate on the same recorded grants."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "reference"))
import home_auth as h
from lease import BootDevice

# Scale all three board timers together to 1,000 ticks per simulated second.
LEASE, LEAD, LIMIT = 10_000, 5_000, 4_000
FIRST_VERDICT = 1_600
ISSUE = LEASE - LEAD + 3  # RUN -> COLLECT, latch nonce, enter SEND
TIMEOUT = ISSUE + LIMIT - 1
EXPIRY = LEASE - 1


def prepare(work):
    events = (ROOT / "evidence/model-replacement-v2/EVENTS.jsonl").read_text()
    first, second = (bytes.fromhex(e["grant_hex"]) for e in map(json.loads, events.splitlines())
                     if e["event"] == "home-request" and e["session"] == "B-approved"
                     and e["decision"] == "approved")
    key = h.su.DemoAuthority(h.HOME_AUTHORITY).public_key
    for grant in (first, second):
        if len(grant) != h.GRANT_BYTES or not h.su.lms_verify(
                key, grant[:h.REQUEST_BYTES], grant[h.REQUEST_BYTES:]):
            raise ValueError("invalid recorded grant")
    (work / "frames.hex").write_text("".join(f"{b:02x}\n" for b in first + second))
    (work / "fixture.svh").write_text(f"""
        localparam integer LEASE={LEASE}, LEAD={LEAD}, LIMIT={LIMIT}, FIRST_VERDICT={FIRST_VERDICT};
        localparam logic [127:0] DEVICE=128'h{h.DEVICE_ID.hex()};
        localparam logic [255:0] GEOMETRY=256'h{h.su.GEOMETRY.hex()};
        localparam logic [255:0] ROOT=256'h{first[64:96].hex()};
        localparam logic [255:0] FIRST_NONCE=256'h{first[32:64].hex()};
        localparam logic [255:0] SECOND_NONCE=256'h{second[32:64].hex()};
    """)
    subprocess.run(["iverilog", "-g2012", "-s", "tb_renewal_deadlines", "-o", "gate",
                    ROOT / "hardware/project/home/home_boot_gate.sv",
                    ROOT / "tests/tb_renewal_deadlines.sv"], cwd=work, check=True)
    return key, first, second


def compare(work, frames, name, issue, count, verdict, stop):
    key, first, second = frames
    result = subprocess.run(["vvp", "gate", f"+issue={issue}", f"+bytes={count}",
                             f"+verdict={verdict}"], cwd=work, check=True, text=True,
                            stdout=subprocess.PIPE, timeout=30)
    traces = [line.split() for line in result.stdout.splitlines() if line.startswith("TRACE ")]
    if len(traces) != issue + LEASE + 1:
        raise AssertionError(f"{name}: incomplete gate trace")
    nonces = iter([first[32:64], second[32:64]])
    device = BootDevice.for_cycles(key, clock=lambda: tick, nonce_source=lambda n: next(nonces),
                                   response_limit_cycles=LIMIT, lease_cycles=LEASE)
    for tick, (_, index, rtl) in enumerate(traces):
        if tick == 0 or tick == issue:
            request = device.boot_verified_root(first[64:96]) if tick == 0 else device.renew()
            if request != (first if tick == 0 else second)[:h.REQUEST_BYTES]:
                raise AssertionError(f"{name}: wrong Python request at {tick}")
        try:
            device.require_inference()
            enabled = True
        except h.Reject:
            enabled = False
        failed = device.failed
        # The verdict is sampled on the next active edge. Its lease is
        # visible from the following interval, anchored to the original SEND.
        accepted = False
        if tick in (FIRST_VERDICT, verdict):
            try:
                device.accept(first if tick == FIRST_VERDICT else second)
                accepted = True
            except h.Reject:
                pass
        reference = f"{int(enabled)}{int(failed)}{int(accepted)}"
        expected = (f"{int(FIRST_VERDICT < tick < stop)}{int(tick >= stop)}"
                    f"{int(tick in (FIRST_VERDICT, verdict) and tick < stop)}")
        if int(index) != tick or rtl != expected or reference != expected:
            raise AssertionError(f"{name} tick {tick} (enabled, failed, new lease): "
                                 f"RTL={rtl} Python={reference} expected={expected}")
    print(f"PASS {name}: issue {issue}, first disabled after approval {stop}")


def main():
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        frames = prepare(work)
        # A partial frame has no complete grant to submit to the Python API.
        for case in [
            ("no response", ISSUE, 0, -1, TIMEOUT),
            ("last byte withheld", ISSUE, h.GRANT_BYTES - 1, -1, TIMEOUT),
            ("late reply", ISSUE, 0, TIMEOUT + h.GRANT_BYTES, TIMEOUT),
            ("verdict at timeout", ISSUE, h.GRANT_BYTES, TIMEOUT, TIMEOUT),
            ("late verdict", ISSUE, h.GRANT_BYTES, TIMEOUT + 1, TIMEOUT),
            ("last timely verdict", ISSUE, h.GRANT_BYTES, TIMEOUT - 1, ISSUE + EXPIRY),
            # Delay nonce collection so the old lease ends before the response window.
            ("old lease first", LEASE - 2_000, h.GRANT_BYTES, EXPIRY, EXPIRY),
        ]:
            compare(work, frames, *case)


if __name__ == "__main__":
    main()
