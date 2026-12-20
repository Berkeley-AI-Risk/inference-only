"""Small offline checks using only disposable device identities and keys."""
import hashlib
import hmac
import json
import multiprocessing
import os
from pathlib import Path
import secrets
import shlex
import sqlite3
import struct
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from live_issuer import (ACTIVE, READY, DOMAIN, HORIZON, REPORT, Card, Denied,
                         Issuer, Policy, provision)


SID = 0x88740001
TRIAL = Policy(800_000, 1_000_000, 50_000, 10_000_000_000)


def compile_sealer(binary):
    card = HERE.parents[1]
    oracle = card / "protected/inputs"
    if not (oracle / "oracle.hpp").is_file():
        oracle = card / "peer-security"

    def flags(option):
        return shlex.split(subprocess.check_output(["pkg-config", option, "libcrypto"], text=True))

    subprocess.run(["c++", "-std=c++17", "-I", HERE.parent, "-I", oracle,
                    "-I", card / "card/transport", *flags("--cflags"), HERE / "seal.cpp",
                    *flags("--libs"), "-o", binary], check=True)


def attest(card, challenge, state=READY, sid=SID, seq=0, deadline=0, age=0):
    """Simulated protected device, with no access to ledger state."""
    body = REPORT.pack(challenge, card.device, state, sid, seq, deadline, age)
    return body + hmac.digest(card.report_key, DOMAIN + body, "sha256")


def compete(server, report, start):
    if not start.wait(10):
        raise RuntimeError("start barrier timeout")
    try:
        server.issue(report)
    except Denied:
        sys.exit(23)


class CrashingIssuer(Issuer):
    def _seal(self, *grant):
        super()._seal(*grant)
        os._exit(64)  # Simulate process loss before the second transaction.


class TestIssuer(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build = tempfile.TemporaryDirectory()
        cls.addClassCleanup(build.cleanup)
        cls.sealer = Path(build.name) / "seal"
        compile_sealer(cls.sealer)

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / "issuer.db"
        self.card = Card(secrets.token_bytes(16), secrets.token_bytes(32), secrets.token_bytes(32))
        provision(self.path, self.card, TRIAL)
        self.a = self.restart()

    def restart(self):
        return Issuer(self.path, self.card, self.sealer)

    def admit(self):
        report = attest(self.card, self.a.challenge())
        self.assertEqual(len(self.a.issue(report)), 320)
        return report

    def test_published_eight_token_wire_stream(self):
        # The same simulated vault identity and boot as the published renewed run.
        card = Card(struct.pack("<4I", 0x7118912a, 0xa008163e, 0xcf104155, 0xf10fe894),
                    struct.pack("<8I", *(0xaf170401 + i for i in range(8))),
                    secrets.token_bytes(32))
        path = self.path.with_name("trial.db")
        provision(path, card, TRIAL)
        server = Issuer(path, card, self.sealer)
        wire = server.issue(attest(card, server.challenge()))
        for seq in range(4):
            server = Issuer(path, card, self.sealer)
            previous = 800_000 + 1_000_000 * seq
            wire += server.issue(attest(card, server.challenge(), ACTIVE, SID, seq,
                                        previous, previous - 50_000))
        expected = json.loads((HERE.parent / "eight/inputs.json").read_text())["grants"]["renew"]
        self.assertEqual(len(wire), 1600)
        self.assertEqual(hashlib.sha256(wire).hexdigest(), expected)

    def test_authentication_and_freshness(self):
        report = attest(self.card, self.a.challenge())
        for index in (0, 32, 48, 49, 53, 57, 65, -1):
            altered = bytearray(report)
            altered[index] ^= 1
            with self.assertRaises(Denied):
                self.a.issue(bytes(altered))
        with self.assertRaises(Denied):
            self.a.issue(report[:-1])
        challenge = self.a.challenge()
        wrong = Card(secrets.token_bytes(16), self.card.grant_key, self.card.report_key)
        for invalid in (report, attest(wrong, challenge), attest(self.card, challenge, sid=1),
                        attest(self.card, challenge, sid=0x10000),
                        attest(self.card, challenge, state=ACTIVE),
                        attest(self.card, challenge, state=2), attest(self.card, challenge, age=1)):
            with self.assertRaises(Denied):
                self.a.issue(invalid)
        with patch("live_issuer.time.time_ns", return_value=100):
            report = attest(self.card, self.a.challenge())
        for now in (99, 100 + TRIAL.report_ttl_ns):
            with patch("live_issuer.time.time_ns", return_value=now), self.assertRaises(Denied):
                self.restart().issue(report)

    def test_no_stockpile_or_stale_predecessor(self):
        admission = self.admit()
        with self.assertRaises(Denied):
            self.restart().issue(admission)
        nonce = self.a.challenge()
        for fields in ((SID, 0, 800000, 749999), (SID, 0, 800000, 799973),
                       (SID, 0, 800000, 800000), (SID + 1, 0, 800000, 750000),
                       (SID, 1, 800000, 750000), (SID, 0, 800001, 750001)):
            with self.assertRaises(Denied):
                self.restart().issue(attest(self.card, nonce, ACTIVE, *fields))
        self.a.issue(attest(self.card, nonce, ACTIVE, SID, 0, 800000, 799972))
        nonce = self.a.challenge()
        for fields in ((SID, 0, 800000, 799972), (SID, 1, 1800000, 799972)):
            with self.assertRaises(Denied):
                self.a.issue(attest(self.card, nonce, ACTIVE, *fields))
        for sid in (SID, SID - 1, SID - 65536):
            with self.assertRaises(Denied):
                self.a.issue(attest(self.card, nonce, sid=sid))
        self.a.issue(attest(self.card, nonce, sid=SID + 1))

    def test_counter_limits(self):
        # Seed synthetic high-water marks without billions of intermediate grants.
        def seed(seq, deadline):
            with sqlite3.connect(self.path) as db:
                db.execute("UPDATE ledger SET session=?, seq=?, deadline=?",
                           (SID, seq, deadline.to_bytes(8, "big")))
            return attest(self.card, self.a.challenge(), ACTIVE, SID, seq, deadline,
                          deadline - TRIAL.lead)

        with self.assertRaises(Denied):
            self.a.issue(seed(0xffffffff, 800000))
        with self.assertRaises(Denied):
            self.a.issue(seed(1, 2**64 - TRIAL.extension))
        self.a.issue(seed(0xfffffffe, 2**64 - 1 - TRIAL.extension))
        with sqlite3.connect(self.path) as db:
            self.assertEqual(db.execute("SELECT seq, deadline FROM ledger").fetchone(),
                             (0xffffffff, b"\xff" * 8))

    def test_timeout_after_reservation(self):
        with patch("live_issuer.time.time_ns", side_effect=[1, 2, TRIAL.report_ttl_ns + 1]):
            report = attest(self.card, self.a.challenge())
            with self.assertRaises(Denied):
                self.a.issue(report)
        with self.assertRaises(Denied):
            self.restart().challenge()

    def test_revocation_during_seal(self):
        self.admit()
        report = attest(self.card, self.a.challenge(), ACTIVE, SID, 0, 800000, 750000)
        original = Issuer._seal

        def revoke_after_seal(server, *grant):
            wire = original(server, *grant)
            self.restart().revoke()
            return wire

        with patch.object(Issuer, "_seal", revoke_after_seal), self.assertRaises(Denied):
            self.a.issue(report)
        self.restart().revoke()
        with self.assertRaises(Denied):
            self.restart().challenge()
        with self.assertRaises(Denied):
            self.a.issue(report)

    def test_revoke_pending_challenge(self):
        report = attest(self.card, self.a.challenge())
        self.restart().revoke()
        with self.assertRaises(Denied):
            self.a.issue(report)
        with self.assertRaises(Denied):
            self.restart().challenge()

    def test_one_winner_across_processes(self):
        ctx = multiprocessing.get_context("spawn")
        start = ctx.Event()
        report = attest(self.card, self.a.challenge())
        jobs = [ctx.Process(target=compete, args=(self.restart(), report, start)) for _ in range(2)]
        for job in jobs:
            job.start()
        start.set()
        for job in jobs:
            job.join(15)
        self.assertCountEqual([job.exitcode for job in jobs], [0, 23])
        with self.assertRaises(Denied):
            self.restart().issue(report)

    def test_no_seal_retry_after_process_loss(self):
        report = attest(self.card, self.a.challenge())
        crashing = CrashingIssuer(self.path, self.card, self.sealer)
        job = multiprocessing.get_context("spawn").Process(target=crashing.issue, args=(report,))
        job.start()
        job.join(15)
        self.assertEqual(job.exitcode, 64)
        with self.assertRaises(Denied):
            self.restart().challenge()
        with self.assertRaises(Denied):
            self.restart().issue(report)
        self.restart().revoke()

    def test_key_binding_and_no_auto_provision(self):
        with self.assertRaises(FileExistsError):
            provision(self.path, self.card, TRIAL)
        for wrong in (Card(self.card.device, secrets.token_bytes(32), self.card.report_key),
                      Card(self.card.device, self.card.grant_key, secrets.token_bytes(32))):
            with self.assertRaises(Denied):
                Issuer(self.path, wrong, self.sealer).challenge()
        missing = self.path.with_name("missing.db")
        with self.assertRaises(sqlite3.OperationalError):
            Issuer(missing, self.card, self.sealer).challenge()
        self.assertFalse(missing.exists())

    def test_policy_limits(self):
        for fields in ((100, 100, 27), (50, 100, 50), (100, 50, 50),
                       (HORIZON + 1, 100, 50), (100, HORIZON - 49, 50)):
            with self.assertRaises(ValueError):
                Policy(*fields, TRIAL.report_ttl_ns)
        Policy(HORIZON, HORIZON - 50, 50, TRIAL.report_ttl_ns)


if __name__ == "__main__":
    unittest.main(verbosity=2)
