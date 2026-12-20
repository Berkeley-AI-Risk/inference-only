"""One trusted W4 issuer ledger for one card and grant key. Synthetic trials only."""
from contextlib import closing, contextmanager
from dataclasses import dataclass
import hashlib
import hmac
import os
from pathlib import Path
import secrets
import sqlite3
import struct
import subprocess
import time


HORIZON = 3_600_000_000_000
READY, ACTIVE = 0, 1
DOMAIN = b"W4-renewable-report-v1\0"
# Challenge, device, state, session, accepted sequence, deadline, active age.
REPORT = struct.Struct(">32s16sBIIQQ")
MIN_LEFT = 28  # 27 verification clocks, with expiry taking precedence.


class Denied(Exception):
    """An authorization condition failed. No frame may be sent."""


@dataclass(frozen=True, repr=False)
class Card:
    device: bytes
    grant_key: bytes  # Little-endian card register image, as in the W4 fixture.
    report_key: bytes

    def __post_init__(self):
        for value, size in ((self.device, 16), (self.grant_key, 32), (self.report_key, 32)):
            if type(value) is not bytes or len(value) != size:
                raise ValueError("invalid card field")
        if self.grant_key in (self.report_key, self.report_key[::-1]):
            raise ValueError("use independent keys")

    def binding(self):
        # The ledger holds a fingerprint. Key material stays with the issuer.
        return hashlib.sha256(DOMAIN + self.device + self.grant_key + self.report_key).digest()


@dataclass(frozen=True)
class Policy:
    initial: int         # Active clocks from admission.
    extension: int       # Increment to the previous absolute deadline.
    lead: int            # Maximum remaining clocks at the attested sample.
    report_ttl_ns: int   # Independent issuer clock, also checked before release.

    def __post_init__(self):
        if (any(type(x) is not int for x in
                (self.initial, self.extension, self.lead, self.report_ttl_ns))
                or not MIN_LEFT <= self.lead < min(self.initial, self.extension)
                or max(self.initial, self.extension + self.lead) > HORIZON
                or not 0 < self.report_ttl_ns < 2**63):
            raise ValueError("outside issuer policy bounds")


@contextmanager
def transaction(path):
    # Never create a missing ledger during service. Serialize independent
    # connections with a writer lock, including the authorization decision.
    with closing(sqlite3.connect(path.as_uri() + "?mode=rw", uri=True,
                                 isolation_level=None)) as db:
        db.row_factory = sqlite3.Row
        db.execute("PRAGMA synchronous=EXTRA")
        db.execute("PRAGMA fullfsync=ON")
        db.execute("BEGIN IMMEDIATE")
        try:
            yield db
            db.commit()
        except BaseException:
            db.rollback()
            raise


def provision(path: Path, card: Card, policy: Policy):
    """Trusted provisioning once per new, dedicated key on a private local disk."""
    path = path.absolute()
    os.close(os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600))
    with transaction(path) as db:
        db.execute("""CREATE TABLE ledger(
            id INTEGER PRIMARY KEY CHECK(id=1), binding BLOB NOT NULL,
            initial INTEGER NOT NULL, extension INTEGER NOT NULL,
            lead INTEGER NOT NULL, ttl INTEGER NOT NULL,
            status TEXT NOT NULL CHECK(status IN ('open','reserved','revoked')),
            session INTEGER NOT NULL, seq INTEGER NOT NULL, deadline BLOB NOT NULL,
            challenge BLOB, issued_ns INTEGER)""")
        db.execute("""INSERT INTO ledger VALUES
                      (1, ?, ?, ?, ?, ?, 'open', 0, 0, zeroblob(8), NULL, NULL)""",
                   (card.binding(), policy.initial, policy.extension,
                    policy.lead, policy.report_ttl_ns))


def _fresh(row):
    if not 0 <= time.time_ns() - row["issued_ns"] < row["ttl"]:
        raise Denied("expired challenge or clock regression")


def _next(row, state, session, seq, deadline, age):
    if not (session >> 16 and session & 0xffff):
        raise Denied("zero epoch or generation")
    if state == READY:
        if session <= row["session"] or seq or deadline or age:
            raise Denied("admission requires a fresh, empty generation")
        return 0, row["initial"]
    # A signed report must confirm the last issued frame took effect.
    if (state != ACTIVE or session != row["session"] or seq != row["seq"]
            or deadline != int.from_bytes(row["deadline"], "big")):
        raise Denied("no matching live predecessor")
    if not MIN_LEFT <= deadline - age <= row["lead"]:
        raise Denied("outside the renewal window")
    proposed = deadline + row["extension"]
    if seq == 0xffffffff or proposed >= 2**64 or proposed - age > HORIZON:
        raise Denied("counter or horizon exhausted")
    return seq + 1, proposed


@dataclass(frozen=True)
class Issuer:
    ledger: Path
    card: Card
    sealer: Path

    def _read(self, db, status):
        row = db.execute("SELECT * FROM ledger WHERE id=1").fetchone()
        if row is None or row["binding"] != self.card.binding() or row["status"] != status:
            raise Denied("ledger unavailable for this key or operation")
        return row

    def challenge(self) -> bytes:
        """Only the latest challenge can authorize one reservation."""
        with transaction(self.ledger.absolute()) as db:
            self._read(db, "open")
            nonce = secrets.token_bytes(32)
            db.execute("UPDATE ledger SET challenge=?, issued_ns=?", (nonce, time.time_ns()))
        return nonce

    def revoke(self):
        """Trusted administrative operation. Permanent for this ledger."""
        with transaction(self.ledger.absolute()) as db:
            changed = db.execute("""UPDATE ledger SET status='revoked', challenge=NULL
                                    WHERE id=1 AND binding=?""", (self.card.binding(),))
            if changed.rowcount != 1:
                raise Denied("card binding mismatch")

    def _seal(self, session, seq, previous, deadline):
        packet = struct.pack("<32s16sIIQQ", self.card.grant_key, self.card.device,
                             session, seq, previous, deadline)
        return subprocess.run([self.sealer.absolute()], input=packet, stdout=subprocess.PIPE,
                              check=True, timeout=5).stdout

    def issue(self, report: bytes) -> bytes:
        """Return a newly authorized frame only after both commits succeed."""
        if type(report) is not bytes or len(report) != REPORT.size + 32:
            raise Denied("invalid report length")
        body, tag = report[:-32], report[-32:]
        expected = hmac.digest(self.card.report_key, DOMAIN + body, "sha256")
        if not hmac.compare_digest(tag, expected):
            raise Denied("invalid device report")
        challenge, device, state, session, seq, deadline, age = REPORT.unpack(body)

        # Consume this nonce durably before any invocation of the sealer.
        # Only this invocation can finish a reservation. Never resume it.
        path = self.ledger.absolute()
        with transaction(path) as db:
            row = self._read(db, "open")
            if device != self.card.device or challenge != row["challenge"]:
                raise Denied("wrong device or stale challenge")
            _fresh(row)
            new_seq, proposed = _next(row, state, session, seq, deadline, age)
            db.execute("""UPDATE ledger SET status='reserved', challenge=NULL,
                          session=?, seq=?, deadline=?""",
                       (session, new_seq, proposed.to_bytes(8, "big")))

        # Revocation can commit here. A crash leaves the key blocked.
        wire = self._seal(session, new_seq, deadline, proposed)
        if len(wire) != 320:
            raise Denied("incomplete seal")
        with transaction(path) as db:
            row = self._read(db, "reserved")
            _fresh(row)
            db.execute("UPDATE ledger SET status='open', issued_ns=NULL")
        return wire
