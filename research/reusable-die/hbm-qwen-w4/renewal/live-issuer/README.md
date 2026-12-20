# Just-in-time authorization for one renewable W4 card

[The issuer](live_issuer.py) uses a fresh authenticated device report for
each decision. In the [eight-token trial](../eight/README.md) schedule,
it can issue a renewal at age 750,000, when the deadline is 800,000.
It needs another report showing that the card accepted that renewal
and reached age 1,750,000 before issuing the next one. A client cannot
obtain the entire chain from a single observation.

This is a software prototype with a simulated reporting device. The card
still consumes the [existing 320-byte grant](../README.md#wire-format-and-acceptance).
The reporting channel and trusted time source are deployment requirements.
The released RTL has no such authenticated reporting endpoint.

## Run the checks

From this directory, with Python 3.12, a C++17 compiler, pkg-config
and OpenSSL 3 development files, run

```sh
python3.12 -I -S -B test_issuer.py
```

[The tests](test_issuer.py) build the [sealing adapter](seal.cpp) in a
temporary directory. They run the [existing OpenSSL fixture](../issuer.hpp)
with disposable inputs. No model weights or hardware are required.

* Admission and four successive decisions produce 1,600 bytes with
  SHA-256 `6d5b13c7eec8a82a6032776ba464adfdd1065b6cb5d6ce3b12f4013fe62e376f`,
  matching the [renewed simulator input](../eight/inputs.json).
* Independent processes competing for the same authorization produce
  one winner. A process that exits after sealing leaves its key blocked.
* The checks exercise replaced and timed-out challenges, report fields,
  card and key identity, sequence and deadline limits, early and late
  requests, stale predecessors, revocation during sealing and persistence
  after reopening the ledger.

This replays the issuer side of that schedule. The trained simulation
used precomputed frames. These checks do not measure device reporting,
storage or transport latency against the simulated renewal window.

## Request and decision

Provision exactly once per dedicated key, in a trusted private directory.
The operator supplies the 16-byte card identifier and 32-byte grant key
in the same little-endian register order as the W4 fixture, an independent
32-byte reporting key and a fixed policy. Provisioning is the operator's
decision to authorize this card for this fixed model and layout until
revocation. The issuer derives all deadlines. The caller supplies none
of the proposed grant terms.

1. `challenge()` returns 32 random bytes and replaces any unanswered
   challenge. Send it to a trusted card monitor.
2. The monitor samples the hardware after receiving the challenge and
   authenticates the sample. It reports READY only for an empty generation
   awaiting admission, and ACTIVE only for a live renewable session with
   a verified current grant. An untrusted host must never choose those
   fields. The test stand-in is `attest` in the test file.
3. `issue(report)` checks the report, reserves the next grant, seals it
   and returns the wire image after a second authorization check. Forward
   that image once to the existing grant port. The next report confirms
   acceptance. If delivery is uncertain, do not send a duplicate. A fresh
   generation may be needed.
4. `revoke()` is a trusted administrative command. It blocks all future
   issuance, including new sessions, for this ledger. Operators must
   verify that the call committed. Send the separate trusted hardware
   revoke signal for immediate interruption.

The report body uses fixed-width big-endian fields. The device identifier
is copied as 16 opaque bytes. Append the 32-byte HMAC-SHA-256 of
`b"W4-renewable-report-v1\0" + body` using the reporting key. The
domain ends with a single zero byte.

| Bytes | Field |
| --- | --- |
| 0–31 | Latest challenge |
| 32–47 | Card identifier |
| 48 | State, 0 for READY or 1 for ACTIVE |
| 49–52 | Boot epoch and generation as one unsigned session ID |
| 53–56 | Last accepted sequence |
| 57–64 | Current absolute deadline |
| 65–72 | Running clocks since admission |

READY requires a strictly higher session with nonzero epoch and generation
and three trailing fields of zero. ACTIVE requires the exact session,
sequence and deadline previously issued. The check uses the issuer's
clock to reject stale challenges before reservation and before committing
release. The test's ten-second timeout is a software fixture setting.

## What remains authorized when issuance stops

Let `L` be the maximum lead, `E` the extension and `I` the initial
duration, in card clocks. A renewal requires between 28 and `L` clocks
remaining at the authenticated sample. The 28-clock minimum accounts
only for the controller's tested verification path. Allow additional
transport and scheduling margin in a deployment.

* The issuer sets the next deadline to the previous deadline plus `E`.
  It is at most `L + E` clocks beyond the sample. Both `E` and `I`
  must exceed `L`, so the next renewal requires further device progress.
* After revocation commits, previously released frames may still be in
  transit. With one monotone card session at a time and authentic samples,
  at most `max(I, L + E)` **running clocks** remain authorized, including
  such frames. The policy caps this bound at 3,600,000,000,000 clocks.
  The test uses `I=800000`, `L=50000`, `E=1000000`, giving 1,050,000
  clocks. This bound does not limit wall time before a delayed admission
  starts or while the device clock is stopped.

## Storage and trust assumptions

Cooperating issuer processes share one SQLite file on one trusted host.
Each decision uses a writer transaction. The first commit consumes the
challenge and reserves the session and sequence **before** sealing.
While reserved, further challenges and grants are blocked. Revocation
can still commit. The second transaction checks that the reservation
remains valid and the report is fresh. Its commit authorizes release.
If revocation wins first, the issuer discards the result. A crash, timeout
or error leaving a reservation outstanding requires retiring the key.
The prototype has no recovery operation that repeats a seal.

The service opens only an existing ledger. An independent copy, rollback
or second provisioning with the same key would violate the single-ledger
assumption. Protect the file and its journal, enforce exclusive provisioning
and rely on working local locks, durable commits and a trusted issuer
clock. Separate machines would need shared, strongly consistent storage
with rollback protection. The tests cover process loss on one host.
They do not cover power loss or distributed failover.

Keep the issuer, monitor, local sealer and administrative controls inside
the trusted boundary. Production use would also require protected per-card
keys, authenticated administration, a measured device reporting path,
fresh nonrepeating boot epochs and a live revocation channel. The example
passes synthetic keys to a child process over a local pipe and provides
no production key custody or network endpoint.
