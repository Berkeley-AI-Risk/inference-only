# Renew a Qwen3-8B grant without dropping context

> The published four-die Qwen3-8B experiment checks renewable grants in the package. That design has been superseded for future W4 development. The planned design moves admission and renewal checks into each die and uses the package only to carry messages. The issuer tests, controller proof and interruption simulations here cover the published design. They do not establish those properties for the planned design.

The protected four-die card can extend a **live, renewable session** while
a STEP is running or its reply is stalled. The issuer authorizes a new
deadline. The card checks the message while the old clock continues to
run. Success changes only the deadline and renewal sequence. The model,
generation, traffic keys, history commitments, pending token, position
and unpublished reply stay with the same computation.

In the [eight-prediction comparison](eight/README.md), the trained
Qwen3-8B card renewed its grant during predictions 2, 4, 6 and 8.
The full output sequence, all scores and each STEP duration matched
the uninterrupted run. Each of the four predictions spanned its
previous deadline.

The [original trained four-die comparison](trained/README.md) ran the renewable
card twice. Both runs returned `[11, 358]` from `9707`. All vocabulary
scores matched bit for bit when the grant was extended during the second
prediction. That prediction finished 231,706 clocks past the old deadline.

In the [trained cutoff tests](cutoff/README.md), the first two
renewals succeeded. Withholding renewal three or revoking permission
on its expected verdict edge stopped the sixth reply. Revocation at
the end of an output stall blocked transfer of a fifth reply that was
already visible. All three fresh sessions needed a new prompt.

The [controller proof](formal/README.md) covers arbitrary stalls and
renewal schedules. A revoke suppresses the current transfer. Expiry
allows the last authorized edge and blocks later output until a new
admission. The proof assumes a correct authentication verdict for claims
about who authorized a session.

A separate [issuer prototype](live-issuer/README.md) requires a fresh
authenticated report before releasing each extension. It reproduces all
five messages in the eight-prediction run with simulated reports. The
trained simulations use prepared messages.

The controller tests below use simulated compute responses and public
credentials. The [original protected benchmark](../protected/README.md)
remains tied to its nonrenewable build.

## Replay and build

Use a little-endian host with Python 3.12, Verilator, make, C++17,
OpenSSL 3 and `pkg-config libcrypto`. From this directory in the public
checkout, run the following commands. No board or model download is needed.

```sh
python3.12 -I -S -B stage.py --check
python3.12 -I -S -B check.py
```

For a faster iteration, `check.py --quick` omits the two multi-million-clock
schedules. With pyslang 12.2.0 and its backend installed, check the complete
four-die top and stage a copy for another build.

```sh
python3.12 -B stage.py --elaborate
build=$(mktemp -d)
python3.12 -I -S -B stage.py --out "$build/rtl"
```

When running these scripts outside the public repository, append
`--public-root /path/to/inference-only` to each Python command. The
[baseline checkout](https://github.com/Berkeley-AI-Risk/inference-only/tree/e229001456fee35835c1d41ec67920c6b5d27e93)
provides the same pinned inputs. [Staging](stage.py) verifies every
source in the original 67-entry manifest. It substitutes only
[admission](q533_admission.sv) and [service](q533_service.sv), checks their
[hashes](CONTROLLERS.sha256) and writes a fresh `sources.sha256`.
Use `sources.f` in the output directory with top `q533_card`. Supply the
qualified secure store and ROM inputs for any implementation. The original
benchmark scripts keep their original source pins.

## What changed in the experiment

Both runs start with a 2,000,000-clock version 2 grant. The host submits
one APPEND and requests four dependent predictions. The first two use
the recorded delays of 515,914 and 515,790 clocks and recorded IDs 11 and
358. The next two use optimistic 493,008-clock queue floors and synthetic
IDs 100 and 101. The test charges the same transfers, eight stall clocks
and 32 idle clocks in each run.

| During STEP 4 | Delivered | End of permission |
| --- | ---: | ---: |
| No renewal | 3 replies, then interruption | 2,000,000 |
| Request at age 1,900,000, verified at 1,900,027 | 4 replies by clock 2,017,765 | 2,100,000 |

[Recorded output](results.txt) includes the controller and elaboration
checks. The [test](test.cpp) also seals a synthetic position-zero K row
through a real record engine. After renewal during processing and another
during output backpressure, it opens the row using the retained key,
checks the plaintext and verifies the original SHA3 history commitment.
A separate run changes a bit between opening and comparison and observes
a guard fault. Expiry purges keys, the controller scrubs 4,096 addresses,
and fresh admission starts from position zero with a different key.

The [test top](renewal_test.sv) exposes internal signals only to the test.
It runs the service, key ladder, grant verifier, one row engine and one
history guard. It models the sealed store, all four prediction responses
and external storage. Full-card elaboration checks wiring, including all
eight history guards and 516 ROM bank bindings. The four-reply schedule
uses modeled timings. The separate two- and eight-prediction comparisons
ran the trained model. Physical timing, attack resistance and production
qualification remain open.

## Wire format and acceptance

The existing grant channel carries one 320-byte W4 record. Transfer
requires `grant_valid && grant_ready` on a rising edge. Send each record
once. Readiness means the input can be accepted. The host has no separate
success acknowledgment. The controller verifies one record at a time
and derives the expected renewal nonce from its own state.

| Encrypted plaintext bytes, little endian | Contents |
| --- | --- |
| 0–31 and 32–63 | Fixed model and layout digests from the protected design |
| 64–79 and 80–83 | Card identity and live session (boot epoch high, generation low) |
| 84–87 | Unsigned sequence, zero for admission and exactly one higher for each renewal |
| 88–91 | `0x00020001` for renewable greedy inference |
| 92–99 | Previous absolute deadline, zero at admission |
| 100–107 | New absolute deadline in running clocks from admission, unsigned 64-bit |
| 108–255 | Zero |

AES-256-GCM authenticates the W4 header and payload, including the
encrypted redundancy check. The existing source, destination and layer
constants are 3, 3 and 63. The initial header selects which format to
authenticate. Kind 13 admits version 2. Kind 14 extends it, with the
upper and lower sequence halves in the position and index fields.
Version 1 uses kind 15 and its original 32-bit lifetime and policy.
A version 1 session cannot be upgraded while active. Its duplicate grant
still invalidates the session. Sequence wrap is forbidden.

- The initial deadline is positive. Each renewal must name the current
  deadline and increase it. At acceptance of the authenticated verdict,
  the remaining horizon may be at most 3,600,000,000,000 running clocks.
  A late delivery cannot shift the authorized end. Time spent idle,
  stalled or verifying records counts. The 4,096-position limit stays fixed.
- Allow **at least 28 clocks remaining at the transfer edge** for the
  tested 27-clock verification path. Add margin for transport and stalls.
  A verdict on the final permitted edge loses to expiry. An existing
  reply may transfer on that last edge under the old permission. After
  expiry a fresh grant and prompt are required.
- A failed tag or policy check invalidates the session when detected.
  A malformed or replayed record cannot extend the session. A hostile
  host can interrupt service. CLEAR, revocation, reset and health faults
  take precedence over renewal. A coincident service fault keeps its
  fault indication through the trip. Only CLEAR, reset or fresh admission
  can clear the service latch. A terminal lock requires a trusted cold boot.

## Trust boundary

The [fixture issuer](issuer.hpp) is an in-memory simulator. It checks a
single monotone chain, including a conservative lower bound on active
age for the horizon check. Early delivery beyond that horizon invalidates
the session. In deployment, authenticate the device and live session,
use a separate grant key per card, and keep one durable, atomic sequence
ledger per key across issuer replicas and restarts. Reserve the nonce
before sealing, never re-encrypt different data under it and retire the
key before epoch reuse. See [NIST SP 800-38D, section 8](https://csrc.nist.gov/pubs/sp/800/38/d/final).
Use a fresh epoch on each cold boot. A cleared, expired or revoked
generation cannot regain its old context through this protocol.

One hour at exactly 1 GHz is a **per-verdict horizon**. An issuer must
withhold future authorizations until due and stop issuing them on
revocation. An issuer that hands out a chain in advance permits stockpiling.
The sealed store, authenticated issuer communication, trustworthy running
clock, continuous revocation path and physical protection remain deployment
assumptions. A stopped clock cannot measure elapsed wall time. The public
test keys and samples confer no real authorization.
