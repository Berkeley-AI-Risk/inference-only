# How much work fits in a Qwen3-8B grant?

This experiment uses the original nonrenewable card. To extend a live
session, use the [renewable controller and four-die build](../../renewal/README.md).
It repeats the same four-prediction schedule with an authenticated
extension during the fourth STEP. The [trained comparison](../../renewal/trained/README.md)
checks two actual predictions on the renewable four-die simulator with
and without a mid-STEP extension.

The [released grant](../inputs/grants.cpp) lasts **2,000,000 running core clocks**.
Starting with the [reported pair](../evidence/short.json), a fourth dependent
prediction cannot fit on the current memory model. The first two STEP latencies
consume 515,914 and 515,790 clocks. The [ordered weight queue](../MEMORY.md#weight-queue)
requires at least 493,008 clocks for each further STEP. The service processes
one command at a time.

```text
515,914 + 515,790 + 2 × 493,008 = 2,017,720 clocks
```

That already exceeds the grant by 17,720 clocks before charging the initial
APPEND, output transfers or any idle time. This bound holds the measured pair
fixed. The queue floor is an optimistic lower bound, so even a third prediction
within the grant needs a full-card demonstration.

## Run the controller experiment

From the parent `protected/` directory on a little-endian Unix host with
Python 3.10+, Verilator (tested with 5.050), make, a C++17 compiler and
OpenSSL 3 available through `pkg-config libcrypto`, run

```sh
python3 -I -S -B session/check.py
```

The [runner](check.py) checks the released RTL and memory model hashes,
validates the short-run record, recomputes the queue floor and builds in a
temporary directory. It needs no weights, network, GPU or board. The
[test](session.cpp) presents the original encrypted short grant to the
[service](../rtl/q533_service.sv), [admission controller](../rtl/q533_admission.sv)
and [record opener](../rtl/w4_record.sv). Each readmission uses the
[OpenSSL fixture](../inputs/oracle.hpp) with the next session generation.
It drives ordinary APPEND, STEP and output handshakes through the public
controller ports. No context is injected.

The controller, including grant verification and expiry, runs in Verilator.
The test supplies ready keys and models four agreeing dies. It supplies the
recorded first two tokens and delays, then synthetic token IDs 100 and 101
at the queue floor. The two-token prompt cases reuse the first two delays
as assumptions for prefill and prediction. Compute, memory, key derivation
and physical erasure are outside this test.

## Results

Elapsed clocks start with the first permitted cycle. Delivery requires
`out_valid && out_ready` at a rising edge. A stalled valid reply alone earns
no credit.

| Generation and workload | Grant | Elapsed to finish or expire | Delivered replies | Discarded work |
| --- | ---: | ---: | ---: | --- |
| 1. One APPEND, four STEP attempts | 2,000,000 | 2,000,000 | 3 | 475,244 clocks of STEP 4 |
| 2. Same schedule, longer grant | 2,100,000 | 2,017,765 | 4 | None |
| 3. Two APPENDs, one STEP, stalled through expiry | 1,031,708 | 1,031,708 | 0 | One completed reply |
| 4. Same prompt, transfer on the final edge | 1,031,708 | 1,031,708 | 1 | None |

The first two rows charge one clock for APPEND, eight stalled output clocks,
32 idle clocks after the first transfer and one clock per delivered reply.
The second row then idles for its remaining 82,235 clocks to force expiry.
The final two rows queue token 9707, process it without publication while
appending 11, then predict 358. The reply is valid for three clocks. On
the last permitted edge it can still transfer. After that edge the service
suppresses the reply even if the host becomes ready.

After expiry the test checks every address of the 4,096-clock scrub before
readmission. The next grant takes 27 clocks to admit. A cold run also has
one reset clock. These intervals precede the active budget. Resident fill
and external grant issuance or transport are excluded. Each first APPEND
after readmission sees position zero and no pending token from the old session.

## Session policy and limits

* Request enough clocks up front for prefill, dependent predictions, output
  handshakes, stalls and host delays. The first APPEND queues an input. Each
  additional APPEND processes the preceding one. A session can process at
  most 4,096 positions. The 2,100,000-clock example covers only the modeled
  schedule above. A service guarantee would require validated upper bounds.
* The lifetime is a nonzero unsigned 32-bit count. A continuously running
  1 GHz clock gives 2 ms for the fixture and at most 4.294967295 seconds for
  any grant. These are conditional conversions. Clock integrity and frequency
  matter for wall time. The [trust assumptions](../CONTROLS.md#what-the-simulator-assumes)
  include sealed identity and keys, a fresh boot epoch and entropy, and an
  issuer that authenticates the device and session. Fixture keys are public.
* There is no pause or renewal. Sending another grant while active invalidates
  the session. After expiry, wait for readiness, obtain a grant bound to the
  new generation and resubmit the prompt. Budget for rebuilding the context.
  Readmission requires a generation still available. At generation `0xffff`,
  invalidation [locks admission](../rtl/q533_admission.sv) until a trusted
  cold boot with a fresh epoch.
  The [version 2 protocol](../../renewal/README.md#wire-format-and-acceptance)
  permits live renewal when selected at admission. A version 1 session
  cannot switch protocols while running.

The [full-context STEP](../RESULTS.md#single-stream-decode) starts from
4,095 synthetic history positions. Fresh long-prompt latency and sustained
throughput with real dependent work, host delays and repeated admissions
remain unmeasured. The controller counts above do not establish model speed.
