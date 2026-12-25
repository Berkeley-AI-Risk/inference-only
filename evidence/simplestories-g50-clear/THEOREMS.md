# What happens to an outstanding read when CLEAR arrives?

The guarded four-bank SimpleStories-V2-5M core can accept CLEAR while a STEP
is waiting for a key/value (K/V) read. The read still has to retire. In the
case proved here, **the old word reaches the response FIFO, but neither cache
payload path accepts it**. Attention receives a fault-marked cancellation
with zero data. The proof tracks validity and ownership even when the original
word itself is zero.

All three results concern the source RTL machine `SV::G50-CANDIDATE-BOARD-FSM`.
The first two are implications for every execution satisfying their hypotheses.
The third establishes one execution from fixed inputs and initial storage.

| Question | Start in the ACL2 books |
| --- | --- |
| What follows from an isolated read and timely service? | [`D491-G50-SINGLE-READ-BUSY-CLEAR-DRAIN`](books/drain.lisp) |
| What history from reset establishes the starting state? | [`Z641-RAW-ISSUE-FROM-RESET` and `Z641-G50-DRAIN-FROM-RESET`](books/reset-to-drain.lisp) |
| Can serial input actually reach this sequence? | [`A644-SERIAL-RUN-COMPLETES`, `A644-UART-TO-MISS` and `A644-UART-TO-DRAIN`](books/uart-result.lisp) |

## Reading the timeline

Each clock number denotes the low-phase sample immediately before a rising
edge. Both core and application clocks rise together in the proof. The
[board](../../demos/simplestories-v2-5m/prebuilt/kv-protected-reset-guarded/README.md)
runs the core at 25 MHz and the DDR application interface at 100 MHz.
The proof leaves that clock crossing open. The **raw** interface faces external memory. The
**typed** interface tracks the kind and epoch of a request on the core side.

Count offsets `k` from the accepted raw read. In the first two proofs, the
sample index is `base + 2k` in a single evaluation of the FSM. CLEAR is
accepted at `c`, and the backend samples the raw reply at `d`. The right-hand
column gives absolute clocks in the fixed UART run only.

| Offset | Event at the core | UART clock |
| --- | --- | ---: |
| `0` | The backend issues one raw K/V read. | 2,606,875 |
| `c` | CLEAR transfers with token zero and one read outstanding. The boundary changes epoch and marks cancellation pending. | 2,619,745 |
| `d` | The backend takes the error-free reply while cancellation is pending. | 2,622,000 |
| `d + 1` to `d + 3` | The backend, shared return register and application boundary pass the word into the FIFO with its original epoch and read kind. | 2,622,001–003 |
| `d + 4` to `d + 6` | The write pointer synchronizes and the destination prefetches the response. | 2,622,004–006 |
| `d + 7` | The FIFO pops. The typed reply transfers to the guard with fault set and all 256 payload bits zero. The drain pulse is still low at this sample. | 2,622,007 |
| `d + 8` | Outstanding and pending are zero. The registered drain pulse is high. The cache discards the guard's zero word with the guard error bit clear. | 2,622,008 |
| `d + 9` | Attention accepts the cancellation with fault set and zero key, value and exponents. The attention timer is below its limit. | 2,622,009 |
| `d + 10` | Guard, cache and attention are idle. The drain pulse, both prefixes, guard validity, captured kind and attention range fault are zero. | 2,622,010 |

[`D491-NO-LIVE-REPLY`](books/drain.lisp) covers **every** offset from
`0` through `d + 9`, including the waits. The committed and pending payload
takes and the guard tag write stay low. The only valid cache response to
attention occurs at `d + 9`. See the [pin map](books/drain-clock.lisp) for
the correspondence between the ACL2 names and the RTL.

## 1. Conditions for the busy CLEAR result

[`D491-ORIGIN` and `D491-QUALIFIED`](books/drain.lisp) constrain the same
initial state and input history.

* **Prior traffic.** A STEP was accepted, a legal guard lookup missed, and
  the typed read was admitted with zero previously outstanding. The row and
  address match at issue. No reset, CLEAR or public result interrupts the
  STEP before issue. From typed admission up to issue there is no further
  admission, typed return or raw transfer.
* **State at issue.** The caller supplies the [initial invariant](books/drain-edge.lisp)
  only at offset zero. It includes one outstanding typed read, waiting
  owners, a registered backend command, a synchronized empty response FIFO
  and the initial timer values. [`D491-RUN-FROM-ISSUE`](books/drain-history.lisp)
  propagates the invariant by induction.
* **CLEAR framing.** At `c − 1` the bridge is waiting for a result, with no
  result or pending CLEAR. It has the CLEAR opcode, token zero and a valid
  final byte matching the accumulated CRC. [`D491-BUSY-CLEAR-ACCEPTED`](books/drain-history.lisp)
  derives acceptance at `c`. Earlier serial decoding is outside this argument.
* **Service through `d + 9`.** [`D491-WINDOW`](books/drain-history.lisp)
  requires READY at issue, one response at `d` and no other CLEAR pulse.
  [`D491-SERVICE` and `D491-CONFIG`](books/drain-edge.lisp) constrain reset,
  locks, competing queues, epoch headroom, fault signals and data format.
  These include ongoing internal conditions on the FIFO, clock crossings,
  authentication, cache and attention. The word may be any 256-bit value
  for rows 0–7. Row 8 requires zero padding above bit 15. Relating that word
  to prior writes at the address is a separate obligation.

The [deadline budget](books/drain-history.lisp) uses natural numbers. Let
`g0`, `b0` and `a0` be the guard, backend and attention ages at raw issue.

```text
0 < c < d
g0 + d + 8 < 49,999,999       b0 < 49,999,999
a0 + c <= 40,000,000          d + 9 <= c + 40,000,000
```

CLEAR resets the attention counter. Its age at cancellation is `d + 8 − c`,
so the latest sample allowed by attention is `d = c + 39,999,991`. The
other bounds still apply. `D491-G50-EXPIRED-HANDSHAKE` shows why timing
matters. Under its release, lock, drain-state, valid-response, no-terminal
and no-CLEAR conditions, an age of at least 40,000,000 permits a handshake
that also sets the range fault.

## 2. Deriving the issue state from reset

[`Z641-HISTORY`](books/reset-to-drain.lisp) starts from arbitrary FSM state.
Reset is low for the first low/rise pair and released at phase 2. Operating
clock `i` starts at phase `2 + 2i`. Earlier reads and writes are allowed.
The [traffic counts](books/reset-counts.lisp) and [ownership records](books/reset-owners.lisp)
must show legal transfers, completed release, no outstanding work at selection,
no FIFO pushes or CLEAR in the preceding two clocks and no pops in the
preceding three.

The caller also identifies an accepted STEP and an [isolated launch](books/read-launch.lisp).
If the cache accepts the attention request at operating clock `n`, the guard
miss is at `n + 1` and typed admission at `n + 2`. The history checks the
matching descriptor at `n + 6`, shared admission at `n + 7`, the queued
address at `n + 8` and UART and shell readiness at `n + 9`.

`Z641-RAW-ISSUE-FROM-RESET` derives the origin and initial invariant at
`n + 9` for any reply word. The guard age is 6, the backend age is 0 and the
attention age comes from the actual counter. This establishes a pending
command before any future service assumption. `Z641-G50-DRAIN-FROM-RESET`
adds the format, budget and service window and invokes the busy CLEAR theorem
to prove the raw transfer and the subsequent timeline.

**Reset binding.** The guard reset aliases the top-level input `reset_n_i`.
An earlier scan predicate demanded a 1 from the FSM output map, where this
name is absent and the lookup yields X. That premise was unsatisfiable.
[The corrected book](books/issue-labels.lisp) checks the alias and absence
during certification. `Z641-SCAN` uses `Z641-LABEL-EDGEP` to read the input,
with reset held across the rise and checked again at the next low phase.
The correction changes the proof binding without changing the RTL.

## 3. One execution driven by serial RX

[`A644-INPUT` and `A644-RX`](books/uart-machine.lisp) fix the ROM inputs and
serial waveform. All 2,417 state entries start at zero. Clock 0 samples reset.
Clock 1 releases reset and asserts model lock. Each byte has a low start bit,
eight data bits least significant first and a high stop bit, at 217 clocks
per bit. The start times are fixed independently of the observed acceptances.

| Command | Frame bytes in hex | First start bit | Accepted |
| --- | --- | ---: | ---: |
| APPEND 23 | `A5 00 17 00 8D` | 64 | 10,809 |
| STEP | `A5 01 00 00 DA` | 24,064 | 34,809 |
| STEP | `A5 01 00 00 DA` | 2,500,000 | 2,510,745 |
| CLEAR | `A5 02 00 00 67` | 2,609,000 | 2,619,745 |

The first STEP produces a valid result with token 15 at clock 2,430,634.
The second reaches cache acceptance at 2,606,866, a legal miss at 2,606,867
and a typed read of row 0 at word address 227072 at 2,606,868. At raw issue
the epoch is 0, the FIFO pointer is 6 and the attention age is 589. The
timeline above uses `c = 12,870` and `d = 15,125`.

[`A644-TRANSACTION`](books/uart-machine.lisp) models an always-ready,
error-free endpoint. Model words 0–227061 are fixed. K/V words 227072–448255
start at zero and retain writes. Reads normally return on the next clock.
For a K/V read accepted during clocks 2,500,000–2,621,998 the endpoint saves
the word at acceptance and returns it at 2,622,000. This delay creates the
overlap with CLEAR. A competing request during the hold, missing delayed
read, invalid transaction or fail-closed indication stops the run.

[`A644-SERIAL-RUN-COMPLETES`](books/uart-result.lisp) proves a ground
equality with no hypotheses. All 2,622,011 clocks complete from the specified
origin. [`A644-JOIN`](books/uart-bridge.lisp) combines 15 proved checkpoint
equalities. [`A644-EVERY-CLOCK`](books/uart-result.lisp) quantifies over
clock indices in that one execution. A failed check would persist through
the end.

The [bridge lemmas](books/uart-bridge.lisp) relate the two state transitions
per clock and the 238 selected low-phase observations to the FSM. The UART
proof checks the launch, station, snapshot and handshake predicates directly
on those streamed observations. Each observation list starts at its current
sample, so the local base `−2k` puts that sample at index zero. The books
do not prove a reindexing of the complete `Z641-HISTORY` and `D491-WINDOW`
lists or use the run as a formal instantiation of the two universal theorems.

## Where the guarantees end

Settlement concerns the listed control and ownership signals. Inactive
storage can retain old bits. Later sessions, arbitrary command streams,
overlapping traffic, independent clocks, unrestricted backpressure and
late or faulty service need separate arguments. The result check for token
15 covers validity and value only. The proofs leave result acceptance,
UART transmission, model accuracy, boot, physical DDR behavior, synthesis
equivalence and FPGA timing outside their scope.
