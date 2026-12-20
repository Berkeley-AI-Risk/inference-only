# What a successful STEP does on guarded SimpleStories

When the serial bridge has a result ready to send, **which request does
it answer, which tokens did the hardware replay, and which token will
the host receive?** The [service theorem](books/service-uart-final.lisp)
answers these questions on one execution of the reset-guarded four-bank
[SimpleStories-V2-5M greedy RTL](../../demos/simplestories-v2-5m/prebuilt/kv-protected-reset-guarded/README.md).
Its ACL2 name is
`SV::FQ684-G50-EVERY-SUCCESSFUL-STEP-REFINES-THE-INFERENCE-SERVICE`.

Suppose the visible tape at the start of the request is a list of tokens
`xs`. Let `b` be the number of positions already retired since the last
clear or reset. A position retires when the final layer commits with the
required engine state and matching prefixes. Let `w` be the token offered
by the physical winner selector. Under the conditions below, the theorem
gives the following account.

1. An earlier accepted UART STEP took the idle shell into replay. There
   was at least one outstanding position, so `b < len(xs)`.
2. The tape read addresses were exactly `b` through `len(xs) - 1`, in order.
   The RAM words and the embedding unit's accepted inputs were both
   `xs[b:]`, including duplicates. By delivery all these positions had
   retired.
3. The selector produced a single accepted result, and the hardware
   appended that token once. The visible tape and the service model's
   list both became `xs + [w]`. The bridge captured the same token.
4. Over 10,855 further qualified clocks the TX pad sends the complete
   reply waveform, including framing and CRC. Decoding yields `w`.
   The transmitter and queue finish idle.

For example, if the entry tape is `[A, B, B]` and one position has
retired, the read sequence must be addresses 1 and 2. Reading address 1
twice would supply the right *values* but violate the address result.
This illustrates why the proof tracks both histories.

## What the result assumes

The outputs are computed by `SV::G50-CANDIDATE-BOARD-FSM` from the input
environments and initial state. The history starts with the specified
board and UART resets. RAM may start with arbitrary contents. Clocks
follow the guarded low, rise, low sample pattern without active override
tests. The relevant control signals, enabled data and accepted tokens must
be defined at their RTL widths. See the [clock contract](books/step-reachability-edge.lisp),
[reset and UART history](books/service-uart-transaction.lisp) and
[winner conditions](books/service-winner-edge.lisp).

A successful observation means a [deliverable or captured result](books/service-uart-result.lisp).
The waiting bridge must have the appropriate live, locked and fault-free
state and no overriding queued CLEAR. A received byte alone does not imply
an accepted command. The theorem also needs a qualified UART window for
the wire guarantee. A reset can interrupt transmission.

The theorem is conditional on success. It gives no deadline or guarantee
that a request succeeds. It connects the reply to the hardware's chosen
winner. It leaves open whether that winner is mathematically correct for
the model, whether the K/V data are correct, and whether every hardware
operation serves inference. The model does not establish the physical
clock crossing, bitstream equivalence or behavior under a hardware
modification. See the [whole-device argument](../../docs/FORMAL-ARGUMENT.md)
and the [separate cancellation result](../simplestories-g50-clear/THEOREMS.md).

## How the proof fits together

| Question | Where to look | Books | Checked names |
| --- | --- | ---: | ---: |
| What prevents the tape count from changing during replay? | [STEP interval](books/step-tape-interval.lisp) and [retirement](books/step-tape-retirement.lisp) | 4 | 17 |
| When does replay reach the last position? | [Tail comparison](books/replay-tail.lisp) | 4 | 13 |
| Why does an admitted STEP from a reset history have work to do? | [Reachability](books/step-reachability-tail.lisp) | 6 | 21 |
| How does one request own the reads, write and serial reply? | [Service history](books/service-uart-transaction.lisp), [read transcript](books/service-transcript.lisp), [embedding handshakes](books/service-embed-history.lisp) and [reply](books/service-uart-final.lisp) | 29 | 110 |

The service model updates a list from command acceptance, resets and
observed completions. An independent [RAM history](books/service-ram-history.lisp)
tracks writes to individual slots. Their visible prefixes agree. The
proof also handles [interrupted jobs](books/service-uart-exits.lisp),
[distinct replies](books/service-uart-distinct.lisp) and
[writes coinciding with faults](books/service-fault-write.lisp).
Some internal RAM words can remain after CLEAR.

[Replay the proof](REPLAY.md) · [Certification report](CERTIFICATION.json) ·
[All 161 event names](events.json) ·
[Complete dependency order](history-order.txt)
