# When the renewable Qwen3-8B controller can release a reply

**A sampled revoke blocks the reply on that edge.** A grant that expires
normally can still deliver a queued reply on its last authorized edge.
A renewal verdict on that last edge cannot extend the session. After
either stop, output remains suppressed until a fresh admission. The new
session starts with empty service state and needs a new prompt.

These statements hold for the two [pinned controllers](INPUTS.sha256)
under the synchronous model below, across arbitrary numbers of clocks,
renewals and stalls. A reply transfers when `out_valid && out_ready`
on a rising edge. A receiver may already have seen a stalled reply
while it was valid. Revocation cannot recall previously exposed data.

## Replay

From this directory, with Python 3.12, Yosys and Icarus Verilog on PATH,
run the following command.

```sh
python3.12 -I -S -B check.py
```

[Recorded output](results.txt) includes all four proof results, three
satisfiable examples, and three simulation checks from one reset trace.
The replay checks the source hashes and runs both tools. Add
`--log-dir /path/to/new-directory` for full logs. The recorded versions
are Yosys 0.68+post with MiniSat and Icarus Verilog 13.0. Solver sizes
can depend on tool versions. No model files are needed.

## Proof

[The Yosys script](proof.ys) reads the original
[admission](../q533_admission.sv) and [service](../q533_service.sv) RTL.
It flattens the design and exposes internal wires as extra read-only
ports. The [monitor](checks.sv) decodes the opener payload, specifies
the admission and service rules and compares them with the RTL, including
the full 64-bit timer and 32-bit sequence. For the remaining authorization
horizon it checks a widened sum against the proposed deadline. The
implementation uses subtraction.

The four SAT queries establish safety by induction. Each failed proof
or timeout stops the replay.

| Query | Starting condition | Proved |
| --- | --- | --- |
| Base | Arbitrary registers, one edge with `por_n=0` | `reset_ok` and `invariant_ok` on the next frame |
| Step | `invariant_ok` | `invariant_ok` on the next frame |
| Gate | `invariant_ok` | `gate_ok` on the current frame |
| Transition | `invariant_ok` | `admission_ok` and `service_ok` on the next frame |

Only the first frame of the step and transition queries is constrained.
The invariant covers state encoding, complementary counters, lease
bounds, pending requests and the relation between pending tokens,
processing and queued replies. The base and step establish it on every
frame after reset. The transition monitor records expected values on the
first edge and compares the resulting registers in frame two.

* Permission requires an active session with age below its deadline,
  healthy controls and no rejected verdict. The output port carries zero
  whenever invalid. Link and die faults suppress publication.
* Every surviving active edge advances age by one, including idle,
  verification and stalled edges. An extension needs a pending renewable
  request, a matching opened record, the next sequence without wrap and
  the previous deadline. The deadline must increase and stay within
  3,600,000,000,000 running clocks of the new age. There is no extension
  on the old last edge.
* A stop enters scrub or terminal lock. Scrub starts at zero and reaches
  readiness after 4,096 uninterrupted sweep clocks. Entry to the checking
  state needs a grant transfer from ready. Only an accepted initial
  verdict can activate an inactive controller. The admission edge leaves
  service state empty. From there a legal APPEND is needed before a STEP
  can start. Only a retiring prediction can create a new valid reply.
* A successful renewal follows the usual service transition. A stalled
  reply retains its value while live. On expiry a service register can
  still hold data internally. The gate suppresses its output and the
  next non-live edge clears that state.

The last three SAT queries exhibit invariant states with a stalled
renewal, a revoked reply and a last-edge transfer. To check reachability
separately, the [simulation](witness.sv) starts at reset and traverses
three actual 4,096-edge scrub intervals. It exercises two live extensions,
a third verdict on the last edge, a revoke coinciding with a valid
verdict and a late record after expiry. The witness supplies synthetic
verdicts and predictions.

## Scope

The proof uses two-valued synchronous RTL and a sampled cold reset.
All external controls, grant inputs, output stalls, four-die responses
and [record opener outputs](record_boundary.sv) may vary independently
on every cycle. This includes arbitrary verdict timing. The claim about
authenticated permission relies on a correctly implemented opener and
trusted issuer. The proof checks how the controllers use the supplied
verdict, including payload validation. It does not verify cryptography,
key or memory erasure, model computation, physical timing or protection
against injected hardware faults. A reliable running clock, trusted
reset and epoch, key provisioning and delivery of revocation remain
[deployment assumptions](../README.md#trust-boundary). Stopping the
issuer alone allows outstanding grants to run to their deadlines.
