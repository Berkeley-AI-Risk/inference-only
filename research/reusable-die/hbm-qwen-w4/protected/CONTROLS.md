# What protects a prediction?

This page covers the original grant controller. For in-session extensions,
see the [renewable grant protocol and trust boundary](../renewal/README.md).
The existing control receipts below belong to the original build.

A grant authorizes a fixed model and session for a limited number of running clocks. The [service](rtl/q533_service.sv) exposes one token stream. It has no host command for an address, an arithmetic operation, a sampling mode or a key. The [card](rtl/q533_card.sv) connects four dies to the same controller. All four must finish and agree on a valid token before publication.

| Command | Effect |
| --- | --- |
| APPEND | Queue one valid token ID. If one is pending, process it without publishing a prediction and queue the new ID. |
| STEP | Process the pending token and present one greedy prediction. Its ID becomes the pending input until processed or the session is invalidated. |
| CLEAR | Withdraw publication and invalidate the session, including during an output stall. |

A session can consume at most 4,096 positions. The controller accepts a command only when both `cmd_valid` and `cmd_ready` are high at the rising edge. A malformed command faults on that handshake. The separate CLEAR signal suppresses the handshake and invalidates the session even when the controller is busy. A stalled memory system can prevent progress. Grant expiry, revocation and reset all prevent publication.

## Four checks along the data path

1. **Weight and embedding contents.** An authenticated page must also match an independently provisioned SHA3-256 digest of its plaintext. The [page verifier](rtl/w4_digest.sv) selects the expected digest by page number. The 512 projection banks and four embedding banks reside within the trusted design. A public demonstration key alone cannot change the expected digest.
2. **Attention history.** Each die stores local commitments to the key and value vectors it created. The [history guards](rtl/w4_history_guard.sv) check retrieved records against these commitments as well as the authenticated transport. The die can load its own query while checking current records. Attention cannot start until verification finishes.
3. **Inter-die communication.** Each [sender](rtl/q533_exchange_striped.sv) can seal a completed row before it finishes the remaining rows. The receiver holds the resulting data provisionally. A [package comparator](rtl/w4_agree.sv) uses separate digest wires to compare received rows with the source's own view. Each die waits for agreement before using peer results. This check assumes trusted endpoints, comparator and digest wires.
4. **Key provisioning.** A [key ladder](rtl/w4_keys.sv) derives session keys for history and directed peer traffic from package secrets, session identity and a fresh sample. The [grant checker](rtl/q533_admission.sv) verifies the model, layout, device, epoch, generation and lifetime. The host cannot supply the root keys or select the boot epoch.

## What the simulator assumes

The [secure store](rtl/w4_secure_store.sv) is an unimplemented hard macro. A physical device needs a sealed identity, independent page keys for the approved image, a grant key, a secret for session derivation, closed debug and scan paths, a nonrepeating boot epoch and qualified entropy. The trusted installer must bind the model, digest ROMs and device credentials correctly. The issuer must authenticate the device and current session. Physical key distribution, entropy, persistent state and the integrity of internal logic and wiring remain assumptions.

All demonstration values in the [simulator](sim/) are public and predictable. Anyone can produce a demonstration grant. The speed tests use a single session each. The [restart fixture](sim/restart_vault.sv) changes its sample on each accepted request and changes the epoch after a power-on reset. This exercises the handshake and repetition monitor. It cannot demonstrate secure provisioning.

## What we tested

* The [ten full-card cases](evidence/controls.json) cover an invalid grant, a damaged embedding page, a damaged projection page, a changed response address, corrupt and stale history, revocation, CLEAR, power-on reset and a duplicate grant. The [driver](sim/restart.cpp) watches both clock edges for unsafe output. After admitted-session interruptions it checks that the memory interface stays quiet and that admission waits at least 4,096 clocks. CLEAR and power-on reset also test reuse of the old grant.
* An additional `+repeat` test deliberately repeats the key sample after a damaged page. The card stays locked out through 4,200 quiet clocks. This tests the repetition check separately from the ordinary restart cases.
* Two full-card runs change only the expected [weight digest](evidence/reject.txt) or [history commitment](evidence/history-reject.txt). The sealed data remains unchanged. The simulation must fail at the corresponding check before returning a prediction.
* The [peer test](tests/peer_probe.cpp) supplies delayed rows, skew and stalls. It compares 20,856 frames against OpenSSL and checks 27,808 digest views, bad tags, replay, wrong keys, authenticated inconsistencies and cancellation. The [history test](tests/history_probe.cpp) exercises all 54 record engines of one die and both guards, with stalls, replay, corruption, wipe and loss of enable. Its checked sink stands in for the attention arithmetic. The full-card runs include the actual arithmetic.

These are finite simulations. An inference-only theorem covering every input sequence on this card remains open. No test here establishes side-channel resistance, single-event fault tolerance or security of physical hardware.
