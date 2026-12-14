# What enforces the token service

## Application interface

The [card](rtl/q533_card.sv) contains four [die instances](rtl/q533_die.sv), a [package controller](rtl/q533_service.sv) and the authenticated transport. One session has one sequence. Every application command is sampled only on a ready edge. The command word has no address, instruction, model, sampling parameter or arithmetic mode field.

| Operation | Accepted operands | What can be observed |
| --- | --- | --- |
| APPEND | One ID from 0 through 151,935 | If no token is pending, queue the ID. Otherwise process the pending token and queue the supplied one, suppressing the intermediate prediction. |
| STEP | Zero payload with a token pending | Consume the pending token. Hold one greedy token for the recipient, then use that same token as the default input. |
| CLEAR | Unconditional, including under stall | Withdraw publication, invalidate the session and keep erasing while asserted. |
| Reserved or malformed command | None | A bad transfer on a ready edge trips the controller. Off-ready commands have no effect. |

A session may cover at most 4,096 positions. A second APPEND at the last available position cannot leave an unprocessable token. The package rejects that command. All four dies must finish and agree on a valid token. Every die computes an independent local winner, verifies the other three authenticated winners and compares score and global token ID. A timeout is not a successful inference. A missing response can stall progress until the lease expires.

## Trust and observation

| Boundary | What is enforced or assumed |
| --- | --- |
| Configuration | The W8 image SHA-256, layout SHA-256, card ID and expected algorithm are immutable within a build. The [image preparer](scripts/image.py) checks the original file and layout before transforming them. Rank-specific keying, ROM initialization and correct binding of the admitted image are provisioning responsibilities. There is no on-chip SHA-256 pass over the entire image. |
| Authority | The [admission engine](transport/q533_admission.sv) authenticates a grant for this model, layout, card, epoch and generation. An unsigned host message cannot directly set permit. The authority must issue only one encrypted grant per key and session. Active lifetime is in running core clocks, including stalls. |
| Keys | Every key used by these experiments is public and reproducible. Anyone with the demonstration keys can forge data and grants. A deployment would need inaccessible keys, distinct across roles and cards, distinct immutable page keys per rank and image, private key installation and a protected grant issuer. Changing the model under an existing key is outside the design. |
| Boot | At least one qualified power-on reset edge precedes service. A trusted source supplies a fresh 16-bit epoch on each cold boot under the same keys. It must rekey or retire before wrap. An untrusted reset must use CLEAR. The 16-bit generation cannot wrap into a valid service under the same epoch. The package controls, clock and immutable on-die state are trusted. |
| External memory | No operation writes a weight. All weight pages, including resident ciphertext and the embedding, pass tag verification. K/V writes contain sealed records from the current QKV calculation. For a given session, layer, head, K or V type and position, that write occurs once. Old-session substitutions and identity changes fail. Returning exactly the requested immutable page again is harmless. |
| Peer traffic | Each receiver derives its expected source, destination, layer, position, kind and ordinal. Collective payloads travel as ciphertext. Package control signals such as start, retire, unanimity and fault are trusted wires inside the boundary. |
| Leakage | A memory observer sees request addresses, timing, lengths and ciphertext. The embedding page identifies a pair of possible token IDs. The design provides no access-pattern hiding, physical tamper protection or side-channel proof. Untrusted memories and links can deny service. |

Trust in the prepared image and secret keys matters to inference-only status. The demo is a functional experiment with fixed hardware controls. Its public cryptographic fixtures are unsuitable for a hostile deployment. Neither finite simulations nor component SAT checks establish a universal theorem about the card.

## Abort and erasure

On loss of permission, the controller and arithmetic stop releasing data. New admission requires 4,096 uninterrupted cooldown clocks. The actual erase address advances independently of the cooldown. Held or repeated untrusted resets cannot pin the weight rings and activation stores at address zero. A subsequent grant starts a fresh sequence. [Attention erasure](scrub/README.md) includes stalled arithmetic pipelines and memory. The [prefetch check](prefetch/tests/README.md) tests both word parity and wipe coverage. The [vector test](vector/README.md) checks all vector stores. For the vector sweep, every concrete 9-bit initial value covers all 512 entries. A four-state simulation with an unknown initial address need not resolve that value. The four-state test of the attention reset is scoped to the components listed there.

The erasure claim covers the specified accessible state and tested storage. It does not include every invalidated ciphertext, tag, address, immutable ROM, fixed key or external copy. Reset requires a running clock. The system lacks a physical remanence measurement and a proof against arbitrary internal faults. For example, single parity bits do not detect all multibit changes, and the separate controller erase address can itself be faulted.

## Negative tests

| Test layer | Specific controls | Evidence |
| --- | --- | --- |
| Grant and record | Session and role binding, invalid grant, lease expiry, replay, wrap, tag and check damage, interrupted and stalled AES | [Admission and transport](transport/README.md), [striped exchange](transport/striped/README.md) |
| Real controller, synthetic rank pins | Reserved operations, bounds, consensus, faulty or missing die, stalled result, suppression, full context, sustained reset and regrant | [Driver](sim/service.cpp), [receipt](evidence/service.txt) |
| Timing-aware memory | Address, type, ordering, empty queue, returned error, absent record, canceled transfer, damaged embedding | [Memory checks](memory/README.md) |
| Numerical units | Arithmetic comparisons, injected failures, nonfinite values, erasure after interruption | [Vector checks](vector/experimental/README.md), [attention checks](scrub/README.md) |
| All four instantiated dies | Bad grant, corrupt embedding, altered projection address, one ciphertext-bit error on a nonresident weight, modified K/V, stale K/V from the previous epoch, duplicate grant, revoke, CLEAR and cold reset with a history write pending | [Card harness](sim/card.cpp), [campaign](sim/faults.sh), [results](evidence/faults.txt) |

The four-die harness injects reset and revocation one clock after the first accepted history write on rank 1. The command-level tests separately exercise the commit and held-output edges. A fault trial must never expose a token. The integrated memory trials require a fault and a clean cooldown. The reset trials also retry the original grant and require rejection. More detailed denial-of-service, physical, cryptographic and power-up assumptions are part of the boundary above.

### Interpreting the full-card receipt

The injection clock is the simulated clock index before the attacked edge. The blocked count follows the edge that exposed the fault or removed permission. On a bad embedding, the driver changed beat zero at 4,266. The final beat arrived at 4,410. The fault was visible at 4,415. The weight test changes lane 17 of rank 3 at nonresident payload address 1,311. In this case the last beat arrived at 6,715 and the fault was visible at 6,719. Both finite tests bound detection to 128 clocks **after the final beat** and 1,024 clocks after injection. If external memory withholds a required beat indefinitely, these response-time bounds no longer apply.

The stale K/V control substitutes an intact, previously authenticated K0 record from a different boot epoch at the same logical address. Its address echo is still correct. The clear and cold reset cases present the previous grant only after the complete erase cooldown. The other tests do not attempt that second grant, which is why their rejected_old_grant field is zero. The fault driver and the performance driver share the same RTL. The test uses demonstration keys and trusted input sequencing.
