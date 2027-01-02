# Controls in the Ergo die

This page says what each control does and where it stops. Most are in [`ergo_controls.sv`](rtl/ergo_controls.sv). Three of them depend on secrets that this release replaces with test values. The [main page](README.md#two-kinds-of-protection) says which.

## 1. Before the die runs

1. **Erase.** The die clears its keys and working memory, with [a few exceptions](LIMITS.md#what-stays-after-an-erase).
2. **Check the fingerprint table.** The die hashes the table in blocks. Each block must match a digest in its built-in ROM. No weight key is made until every block has matched.
3. **Check the layout.** [`ergo_layout_bind`](rtl/ergo_layout_bind.sv) hashes the loaded schedule, the address range for attention rows, the context limit and the protection settings. The result must equal the approved layout. The check repeats while the die runs.
4. **Make the weight key.** [`ergo_wkey_kdf`](rtl/ergo_wkey_kdf.sv) mixes the board's key and salt with the model, the layout, the table digests and the build settings. A build with the page check or the layout check off, or with test links, gets a different key. Other settings, such as the link share check and the token rate, don't change the key.
5. **Link** with both neighbors in the ring.
6. **Get a lease** from the authority.

The board must wait for the running signal. The die checks readiness at `PIN_RUN_AT`. If startup fails, the die signals a fault and the board must end the session before retrying.

## 2. How the controls connect

The datapath runs only while the die has a checked table, keys, links, a lease and no fault. The main decisions are carried on two wires with opposite values. The source computes them separately, from partly shared inputs. A unit acts only when both agree. If they contradict each other, the die closes and records a fault.

When a session ends, the die stops releasing tokens and issuing memory requests. With the clock running it erases selected state. [Some activation words and token numbers](LIMITS.md#what-stays-after-an-erase) can remain in storage after the die marks them empty. The other dies aren't told. They stop when its frames stop arriving.

## 3. Weight pages

A page's number holds the die's place in the ring, the lane and the page index. The number is part of the page's encryption and of its fingerprint, so a valid page can't be moved to another place.

[`ergo_page_audit.sv`](rtl/ergo_page_audit.sv) computes the fingerprints. It hashes each lane's page with SHA-256, then hashes the 128 results for one index into one value. It compares that value with the table twice, in different clocks. [`ergo_stream_lane_open.sv`](rtl/ergo_stream_lane_open.sv) holds the decrypted words until the tag and the fingerprint have both passed.

- An altered, repeated or reordered page ends the session.
- A page that never arrives stalls the die. The die releases nothing while it waits, but it doesn't end the session by itself.
- Whoever sets the built-in digests decides which weights can run.
- The check runs as a page is read. It doesn't detect a bit that changes later inside the chip.

## 4. Permission and stopping

**Leases.** For each lease the die draws a secret and shows a challenge made from it. The authority answers with a tag tied to that challenge, the model, the layout and the fingerprint table. By default a lease covers up to 1,048,576 tokens and 2^40 clocks. The die can store two. The `live` pin stops the die, and can't start it without a lease. The authority can't tell one die from another. The exchange uses X25519, which a large quantum computer could break.

In a test build the authority's private key is published. The secret comes from the board's seed, so the same challenge returns after a reset with the same seed, and an old answer works again. In a non-test build the slot for the authority's key holds zero, and the die refuses zero.

**Token rate.** After releasing a token the die waits a fixed minimum number of clocks before it can release another. The board supplies the clock, and the on-chip reference that should check it is only a model here.

**Pins.** One output reports that the session has ended. It gives no reason. A fault, an expired lease and a late start look the same. The two outputs `run_enable` and `zeroize` change only at fixed clocks or when the session ends. Other outputs do show progress ([list](LIMITS.md#what-an-observer-can-learn)).

**Fault count.** [`ergo_fault_counter`](rtl/ergo_fault_counter.sv) counts faults across restarts. There are two limits:

- After 16 internal faults the die stops for good.
- Failed data checks have their own count. It rises to 255, and then the die stops for good.

After the first few faults the die also waits before it tries again. A reset or power loss during an open session counts as an internal fault, so the board should lower `live` and let the die finish first. The permanent memory for the counts is only a model here.

This means that whoever controls the board can always stop the die, and can stop it for good.

## 5. Writes to memory

The die has one path that writes to memory. It carries encrypted attention rows, and the address must be inside a range fixed at build time. [`ergo_kv_path`](rtl/ergo_kv_path.sv) checks this in the circuit and with assertions in simulation. [`check_no_weight_write.py`](sim/check_no_weight_write.py) checks the source for any other path.

## 6. Links between dies

**Keys.** [`ergo_link_pqc`](rtl/ergo_link_pqc.sv) combines ML-KEM-1024 with X25519. The circuit tests its own ML-KEM unit when it powers on. **In this release the identities are [published](copied/hardened/link_emulation_identity.svh), so anyone who drives the link pins can play the other seven dies.** They can then send this die any activations they like. The weights the die uses still have to pass the page check. The link keys also repeat after a reset with the same seed.

**Frames.** Each frame is encrypted with AES-256-GCM. Its one-time number comes from the session, position, layer and stage. The die refuses an exact repeat. Going back to an earlier position starts a new link session with new numbers.

**Finishing together.** The input `col_commit` tells a die that all eight have finished an exchange. Holding it back delays the exchange. After 65,536 clocks the die ends the session with a fault.

**Results passed along the ring.** A die forwards its neighbor's data. To stop it from altering that data, each die first commits to its own part. [`link_share_bind_ov`](rtl/link_share_bind_ov.sv) then checks what arrives against the commitment. If the link keys are secret, this catches a single die that alters the data it passes on. With the published keys here, it doesn't stop whoever drives the link pins. It also doesn't stop a die from reporting a wrong result of its own, or two dishonest dies that control both ways around the ring.

## 7. Faults inside the chip

In the source, most state codes, counters and decisions above have a second copy, or a code that makes a single changed bit visible. This holds on a chip only if the design tools keep both copies, which needs [these settings and a count](copies/README.md). The tests include single-bit upsets. This doesn't show that the die resists a deliberate attack with a laser or a voltage or clock glitch.
