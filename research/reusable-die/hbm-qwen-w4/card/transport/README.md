# Authenticated transport and fixed-model admission

The card uses the same [record engine](w4_record.sv) for K/V history, inter-die packets and the grant that starts a session. Each of these three roles has a separate key. The application has no key input.

**The demonstration keys are public.** The tests exercise the circuitry with reproducible keys. Anyone with these fixtures can create a cryptographically valid packet or grant. Deployment assumes trusted key provisioning, a fresh trusted cold-boot epoch, a running clock and protected internal control signals. The tests do not show resistance to physical attacks, key disclosure or fault injection in general.

## Reproduction

Run from this directory with a new absolute scratch path without spaces. The scripts copy the shared [AES and GCM source](../../../moe-die-ergo-r3/copied/hardened/) from this checkout. The replay requires Verilator, Icarus, sv2v, Yosys, Python 3, make, C++17, pkg-config and OpenSSL 3 development files. The [recorded output](checked.txt) includes tool versions, results and SHA-256 values.

```sh
work=$(mktemp -d /tmp/q533-replay.XXXXXXXX)
sh check.sh "$work/test" > "$work/report"
diff -u checked.txt "$work/report"
```

The script saves each compiler log, native test output and the structural check under the new directory. Yosys reports register replacement warnings for arrays in the AES and GF arithmetic. The structural check runs through `proc`, `opt_clean` and `check -assert`. It gives no placed frequency or resource fit.

## Admission

[The grant verifier](q533_admission.sv) owns one session for the four dies. One qualified edge with `por_n=0` starts generation 1. The first released edge captures the trusted 16-bit boot epoch. The upper half of the 32-bit session is this epoch. The lower half is the current generation. Untrusted resets must be wired to `clear`. The circuit requires a **non-repeating external boot epoch** across cold boots. Changing that field after capture locks the service until a qualified cold boot.

The verifier holds permission low during 4,096 scrub edges numbered 0 to 4,095. A grant can transfer only after those edges. A successful transfer at edge T opens a lease after edge T+26. A lifetime of N admits the next N rising edges including idle clocks. The counter then expires. The lease does not pause while waiting for HBM, a link or a command.

Clear, revocation or a duplicate grant during a lease suppresses permission immediately. A rejected grant or expiry also prevents further work. Each invalidation of a waiting, verifying or active session increments the generation once. Holding clear or revoke keeps the scrub index at zero. Additional clears during a scrub restart the sweep without consuming generations. Fault status for revocations, invalid grants, duplicates and expiry remains set through the sweep. A normal clear alone raises no fault. Exhausting generation 65,535 causes lockout and a final scrub. The [bench](admission.cpp) uses [test-only state access](admission_test.vlt) to reach exhaustion and perturb selected control registers. No such inputs exist in the RTL.

Generate a 320-byte **simulation** grant for epoch 1 and generation 1 with the following commands. Replace the last two numbers by the current epoch and generation. An optional third number chooses the lease in clocks, from 1 to 4,294,967,295. The maximum is the default. The generator refuses to replace a file.

```sh
c++ -O2 -std=c++17 grant.cpp $(pkg-config --cflags --libs libcrypto) -o "$work/grant"
"$work/grant" "$work/session-65537.bin" 1 1
```

The [payload](demo_grant.hpp) fixes the following fields. Their little-endian encoding places bit 0 at the low end of byte 0. The model and layout match [image.json](../evidence/image.json).

| Bytes | Field |
| --- | --- |
| 0–31 | W8 model commitment |
| 32–63 | Layout commitment |
| 64–79 | Card ID 0x513533332d57342d44454d4f00000001 |
| 80–83 | Session |
| 84–87 | Clock budget |
| 88–91 | Version 1 and fixed greedy permission 1 |
| 92–255 | Reserved, all zero |

## Record protocol

The engine adapts the [Ergo AES-256-GCM and K14 design](../../../moe-die-ergo-r3/rtl/ergo_kv_record.sv). The 256-byte payload and encrypted 16-byte plaintext check are the GCM message. The additional authenticated data (AAD) is one 16-byte header. The engine accepts one frame on an input handshake, privately buffers the transformed words, compares the tag and K14 check and rechecks the registered comparisons on every output cycle. It holds data until output acceptance. Invalid data ports are zero. Clearing, reset or disabling the engine cancels pending work and masks the output immediately. A fault remains latched until wipe or reset.

Wire byte 0 is at bits 7 through 0. The first byte of the 256-bit AES key occupies bits 255 through 248. Header bytes are in network order. The AAD is the 32-bit magic 0x51573301 followed by the 96-bit nonce. From most to least significant, the nonce fields are the 16-bit constant 0x5734, 32-bit session, 2-bit source, 2-bit destination, 4-bit kind, 2-bit version 1, 6-bit layer, 16-bit position and 16-bit index.

| Wire bytes | Meaning |
| --- | --- |
| 0–255 | Encrypted row |
| 256–271 | GCM tag |
| 272–287 | Encrypted K14 check |
| 288–303 | Header |
| 304–319 | Zero padding, checked on opening |

The K14 plaintext check follows Ergo. Its high half is the upper 64 bits of GHASH over the plaintext row initialized with the position and keyed by AES of block 1. Its low half is the XOR of the position and the 32 little-endian 64-bit words, each rotated left by its ordinal. [Independent reference code](gcm_reference.hpp) computes this redundancy with a bit-serial multiplier and invokes OpenSSL to seal the complete frame. GCM authenticates the ciphertext and header. The extra check is redundancy for the internal transformation.

The caller must derive expected descriptors from internal state and **seal at most once per key and nonce**. Opening a K/V row repeatedly uses the original identity. A retry must replay the same ciphertext. The standalone engine has no global history of previously seen descriptors. The card supplies the schedule and session boundaries. A rank uses kinds 0 and 1 for its own K and V rows, with index identifying the local head. Collectives use kinds 2 through 7 and the row index. Grants use kind 15, ranks 3 and 3, layer 63, position and index zero. Deliberately malformed test vectors are confined to the demonstration keys.

| Fold | AES round circuits per engine | Clocks to valid after acceptance | Minimum acceptance interval |
| ---: | ---: | ---: | ---: |
| 1 | 28 | 25 | 27 |
| 2 | 14 | 35 | 37 |
| 7 | 4 | 85 | 87 |
| 14 | 2 | 155 | 157 |

The [test](test.cpp) exercises each setting against 192 whole-frame OpenSSL cases. Each set rejects all 2,560 individual bit flips of one reference frame, 16 validly tagged frames with incorrect redundancy, a wrong key, and 14 stale or relabeled frames. It checks cancellation, suppression, state scrubbing and fresh recovery at each pipeline phase.

## Collectives

[Each endpoint](q533_exchange.sv) sends one shard to the next rank, then the rank two steps away, then the previous rank. Receive order is the inverse rotation. Each peer receives all rows in ascending order with a separately checked descriptor. A single-cycle start captures the key, rank, session and operation. The local row port supplies combinational data. The next stage must accept every verified write. Completion follows the final remote write and final local transmission. A packet with a wrong identity or authentication fault cannot produce a write. A remote fault also needs the package-wide trip and commit check. The local completion signal alone cannot authorize a token.

[The fabric](q533_fabric.sv) holds 72 ciphertext quartets and accepts all four transmitters together when space is available. It validates a common nonzero rotation. The first possible receive edge is the transmit edge plus LATENCY, normally 300. All four recipients must be ready. Backpressure can extend this interval. Clearing invalidates the queue and pending arrivals. Ciphertext may remain in its external storage. Tests cover FIFO saturation, simultaneous traffic, wrap, delayed recipients and clearing a full FIFO.

The [four-peer simulation](exchange.cpp) measured 407, 974 and 2,270 clocks from start to completion for 1, 8 and 24 rows per peer. The [optional striped design](striped/README.md) changes the number of simultaneous record engines and retains the same wire format.
