# Attention cache

Attention needs the keys and values (K/V) of earlier tokens. They're too large for the chip, so the die keeps them in outside memory. It protects them in two ways:

- **A history check**, which needs no secret. For each user and layer the die keeps one hash for the current key rows and another for the current value rows. It checks the rows against those hashes.
- **Encryption**, which needs a secret key.

**In this release the K/V key isn't secret.** Every build of these files makes it from a seed that the board supplies. So the board can read the rows, and it can make records that pass the encryption check. Only the history check stops changed rows here. A real chip needs its own random source.

## Separate checks in the circuit

The die keeps two copies of several decisions. For example, the two checks on the writer in [the K/V path](rtl/ergo_kv_path.sv) each check which record and beat can be written. In [attention](rtl/ergo_attention.sv), two blocks independently check when the erase, sum and reciprocal operations finish. They share inputs, so this split alone doesn't show resistance to physical faults. The [two-layer test of one die](LIMITS.md#what-has-been-tested) includes this change. The 64-layer and eight-die tests don't.

## The history check

For each user, layer and kind (key or value), the die keeps one 256-bit value that summarizes all the rows. It's the root of a SHA3-256 tree. Each leaf covers the user, layer, kind, position and row. Each inner node covers four children. [`ergo_kv_digest.sv`](rtl/ergo_kv_digest.sv) computes it.

Only the roots stay on the chip. For one user and 64 layers they take 4,096 bytes.

During attention:

1. As rows come back from memory, the die hashes them and rebuilds the root.
2. The rebuilt root must equal the stored one.
3. In the same pass the die computes the next root, which includes the new row.
4. The attention result waits until the keys and the values have both matched.

If a root doesn't match, the session ends and the die clears all roots. The comparison is made twice, and both must agree. The time it takes doesn't depend on the contents of the rows.

The check relies on SHA3-256 being resistant to collisions. The two copies of the comparison must stay separate when the circuit is laid out. A simulation can't show that. Reset clears the roots, so no history carries over.

## One record

A record holds one row for one position in one layer. [`ergo_kv_record.sv`](rtl/ergo_kv_record.sv) seals it before it leaves the die and checks it when it returns. It takes 320 bytes, or five beats of 64 bytes.

| Bytes | Contents |
| --- | --- |
| 0 to 255 | The row, encrypted |
| 256 to 271 | AES-256-GCM authentication tag |
| 272 to 287 | A second check of the row, encrypted |
| 288 to 303 | Header: session count, key or value, layer, user slot, die and position |
| 304 to 319 | Zero |

The tag covers the header, so a record moved to another position, layer, user or die is refused. The record's one-time number uses the same fields. With a real random source, no number repeats under one key.

The second check is computed on the opened row with its own key. It catches an error in the decryption circuit.

## The K/V key

With a real random source:

- The die makes a new key after each reset and after each event that ends a session.
- It never sends the key out.
- It refuses a random draw that repeats the last one.
- It retires a key after 2^31 records.

In this release the board chooses the seed. There are two cases when it uses the same seed again:

- **After a reset with the power on**, the old key doesn't come back. The die counts its key setups in a register that reset doesn't clear, and the count goes into the key. If the new random draw equals the last one, the session also ends in a fault before its keys are ready.
- **After a power cycle**, the count can start again, and the die can't notice the repeat. The same key comes back, and a record's one-time number can repeat, so old records pass the encryption check again. The history check still refuses old rows, because the roots were cleared.

We [tested both cases](REPLAY.md#with-a-simulator) in simulation, on the K/V path alone. For the reset we tested each half: the counted key, and the refusal of a repeated draw.

## Names in the source

The source labels some rules E1 to E13 (the record format) and K1 to K14 (duplicate checks and state codes). They're names for comments and tests.
