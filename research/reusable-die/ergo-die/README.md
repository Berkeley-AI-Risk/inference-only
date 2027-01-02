# Ergo die

This is a die for [Amazon Ergo](https://huggingface.co/Amazon-FMR/Ergo), a mixture-of-experts model with 1.1 trillion parameters. Eight of these dies would share the work of each token. The design is written in SystemVerilog. We have simulated one complete die with all 64 layers of Ergo's weights, and the [card that joins all eight dies](../ergo-card/README.md) with the first two layers. [Limits](LIMITS.md#what-has-been-tested) gives the results and how the circuits in these tests differ from this one.

The weights are too large for the chip, so they stay in memory outside it. **Each die checks each weight page against a built-in fingerprint before storing it for use.**

## Two kinds of protection

**What the die enforces by itself.** No data the board sends can switch these off, as long as the chip, its clock and its power work as designed. All but the last use no secret:

- Each weight page must match the approved fingerprints before the die stores it for use.
- The schedule is fixed. The die hashes it and won't start if it differs from the approved one.
- Attention rows (the model's stored record of earlier tokens) that were changed or replaced in outside memory are refused, because the die keeps its own hash of the history.
- When a session ends, the die stops and erases its keys and working memory, with [a few exceptions](LIMITS.md#what-stays-after-an-erase). The erase needs a running clock.
- The die runs only while it holds a lease, a permission that runs out. Who can grant one depends on secrets, described next.

**What needs a secret inside the chip.** Three protections depend on secrets that a real chip would make or store:

- keeping the attention cache private,
- knowing that a neighboring die is genuine,
- deciding who may grant a lease (the authority).

**The files here don't protect those three against whoever drives the pins.** They run in simulation. Their link and lease keys are published test keys, and the board supplies the seed for the random numbers. So the board can read the attention cache, imitate the other seven dies and grant its own leases.

You can't build a working chip from these files. Five things must be added first: a random source on the chip, private storage for each die's identity, a real authority key, a permanent memory cell for the fault count, and an on-chip clock reference. A non-test build of these files refuses to run, because several of these are empty. **That refusal doesn't protect the attention cache.** Its key comes from the board's seed until the builder replaces [its source](copied/hardened/kv_entropy_source.sv).

## How the page check stops other weights

Suppose the owner of the board puts other weights in memory and encrypts them with a key of their own. The encryption alone would accept those pages, because the owner also supplies that key. The page check refuses them:

1. At the start, the die reads a table of page fingerprints. It hashes the table and compares the hashes with digests built into the chip. Then it locks the table.
2. The die decrypts each page and checks its authentication tag.
3. It hashes the decrypted page. The die has 128 memory lanes. The pages they hold at the same index form one group, and the group's fingerprint must equal the table entry.
4. A page must pass both checks before a multiplier can use it. If either fails, the session ends.

A lane does not recheck stored weights when it reads them. If a bit changes after the checks, a lane can use the changed value.

The [page check](rtl/ergo_page_audit.sv) and the [memory lane that waits for it](rtl/ergo_stream_lane_open.sv) are on by default. A die built with the check off derives a different decryption key, so it can't open weights sealed for a die with the check on.

## What the board supplies

| Input to [`ergo_die_top`](rtl/ergo_die_top.sv) | What limits it |
| --- | --- |
| Weight pages and the fingerprint table | Must match the digests in the chip |
| Weight key and its salt | **Enter unencrypted.** Zero is refused. Another key can't make other weights pass |
| `live`, the permission pin | Can only stop the die |
| Lease tag | Must answer the die's challenge. In this release the board can compute a valid answer itself |
| `go` and the token for each step | Tokens are checked for range. The board chooses the prompt |
| Attention rows read back from memory, and the write acknowledgements | Rows must pass the record and history checks |
| Frames from the two neighboring dies, and this die's place in the ring | Checked in the link handshake, which uses test keys here |
| `col_commit`, which says that all dies have finished an exchange | Can delay an exchange. After 65,536 clocks the die ends the session |
| Requests to read back the fingerprint table | Read only |
| `kv_emulation_seed` and `link_emu_material` | Test seeds. The board knows them |
| `ses_generation` | Not used |
| Clock, reset and power | Not controlled by the die |

Each of the eight dies holds different weights. So each needs its own digests, and a real chip would also need its own identity.

## What is unfinished

- **The released files take the weight key and salt in the clear.** Someone who watches those pins can decrypt the approved weights. The page check still stops other weights from running.
- **Protection against deliberate faults and power measurement isn't finished.** Duplicating decisions can catch some single faults. The tests do not show that every single fault stops the die. The released ciphers have no protection against power measurement.
- **There is no proof of the whole die.**
- **There is no silicon.** We make no claim about speed, power or area.

No demonstrated design has a certified residual training factor. This is because the [methodology](../../../docs/analysis/RESIDUAL-TRAINING-METHODOLOGY.md) for assigning a certified factor to a design is itself research in progress.

[Limits](LIMITS.md) has the rest, including what someone watching the pins can learn.

## Try it

These need Python 3 and no model weights. Run them from this folder:

```sh
python3 -B sim/check_no_weight_write.py rtl   # the only path that writes to memory carries attention rows
python3 -B sim/check_fault_line.py rtl        # one fault output
```

To simulate the page check, you also need Verilator 5, a C++17 compiler, OpenSSL 3 and NumPy. Allow half an hour or more:

```sh
JOBS=2 sh sim/run_page_check.sh /tmp/ergo-page-build /tmp/ergo-page-results
```

It runs honest and altered pages through real decryption. Then it removes parts of the check, to confirm that the tests notice.

## Guide

| Page | Contents |
| --- | --- |
| [Design](DESIGN.md) | How one token moves through the die |
| [Controls](CONTROLS.md) | Start-up, page check, leases, links and faults |
| [Attention cache](KV.md) | How rows are protected outside the chip |
| [Limits](LIMITS.md) | What isn't covered and what has been tested |
| [Replay](REPLAY.md) | How to run the tests |

The files `copied/hardened/*.v` and `*.vi` come from Berkeley HardFloat and keep their own [BSD-style license](copied/hardened/mulRecFN.v). We changed one of them, `divSqrtRecFN_small.v`, so that it clears its registers at reset. The rest is project code under the repository's [license](../../../LICENSE).
