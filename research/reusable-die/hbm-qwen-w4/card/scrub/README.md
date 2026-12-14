# Attention and transport state after a session reset

The default [staging step](../scripts/build.py) applies [harden](attention.py)
to copies of thirteen attention sources. It checks the complete
[pre-edit hashes](inputs.sha256) and the count of each edit before writing.
One earlier staging order is accepted after moving the same declaration
before its first use. The [output hashes](outputs.sha256) cover the
resulting files. The legacy build excludes this hardening and fails the
focused test's hash check.

## Reset contract

The rank takes a trusted low `por_n` on a rising clock at power-up.
The wrapper holds the session reset `rst_n` low throughout each wipe.
The integration must keep the rank clock running during these intervals.
In normal operation the shared sweep address stays at zero. During wipe
it advances modulo 2048. Every score and exponential SRAM tile writes zero
at that address, in parallel, with priority over all ordinary accesses.
Each 4096-clock admission wipe thus includes two full passes. If the reset
period starts earlier than the controller's wipe count, the passes can
start at a nonzero address. Any 2048 consecutive sweep clocks cover a tile.

The scrub clears pending writes and saved addresses, registered RAM outputs,
score tracking, temporary indices, exponential pipelines, QK dot state, FP32
add and multiply stages, and ordered AV sums even when stalled. The divider
uses the existing registered reset. Its remaining operand and quotient
registers clear by the second wipe edge. Intra-operation `clear` also
serves ordinary flushes. Erasure requires the session reset. The fixed
coefficient ROM remains in place. The unused stream16 library module only
receives compatible FP port wiring.

## Focused simulation

Run from the card directory with `PUBLIC` set to the root of this checkout.
The recorded run used Icarus Verilog 13.0 and Python 3.14.7. Use a fresh
directory for staging.

```sh
work="$(mktemp -d)"
python3 -B scripts/build.py "$PUBLIC" "$work" stage
python3 -B scrub/verify.py "$PUBLIC" "$work/src" > "$work/result.txt"
diff -u scrub/checked.txt "$work/result.txt"
(cd scrub && shasum -a 256 -c verification.sha256)
```

[verify.py](verify.py) checks the hardened files and the actual softmax ROM
and generates test-only hierarchical writes and checks in a disposable
directory. Icarus 13 mishandles the generated array indices in the
exponential store and the probability word assignment, and rejects an
enum-valued ternary. The simulation copy names the same two indices as local
constants and expands that ternary to an if/else. The staged RTL is unchanged.

The [four-state testbench](tb.sv) instantiates the rank's actual sweep
counter, a complete two-bank softmax head, a 128-coordinate QK tree and one
AV coordinate. It starts from an unknown counter, checks the first trusted
edge, deposits and checks all ones in 2,824 register fields and 65,536
39-bit words, and refills all words halfway through the cold wipe. It
checks all register fields after two clocks and at the end of each pass.
It checks every word after each pass. An unknown bit fails comparison.
Nonzero inputs and valid remain asserted during the wipe.

The test also interrupts three stalled outputs together and interrupts
a live reciprocal. The [recorded results](checked.txt) show the same BF16
answers after restarting. The dot product uses 128 unit products and the
fixed scale. Equal scores yield probabilities of one half, and the ordered
weighted sum of 1 and 3 yields 2. This is a unit simulation. It does not
elaborate the outer rank, other copies or package wiring, establish a
formal property, or verify physical remanence.

## Transport checks and limits

The [record observer](../transport/w4_record_test.sv) and
[interruption tests](../transport/test.cpp) check active and stalled
seals and opens. Reset, wipe and disable mask output immediately and
clear the tested payload, expanded keys, tags, accumulators and AES stage
data, validity, tags and parity on the next edge. The [record and baseline
receipts](../transport/checked.txt) include 1,872 interruptions across the
four fold settings. The [striped receipts](../transport/striped/checked.txt)
include three interrupted exchanges each for 1, 4, 8 and 27 pipelines.
The nine existing test binaries were rerun and their result lines matched
these receipts. The staged public AES pipeline differs from the test input
in one source comment. Exchange tests check interface suppression and
recovery. Direct inspection of internal residue is at the record level.

Clearing invalidates the fabric FIFO, outstanding HBM identities and
receive queues. It does not overwrite every stored ciphertext, tag, index
or page address. In particular, `q533_hbm_guard.ids` can retain a previous
embedding request whose page identifies a pair of token IDs. Those accesses
are visible at the HBM boundary. External memory can retain sealed records.
The design makes no claim of address confidentiality, deletion of all
prompt-related metadata, or erasure of permanent keys or model constants.
