# Guarded SimpleStories RTL proof of cancellation during a read

What if a host clears the context while attention is waiting for a key/value
(K/V) word from memory? For one isolated read with timely service, the
[reset-guarded four-bank greedy design](../../demos/simplestories-v2-5m/prebuilt/kv-protected-reset-guarded/README.md)
retires the outstanding request. Neither cache payload path accepts the stale
word. Attention receives a fault-marked cancellation with zero data.

| ACL2 result | What the caller supplies | Book |
| --- | --- | --- |
| Busy CLEAR | A qualifying read at issue, bridge state, service conditions and deadlines | [drain.lisp](books/drain.lisp) |
| From reset | A qualifying history from reset, including the STEP, isolated miss and internal transfers, plus the drain conditions | [reset-to-drain.lisp](books/reset-to-drain.lisp) |
| From serial RX | One fixed initialization, waveform and memory model. ACL2 derives the handshakes on this run | [uart-result.lisp](books/uart-result.lisp) |

**[Read the theorem statements and timeline](THEOREMS.md)** for the exact
hypotheses, cancellation signals, reset binding and scope. The third result
checks every clock of one 2,622,011-clock execution. A complete inference-only
theorem for arbitrary host traffic [remains open](../../demos/simplestories-v2-5m/FORMAL-STATUS.md).

## Check the inputs

Run from the repository root. Python 3.12 and its standard library suffice
for this step. Use a new scratch directory for each invocation.

```sh
proof=evidence/simplestories-g50-clear
python3.12 -I -S -B "$proof/replay.py" prepare --work "$(mktemp -d)"
```

This checks the guarded release record, configuration image, model and ROM
bytes, rebuilds the [72 parser inputs](inputs/README.md) from this checkout,
and emits the 17 supplied and 15 generated ACL2 books in
`tree/cache/g50-qualification` under the work directory. It runs no prover.
The bitstream hash identifies the build. ACL2 reasons about the elaborated
RTL. The source adaptations, correspondence to the mapped design, physical
DDR and board timing are outside the proof.

## Replay in ACL2

Use Python 3.12, ACL2 8.7 on SBCL (tested with 2.6.10), CaDiCaL 3.0.0, a
POSIX shell and certified ACL2 8.7 Community Books with the
[two-line translator correction](../simplestories-kv-record/translator/README.md).
The change makes nonblocking assignments read the block's prior values.
With a built ACL2 8.7 installation and its certified system books, use the
[existing library setup script](../simplestories-kv-record/translator/build_corrected_library.sh)
once, with a new destination. Use paths without spaces.

```sh
export ACL2_HOME=/path/to/acl2-8.7
corrected=/path/to/acl2-8.7-corrected
sh evidence/simplestories-kv-record/translator/build_corrected_library.sh "$corrected"
```

Set the paths to your installations, then run the following. The driver
checks [selected library hashes](library.json) and the solver version.
The full replay is CPU intensive. Allow at least half a day, room for a
20 GiB dynamic heap, and extra time for the prerequisite books on slower
machines. Keep the machine awake. No FPGA, vendor tools or network are
required once the dependencies are installed.

```sh
export SBCL_USER_ARGS='--control-stack-size 4000 --dynamic-space-size 20480'
work=$(mktemp -d)
python3.12 -I -S -B evidence/simplestories-g50-clear/replay.py full \
  --work "$work" --acl2 "$ACL2_HOME/saved_acl2" \
  --books "$corrected/books" --cadical "$(command -v cadical)"
```

Replace `full` with `drain` for the first result or `reset` for the first
two. Each run starts from empty scratch. Success for `full` ends with
`Passed full replay with 35 fresh ACL2 processes.` The
[driver](replay.py) certifies 32 books and loads each of the three final
books in a new process. Inspect `$work/passed.json` for elapsed times and
hashes, `$work/sources.json` for book hashes, and
`$work/readback-uart-result/acl2.log` for the final events. The 15 checkpoint
books compute their own states and prove the equalities that connect them.
The replay imports no saved hardware state, project certificates or trace.

## What is trusted

* The [elaboration book](books/g50-elaboration.lisp) checks the files read
  by VL against the [ordered pins](books/g50-input-pins.lisp). The
  [digest book](books/g50-file-digests.lisp) checks the ACL2 version and
  corrected translator source. The proof relies on the translator's
  semantics and on the system certificates matching their sources.
* The driver checks and packs 227,062 little-endian 256-bit model words and
  six ROM bindings. The [UART machine](books/uart-machine.lisp) imports the
  generated values as constants. Relating this packing and initial memory to
  a board after boot is an external assumption.
* The trusted base includes ACL2, SBCL, the installed Community Books,
  their trust tags and the execution environment. Certification and readback
  disallow skipped proofs and axioms. Readback also rejects redefinition.
  The [FGL configuration](books/g50-checked-solver.lisp) enables SATLINK's
  LRAT checker. The [adapter](satlink-cadical.sh) requests proof output
  from CaDiCaL and [normalizes clause order](normalize-lrat.py) for checking.
  An UNSAT status alone cannot discharge a goal.
