# Replay the guarded history proof

Run from the repository root with Python 3.12 or later. Choose a new,
space-free directory outside the checkout for each run.

## Check the inputs without ACL2

```sh
here=evidence/simplestories-g50-history
scratch=$(mktemp -d /tmp/g50-history.XXXXXXXX)
python3 -IB "$here/replay.py" prepare --work "$scratch/sources"
python3 -IB "$here/test_replay.py"
```

[Preparation](sources.py) reconstructs the [72 parser inputs](../simplestories-g50-clear/inputs/README.md)
and the model and ROM inputs from this release. It reuses six existing
foundation books, regenerates six books of constants from the model and
ROMs, and stages 797 other source books. It checks the full source map,
local includes, book order, two control files and [event list](events.json).
The tests also check the certification commands and reject altered sources
and incomplete transcripts. These checks run without ACL2 and do not
establish any theorem.

The SHA-256 of the compact sorted JSON map from book name without extension
to source SHA-256 is
`60844cb562cf26e32b3eaeb9dde99bbd8454b80e990dd3d51377280eff3ae7f3`.
The map covers the generated books as well. Obsolete working-copy labels were
removed from seven source headers before certification. Numbered references
in comments are historical. The [proof index](README.md)
and the commands on this page describe the released layout.

## Recorded certification

The [native report](CERTIFICATION.json) records **809 fresh certificates**
and **161 distinct theorem checks** in four new ACL2 sessions. Both control
suites passed. The run began on 19 December 2026 on an M2 Ultra with
ACL2 8.7, SBCL 2.6.10, CaDiCaL 3.0.0 and up to five simultaneous workers.
The corrected system library was rebuilt first.

ACL2 rejected the first LRAT trace for `rms-shift`. After checking the
332 completed certificates, their prerequisites, input commands and logs,
we kept them in the same fresh directory. We used the [solver settings](#solver-settings)
below to certify the remaining 477 books, including both shifters. The
proof inputs and checker stayed the same. The replay command below uses
these settings from the start and requires an empty directory.

The report is the successful run's `passed.json` file. Its SHA-256 is
`8b411632fd96ac6db910b7b64f30c07e90e6477c1a0c8ac64f8961f30a57f6e6`.
The source map and certification commands can be checked offline. Readback
commands include the absolute work path. Transcript and certificate hashes
identify this run and can differ on another machine. To check the proofs
independently, run the full certification below.

## Prepare the system books

Use ACL2 8.7 on SBCL and CaDiCaL 3.0.0. ACL2's released translator needs
a [two-line correction](../simplestories-kv-record/translator/README.md)
to the semantics of nonblocking assignments. The [library source pins](../simplestories-g50-clear/library.json)
include that correction. Start with a **fresh, uncompiled** copy of the
ACL2 8.7 release's `books/` directory. The executable must honor
`ACL2_SYSTEM_BOOKS`. Some package-manager wrappers override this variable.
Set `ACL2_87_SOURCE` to the unpacked release root, `ACL2` to the built
`saved_acl2` and `CADICAL` to the solver executable. Use absolute paths
without spaces. With GNU Make, Perl and `patch` installed, run the following
in the same shell used for preparation.

```sh
set -e
: "${scratch:?}" "${ACL2_87_SOURCE:?}" "${ACL2:?}" "${CADICAL:?}"
export ACL2 CADICAL
export PATH="$(dirname "$CADICAL"):$PATH"
here="$PWD/evidence/simplestories-g50-history"
export ACL2_SYSTEM_BOOKS="$scratch/books" ACL2_CUSTOMIZATION=NONE
export SBCL_USER_ARGS="--control-stack-size 4000 --dynamic-space-size 28672"
export STARTJOB=bash
export TMPDIR="$scratch/build-temp" QUICKLISP_ASDF_HOME="$scratch/build-asdf"
mkdir "$TMPDIR" "$QUICKLISP_ASDF_HOME"
cp -R "$ACL2_87_SOURCE/books" "$ACL2_SYSTEM_BOOKS"
patch "$ACL2_SYSTEM_BOOKS/centaur/sv/vl/svstmt-compile.lisp" \
  < evidence/simplestories-kv-record/translator/svstmt-compile.patch
(cd "$ACL2_SYSTEM_BOOKS/build" && ./features.sh &&
  grep -q '^export ACL2_FEATURES_DETECTED := 1$' Makefile-features)
(cd "$ACL2_SYSTEM_BOOKS" && ./build/cert.pl -a "$ACL2" -b "$ACL2_SYSTEM_BOOKS" \
  -j 4 $(cat "$here/system-targets.txt"))
```

Use the stock source tree only as the copy source. Keep the corrected
library in place throughout certification. The [41 targets](system-targets.txt)
cover system includes in the eight-book preamble and all project sources.
Each target may itself require many other system books.

## Certify and read back

```sh
python3 -IB "$here/replay.py" certify --work "$scratch/proof" \
  --acl2 "$ACL2" --books "$ACL2_SYSTEM_BOOKS" --cadical "$CADICAL" --jobs 1
```

Allow several hours and ample disk for solver files. Start with one process
on a memory-constrained machine. The SBCL limits above are per process.
Raising `--jobs` runs independent books concurrently after the six serial
foundations. Keep each run's logs, decks and certificates in its own stage.

The [driver](replay.py) starts a new ACL2 process for each book. The
[certification preamble](../simplestories-g50-clear/preamble.lsp) installs
the required packages. Defaxioms and skipped proofs are disabled, and
strict includes reject uncertified books. Four further fresh processes
load the certified history packets, check for skipped proofs and
redefinitions, and look up and print each theorem. Two also evaluate
[replay-tail](replay-tail-controls.lsp) and [reachability](step-reachability-controls.lsp)
control cases. A successful run writes `passed.json` with all 809
certifications and four readbacks. The driver retains the individual
transcripts under `certify-*` and `readback-*`. It rejects a nonempty work
directory, missing success markers, proof failures and missing theorem prints.

### Solver settings

The driver selects CaDiCaL 3.0.0's `--plain` preset for `rms-shift` and
`projection-normalizer-shift`, which share the same shift calculation.
It uses `--unsat` for all other books. Both settings produce proof traces
for the same ACL2 LRAT checker. Each worker receives its own setting.

### Trust boundary

Trust tags are enabled. The result depends on ACL2, SBCL, trusted code,
the installed system books matching their certificates, the corrected
SystemVerilog translation and the mapping from RTL inputs to the formal
model. SATLINK uses [CaDiCaL with LRAT output](satlink-cadical.sh) and
the [normalizer](../simplestories-g50-clear/normalize-lrat.py). ACL2
checks the proof for an unsatisfiable result. The [Intel arithmetic
library](books/rms-root-library.lisp) retains its MIT/X11 notice.
Model-derived constants come from the [released inputs](../../THIRD-PARTY-NOTICES.md).
