# Replaying the stories260K fit14 ACL2 proof

The [post-reset theorem](../sources/fit14-inference-only.lisp) and the
[configured-power-up theorem](../sources/fit14-inference-from-powerup.lisp)
describe the greedy fit14 configuration. The [payload observer](../sources/payload-observer.lisp)
compares the serial bit and records work visible through the monitored circuit signals.

## Check the project sources

Run from `evidence/stories260k-fit14` using Python 3.8 or later.

```sh
python3 -I -B replay/check-loaded.py
```

[The loaded-book inventory](loaded-books.json) records what ACL2 actually
loaded, including local includes. The post-reset theorem uses 973 distinct
project sources across 1,186 book instances. Four more sources bring the
configured-power-up totals to **977 sources and 1,190 instances**. Identical
sources can occur in multiple certification environments. The anonymous
stage directories distinguish those environments. The inventory records
source hashes, direct project includes, preloaded books, session labels
and the load-set digest of each accepted top-level certificate. The checker
verifies the source bytes, the literal include bindings and both closures.
[Additional loaded versions](loaded-versions/)

The [older staging map](source-map.json) preserves the 14,263 source paths
assembled for historical checks. That map missed six lemma books and three
versions of other lemma books used by the accepted certificates. To inspect
that earlier layout, run `python3 -I -B replay/check-sources.py`. Adding
`--materialize DIRECTORY` reconstructs it. For the executable specification
and startup logic, `sh check-spec.sh` certifies five books with stock ACL2 8.7.

## Prepare the hardware inputs

The [exact fit14 synthesis netlist](../netlist/stories260k.vg) is included byte for byte (2,662,104 bytes). Its SHA-256 is `9a050a27a9b5a2a7143dd63e5d1779ee7f149541057d326c87613c166f90f6da`. Both preparation scripts use it by default.

The [hardware manifest](ancestor-hardware.json) identifies every HDL input
by SHA-256 and lists its consuming proof book. Thirteen books read 32 files
directly. Verilog also includes `geometry.svh` and `schedule.svh`. The
release includes 19 project-owned [RTL files and wrappers](ancestor-rtl/).
The helper prepares all 34 files and checks their digests before writing
them to a new directory.

| Input to supply | Where it comes from |
| --- | --- |
| Gowin primitive library | `IDE/simlib/gw5a/prim_sim.v` from [Gowin EDA Standard](https://www.gowinsemi.com/en/support/download_eda/) 1.9.12.04. |
| Three PLL/IP sources | [Pinned Sipeed Tang Mega examples](https://github.com/sipeed/TangMega-138K-example/tree/06e7d8b118d345915ab6f257b7c22226f81575cd). The helper applies six fit14 settings and checks the resulting hashes. Alternatively pass the original fitted IP directory with `--pll-dir`. |

```sh
python3 -I -B replay/prepare-ancestor-hardware.py \
  --primitives "$GOWIN_PRIMITIVES" \
  --board-examples "$SIPEED_EXAMPLES" --output "$WORK/hdl"
```

Both PLL input routes reproduced all 34 historical inputs byte for byte.
The [original two-file helper](prepare-hardware.py) remains available for
regenerating just the fitted service netlist and its primitives. The
bitstream used for the board test is identified by hash and remains
unpublished. Repeating the physical board trial requires that image. Proof verification uses the netlist and the prepared HDL.
[Recorded identities](../verification.json) · [License notices](NOTICES.md)

## Rebuild the certificates

Use [ACL2 8.7 with its Community Books](https://github.com/acl2/acl2/tree/8.7), SBCL, and [CaDiCaL 3.0.0](https://github.com/arminbiere/cadical/releases/tag/rel-3.0.0) on PATH. The proof host used SBCL 2.6.10.
Apply the [VL nonblocking-assignment correction](acl2-8.7-vl-nonblocking.patch)
at the Community Books root and rebuild the affected system certificates.
The change preserves pre-edge values for a register or memory address
read by a nonblocking assignment. `ACL2_SYSTEM_BOOKS` must point to the
corrected books tree. Project certification uses the [LRAT adapter](satlink-cadical.sh).
The proof harness starts the SAT shell for the arithmetic book and the
example below provides the larger SBCL control stack needed by two books.
Use new, space-free build directories. Start with the 8.7 system book sources,
apply the patch once, and verify all 1,154 system sources against the
[recorded file hashes](system-books.json). The optional `--certify-with`
argument asks ACL2’s own build tool to certify these dependencies.

```sh
patch -d "$ACL2_SYSTEM_BOOKS" -p1 < replay/acl2-8.7-vl-nonblocking.patch
python3 -I -B replay/prepare-system.py --books "$ACL2_SYSTEM_BOOKS" \
  --certify-with "$ACL2" --jobs 1
```

The [front-end regression](nonblocking-check/check.lsp) samples the old
value of a register and the old write index of a memory on one rising edge.
Run `"$ACL2" < check.lsp` from `replay/nonblocking-check` with the patched
system books. The corrected front end returned `(0 2)` and passed the
assertion. Stock 8.7 returned `(1 4)` and failed it.

```sh
export ACL2_SYSTEM_BOOKS=/path/to/corrected/books
export SBCL_USER_ARGS='--control-stack-size 2048'
python3 -I -B replay/rebuild-loaded.py --acl2 /path/to/saved_acl2 \
  --hardware "$WORK/hdl" --work "$WORK/certification" --jobs 1
```

The driver starts each book in a fresh ACL2 process. It reconstructs the
book’s certification preamble, uses the exact project sources, waits for
its prerequisites and records each newly issued certificate. Provision the corrected ACL2 system certificates separately. After certification, the driver reloads each top theorem in a new process and checks its exact statement, rule classes, load paths and trust annotations. The result is written to `readback.json`.

## Evidence and limits

The archived [post-reset readback](../theorem-readback.txt) and
[power-up readback](../startup-readback.txt) report the admitted formulas
on the original proof host. A December 3 audit re-certified all 977
distinct project sources there, checking each against existing dependency
certificates. Those checks establish that the individual proofs replay in
their recorded environments. An end-to-end build exercises a different
condition, because every downstream book must use newly built dependencies.

The isolated rebuild has re-certified the fitted circuit translator and
reproduced its 10,436 equations with the historical proof directories
blocked. A fresh process loaded that new certificate and passed the
project trust-tag and load-annotation checks. Full isolated certification
and readback of both top theorems are still being tested.
