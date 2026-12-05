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
Both top-level project load sets match the historical certificates exactly.
For 48 intermediate books the historical record also contains one or two
copies of a dependency from a different stage with identical source bytes.
For example, the original `stage-05/native-joint-kv-store-address` also
records `stage-47/native-scratch-cold-plans`. All 48 intermediate input
sets match when compared by book name and source digest. The new build
uses fresh certificates for the dependencies in the published recipes.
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
| Gowin primitive library | `IDE/simlib/gw5a/prim_sim.v` from [Gowin’s versioned EDA downloads](https://www.gowinsemi.com/en/document/main/database/14/?order=ASC&page=1&support_search=&type=version). Choose the Standard EDA 1.9.12.04 software package. The required file SHA-256 is `7109c2568188627465d218bc099cf72f12e90807c21d4d862d2335b499043544`. |
| Three PLL/IP sources | [Pinned Sipeed Tang Mega examples](https://github.com/sipeed/TangMega-138K-example/tree/06e7d8b118d345915ab6f257b7c22226f81575cd). The helper applies six fit14 settings and checks the resulting hashes. Alternatively pass the original fit14 IP directory with `--pll-dir`. |

```sh
python3 -I -B replay/prepare-ancestor-hardware.py \
  --primitives "$GOWIN_PRIMITIVES" \
  --board-examples "$SIPEED_EXAMPLES" --output "$WORK/hdl"
```

Both PLL input routes reproduced all 34 historical inputs byte for byte.
The [original two-file helper](prepare-hardware.py) remains available for
preparing the service module and primitive models for ACL2 from the mapped netlist and vendor library. The
bitstream used for the board test is identified by hash and remains
unpublished. Repeating the physical board trial requires that image. Proof verification uses the netlist and the prepared HDL.
[Recorded identities](../verification.json) · [License notices](NOTICES.md)

## Check the generated ROM and startup tables

The theorem evaluates an integer model whose ROM contents appear in
`sources/rom-inputs.lisp`. To verify where those integers came from,
download the [pinned upstream checkpoint](https://huggingface.co/karpathy/tinyllamas/resolve/0bd21da7698eaf29a0d7de3992de8a46ef624add/stories260K/stories260K.bin).
The checker authenticates the checkpoint, applies the specified rounding
and scales, reads the initializers from the included fit14 netlist, and
recreates the ACL2 book byte for byte. This covers the 260,032 trained
weights, 1,024 rotary values, 4,097 exponential table entries and all 169
ROM instances in the mapped netlist. The Python conversion is independently executable.
The ACL2 [ROM theorem](../sources/native-rom.lisp) compares the logical
and mapped words inside the proof.

```sh
python3 -I -B replay/bindings/check-model-rom.py --checkpoint "$CHECKPOINT"
```

The startup theorem uses a table of 36 selected cells from eight modules.
Regenerate it from the netlist and compare it with the theorem input.
An independent Yosys check compares all 220 connections and 110 parameters
and rejects 366 deliberately altered cell types, connections and parameters.

```sh
python3 -I -B replay/bindings/extract_powerup.py \
  netlist/stories260k.vg "$GOWIN_PRIMITIVES" "$WORK/powerup-netlist.lisp"
cmp "$WORK/powerup-netlist.lisp" sources/powerup-netlist.lisp
python3 -I -B replay/bindings/check_powerup_binding.py \
  netlist/stories260k.vg sources/powerup-netlist.lisp
```

To test the same startup boundary with the Gowin primitive models and
Icarus Verilog, run `python3 -I -B replay/bindings/check_vendor_startup.py
netlist/stories260k.vg "$GOWIN_PRIMITIVES"` from the evidence directory.
The unmodified startup slice passes 256 rising/falling edges. Deliberate
mutations produce simulator failures that the checker requires and records.

## Audit the service bindings and primitive coverage

With Yosys on PATH, run the checker from the evidence directory. It
elaborates the released netlist independently of VL/SV. Supply the pinned
Gowin library to check the static bindings as well as the contact and
primitive inventory.

```sh
python3 -I -B replay/bindings/audit_service_bindings.py --primitives "$GOWIN_PRIMITIVES"
```

The checker reconstructs all **690** static inputs from the mapped
instances and the vendor modes. It compares the 169 ROM images and their
169 address widths, and the two data and address widths for each of the
88 block RAMs. It also resolves all 3,379 pre-edge and 1,808 post-edge
probe bindings against the netlist, verifies that the event, issue and
polarity contacts resolve to those probes, and checks the ALU polarity
wiring and LUTs.

| Mapped primitive | Count | Coverage checked |
| --- | ---: | --- |
| `pROM` | 169 | Clock, read enable and inactive output clock enable |
| `SDPB` | 87 | Both clocks and port enables, with output clock enable tied low |
| `SDPX9B` | 1 | Both clocks and port enables on the token tape, with output clock enable tied low |
| `RAM16SDP4` | 22 | Write clock and enable, plus the clock and read enables on all 88 output-capture flip-flops |
| `MULT27X36`, `MULTALU27X18` | 3 | Clock and enable for the two operand capture stages, and all A and B port bits |
| `MULT12X12` | 1 | Bypassed pipeline stages and hardwired factor 172 |

All of these primitives are inside the service hierarchy. This structural
check supplies evidence for the link between the 47 proof observation
lanes and the mapped memory and multiplier hardware.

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

## Audit the translated state cone

After certification, point `MACHINE` at
`$WORK/certification/books/stage-02/native-machine/native-machine` without
the `.lisp` suffix. From the evidence directory, use the corrected system
books and the same ACL2 executable as the rebuild.

```sh
ACL2_CUSTOMIZATION=NONE "$ACL2" > "$WORK/cone.log" <<EOF
(include-book "centaur/sv/portcullis" :dir :system :uncertified-okp nil :ttags :all)
(set-slow-alist-action nil)
(include-book "$MACHINE" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(ld "replay/bindings/state-cone.lsp" :ld-error-action :error)
(good-bye 0)
EOF
python3 -I -B replay/bindings/audit_service_bindings.py \
  --primitives "$GOWIN_PRIMITIVES" --cone-log "$WORK/cone.log"
```

Starting at all pre- and post-edge probes, the ACL2 script follows the
dependencies of the compiled updates and lists the state keys outside
that cone. The machine has **4,233** state keys. The dependency cone has
**3,166** keys, of which **2,560** are state keys and **606** are non-state
dependencies. The set difference therefore contains **1,673** state keys.

| Location of the excluded state keys | Count |
| --- | ---: |
| Inside the pROM simulation models | 845 |
| Inside the SDPB and SDPX9B simulation models | 616 |
| Inside the four DSP simulation models | 199 |
| Named nets outside those primitives | 13 |

The last thirteen names are twelve scratchpad write-address nets and
one ground net. The counts describe the compiled digital model and
its chosen probes. The [recorded report](bindings/service-audit.json)
lists the exact remaining paths and the counts by primitive type.

## Compare the full service with Icarus Verilog

With Icarus Verilog and Python 3.10 or later, run the compare script from
the evidence directory after certification. It drives the exact
`stories260k_service` module from the released netlist using the
unmodified Gowin simulation library. A separate ACL2 process drives
`s14-native-observed-rise` from the same pin history. The comparison
starts after the first reset edge and checks serial output and selected
service, tape, arithmetic-issue and scratchpad probes on each clock.

```sh
python3 -I -B replay/bindings/cosim_service.py \
  --acl2 "$ACL2" --machine-book "$MACHINE.lisp" \
  --primitives "$GOWIN_PRIMITIVES" --work "$WORK/service-trace"
```

Use `--smoke` for a short reset and serial-prefix trace. The default
84,572-clock workload includes a malformed CRC, a successful APPEND, a
STEP that reads the tape and issues arithmetic, and a CLEAR while STEP is
in progress. It checks the three UART replies and saves both raw traces.
The directed workload stops short of a completed STEP and the 128-token
tape limit. The comparison is a test of the translation and primitive
models on these traces. The ACL2 theorem supplies the universal result for
the translated model.

## Evidence and limits

The archived [post-reset readback](../theorem-readback.txt) and
[power-up readback](../startup-readback.txt) report the admitted formulas
on the original proof host. A December 3 audit re-certified all 977
distinct project sources there, checking each against existing dependency
certificates. Those checks establish that the individual proofs replay in
their recorded environments. An end-to-end build exercises a different
condition, because every downstream book must use newly built dependencies.

On December 4, 2026, a clean run on the proof host finished with exit status 0. It started with the corrected ACL2 8.7 system books, zero project certificates and the historical proof directories blocked. It certified all 1,190 project book instances from the published inputs and reproduced the circuit translation with 10,436 compiled equations. Each top-level theorem then loaded in a separate fresh ACL2 process. Both matched the expected statement, rule classes, trust annotations and project load set. Each process loaded 1,154 system books. [Runner outcome](clean-rebuild/isolated-outcome.json) · [Readback results](clean-rebuild/readback.json)

| Theorem | Project instances loaded | SHA-256 of the certificate built in this run |
| --- | ---: | --- |
| `stories260k-inference-only` | 1,186 | `c16df0f7edfd4409d1dd1d8d4b1f8d2c651771a5a7b3a2a317c74d4ab650bc21` |
| `stories260k-inference-only-from-configured-powerup` | 1,190 | `445faa8e5b189da8b728fe7f1058950a1686da758ed2511e46c645af90ebea4c` |

The [certification journal](clean-rebuild/certified.jsonl) records a certificate digest for every project instance in that run. The published rebuild command generates fresh certificates locally and compares the resulting top-level load sets with the [accepted inventory](loaded-books.json).
