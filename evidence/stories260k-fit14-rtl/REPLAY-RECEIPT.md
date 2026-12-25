# stories260K fit14 source RTL replay receipt

The December 7, 2026 verification used ACL2 8.7 on SBCL 2.6.10, the corrected ACL2 8.7
Community Books, and CaDiCaL 3.0.0 for the existing FGL certificates.
The FGL obligations use ACL2's LRAT checker. The source model uses the
prepared simulation library from Gowin Standard EDA 1.9.12.04.
[Replay instructions](README.md#replay)

## Bound inputs

| Input | Identity |
| --- | --- |
| Public fit14 evidence revision | `0fa777596b4a7e229dbf151c942508427eebb77b` |
| Public evidence snapshot, 1,044 files | `1646675da13453d3e30dd704369696253983634b5e8e44dca6d6cb615ad5e898` |
| Qualified manifest, 25 staged project files | `c5a4317ded621a0ae2890e5cd618576f2315d12587a979a78b2c0f083f5e4f00` |
| Community Books source manifest, 1,154 files | `4d82006e5736b91f89507a2a2cf929d96e398d5b343703837f109946f219bb61` |
| Corrected VL statement compiler | `99f4a19521edf7aa657744c3865bec70f05ffd4135696b7c04f0dc3a6c46486c` |
| Expected Gowin `prim_sim.v` | `7109c2568188627465d218bc099cf72f12e90807c21d4d862d2335b499043544` |
| Prepared HDL manifest | `bcff40962f5d27d7ca96ad588e3e72101727cc2d32dd695820be65f7f92368da` |
| `weights.hex` | `8a98fe0049aff134f52c02cd98f3c619abd96dc9f177f4687c0cdd278191a5cc` |
| `exp.hex` | `c3e491c6abcd545f73dce0fabb37f86d2eed31a0334268da1e035a75f4c62a3f` |
| `cos.hex` | `31debbb4f9bcf0defc71cafa0959858e2ed87b126c1818407b46f68a649bc5fb` |
| `sin.hex` | `aabd3d8a4772d677a31de316c490d8fca5fb330d847d0cef1d6c5d93260c81e9` |

The revision is a Git commit. The remaining identifiers are SHA-256.
The snapshot digest covers the sorted relative paths and each file's
byte digest. Replay requires this exact revision because the digest
includes the netlist guide.
[Public evidence](https://github.com/Berkeley-AI-Risk/inference-only/tree/0fa777596b4a7e229dbf151c942508427eebb77b/evidence/stories260k-fit14) · [Qualified source manifest](project/inputs.json)

## Original verification run

The run checked the exact public snapshot, all 1,154 installed Community Books
sources, the 17 retained prepared HDL files, and the four retained ROM images.
It used 164 public prerequisite certificates and 246 existing local certificates
from the proof at `69fa0568ad7157ee565854add1f219944db1cab7`. ACL2 certified the new
`source-write-coverage` book in a separate workspace with skipped proofs and
axioms disallowed. The raw Gowin input digest above identifies the required
library for a clean replay. This run checked the prepared outputs of that input.

The write-port theorem compares the observer's inventory with the mutable
memory declarations and indexed updates in the compiled service. The 79
entries account for 14 scratch arrays, 64 K/V RAM bit planes, and one tape RAM.
[Write-port theorem](source-write-coverage.lisp)

A fresh ACL2 process loaded 411 project books, comprising 247 local books
and 164 public prerequisites, plus 1,036 distinct Community Books. It
passed 459 theorem-presence assertions, four exact formula, rule-class,
and world checks, and one exact trust-tag assertion. The final marker was
`:STORIES260K-RTL-READBACK-OK`. The runner also matched the project source
hashes and the system book path inventory.
[Readback specification](readback.lsp)

The source preflight rejected a scratch change to a Community Book outside
the corrected front end. Separate ACL2 checks rejected a coverage inventory
with a missing memory and a contact list with the tape RAM's write enable
removed.

| Generated artifact | Run-local SHA-256 |
| --- | --- |
| `source-write-coverage.cert` | `2adf61bb09ea1d2ed164ecb8252b56204eb49918a92e31064ab82458312d51a9` |
| Coverage certification log | `00d8592029b16beabcbefe25668fec559f2c0158532ed1905d76e230eb37d0ee` |
| `readback.log` | `6132022c6cf09de237973c702daa65b9cddd08acf563f96c75551f8ed8aec60a` |
| `readback.paths` | `75991c9a05f7e20c876495d7b505f1925733a3262c0f0c09c697dfd2c98f6a71` |

ACL2 logs and certificates include local paths and run metadata. The hashes
identify this run's artifacts. The clean replay checks formulas, source
hashes, and normalized load paths.

## Public release verification

On December 7, 2026, the public preparation script reconstructed all 25
qualified fit14 inputs using the released tensors and RTL, the included
project files, and the pinned Sipeed checkout. The replay checked the raw
Gowin primitive library, generated all 17 HDL inputs, and authenticated the
1,044-file evidence snapshot and 1,154 corrected Community Books sources.
The prepared HDL and the four ROM files used by the proof matched the earlier
certified inputs byte for byte. Icarus 13.0 reproduced TX `x` before the
first rising edge and TX `1` immediately after the edge under reset.

In a new directory, ACL2 certified `program`, `service`, `service-v2`,
`square-slot` and `board-pins` from the public prerequisite sources, then
certified `source-declarations` against the reconstructed hardware. In a
separate run, ACL2 recertified `source-inference-only` and
`source-write-coverage` using existing dependency certificates. A fresh
ACL2 process loaded all 411 project books and 1,036 distinct system books,
passed all 459 theorem-presence checks, four exact export checks and the
trust-tag check, and emitted `:STORIES260K-RTL-READBACK-OK`. The runner
verified the loaded source hashes and system inventory.

The public release check reused certificates for dependencies outside the
freshly certified books listed above. The [full replay command](README.md#certify-and-read-back-the-theorem)
starts with a new work directory and certifies all 411 project book instances.

| Public release check artifact | Run-local SHA-256 |
| --- | --- |
| `source-inference-only.cert` | `4c913d7012eb405cb19682135114590d7048e279922002bc3ecefa921ad206d5` |
| `source-write-coverage.cert` | `7fb1d576f2373f9a8967d0910628d19752f0a709eecdd2729dc8ce4f7c6aa91b` |
| `readback.log` | `c7276c2aad79823029b0ba735e73e5e7bd06e56c54e7c0e549b3b2a06fbbe0da` |
| `readback.paths` | `161162e8553ae610e3eb048d81c1c1cf6017d2b0426e69c91997fface3e7e8c5` |
