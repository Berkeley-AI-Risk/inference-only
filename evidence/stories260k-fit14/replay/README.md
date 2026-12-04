# stories260K fit14 proof source bundle

This directory maps the project ACL2 sources for both published fit14
theorems to their exact staging locations. It includes the observer
book, generated ACL2 inputs, and the named provider versions used by
the accepted proof. The model uses greedy decoding. The theorem with
the configured power-up boundary starts in
[fit14-inference-from-powerup.lisp](../sources/fit14-inference-from-powerup.lisp).
The earlier post-reset theorem starts in
[fit14-inference-only.lisp](../sources/fit14-inference-only.lisp).

The [source map](source-map.json) lists every staged project source and the
SHA-256 of its published bytes. The map is derived from the binding inventory pinned by the accepted post-reset replay, plus the configured-power-up source books. The main proof directory's books are in
[`sources/`](../sources/). A named provider can bind a different version of
a book with the same filename. Matching copies share one published file,
and alternate versions are available under [`variants/`](variants/).
Materialize the named directories using the map so ACL2 resolves each
include to the intended version.

The [payload observer](../sources/payload-observer.lisp) defines
`SV::S14-OBSERVE-VERIFIED-BOARD-EDGE`. It takes the fitted signals
immediately before and after a rising edge and returns the serial bit
and monitored effects for that edge, together with the observer's updated
state. The [native history runner](../sources/native-history.lisp) calls
it on each edge.

## Verify and materialize the sources

Run these commands from the parent evidence directory using Python 3.8 or
later. Choose a new, space-free path for `WORK`.

```sh
python3 -I -B replay/check-sources.py
python3 -I -B replay/check-sources.py --materialize "$WORK"
```

The checker verifies the source hashes, checks the exact path and version
bindings against the accepted replay, and resolves literal `include-book`
references from the two top books and the evidence roots. The second command
also reconstructs the proof directories and writes `include-dirs.lsp` with
the ACL2 directory bindings. These are source checks. The existing
[`check-spec.sh`](../check-spec.sh) certifies the executable reference
specification and the included startup logic with stock ACL2 8.7.

## Fitted hardware and ACL2 inputs

See the [provenance and license notices](NOTICES.md) for the model and patch.

The full fitted proof used ACL2 8.7 with its Community Books and the
[nonblocking-assignment fix](acl2-8.7-vl-nonblocking.patch) in Centaur VL.
Apply that patch at the Community Books root and rebuild the affected
certificates. Pass `--system-books "$ACL2_SYSTEM_BOOKS"` to the source
checker to verify the corrected file and the referenced system source
paths. The checked SAT path used CaDiCaL 3.0.0 and the included
[LRAT adapter](satlink-cadical.sh).

The fitted elaboration requires the exact Gowin synthesis netlist used
in fit14 and `IDE/simlib/gw5a/prim_sim.v` from Gowin EDA Standard 1.9.12.04.
Their identities and the original model digest are recorded in
[verification.json](../verification.json). Obtain the simulation library
with your Gowin installation. The project bundle carries the ACL2 input
tables derived from the pinned MIT-declared stories260K checkpoint. The
original checkpoint is available upstream.
[Gowin EDA](https://www.gowinsemi.com/en/support/download_eda/) ·
[Pinned model](https://huggingface.co/karpathy/tinyllamas/tree/0bd21da7698eaf29a0d7de3992de8a46ef624add/stories260K)

Given the original fit14 netlist and the vendor library, regenerate the
two digital inputs as follows. The helper checks both input hashes and
both generated output hashes.

```sh
python3 -I -B replay/prepare-hardware.py \
  --netlist "$FIT14_NETLIST" --primitives "$GOWIN_PRIMITIVES" \
  --output "$WORK/hardware-inputs"
```

The full hardware certification also requires rebuilding the provider
certificates with their original dependency bindings. The historical
provider certificates recorded build-host paths, so a portable full
rebuild remains unverified. The published
[post-reset readback](../theorem-readback.txt) and
[configured power-up readback](../startup-readback.txt) document the
previous strict ACL2 runs. The source and hardware input commands above
reconstruct the corresponding inputs and do not certify the full theorem.
