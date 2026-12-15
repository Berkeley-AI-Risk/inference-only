# Which Ergo fixture did the simulation use?

The [die](sim/build_top3.sh) and [card](../ergo-card/sim/build_card_s8.sh)
builds derive their identifiers from the indexed image bytes that the
bench actually opens. The 1-die fixture with seven reference peers and
the 8-die fixture are distinct, even for the same layer count. **Every
record from this tool is a fixture.** A successful replay identifies the
input to a simulation. It grants no authority to deploy a model.

## Check with small inputs

From this directory run the following with Python 3.10+, a C++17 compiler
and OpenSSL development headers. Set `OSSL` to the OpenSSL prefix if needed.
Both checks use temporary synthetic files and need no model download or
full simulator build.

```sh
python3 -I -S -B sim/test_ergo_identity.py -v
python3 -I -S -B sim/test_identity_builds.py -v
```

The first suite recomputes commitments, changes the rank assignment and
region order, and compiles the runtime guard. The second invokes both build
scripts through their identity stage and independently recomputes the two
admission digests. The tests reject the old Qwen identifier, a card built
against the single-die expectation and a changed rank 7 image.

## Version 1

1. [Generate](sim/ergo_identity.py) the canonical region lists from the actual
   image indexes. For each physical rank, retain each region's ordered role,
   layer, expert, length and content digest. Commit to the entire image as
   well. The published 64-layer example uses repeated layer-1 data. Aliased
   slices are hashed once and committed at every logical use.
2. `LAYOUT` is the SHA-256 of the layout object. It includes the rank-ordered
   placement commitments, schedule, run configuration, K/V fence, lane count,
   68-beat page size and packing. Index comments and paths do not set layout
   identity. The runtime check also requires the exact index file used at build.
3. `MODEL` is the SHA-256 of the model object. It binds the fixture type and
   participation, geometry, numerical encoding, lookup tables, ordered rank
   image commitments and `LAYOUT`. Each object digest uses ASCII JSON with
   sorted keys, comma and colon separators without spaces, and a final LF.
   Inspect the two objects and their digests in `BUILD/identity.json`.
4. The build supplies both values to the RTL and to the C++ page sealer.
   Its synthetic root headers and the RTL admission tag use `MODEL`.
   [The runtime guard](sim/ergo_identity.h) checks the files against compiled
   digests before sealing pages. A checkpoint includes the two identifiers
   before the saved state. Use only trusted checkpoints from the same build.
   Historical checkpoints lack this prefix and must be regenerated for a
   current simulation.

Use the [replay guide](REPLAY.md) to stage an identity before compilation.
An independently reviewed expected MODEL is the way to check for an
unintended fixture change. Without an expected value the tool describes
the supplied inputs. It cannot determine whether those inputs should have
been selected. Keep files immutable from preflight through the end of a run.
Host checks depend on the local reader, tools and inputs. A user who can
replace them can replace the check. Neither a checkpoint nor the identifier
is a signature.

## What this leaves open

The eight admission roots used by these functional benches are synthetic.
The ordinary die and card still depend on the sealer for the actual contents
of each page. [Control C4](CONTROLS.md) describes the trust assumption.
The card's permission and keys remain trusted board inputs. The fixture
identifiers do not establish a full checkpoint conversion, an approved
sampling policy, hardware enforcement of image provenance or a training bound.

Earlier simulation builds reused fixed Qwen labels for page authentication.
These were test constants. They do not identify the model weights that ran.
The [isolated opener equivalence test](sim/open_equiv_top.sv) still sets the
same legacy constants on both sides by design. Standalone controls use
their own synthetic vectors. The new system-level identities have been
tested with small synthetic images. Historical token counts and timing
records have not been remeasured with them.
