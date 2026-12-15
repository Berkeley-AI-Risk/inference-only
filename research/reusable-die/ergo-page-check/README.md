# Independent approval of synthetic Ergo weight pages

**Experimental two-lane simulation.** The ordinary Ergo die and card
builds still rely on a trusted sealer to select the approved plaintext.
This separate build checks the opened bytes against an independently
supplied table before the multiplier can consume a page. No existing
benchmark includes this check.

## Reproduce

From this directory run the following with Python and NumPy, Verilator,
make, a C++17 compiler and OpenSSL 3 available through `pkg-config libcrypto`.
The test used NumPy 1.24.4 and Verilator 5.050. It needs no model, board,
network or secret. The build and synthetic data live in a temporary directory.

```sh
python3 -I -B check.py
```

[check.py](check.py) builds only [this top](page_check_top.sv) and its
dependencies. It fixes `ROOT_CHECK=1`, uses the [experimental lane](rtl/ergo_stream_lane_open.sv)
and reuses the [public page opener](../moe-die-ergo-r3/rtl/ergo_page_open.sv)
and [multiplier](../moe-die-ergo-r3/rtl/ergo_lane_mac.sv). Compile this lane
separately from the ordinary die lane, which has the same module name.

The test uses synthetic rank 3, two lanes and eight pages per lane. Each
page contains 68 beats of 64 bytes. There is one contiguous weight region.
The model identifier is SHA-256 of image A in lane order. The layout
identifier is SHA-256 of the fixed layout string in the runner. Both go
to the opener and to the independent OpenSSL sealer. Image B changes
page 3 of lane 1 while retaining those identifiers. A and B use separate
public fixture keys. Both B cases use identical ciphertext, tags and key.

| Served bytes | Approved roots | Opener fault | Root mismatch | Slices granted | Beats consumed per lane |
| --- | --- | ---: | ---: | ---: | ---: |
| A | A | 0 | 0 | 8 | 544 |
| B | A | 0 | 1 | 3 | 204 |
| B | B | 0 | 0 | 8 | 544 |

The [driver](driver.cpp) checks each consumed word against the supplied
plaintext. With B and A's roots, exactly three complete pages per lane
pass. The fourth slice fails the independent comparison. Neither lane
may present a valid beat of that slice or any later one. The test keeps
checking for 3,000 clocks after the fault. The final row shows that the
same sealed replacement passes when its roots are approved.

## What is trusted?

[page_roots.py](page_roots.py) computes each page root from its rank, lane,
page index and plaintext using a fixed tree of SHA-256 compression operations.
The slice root binds both lanes at one page index in lane order. The runner
pins the two table digests. The [RTL checker](rtl/ergo_page_audit.sv)
computes roots from the opened stream and compares against the loaded table.
The lane waits for both tag verification and the corresponding slice grant.

The driver stands in for the trusted block verifier, providing a verdict
for each block of four roots, then asserting admission. It also supplies
the key, rank, region and commands. Whoever controls the table can approve
B, as the final row illustrates. A deployed system must authenticate and
bind the approving authority's table, model, layout and session independently
of the sealer. The test checks permission to consume a beat. It gives no
confidentiality guarantee for internal wires or unauthenticated buffer contents.

The [card interface](../ergo-card/rtl/ergo_card.sv) receives operating
permission and weight keys from the board. This experiment does not
implement that trust boundary, integrate the full control path, measure
whole-die performance or qualify a model. See [C4](../moe-die-ergo-r3/CONTROLS.md#3-deltas-forced-by-the-streaming-die)
for the existing design's assumption.

The page and slice checks adapt project work by Wesley H. Holliday with
Claude Fable 5.2 and Claude Opus 5.5. The [project license](../../../LICENSE-SCOPE.md)
and existing dependency notices apply.
