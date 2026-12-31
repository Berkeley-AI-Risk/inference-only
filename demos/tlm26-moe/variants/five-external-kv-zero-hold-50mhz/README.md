# TLM26 with five layers of authenticated external K/V

The [50 MHz image](../../prebuilt/five-external-kv-zero-hold-50mhz/README.md)
measured **10.711110 cached tokens/s** on a Tang Mega 138K. The
[route inputs](IMAGE-SOURCE.json) identify the source of that image.
Paths in the list start at [the TLM26 directory](../../README.md).
The [top level](rtl/top.sv) selects five external layers and zero cycles
of diagnostic delay. The [decoder](rtl/tlm_decoder.sv) uses the
[cache in tlm_product.sv](rtl/tlm_product.sv) to check each group's keys
and values before it uses them.

## Verify the source

Run these commands from the repository root. The check uses Python 3.12
and the files in this release. It needs no network, board or vendor tools.

```sh
variant=demos/tlm26-moe/variants/five-external-kv-zero-hold-50mhz
python3.12 -ISB "$variant/check_sources.py"
```

The [held image record](../../../../evidence/tlm26-tang-five-layer-kv-board/IMAGE-SOURCE.json)
lists 28 inputs. The [measured image record](../../prebuilt/five-external-kv-zero-hold-50mhz/IMAGE.json)
gives the two files that differ, `top.sv` and `tlm_first_return.sv`.
The check compares the 24 supplied files and four vendor pins to those
records. It checks the project file list, the FPGA image, the shared
model and all 768 page digests. It does not rerun place and route.

## Test acceptance and refusal

Use Verilator 5.050, a C++ compiler, Make and Python 3.12. Use a new log
directory. CI runs this test in the [pinned Verilator image](../../../../tools/hardware_ci/toolchain.json).

```sh
work=$(mktemp -d)
python3.12 -ISB "$variant/run_kv.py" --output "$work/logs"
```

The [testbench](test_layer_kv.sv) drives the actual `tlm_layer_kv` module
and [SHA-256 core](../../rtl/moe_sha256_core.sv). The cache writes its own
records to a simulated memory. In the ordinary run the test checks every
returned lane for two successive token positions across all five layers
and four groups per layer. That gives 40 group reads, 960 operand checks
and two token commits.

In a second run the memory flips one bit of the first token's key when
the cache reads it back for the second token. The test requires a failure
before the cache signals a verified head, completes the read or exposes
an operand. The failure must persist for four more cycles. A control
build in a temporary directory omits just the final tag equality check.
The same genuine input must pass. The altered input must now fail the
test with `ALTERED_RECORD_EXPOSED`. A compile error or a timeout cannot
satisfy this check.

This component test uses synthetic lane values and the cache's own tags.
It does not exercise the UART, DDR controller, full decoder or physical board.

## Rebuild the route

Install GOWIN V1.9.12.04-1 (89079) for the GW5AST-LV138PG484AC1/I0.
Obtain the following files separately under their upstream terms and
keep their notices. The [vendor input list](../../metadata/pins.json)
gives the Sipeed revision, URLs, byte counts and SHA-256 digests under
`vendor_inputs`.

- `ddr3_memory_interface.v`
- `gowin_pll.v`
- `gowin_pll_mod.v`
- `pll_init.v`

Put those four files together in a directory and set `VENDOR` to its path.
Stage into a new directory outside the checkout. The script verifies every
file before writing the 28 build inputs. Use the same `variant` as above.

```sh
work=$(mktemp -d)
python3.12 -ISB "$variant/check_sources.py" --vendor "$VENDOR" --stage "$work/board-5"
(cd "$work/board-5" && gw_sh build.tcl)
```

The [build script](rtl/build.tcl) sets the output name to
`tlm26_external5_clean`. A local build may produce different image bytes.
The board rate applies to the recorded bitstream. Its vendor DDR timing
report still lists 120 setup or recovery and 34 hold or removal violations.
See [timing and attribution](../../prebuilt/five-external-kv-zero-hold-50mhz/README.md#timing-and-attribution),
[the board constraint notice](../../board/product.cst.NOTICE) and
[model and source notices](../../NOTICES.md).
