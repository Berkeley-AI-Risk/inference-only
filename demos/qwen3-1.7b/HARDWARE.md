# Qwen3-1.7B circuit and source selection

[Guide](README.md) · [Inputs](SOURCE-INPUTS.json) · [Notices](NOTICES.md)

The source list in [qwen_sources.tcl](hardware/build/scripts/qwen_sources.tcl)
selects the [protected machine](hardware/design/qwen_protected_machine.sv)
through the [HBM wrapper](hardware/design/qwen_hbm_cdc_verified_machine.sv).
The design authenticates model pages and stores keys and values in external
HBM. The writer publishes a new trusted root after each completed update.
The reader checks a retained manifest and leaf against the local commitment
and supplies the checked bytes to attention.

## Two protected readers

The [board reader](hardware/design/qwen_kvp_reader.sv) has SHA-256 prefix
`3aa2d9a1`. The [input inventory](SOURCE-INPUTS.json) pins 89 design files
and eight build files for this selection. The [capture binding](evidence/protected-common-speed-2026-11-25/image-binding.json)
records the source manifest for the measured FPGA image. The
[implementation inputs](hardware/IMPLEMENTATION-INPUTS.json) specify the
implementation scripts and clock choices. See the [source check](REPRODUCE.md#source-selection-check).
These source files are byte-identical to the synthesis inputs, comments included. Comments that mention a "plain" reader, writer, store or published target do not describe this design. The selected design always checks K/V read from HBM.

The [simulation reader](variants/protected-kv-simulation/rtl/qwen_kvp_reader.sv)
pairs a V request with a K prefetch. The [reader comparison](variants/protected-kv-simulation/README.md)
measures simulated cycles. The board rate applies only to the measured image.

## Timing and trust

The [capture](evidence/protected-common-speed-2026-11-25/capture.json) records
the configured 100 MHz core, 125 MHz memory interface and 250 MHz shell
clocks. The SDK clock probe was unsupported. An independent check of routing,
clock crossings, reset release and the HBM adapter would be needed to qualify
an implementation. The image is private. There is no independently verified
install procedure here.

## Local build tools

We have not run the synthesis or packaging commands below from this release.

For a local synthesis run, start in `demos/qwen3-1.7b` with Vivado
2025.2, the separately installed HDK, IP and shell pinned in the
[implementation inputs](hardware/IMPLEMENTATION-INPUTS.json), and a new
output directory. Substitute your own HDK and workspace paths.

```sh
python3.12 tools/prepare_hardware.py --hdk /path/to/aws-fpga \
  --output /data/qwen-build
export QWEN_BUILD=/data/qwen-build
python3.12 ../../tools/qwen_build.py synth \
  --profile qwen3-1.7b --build-dir "$QWEN_BUILD" \
  --hdk /path/to/aws-fpga --output "$QWEN_BUILD/synthesis-control"
```

Packaging requires a separately routed checkpoint. Review its timing,
design and digest first. In the same environment, supply the checkpoint
you produced and use a fresh output directory.

```sh
export QWEN_ROUTED_DCP="/path/to/your-routed.post_route.dcp"
export QWEN_PACKAGE_TAG="$(date -u +%Y_%m_%d-%H%M%S)"
python3.12 ../../tools/qwen_build.py package \
  --profile qwen3-1.7b --build-dir "$QWEN_BUILD" --hdk /path/to/aws-fpga \
  --checkpoint "$QWEN_ROUTED_DCP" \
  --checkpoint-sha256 "$(sha256sum "$QWEN_ROUTED_DCP" | cut -d ' ' -f 1)" \
  --tag "$QWEN_PACKAGE_TAG" --output "$QWEN_BUILD/package-$QWEN_PACKAGE_TAG"
```

These commands operate on local build artifacts. They do not install a
client or grant access to the measured FPGA image.
