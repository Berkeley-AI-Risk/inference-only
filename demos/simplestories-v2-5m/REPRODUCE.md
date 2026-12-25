# Reproduce SimpleStories assets and evidence

## Check the supplied release and recorded results

Run these checks from `demos/simplestories-v2-5m` with Python 3.12.
Use a clean copy for strict verification. The other commands inspect
recorded files without programming the board or running a model.

```sh
python3.12 -I -S -B ../../tools/verify_release.py --strict
python3.12 -I -S -B tools/check_configuration_sources.py
python3.12 -I -S -B tools/check_timing_disclosure.py
python3.12 -I -S -B tools/check_protected_capacity.py
python3.12 -I -S -B ../../tools/check_protected_seeded_capture.py
python3.12 -I -S -B ../../tools/fpga_speed_benchmark.py --check
python3.12 -I -S -B reference/seeded-sampling/check_package.py
```

The [programming guide](PROGRAMMING.md) explains how to back up and restore
flash. The [host guide](host-app/README.md) lists the separate hardware
checks required after programming.

## Prerequisites

Use Python 3.12 for the numerical environment. The canonical quantization
manifest records NumPy 1.26.4; a newer NumPy version is not interchangeable
merely because the model's apparent outputs look similar. For fresh RTL proofs, use the toolchain pinned by the named formal replay.
Use a whitespace-free work path (an existing alias is acceptable).

Choose a dedicated asset directory **outside the source repository**. Replace
the example absolute paths below with your own paths. Keep both the asset directory
and `FPGA_REFERENCE_ENV` outside the entire checkout so strict release checking
does not encounter an unlisted Python environment. The downloader accepts
only the six pinned, hash-checked model/tokenizer data files and does not run
upstream model code. Retain the downloaded upstream notices.

```sh
FPGA_REFERENCE_ENV="/absolute/path/outside-the-checkout/fpga-reference-env"
python3.12 -m venv "$FPGA_REFERENCE_ENV"
"$FPGA_REFERENCE_ENV/bin/python" -m pip install -r reference/requirements.txt
"$FPGA_REFERENCE_ENV/bin/python" -I -B reference/scripts/fetch_upstream.py /absolute/asset-directory/upstream
"$FPGA_REFERENCE_ENV/bin/python" -I -B reference/scripts/quantize.py /absolute/asset-directory/upstream /absolute/asset-directory/rom
```

The first command that fetches assets uses the network. Once the snapshot is
present, `fetch_upstream.py --check` is strictly offline. The quantizer computes
all eight canonical artifacts from the pinned checkpoint; `--check` recomputes
them and compares exact bytes without writing.

## Configuration and build authority

<!-- MEASURED-IMAGES:START -->
| Tang configuration | Input inventory | Native entry or release | Image SHA-256 prefix | Cached tokens/s | Proof and timing scope |
| --- | --- | --- | --- | --- | --- |
| F-AWIC protected K/V, reset-guarded greedy | [93 inputs, two changes](prebuilt/kv-protected-reset-guarded/RELEASE.json) | [Stage guarded sources](../../evidence/simplestories-tang-reset-guard/README.md#image-and-timing) | `0e9a17722a3e` | 7.05 | Reset simulation and board tests, DDR violations |
| F-AWIC encrypted memory | [100 inputs](host-app/hardware-inputs-encrypted-memory.json) | [Project](variants/encrypted-memory/hardware/project/product.gprj), [Tcl](variants/encrypted-memory/hardware/run.tcl) | `cfc8a3d8832b` | 6.04 | Attention bridge only, DDR signoff open |
| F-AWIC protected K/V and seeded, temperature 1 | [94 input hashes](../../evidence/simplestories-tang-protected-seeded-board/IMAGE-SOURCE.json) | [Prebuilt image](prebuilt/protected-seeded-sampling/README.md), no packaged build recipe | `490a58526e6a` | 7.03 | Board tests, DDR violations |
<!-- MEASURED-IMAGES:END -->

The [guarded staging script](../../evidence/simplestories-tang-reset-guard/stage-source.py)
verifies the 93 input hashes and applies the reset guard and placement edits.
The [vendor instructions](VENDOR-SETUP.md) cover the encrypted-memory build.
The protected seeded package includes a bitstream and 94 input hashes.
It lacks a complete build recipe. The DDR timing failures in
[Validation](VALIDATION.md) apply to the measured images.

## Scope of the checks

- [K/V checks](KV-PROTECTION.md) distinguish the component results.
- The [reference](reference/seeded-sampling/README.md) covers the numerical
  sampling rules independently of board timing.
- [Combined simulation](variants/combined-security-simulation/README.md)
  has its own source selection and fixtures. The signed-update results on
  F2 use private images.
