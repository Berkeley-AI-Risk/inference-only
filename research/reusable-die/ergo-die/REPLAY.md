# Running the tests

Run these from this folder. Put build folders outside the repository, in paths without spaces.

## Without a simulator

These need Python 3. The first also needs a C++17 compiler and OpenSSL headers.

```sh
python3 -I -S -B sim/test_ergo_identity.py -v     # records of test inputs
python3 -B sim/check_no_weight_write.py rtl       # one write path, attention rows only
python3 -B sim/check_fault_line.py rtl            # one fault output
python3 -B sim/patch_gather_lane.py --check       # the link lane matches its source
(cd copied/hardened && shasum -a 256 -c ../hardened-SHA256SUMS)
sh sim/test_control_result.sh                     # a control counts only if its own check fails
```

These need the Python packages `cryptography` and `numpy`. They test the fingerprint calculation and the tool that seals a memory image.

```sh
python3 -B sim/page_roots.py selftest
python3 -B sim/test_seal_inputs.py
python3 -B sim/test_seal_ledger.py
```

## With a simulator

These need Verilator 5, make, a C++17 compiler, OpenSSL 3 and Python 3 with `numpy` and `cryptography`. Set `OSSL` to the OpenSSL folder if the scripts don't find it. `JOBS` sets the number of parallel build jobs. Verilator needs several gigabytes of memory for the larger builds.

```sh
export JOBS=2
sh sim/run_page_check.sh /tmp/ergo-page-build /tmp/ergo-page-results
sh sim/run_layout_bind.sh /tmp/ergo-layout-build /tmp/ergo-layout-results
sh sim/run_div_ct.sh /tmp/ergo-div-results
sh sim/run_kv_path.sh /tmp/ergo-kv-build /tmp/ergo-kv-results
STEPS=check sh sim/run_start.sh /tmp/ergo-start-build /tmp/ergo-start-results
```

| Test | What it does |
| --- | --- |
| Page check, half an hour or more | Runs the real decryption and page check on a few lanes. It feeds in correctly sealed pages of other weights, altered pages, pages sealed for another model, layout or place, and altered fingerprint tables |
| Layout | Changes one schedule word or setting at a time. Each change must be refused |
| Division timing | Confirms that division in attention takes the same time for every input |
| Attention cache | Runs the K/V path with eight lanes and a short context. It refuses rows that were changed, swapped, taken from an old session, or changed and sealed again with the correct key. It also repeats the seed after a reset and after a power cycle, and offers old rows. In one test two sessions run before the reset, so the first draw after it differs from the last one before it. Neither session's key may come back |
| Start | Confirms that a build is refused when its start deadline is too short for its fingerprint table |

The page, layout and attention cache tests write a summary with the expected and actual result on every line, and every line must end in `PASS`. Lines marked CONTROL remove part of the check, to confirm that the test notices. A control counts only if the test fails at the check it removed. A build error or a crash is reported as an error. The division test runs twice. It must print `PASS` for the die's divider, then `FAIL` for a deliberately changed one.

## Controls and links

These tests use a stand-in for the lease authority, [`ergo_live_authority_sim.sv`](sim/ergo_live_authority_sim.sv). **Its private key is public. Never use it in a chip or an FPGA image.**

A short run builds eight copies of the control block on one ring, then tests leases and the fault count:

```sh
sh sim/build_controls.sh /tmp/ergo-ring ring && (cd /tmp/ergo-ring && ./Vcontrols_ring)
sh sim/build_controls.sh /tmp/ergo-harden harden && (cd /tmp/ergo-harden && ./Vcontrols_ring lease && ./Vcontrols_ring fc)
```

The full suites take hours:

| Command | What it covers |
| --- | --- |
| `sh sim/run_controls.sh BUILD RESULTS` | Start-up, token release, leases, fault counts, single-bit upsets, and a deliberately broken version for each rule. Also needs Icarus Verilog |
| `sh sim/run_link_bind.sh BUILD RESULTS` | Exchanges on the ring, with data altered on the way |
| `sh sim/run_start.sh BUILD RESULTS` | Start-up of eight control blocks with a fingerprint table for all 64 layers |
| `sh sim/build_mlkem_tests.sh BUILD link` | The link handshake compared with OpenSSL |

`build_mlkem_tests.sh BUILD kat` also reads NIST test vectors, which we don't include.

## One complete die with real weights

[Limits](LIMITS.md#what-has-been-tested) gives the result.

This test joins one complete die to seven simpler stand-ins, which send the values the other dies would send. It uses a reduced setting: layers 0 and 1, a context limit of 4,096 and four attention positions per clock (`AP = 4`). The die's defaults are 64 layers, 131,072 and 16.

You need the [Ergo weights](https://huggingface.co/Amazon-FMR/Ergo/tree/6c3135eb42c8ef2ae46eb693e1a503f57432ff26), which we don't redistribute, and a computer with a lot of memory. In outline, with `W` for a work folder and `WEIGHTS` for the weights:

```sh
mkdir -p "$W/images"
python3 -B golden/router_tables.py lut "$W/sigmoid_q32.hex"
python3 -B golden/die_model.py --wdir "$WEIGHTS" --ids sim/ids8.txt --tokens 2 --layers 2 --out "$W/stream"
python3 -B sim/build_image.py --die 3 --experts all --stream "$W/stream/die_stream.npz" --wdir "$WEIGHTS" --out "$W/images"
export LUT="$W/sigmoid_q32.hex" ERGO_IMAGES="$W/images" IMAGE="$W/images/die3.img" RANK=3
sh sim/build_top3.sh "$W/top" 2 -GREAL=3 -GLINK_UNITS=16
IDS="$PWD/sim/ids8.txt"; cd "$W/top"
./Vdie_top_ring3 "$IMAGE" "$W/stream" "$IDS" $(cat fence.txt) --rank 3 --tokens 2 --rate 1.04 --sealed sealed
```

`--rate` sets how many 64-byte beats per clock the simulated memory gives each lane.

| Program | Job |
| --- | --- |
| `golden/router_tables.py` | Makes the lookup table for expert scores |
| `golden/die_model.py` | Computes the expected values for all eight dies. It models layers 0 and 1. With `--layers 64`, layers 2 to 63 reuse layer 1's weights |
| `sim/build_image.py` | Builds one die's memory image |
| `sim/range_cert.py` | Bounds the size of every value the weights can produce, and writes a certificate |
| `sim/seal_image.py` | Encrypts the image and makes the fingerprint table and digests. It refuses an image without a certificate, except with the public test key and `--no-range-cert` |
| `sim/build_top3.sh` | Runs the sealing tool and builds the simulation. Without `RANGE_CERT` it seals a test image |

The test needs at least two tokens to exercise attention over earlier rows.

[`sim/ergo_identity.py`](sim/ergo_identity.py) hashes the image, layout and lookup tables, and the simulation refuses to run if one of them changes. Set `ERGO_EXPECT` to a model value from an earlier `identity.json` to insist on the same input. **These values identify a test input. They don't approve a model.** Approval comes from the fingerprint digests built into the die.

## Eight complete dies

The [card bench](../ergo-card/README.md) uses all eight images and the same two layers. Its four recorded runs predate the latest K/V change. The whole-die test above covers that change. We haven't run the card commands here from start to finish, and the four recorded runs used the earlier die commit and our own cluster scripts.

## A full-depth build

[Limits](LIMITS.md#what-has-been-tested) gives the result of one 64-layer run. **You can't repeat that run from these files.** Its software model and image tool read the weights of every layer, and we don't include these programs. Its [circuit](LIMITS.md#the-64-layer-run) also differs slightly.

The tools here reuse layer 1's weights for layers 2 to 63. They are meant for a build with the full amount of work, which doesn't give Ergo's tokens. We haven't run such a build with this circuit.

Check these two settings when you change the depth.

- **`ROOT_PAGES`, the size of the fingerprint table.** The 64-layer layout has 140,864 entries. Padded to whole blocks of 1,024, that's 141,312. The default, 134,705, is too small. `ROOT_SPLIT`, `ROOT_HI_BASE` and the digest file must match the table. `sim/seal_image.py` writes all of them, and `build_top3.sh` passes them on.
- **`PIN_RUN_AT`, the start deadline.** The default deadline of 4,194,304 clocks covers the fingerprint table bound. Check all startup work for the chosen build. `build_top3.sh` uses a shorter one for small tests, so set `PIN_RUN_AT=4194304`.
