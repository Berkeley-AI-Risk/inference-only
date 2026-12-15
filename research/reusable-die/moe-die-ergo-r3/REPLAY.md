# Replaying the die and card simulations

Run the commands below in a checkout of the complete public repository. Use Python 3 with NumPy, a C compiler for the numerical kernel, Verilator 5, make, C++17 and OpenSSL development headers. The eight-real-die build is large. Its Linux driver splits the model into shared libraries to stay within linker limits.

## Prepare the numerical inputs

Set `DIE` to the absolute path of this directory and `WORK` to a new directory on a disk with space for the images and builds. Set `WDIR` to a local copy of [Amazon-FMR/Ergo](https://huggingface.co/Amazon-FMR/Ergo/tree/6c3135eb42c8ef2ae46eb693e1a503f57432ff26) at the linked revision. The checkpoint's config, weight index and referenced shards must be available. The reader memory-maps the shards. Inputs, plaintext images and intermediate arrays stay on your system.

```sh
CARD="$DIE/../ergo-card"
mkdir -p "$WORK/image" "$WORK/s1"
export PY=python3
export LUT="$WORK/sigmoid_q32.hex"
"$PY" -B "$DIE/golden/router_tables.py" lut "$LUT"
"$PY" -B "$DIE/golden/die_model.py" --wdir "$WDIR" --ids "$DIE/sim/ids8.txt" \
  --tokens 4 --layers 64 --out "$WORK/reference64"
IDS=$(tr -s '[:space:]' ',' < "$DIE/sim/ids8.txt" | sed 's/,$//')
"$PY" -B "$DIE/sim/build_image.py" --wdir "$WDIR" --out "$WORK/image" \
  --ids "$IDS" --experts all --die 0
"$PY" -B "$CARD/sim/make_card_idx64.py" "$DIE" "$WORK/image" --dies 0
ln -s "$WORK/image/die0.img" "$WORK/s1/die0.img"
ln -s "$WORK/image/die0.64.idx" "$WORK/s1/die0.img.idx"
```

The first four inputs begin with token ID 2. The original four-token 64-layer reference `die_stream.bin` has SHA-256 `28dbe5184cc8c43633c8114ed24e586c948104bd3b92b3b4b77907af4a26b2f1`. S1 consumed its first token. Both the image and reference use layer 1's trained tensors for layers 2–63. The attention schedule and record identities follow the actual layer index.

## Check the input identity

Each new build requires `ERGO_IMAGES`. The bench will check the same
image, index, configuration, schedule, fence and lookup tables at runtime.
Keep those files unchanged. For a quick preflight add `STEP=identity` to
either build invocation below, using a separate fresh output directory.
This writes `identity.json` without invoking Verilator. Inspect the
[identifiers and scope](IDENTITY.md). To require a previously reviewed
fixture, set `ERGO_EXPECT` to its 64-character lowercase `model_sha256`
when building. Use a separate expectation for each die or card profile.
The generated identifiers replace historical fixed test values.
The clock and token figures below are historical comparison targets.

## One complete die and seven reference peers

```sh
ERGO_IMAGES="$WORK/s1" SAVABLE=0 sh "$DIE/sim/build_top3.sh" "$WORK/build-die" 64 -GLINK_UNITS=16
cd "$WORK/build-die"
read -r lo hi < fence.txt
./Vdie_top_ring3 "$WORK/s1/die0.img" "$WORK/reference64" "$DIE/sim/ids8.txt" \
  "$lo" "$hi" --tokens 1 --rate 1.04 --verbose 1
```

Check token 85542 at 2,186,754 clocks, 242,207 compared words, zero differing words and zero requests without run permission. The reference index records collectives in a different order for 882 transfers. The bench matches their identifiers and compares the payloads. The [historical totals](evidence/bf16-word-counts.md) separate this comparison from the order diagnostic.

## Eight complete dies

Build an image for each of the other seven ranks by repeating the image command above with `--die 1` through `--die 7`. For a two-layer check, create a second stream and use the two-layer image indexes.

```sh
"$PY" -B "$DIE/golden/die_model.py" --wdir "$WDIR" --ids "$DIE/sim/ids8.txt" \
  --tokens 2 --layers 2 --out "$WORK/reference2"
ERGO_IMAGES="$WORK/image" sh "$CARD/sim/build_card_s8.sh" "$DIE" "$WORK/build-card" 2
cd "$WORK/build-card"
read -r lo hi < fence.txt
./Vergo_card_s8_tb "$WORK/image" "$WORK/reference2" "$DIE/sim/ids8.txt" \
  "$lo" "$hi" --tokens 2 --rate 1.04 --scenario clean
```

For 64 layers, generate all eight 64-layer indexes with `make_card_idx64.py` (omit `--dies`), use a separate 64-layer build with `ERGO_INDEX_SUFFIX=.64.idx` and the 64-layer reference, and pass `--idx-suffix .64.idx`. Check the token and collective counts on every rank in addition to the simulator exit code.
