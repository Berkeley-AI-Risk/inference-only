# Independent decoder references

The [generator](prepare.py) reads the pinned W8 four-shard image and contracts its tiled weights directly with signed activation codes. It uses the published numerical conventions, including an ordered FP32 sum of squares, the fixed softmax table, tree dot products, ordered FP32 value accumulation and BF16 nearest-even rounding. It does not read simulated projection results, per-rank weight streams, RTL constants or the RTL's decisions.

- **Short** starts with token 9707 at position 0. It retains all layers' computed K/V and feeds the first emitted token, 11, into position 1. The second output is 358. The independent calculation matched all 1,302 boundary hashes from the first two steps of the eight-step [published receipt](https://github.com/Berkeley-AI-Risk/inference-only/blob/aee77f737c1a6dbe83b2d6f71b5d1a3f955ba09b/research/qwen3-8b-cards/rtl/card/memory-fabric/validation/full-decoder/receipts/oracle.json.gz). That older receipt identifies the original layout. This calculation checks the numerical agreement using the four-shard layout. The [short record](short.json) extracts the 72 end-of-layer hashes.
- **Long** computes token 9707 at position 4,095 against seeded previous K/V. The first four end-of-layer hashes match the [published fixture](https://github.com/Berkeley-AI-Risk/inference-only/blob/aee77f737c1a6dbe83b2d6f71b5d1a3f955ba09b/research/reusable-die/hbm-qwen-w4/evidence/fixture.json). The same random sequence continues through layer 35. The independent greedy output is also 9707. The [long record](long.json) gives all 36 residual hashes and the vocabulary projection hash. This test measures long-context decode with synthetic history. It skips prefill and does not establish that a real prompt reaches the seeded state.

Each residual digest covers 4,096 little-endian BF16 words, after addition of the down projection. The head digest covers the 151,936 BF16 logits before greedy selection. The output text files have one line per step with position, input token, predicted token and 36 hex residual hashes. The [expected digests](sha256.json) bind the two JSON files, two text files and four generated histories. Keep generated payloads outside Git.

## Simulation-only history

[history.py](history.py) emits one file per rank in increasing logical record order. Each of 36 layers has four streams (K0, K1, V0, V1) with 4,096 slots of 320 bytes. Every last slot is a zero placeholder that the loader skips. The die must compute, seal and write position 4,095 itself. The other 2,358,720 records use the wire format of [w4_record](../transport/w4_record.sv), session 65537, source and destination equal to rank, kind 0 or 1 for K or V and index 0 or 1 for the on-die head. The sixth entry of the demonstration key file protects history. Reserve this demonstration key and session pair for this fixed synthetic fixture. Use a distinct session for short decode to avoid repeated GCM nonces with different data. These reproducible keys offer no security for deployment.

Every generated record is decrypted and checked in software before writing. A scalar GF(2¹²⁸) recurrence verifies the byte-table K14 computation on three positions of every stream. An independent RTL test regenerates four plaintext rows per stream directly from the seeded generator, rechecks all eight file digests and feeds 2,304 records to the real opener. All 294,912 BF16 words matched. See the [run output](results.txt).

## Reproduction

Set `PUBLIC` to the checkout root. Use the [simulation environment](../REPRODUCE.md#prepare-a-full-simulation) with NumPy 1.26.4, cryptography 46.0.7, Verilator 5.050 and a C++17 compiler. Prepare the demo image with [image.py](../scripts/image.py). MODEL is the original four-shard W8 model.bin. The preparer verifies the full model, layout, released short and four-layer references and demo key file by SHA-256 before creating a fresh output directory. Allow at least 800 MB for the histories plus Verilator scratch. From this directory run

```sh
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHON=python3
"$PYTHON" -B prepare.py "$PUBLIC" "$MODEL" "$IMAGE/keys.hex" "$SCRATCH/ref"
sh check.sh "$PUBLIC" "$SCRATCH/ref" "$IMAGE/keys.hex" "$SCRATCH/check"
```

The recorded transcript combines both commands. The final `PASS history` line comes from `check.sh`.
