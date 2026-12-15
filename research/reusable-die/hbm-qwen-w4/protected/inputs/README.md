# Prepare the protected card inputs

Run the commands below from `hbm-qwen-w4/protected`. This procedure uses only
deterministic public simulation values. Keep all generated data outside Git.
Never supply a live credential or use this recipe to provision a device.

Use a little-endian host, Python 3.10 or newer with the
[pinned packages](../../requirements.txt), a C++17 compiler, pkg-config and
OpenSSL 3 development files. Allow 12 GiB of scratch beyond the source image
for this step. Building the simulator requires additional space.

## Start with the approved demonstration image

If you already have the [card image](../../card/REPRODUCE.md#prepare-and-check-the-inputs),
set `IMAGE` to its absolute directory path. Otherwise, follow the
[W8 export instructions](../../REPRODUCE.md#reconstruct-the-w8-model) and set
`MODEL` to the absolute path of the resulting four-shard `model.bin`. Then run

```sh
set -eu
export PYTHON=${PYTHON:-python3}
public=$(cd ../../../.. && pwd)
x=$(mktemp -d /tmp/qwen-card.XXXXXXXX)
IMAGE="$x/image"
"$PYTHON" -B ../card/scripts/image.py "$public" "$MODEL" "$IMAGE"
cmp ../card/evidence/image.json "$IMAGE/manifest.json"
```

## Generate and verify

Use a new, empty scratch directory for each attempt. The recipe reads the
original image without modifying it and runs offline.

```sh
set -eu
b=$(mktemp -d /tmp/qwen-protected.XXXXXXXX)
sh inputs/prepare.sh "$IMAGE" "$b"
```

Keep `b` for the simulator. The last line should read
`PASS RTL, sealed image, 516 banks, grants, history and commitments`.
To repeat just the file checks after preparation, run

```sh
"${PYTHON:-python3}" -B inputs/check.py "$b"
```

| Scratch path | Contents |
| --- | --- |
| `rom/` | 512 projection banks, four embedding banks and their hash manifest |
| `image/` | Four sealed shards, six immutable tables, softmax ROM, links to all 516 banks and `install.json` |
| `short.bin`, `long.bin` | Two 320-byte grants for distinct boots, each valid for 2,000,000 clocks |
| `ref/` | Four encrypted history files and four tables of SHA3-256 commitments |
| `grants`, `synthetic.bin` | OpenSSL fixture generator and its four public test keys for long-session history |

Keep `image/` and `rom/` together. Discard any partial output if preparation fails.

## What the checks establish

[roots.py](roots.py) checks the eleven image files against the repository's
[pinned manifest](../../card/evidence/image.json). It authenticates each
4 KiB page with AES-GCM and computes its SHA3-256 digest in the byte order
expected by the RTL. The hash of the complete bank manifest must match the
independent pin in the script.

[seal.py](seal.py) verifies the [RTL manifest](../rtl/sources.sha256),
the bank files, all page tags and every plaintext digest before resealing
with four rank-specific simulation keys. [image.py](image.py) checks
decryption, rejects unchanged ciphertext, verifies each written shard and
repeats the conversion against the files the simulator will read. The
comparison covers all 2,151,680 pages, tags and padding. The installation
manifest binds the RTL, banks, model, layout, six tables, sealed shard hashes
and simulated card identity. The RTL manifest separately binds the softmax ROM.

[grants.cpp](grants.cpp) uses the [OpenSSL oracle](oracle.hpp) to create
grants for sessions `0x88650001` and `0x88660001` and derive the four
long-session K/V keys with KMAC256. [checkpoint.py](checkpoint.py) generates
the seeded BF16 history twice with the [card oracle](../../card/oracle/history.py).
It checks the original encrypted history against the published hashes and
writes the same rows under the new keys. For each rank and layer, the four
streams K0, K1, V0 and V1 each have 64 independent digest chains selected by
position modulo 64. The script hashes the descriptor, row and previous
digest for each of the first 4,095 positions. The final position is left for
the circuit to compute. This seeded trial measures one decode with a full
context. It does not time a 4,096-token prefill.

[check.py](check.py) checks the [published hashes](pins.json), the complete
image file set and its bank bindings, plus the exact RTL and ROM manifests.
The fixed keys and sessions make the simulation reproducible. These checks
do not establish hardware key isolation or device authorization.
