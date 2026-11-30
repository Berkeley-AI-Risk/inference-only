#!/usr/bin/env python3
"""Write the PUBLIC DEMONSTRATION weight key of the eight-die Qwen3-8B card (RC1).

The key is SHA-256 of a fixed, published ASCII label. Anyone can recompute it:

    printf '%s' "$(python3 -I -B make_demo_key.py --label)" | shasum -a 256

It is not secret and protects nothing. It exists so that readers can rerun the
encrypted replays and simulations. It is not, and is not derived from, any lab key.
"""
import argparse
import hashlib
import json
from pathlib import Path

LABEL = ("inference-only eight-die Qwen3-8B card, release candidate 1: "
         "PUBLIC DEMONSTRATION weight key. Not secret. Protects nothing.")
KEY = hashlib.sha256(LABEL.encode("ascii")).digest()
KEY_SHA256 = hashlib.sha256(KEY).hexdigest()


def record():
    return {
        "schema": "ndie-public-demo-key-v1",
        "secret": False,
        "purpose": ("Public demonstration value. Anyone with this file can decrypt the demonstration "
                    "image. It is not a production secret and gives no confidentiality."),
        "derivation": "weight_aes256_key = SHA-256(label as ASCII bytes, no trailing newline)",
        "label": LABEL,
        "weight_aes256_key_hex": KEY.hex(),
        "key_file_sha256": KEY_SHA256,
        "aead": "AES-256-GCM, 96-bit nonce = page number (big-endian), 16-byte tag",
        "associated_data": "b'NDIE-IMMUTABLE-PAGE-v1\\0' + model sha256 + layout sha256 + nonce",
        "not_the_lab_key": ("The private lab key was drawn by AESGCM.generate_key (os.urandom). "
                            "This key is computed from the label above only."),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--label", action="store_true", help="print the label and exit")
    parser.add_argument("--key", type=Path, help="write the 32-byte key here (refuses an existing file)")
    parser.add_argument("--json", type=Path, help="write PUBLIC-DEMO-KEY.json here (refuses an existing file)")
    args = parser.parse_args()
    if args.label:
        print(LABEL, end="")
        return
    if args.key:
        with args.key.open("xb") as f:
            f.write(KEY)
    if args.json:
        with args.json.open("x") as f:
            f.write(json.dumps(record(), indent=2) + "\n")
    print(KEY.hex())


if __name__ == "__main__":
    main()
