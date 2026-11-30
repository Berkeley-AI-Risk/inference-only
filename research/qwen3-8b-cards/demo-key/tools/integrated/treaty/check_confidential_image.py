"""Round-trip the enrolled Qwen image through encrypted pages and its existing root ROM.

Software reference. Only receipts leave memory. The content key is generated once
per invocation. Multiple ranks reading the same page use the same sealed record.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
from pathlib import Path

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

from check_model_binding import (BLOCK, GROUP, LAYOUT, METADATA, MODEL, MODEL_DIR,
                                 PAGE, PAGES, PAGE_ROOTS, checked_root_block, page_root)

AAD = b"NDIE-IMMUTABLE-PAGE-v1\0" + MODEL + LAYOUT
TAG_BYTES = 16


def invalid(cipher, nonce, record, aad):
    try:
        cipher.decrypt(nonce, record, aad)
    except InvalidTag:
        return
    raise ValueError("Invalid encrypted page accepted")


def open_approved(cipher, number, record, expected_root):
    nonce = number.to_bytes(12, "big")
    plain = cipher.decrypt(nonce, record, AAD + nonce)
    if page_root(number, plain) != expected_root:
        raise ValueError("Plaintext differs from the approved model")
    return plain


def check_pages(job):
    image, metadata, index, expected_root, key = job
    cipher = AESGCM(key)
    roots = checked_root_block(metadata, index, expected_root)
    first = index * BLOCK
    count = min(BLOCK, PAGES - first)
    with image.open("rb") as source:
        source.seek(first * PAGE)
        for number in range(first, first + count):
            plain = source.read(PAGE)
            nonce = number.to_bytes(12, "big")
            # The address and image are immutable under this single-use content key.
            aad = AAD + nonce
            record = cipher.encrypt(nonce, plain, aad)
            offset = 32 * (number - first)
            expected_page = roots[offset:offset + 32]
            recovered = open_approved(cipher, number, record, expected_page)
            if recovered != plain or len(record) != PAGE + TAG_BYTES:
                raise ValueError(f"Page round-trip {number}")
            if number == first:
                changed = bytes([record[0] ^ 1]) + record[1:]
                invalid(cipher, nonce, changed, aad)
                invalid(cipher, nonce, record[:-1] + bytes([record[-1] ^ 1]), aad)
                other = (number + 1).to_bytes(12, "big")
                invalid(cipher, other, record, AAD + other)
                invalid(cipher, nonce, record, aad + b"other image")
                alternate = AESGCM(AESGCM.generate_key(bit_length=256))
                invalid(alternate, nonce, record, aad)
                # A valid envelope still has to name the committed plaintext.
                changed_plain = bytes([plain[0] ^ 1]) + plain[1:]
                different_model = alternate.encrypt(nonce, changed_plain, aad)
                try:
                    open_approved(alternate, number, different_model, expected_page)
                except InvalidTag:
                    raise ValueError("Control did not reach the plaintext commitment") from None
                except ValueError as error:
                    if str(error) != "Plaintext differs from the approved model":
                        raise
                else:
                    raise ValueError("Accepted a correctly sealed page of a different model")
    return count


def run(private, rom, jobs):
    image = private / MODEL_DIR / "model.bin"
    layout = private / MODEL_DIR / "layout.json"
    metadata = private / METADATA
    raw_rom = rom.read_bytes()
    if hashlib.sha256(raw_rom).digest() != PAGE_ROOTS or hashlib.sha256(layout.read_bytes()).digest() != LAYOUT:
        raise ValueError("Incorrect root ROM or image layout")
    roots = [bytes.fromhex(line.decode()) for line in raw_rom.splitlines()]
    if (len(roots) != (PAGES + BLOCK - 1) // BLOCK or metadata.stat().st_size != len(roots) * PAGE
            or image.stat().st_size != PAGES * PAGE):
        raise ValueError("Image or authenticated root table geometry")
    key = AESGCM.generate_key(bit_length=256)
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        pages = sum(pool.map(check_pages, [(image, metadata, i, root, key) for i, root in enumerate(roots)]))
    if pages != PAGES:
        raise ValueError("Incomplete page coverage")
    return dict(scope="Software round-trip against the enrolled plaintext root ROM",
                model_sha256=MODEL.hex(), deployment_sha256=GROUP.hex(), root_rom_sha256=PAGE_ROOTS.hex(),
                aead="AES-256-GCM", bytes_per_page=PAGE, pages_verified=pages,
                plaintext_bytes=pages*PAGE, additional_tag_bytes=pages*TAG_BYTES,
                targeted_rejections={mode:len(roots) for mode in
                                     ("changed_ciphertext", "changed_tag", "wrong_address", "wrong_context", "wrong_key", "valid_envelope_wrong_weights")})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("private", type=Path)
    parser.add_argument("rom", type=Path)
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    print(json.dumps(run(args.private, args.rom, args.jobs), indent=2))
