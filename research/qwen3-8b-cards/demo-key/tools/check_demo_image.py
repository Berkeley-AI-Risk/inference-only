#!/usr/bin/env python3
"""Open the demonstration-sealed image independently of the sealing code and compare it
with the plaintext card image, page by page.

Uses no code from the sealing tool. Two implementations:
  1. pyca/cryptography AES-256-GCM: decrypt and authenticate every page (ciphertext from
     weights.bin, tag from roots-tags.bin) and require the plaintext to equal model.bin.
  2. The system OpenSSL command line, AES-256-CTR: re-encrypt sampled pages with the GCM
     counter (J0 = nonce || 00000001, data starts at J0 + 1) and require equal ciphertext.
     OpenSSL's `enc` has no GCM mode, so tags are checked by (1) and by the RTL replays.
It also checks the receipt, the root-table halves of roots-tags.bin and the key derivation,
and that a wrong key, a changed tag and a changed ciphertext byte are refused.

usage: check_demo_image.py SEALED MODEL_BIN [--openssl PATH] [--every N] [--jobs J]
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
from pathlib import Path
import shutil
import subprocess

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

PAGES, PAGE, BLOCK, ROOTS = 134705, 65536, 1024, 32768
MODEL = bytes.fromhex("611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df")
LAYOUT = bytes.fromhex("47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a")
AAD = b"NDIE-IMMUTABLE-PAGE-v1\0" + MODEL + LAYOUT
LABEL = ("inference-only eight-die Qwen3-8B card, release candidate 1: "
         "PUBLIC DEMONSTRATION weight key. Not secret. Protects nothing.")
TRAINED_PAGE = 115585 + 9707 * 8192 // PAGE   # page holding token 9707's embedding row (116798)


def tag_offset(number):
    return (number // BLOCK) * PAGE + ROOTS + (number % BLOCK) * 16


def check_range(job):
    sealed, model, key, start, stop = job
    cipher = AESGCM(key)
    table = (sealed / "roots-tags.bin").open("rb")
    with (sealed / "weights.bin").open("rb") as w, model.open("rb") as m:
        w.seek(start * PAGE); m.seek(start * PAGE)
        for number in range(start, stop):
            body, plain = w.read(PAGE), m.read(PAGE)
            table.seek(tag_offset(number)); tag = table.read(16)
            nonce = number.to_bytes(12, "big")
            if cipher.decrypt(nonce, body + tag, AAD + nonce) != plain:
                raise ValueError(f"page {number} decrypts to other bytes")
    table.close()
    return stop - start


def ctr(openssl, key, number, data):
    iv = number.to_bytes(12, "big") + (2).to_bytes(4, "big")
    out = subprocess.run([openssl, "enc", "-aes-256-ctr", "-K", key.hex(), "-iv", iv.hex(), "-nosalt"],
                         input=data, capture_output=True, check=True, timeout=60).stdout
    return out


def refused(cipher, nonce, record, aad):
    try:
        cipher.decrypt(nonce, record, aad)
    except InvalidTag:
        return True
    return False


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("sealed", type=Path)
    p.add_argument("model", type=Path)
    p.add_argument("--openssl", default=shutil.which("openssl"))
    p.add_argument("--every", type=int, default=97, help="OpenSSL sample stride in pages")
    p.add_argument("--jobs", type=int, default=4)
    a = p.parse_args()
    key = (a.sealed / "demo-key.bin").read_bytes()
    if key != hashlib.sha256(LABEL.encode("ascii")).digest():
        raise SystemExit("demo-key.bin is not SHA-256 of the published label")
    receipt = json.loads((a.sealed / "sealed.json").read_text())
    sizes = {"weights.bin": PAGES * PAGE, "roots-tags.bin": 132 * PAGE}
    for name, size in sizes.items():
        if (a.sealed / name).stat().st_size != size:
            raise SystemExit(f"{name} size")
    digests = {}
    for name in ("weights.bin", "roots-tags.bin", "demo-key.bin"):
        h = hashlib.sha256()
        with (a.sealed / name).open("rb") as f:
            while chunk := f.read(8 << 20):
                h.update(chunk)
        digests[name] = h.hexdigest()
    if (digests["weights.bin"], digests["roots-tags.bin"]) != (receipt["ciphertext_sha256"], receipt["tag_table_sha256"]):
        raise SystemExit("receipt hashes differ from the files")
    h = hashlib.sha256()
    with a.model.open("rb") as f:
        while chunk := f.read(8 << 20):
            h.update(chunk)
    if h.digest() != MODEL or receipt["model_sha256"] != MODEL.hex():
        raise SystemExit("model.bin is not the card image 611c8b86...")
    # 1. every page through pyca/cryptography
    step = 2048
    jobs = [(a.sealed, a.model, key, s, min(s + step, PAGES)) for s in range(0, PAGES, step)]
    with ProcessPoolExecutor(max_workers=a.jobs) as pool:
        opened = sum(pool.map(check_range, jobs))
    if opened != PAGES:
        raise SystemExit("page coverage")
    # 2. sampled pages through the OpenSSL command line (CTR body only)
    sample = sorted(set(range(0, PAGES, a.every)) | {1, PAGES - 1, TRAINED_PAGE - 1, TRAINED_PAGE, TRAINED_PAGE + 1})
    with (a.sealed / "weights.bin").open("rb") as w, a.model.open("rb") as m:
        for number in sample:
            w.seek(number * PAGE); m.seek(number * PAGE)
            if ctr(a.openssl, key, number, m.read(PAGE)) != w.read(PAGE):
                raise SystemExit(f"OpenSSL ciphertext differs at page {number}")
    version = subprocess.run([a.openssl, "version"], capture_output=True, text=True).stdout.strip()
    # 3. refusals on page 0
    with (a.sealed / "weights.bin").open("rb") as w:
        body = w.read(PAGE)
    with (a.sealed / "roots-tags.bin").open("rb") as t:
        t.seek(tag_offset(0)); tag = t.read(16)
    nonce = bytes(12)
    good = AESGCM(key)
    refusals = dict(
        wrong_key=refused(AESGCM(hashlib.sha256(b"other").digest()), nonce, body + tag, AAD + nonce),
        changed_tag=refused(good, nonce, body + bytes([tag[0] ^ 1]) + tag[1:], AAD + nonce),
        changed_ciphertext=refused(good, nonce, bytes([body[0] ^ 1]) + body[1:] + tag, AAD + nonce),
        wrong_page_number=refused(good, (1).to_bytes(12, "big"), body + tag, AAD + (1).to_bytes(12, "big")),
    )
    if not all(refusals.values()):
        raise SystemExit(f"a tampered page was accepted: {refusals}")
    print(json.dumps(dict(passed=True, pages_opened_pyca=opened, plaintext_equal_to_model_bin=True,
                          openssl=version, openssl_pages_checked=len(sample), trained_page=TRAINED_PAGE, refusals=refusals,
                          model_sha256=MODEL.hex(), **{k.replace(".bin", "_sha256").replace("-", "_"): v
                                                        for k, v in digests.items()}), indent=2))


if __name__ == "__main__":
    main()
