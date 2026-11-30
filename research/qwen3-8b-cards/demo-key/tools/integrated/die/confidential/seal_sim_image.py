"""Seal one whole simulation image with a disposable, local-only fixture key."""
import argparse
import hashlib
import json
from pathlib import Path
import os
import sys

from cryptography.hazmat.primitives.ciphers.aead import AESGCM

sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"treaty"))
from check_confidential_image import AAD
from check_model_binding import BLOCK, LAYOUT, MODEL, METADATA, MODEL_DIR, PAGE, PAGES, PAGE_ROOTS, checked_root_block


def seal(private, rom, out):
    layout = private / MODEL_DIR / "layout.json"
    roots = rom.read_bytes()
    if hashlib.sha256(layout.read_bytes()).digest()!=LAYOUT or hashlib.sha256(roots).digest()!=PAGE_ROOTS:
        raise ValueError("Unrecognized image layout or root ROM")
    source = private / MODEL_DIR / "model.bin"
    metadata = private / METADATA
    hashes = [bytes.fromhex(line.decode()) for line in roots.splitlines()]
    if source.stat().st_size!=PAGES*PAGE or metadata.stat().st_size!=len(hashes)*PAGE:
        raise ValueError("Invalid image geometry")
    table = bytearray(metadata.read_bytes())
    for i,expected in enumerate(hashes):
        if table[i*PAGE:i*PAGE+32768]!=checked_root_block(metadata, i, expected):
            raise ValueError("Metadata changed")
    out.mkdir(mode=0o700,parents=True,exist_ok=False)
    key=AESGCM.generate_key(bit_length=256)
    cipher=AESGCM(key)
    digest, encrypted_digest=hashlib.sha256(), hashlib.sha256()
    with source.open("rb") as f,(out/"weights.bin").open("xb") as dest:
        for number in range(PAGES):
            page=f.read(PAGE);digest.update(page)
            nonce=number.to_bytes(12,"big")
            record=cipher.encrypt(nonce,page,AAD+nonce)
            dest.write(record[:-16]);encrypted_digest.update(record[:-16])
            offset=(number//BLOCK)*PAGE+32768+(number%BLOCK)*16
            table[offset:offset+16]=record[-16:]
    if digest.digest()!=MODEL:raise ValueError("Model identity mismatch")
    (out/"roots-tags.bin").write_bytes(table)
    (out/"card-key.bin").write_bytes(key)
    receipt=dict(model_sha256=MODEL.hex(),plaintext_bytes=PAGES*PAGE,pages=PAGES,
                 ciphertext_sha256=encrypted_digest.hexdigest(),tag_table_sha256=hashlib.sha256(table).hexdigest())
    (out/"sealed.json").write_text(json.dumps(receipt,indent=2)+"\n")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("private","rom","out"):parser.add_argument(name,type=Path)
    args=parser.parse_args()
    os.umask(0o077)
    seal(args.private,args.rom,args.out)
