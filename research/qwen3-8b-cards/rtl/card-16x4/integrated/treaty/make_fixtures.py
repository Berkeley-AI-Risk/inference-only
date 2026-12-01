"""Rebuild public test envelopes using the independently implemented LMS reference."""
import argparse
import hashlib
import importlib.util
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

REFERENCE_HASH = "a568a80976dd35a7d4143e714758fc44af0c19bf9a029f42baceb6779bb7bd1b"
DOMAIN = b"NDIE-TREATY-v1".ljust(16, b"\0")
# These are the hashes checked by the trained full-decoder replay. The treaty
# names the exact weight-image digest, plus a separate deployment commitment.
MODEL = bytes.fromhex("611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df")
LAYOUT = bytes.fromhex("47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a")
PAGE_ROOTS = bytes.fromhex("cd60b9ed6a56c9f61beddcb14c13c362382a7eb6c706724f262280983197635f")
# The deployment commitment names the ordered rank membership, so each card shape has its own.
# QWEN_CARD_RANKS selects it (8 by default: the enrolled lab identity; 16: the 16 x 4 lab card,
# the same formula with "16x64" and ranks 0..15, as in qwen_field_authority.sv).
import os
RANKS = int(os.environ.get("QWEN_CARD_RANKS", "8"))
if RANKS not in (8, 16):
    raise ValueError("card ranks")


def deployment(ranks):
    return hashlib.sha256(b"NDIE-LAB-1/Qwen3-8B-W8/greedy/%dx64/ranks:" % ranks
                          + bytes(range(ranks)) + MODEL + LAYOUT + PAGE_ROOTS).digest()


GROUP = deployment(RANKS)
OTHER = hashlib.sha256(b"another model").digest()
BOOT_A, BOOT_B = (n.to_bytes(16, "big") for n in (11, 12))
# Each (signer, record) gets a distinct leaf. Replays reuse the same signature.
CASES = [
    ("allow", 1, 1, MODEL, BOOT_A, 100, 160, [0, 1, 2]),
    ("other", 1, 1, OTHER, BOOT_A, 100, 160, [0, 1]),
    ("deny", 2, 2, MODEL, bytes(16), 0, 0, [1, 2]),
    ("old_epoch_new_boot", 1, 1, MODEL, BOOT_B, 120, 180, [0, 2]),
    ("equal_epoch_new_boot", 1, 2, MODEL, BOOT_B, 120, 180, [0, 2]),
    ("relist", 1, 3, MODEL, BOOT_B, 120, 180, [0, 2]),
    ("long", 1, 4, MODEL, BOOT_B, 120, 10000000, [0, 1]),
    ("allow_later", 1, 1, MODEL, BOOT_A, 101, 159, [1]),
]


def sign_for_member(row):
    key_id, source, records = row
    spec = importlib.util.spec_from_file_location("lms_reference", source)
    lib = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lib)
    lib.LMS_TYPE, lib.TREE_HEIGHT, lib.SIG_BYTES = 6, 10, 1452
    # A different corpus gets a different public test tree and fresh signing leaves.
    seed = bytes([key_id]) + b"".join(msg for _, msg in records)
    tree_id = int.from_bytes(hashlib.sha256(b"treaty-test/" + seed).digest()[:4], "big")
    issuer = lib.DemoAuthority(tree_id)
    results = {}
    for leaf, (name, msg) in enumerate(records):
        sig = issuer.sign_reserved_leaf(msg, leaf)
        if not lib.lms_verify(issuer.public_key, msg, sig):
            raise ValueError("bad independently generated signature")
        results[f"{name}_{key_id}"] = bytes([key_id]) + msg + sig
    return issuer.public_key, results


def main():
    args = argparse.ArgumentParser()
    args.add_argument("reference", type=Path)
    args.add_argument("output", type=Path)
    p = args.parse_args()
    if hashlib.sha256(p.reference.read_bytes()).hexdigest() != REFERENCE_HASH:
        raise ValueError("reference source changed")
    jobs = [[] for _ in range(3)]
    for name, action, epoch, model, nonce, start, end, signers in CASES:
        msg = (DOMAIN + bytes([action]) + bytes(7) + epoch.to_bytes(8, "big") + model +
               GROUP + nonce + start.to_bytes(8, "big") + end.to_bytes(8, "big"))
        if len(msg) != 128:
            raise ValueError("wire length")
        for member in signers:
            jobs[member].append((name, msg))
    p.output.mkdir(parents=True, exist_ok=True)
    directory, wires, keys = {}, bytearray(), []
    with ProcessPoolExecutor(max_workers=3) as pool:
        for key, outputs in pool.map(sign_for_member, [(i, p.reference, rs) for i, rs in enumerate(jobs)]):
            keys.append(key)
            for name, envelope in outputs.items():
                directory[name] = len(wires)
                wires.extend(envelope)
    (p.output / "envelopes.hex").write_text("".join(f"{b:02x}\n" for b in wires))
    defs = [f"localparam int OFF_{name.upper()}={offset};" for name, offset in directory.items()]
    for symbol, value in [("MODEL", MODEL), ("GROUP", GROUP)]:
        defs.append(f"localparam logic [255:0] {symbol}=256'h{value.hex()};")
    # Packed key array index zero occupies the low bits.
    for symbol, lo, hi in [("IDS", 8, 24), ("ROOTS", 24, 56)]:
        value = b"".join(k[lo:hi] for k in reversed(keys))
        defs.append(f"localparam logic [{len(value)*8-1}:0] {symbol}={len(value)*8}'h{value.hex()};")
    defs.append(f"localparam int FIXTURE_BYTES={len(wires)};")
    (p.output / "fixture_params.svh").write_text("\n".join(defs)+"\n")
    print(len(directory), "verified H10 signed envelopes", hashlib.sha256(wires).hexdigest())


if __name__ == "__main__":
    main()
