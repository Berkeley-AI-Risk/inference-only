"""Generate public lab Home signatures for the same trained Qwen deployment as the treaty fixtures."""
import argparse
import hashlib
from pathlib import Path

from make_fixtures import GROUP, RANKS, REFERENCE_HASH, sign_for_member

DOMAIN = b"NDIE-HOME-v1".ljust(16, b"\0")


def grant(rank, serial=1, start=100, end=140, epoch=1, boot=11, context=GROUP):
    return (DOMAIN + context + boot.to_bytes(16, "big") +
            b"".join(v.to_bytes(8, "big") for v in (epoch, serial, start, end, rank)) + bytes(24))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("reference", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    if hashlib.sha256(args.reference.read_bytes()).hexdigest() != REFERENCE_HASH:
        raise ValueError("Unexpected test signer")
    # One grant per rank at offsets rank*1580 (test_group.cpp reads them from HOME_RANK0), then the controls.
    last = RANKS - 1
    cases = [(f"rank{rank}", grant(rank)) for rank in range(RANKS)]
    cases += [(f"renew{last}", grant(last, serial=2, end=155)), ("epoch2", grant(3, epoch=2)),
              ("boot12", grant(5, boot=12)), ("other", grant(6, context=bytes(32))),
              ("overlong", grant(last, serial=3, end=10000000))]
    key, messages = sign_for_member((19, args.reference, cases))
    raw = bytearray()
    defs = []
    for name, body in cases:
        signed = messages[f"{name}_19"][1:]  # Home has one fixed key and no member byte.
        assert len(body) == 128 and len(signed) == 1580 and signed[:128] == body
        defs.append(f"localparam int HOME_{name.upper()}={len(raw)};")
        raw.extend(signed)
    defs += [f"localparam int HOME_BYTES={len(raw)};",
             f"localparam logic [127:0] HOME_ID=128'h{key[8:24].hex()};",
             f"localparam logic [255:0] HOME_ROOT=256'h{key[24:56].hex()};"]
    args.destination.mkdir(parents=True, exist_ok=True)
    (args.destination/"leases.hex").write_text("".join(f"{v:02x}\n" for v in raw))
    (args.destination/"home_params.svh").write_text("\n".join(defs)+"\n")
    print(len(cases), "verified test grants", hashlib.sha256(raw).hexdigest())


if __name__ == "__main__":
    main()
