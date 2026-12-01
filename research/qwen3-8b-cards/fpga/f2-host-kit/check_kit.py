#!/usr/bin/env python3
"""Check the F2 host kit of this folder without hardware.

usage: python3 -I -B fpga/f2-host-kit/check_kit.py CARD --json OUT

CARD is the card folder (research/qwen3-8b-cards). The script checks that
  1. every file listed in fpga/f2-host-kit/SHA256SUMS has that hash, and no other file is in the kit;
  2. the kit's own hash lists hold for the files it ships (z2sc-pair/SHA256SUMS, and s16c-pair/SHA256SUMS
     when the 16x4 die is the two-FPGA pair) and for the native reference traces it expects, which assemble.sh
     copies from evidence/ (the addon-k3/refs-labelled entries of z2sc-pair/SHA256SUMS against
     evidence/native-refs/addon-k3/refs-labelled/; those of s16c-pair/SHA256SUMS, or
     z2s16-whole/addon-s16/refs.sha256, against evidence/16x4/native-refs/refs-labelled/);
  3. the identity each kit checks on hardware is the release one: tag 0x2a on both slots for z2sc; for the
     16x4 die, tag 0x16042B on one slot (z2s16, whole) or tag 0x16042C on both slots (s16c pair); probe
     width 0 everywhere.
The kit holds exactly one 16x4 folder: z2s16-whole/ or s16c-pair/.
It writes a JSON summary and exits 1 on any failure. It does not build or run anything.
"""
import hashlib
import json
import re
import sys
from pathlib import Path


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def sums(path):
    out = {}
    for line in path.read_text().splitlines():
        h, name = line.split("  ", 1)
        out[name] = h
    return out


def main():
    a = sys.argv[1:]
    if len(a) != 3 or a[1] != "--json":
        sys.exit(__doc__)
    card, out = Path(a[0]), Path(a[2])
    kit = card / "fpga/f2-host-kit"
    fails, res = [], {}

    listed = sums(kit / "SHA256SUMS")
    present = sorted(p.relative_to(kit).as_posix() for p in kit.rglob("*") if p.is_file())
    for n in present:
        if n != "SHA256SUMS" and n not in listed:
            fails.append(f"kit: unlisted file {n}")
    for n, h in listed.items():
        if not (kit / n).is_file() or sha(kit / n) != h:
            fails.append(f"kit: {n} missing or hash differs")
    res["kit_files"] = len(listed)

    refs8 = card / "evidence/native-refs/addon-k3/refs-labelled"
    refs16 = card / "evidence/16x4/native-refs/refs-labelled"

    def pair_sums(folder, refs):
        zs = sums(kit / folder / "SHA256SUMS")
        for n, h in zs.items():
            p = refs / n.split("/")[-1] if n.startswith("addon-k3/refs-labelled/") else kit / folder / n
            if not p.is_file() or sha(p) != h:
                fails.append(f"{folder}/SHA256SUMS: {n} missing or hash differs")
        return len(zs)
    res["z2sc_pair_sums"] = pair_sums("z2sc-pair", refs8)

    smoke8 = (kit / "z2sc-pair/f2_smoke_onecfg.cpp").read_text()
    row = r"\{'%s', \d+, \d+, \d+, \d+, 0\}"  # Expect {side, in, out, peer_in, peer_out, probe width}
    pair_re = r"EXPECT\[2\] = \{" + row % "A" + ", " + row % "B" + r"\}"
    checks = {
        "z2sc tag 0x2a": "(info >> 8) == 0x00002au" in smoke8,
        "z2sc probe width 0 on sides A and B": re.search(pair_re, smoke8) is not None,
    }
    whole, pair = (kit / "z2s16-whole").is_dir(), (kit / "s16c-pair").is_dir()
    if whole == pair:
        fails.append("kit: exactly one 16x4 folder expected (z2s16-whole/ or s16c-pair/)")
    if whole:
        rs = sums(kit / "z2s16-whole/addon-s16/refs.sha256")
        for n, h in rs.items():
            p = refs16 / n.split("/")[-1]
            if not p.is_file() or sha(p) != h:
                fails.append(f"addon-s16/refs.sha256: {n} missing or hash differs")
        res["z2s16_refs"] = len(rs)
        smoke16 = (kit / "z2s16-whole/f2_smoke_one.cpp").read_text()
        checks["z2s16 tag 0x16042B"] = "(info >> 8) == 0x16042Bu" in smoke16
        checks["z2s16 probe width 0"] = re.search(r"EXPECT\[NS\] = \{" + row % "A" + r"\}", smoke16) is not None
    if pair:
        res["s16c_pair_sums"] = pair_sums("s16c-pair", refs16)
        smoke16 = (kit / "s16c-pair/f2_smoke_onecfg.cpp").read_text()
        checks["s16c tag 0x16042C"] = "(info >> 8) == 0x16042cu" in smoke16.lower()
        checks["s16c probe width 0 on sides A and B"] = re.search(pair_re, smoke16) is not None
    for k, ok in checks.items():
        if not ok:
            fails.append(f"identity: {k} not found")
    res["identity"] = sorted(k for k, ok in checks.items() if ok)
    res["fails"] = fails
    res["result"] = "PASS" if not fails else "FAIL"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(res, indent=1, sort_keys=True) + "\n")
    for f in fails:
        print("FAIL", f)
    print(f"F2_HOST_KIT {res['result']} files={len(listed)}")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
