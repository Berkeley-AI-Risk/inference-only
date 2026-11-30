"""Prepare the clocked serving group build of a work tree, as die/memory/build_signed_group.py does
from a Git revision: flat RTL export, field_fixture.hpp from the lab treaty and Home fixtures,
test_group.cpp, and the Verilator argument list (one argument per line, verilator-args.txt).
With --receipt it writes signed-build.json for a finished binary instead.

usage: build_clocked.py prepare TREE BASE OUT [--ranks R --banks B] [--confidential] [--aes-lanes N] [--early-root N] [--harness FILE]
       build_clocked.py receipt OUT
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


def prepare(a):
    tree, base, out = a.tree.resolve(), a.base.resolve(), a.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    subprocess.run([sys.executable, "-B", str(Path(__file__).with_name("export_clocked.py")), str(tree), str(base), str(out/"rtl")], check=True)
    treaty = tree / "integrated/treaty"
    # Eight ranks use the committed fixtures; sixteen use the lab fixtures generated for that deployment identity.
    suffix = "" if a.ranks == 8 else f"-{a.ranks}"
    definitions = "\n".join((treaty/p).read_text() for p in (f"fixtures{suffix}/fixture_params.svh", f"home-fixtures{suffix}/home_params.svh"))
    def constant(name):
        value, = re.findall(r"\b"+name+r"=(\d+(?:'h[0-9a-f]+)?);", definitions)
        return value
    header = ["#pragma once", "#include <array>", "#include <cstdint>", "#include <vector>", "namespace field_fixture {"]
    for var, key in (("model", "MODEL"), ("deployment", "GROUP")):
        val = int(constant(key).split("'h")[1], 16)
        words = [hex((val >> (32*i)) & 0xffffffff)+"u" for i in range(8)]
        header.append(f"constexpr std::array<uint32_t,8> {var} = {{"+",".join(words)+"};")
    for var, key in (("allow0", "OFF_ALLOW_0"), ("allow1", "OFF_ALLOW_1"), ("rank0", "HOME_RANK0")):
        header.append(f"constexpr unsigned {var}={int(constant(key))};")
    captures = {}
    for var, path in (("treaty", f"fixtures{suffix}/envelopes.hex"), ("home", f"home-fixtures{suffix}/leases.hex")):
        data = bytes.fromhex((treaty/path).read_text())
        captures[var] = hashlib.sha256(data).hexdigest()
        lines = [",".join(str(b) for b in data[i:i+32]) for i in range(0, len(data), 32)]
        header.append(f"const std::vector<uint8_t> {var}={{\n"+",\n".join(lines)+"\n};")
    (out/"field_fixture.hpp").write_text("\n".join(header)+"\n}\n")
    harness = (tree/"integrated/die/memory"/a.harness).read_bytes()
    (out/"test_group.cpp").write_bytes(harness)
    keys = ["-G"+p+"="+constant(key) for p, key in
            (("KEY_IDS", "IDS"), ("KEY_ROOTS", "ROOTS"), ("HOME_ID", "HOME_ID"), ("HOME_ROOT", "HOME_ROOT"))]
    cflags = "-std=c++17 -O2 -DQWEN_SIGNED_AUTHORITY -DQWEN_CLOCKED"
    shape = []
    if a.shape_defines:
        shape = [f"-DQWEN_CARD_RANKS={a.ranks}", f"-DQWEN_CARD_BANKS={a.banks}"]
        cflags += f" -DCARD_RANKS={a.ranks} -DCARD_BANKS={a.banks}"
    elif (a.ranks, a.banks) != (8, 8):
        raise ValueError("a shape other than 8 x 8 needs --shape-defines")
    if a.confidential:
        cflags += " -DQWEN_CONFIDENTIAL_WEIGHTS"
        keys.append("-GENCRYPTED_WEIGHTS=1'b1")
    if a.aes_lanes != 4:
        keys.append(f"-GAES_LANES={a.aes_lanes}")
    if a.early_root:
        keys.append(f"-GEARLY_ROOT={a.early_root}")
    cflags += " -DQWEN_TOKEN_TAPE"
    keys.append("-GSKIP_PREFIX_HEAD=1")
    top = "qwen_clocked_serving_group"
    args = ["--cc", "--exe", "--threads", "4", "-O2", "-Wno-fatal", "-Werror-UNOPTFLAT",
            *(["-Werror-MULTIDRIVEN"] if a.confidential else []), "+define+FFN_TEST_PROBES", *shape, "--top-module", top,
            "-GDQ_BITS=64", "-GMAX_HOME_SECONDS=60", *keys, "--Mdir", str(out/"obj"), "-f", "sources.f",
            str(out/"test_group.cpp"), "-CFLAGS", cflags]
    (out/"verilator-args.txt").write_text("\n".join(args)+"\n")
    profile = dict(top=top, revision="work tree "+tree.name+" (die RTL: packet PRIVATE-REVISION + shared-full overlay)", dq_bits=64,
                   skip_prefix_head=True, fixture_sha256=captures, encrypted_weights=a.confidential, sampled=False,
                   aes_lanes=a.aes_lanes if a.confidential else 0, early_root=a.early_root, ranks=a.ranks, banks=a.banks)
    if a.harness != "test_group.cpp":
        profile.update(harness=a.harness, harness_sha256=hashlib.sha256(harness).hexdigest())
    (out/"build-profile.json").write_text(json.dumps(profile, indent=2)+"\n")
    print("prepared", out)


def receipt(a):
    out = a.out.resolve()
    profile = json.loads((out/"build-profile.json").read_text())
    binary = out/"obj"/("V"+profile["top"])
    profile["binary_sha256"] = hashlib.sha256(binary.read_bytes()).hexdigest()
    (out/"signed-build.json").write_text(json.dumps(profile, indent=2)+"\n")
    print(profile["binary_sha256"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("prepare")
    for name in ("tree", "base", "out"):
        p.add_argument(name, type=Path)
    p.add_argument("--ranks", type=int, choices=(8, 16), default=8)
    p.add_argument("--banks", type=int, choices=(4, 8), default=8)
    p.add_argument("--shape-defines", action="store_true", help="pass the shape macros (required for any shape but 8 x 8)")
    p.add_argument("--confidential", action="store_true")
    p.add_argument("--aes-lanes", type=int, choices=(1, 2, 4), default=4)
    p.add_argument("--early-root", type=int, choices=(0, 1, 2), default=0)
    p.add_argument("--harness", default="test_group.cpp", help="C++ harness in integrated/die/memory (test_group_arms.cpp: fault and CLEAR arms)")
    p.set_defaults(run=prepare)
    r = sub.add_parser("receipt")
    r.add_argument("out", type=Path)
    r.set_defaults(run=receipt)
    a = parser.parse_args()
    a.run(a)
