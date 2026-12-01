"""Build the signed numerical top and two-token host from the same Git revision."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

from export_bursts import export_group


def build(output, ref, width, serving=False, full_prefix_head=False, clocked=False, confidential=False, sampled=False, aes_lanes=4, early_root=0):
    here = Path(__file__).resolve().parent
    repo = here.parents[4]
    revision = subprocess.check_output(["git","-C",str(repo),"rev-parse","--verify",ref+"^{commit}"],text=True).strip()
    def source(name):
        return subprocess.check_output(["git","-C",str(repo),"show",revision+":"+name])

    if aes_lanes not in (1, 2, 4) or (aes_lanes != 4 and not confidential):
        raise ValueError("Selecting fewer AES lanes requires the encrypted service")
    if early_root not in (0, 1, 2) or (early_root and not clocked):
        raise ValueError("Selecting a metadata prefetch policy requires the clocked service")
    if sampled and (not clocked or not serving or full_prefix_head):
        raise ValueError('Sampled execution requires a clocked service with prefix skipping')
    if confidential and not (clocked and serving and width==64):
        raise ValueError("Encrypted weights require --clocked --serving --width 64")
    if clocked and not serving:
        raise ValueError("The independently clocked top uses the signed token service")
    if full_prefix_head and not serving:
        raise ValueError("The full-prefix control requires the serving top")
    output.mkdir(parents=True,exist_ok=False)
    if clocked:
        subprocess.run(["python3","-B",str(here.parent/"links/export_decoder.py"),str(output/"rtl"),"--ref",revision],check=True)
    else:
        export_group(output/"rtl",revision,authorized=True,serving=serving)
    treaty = "research/reusable-die/integrated/treaty/"
    definitions = "\n".join(source(treaty+p).decode() for p in ("fixtures/fixture_params.svh","home-fixtures/home_params.svh"))
    def constant(name):
        value, = re.findall(r"\b"+name+r"=(\d+(?:'h[0-9a-f]+)?);",definitions)
        return value

    header = ["#pragma once","#include <array>","#include <cstdint>","#include <vector>","namespace field_fixture {"]
    for var,key in (("model","MODEL"),("deployment","GROUP")):
        val = int(constant(key).split("'h")[1],16)
        words = [hex((val>>(32*i))&0xffffffff)+"u" for i in range(8)]
        header.append(f"constexpr std::array<uint32_t,8> {var} = {{"+",".join(words)+"};")
    for var,key in (("allow0","OFF_ALLOW_0"),("allow1","OFF_ALLOW_1"),("rank0","HOME_RANK0")):
        header.append(f"constexpr unsigned {var}={int(constant(key))};")
    captures = {}
    for var,path in (("treaty","fixtures/envelopes.hex"),("home","home-fixtures/leases.hex")):
        data = bytes.fromhex(source(treaty+path).decode())
        captures[var] = hashlib.sha256(data).hexdigest()
        lines = [",".join(str(b) for b in data[i:i+32]) for i in range(0,len(data),32)]
        header.append(f"const std::vector<uint8_t> {var}={{\n"+",\n".join(lines)+"\n};")
    (output/"field_fixture.hpp").write_text("\n".join(header)+"\n}\n")
    (output/"test_group.cpp").write_bytes(source(str(here.relative_to(repo)/"test_group.cpp")))
    keys = ["-G"+p+"="+constant(key) for p,key in
            (("KEY_IDS","IDS"),("KEY_ROOTS","ROOTS"),("HOME_ID","HOME_ID"),("HOME_ROOT","HOME_ROOT"))]
    top = "qwen_serving_group" if serving else "authorized_burst_qwen_group"
    cflags = "-std=c++17 -O2 -DQWEN_SIGNED_AUTHORITY"
    if clocked:
        top = "qwen_clocked_serving_group"
        cflags += " -DQWEN_CLOCKED"
    if sampled:
        keys.append("-GSAMPLED_HEAD=1'b1")
        cflags += " -DQWEN_SEEDED"
    if confidential:
        cflags += " -DQWEN_CONFIDENTIAL_WEIGHTS"
        keys.append("-GENCRYPTED_WEIGHTS=1'b1")
    if aes_lanes != 4:
        keys.append(f"-GAES_LANES={aes_lanes}")
    if early_root:
        keys.append(f"-GEARLY_ROOT={early_root}")
    if serving:
        cflags += " -DQWEN_TOKEN_TAPE"
        keys.append("-GSKIP_PREFIX_HEAD="+str(int(not full_prefix_head)))
    subprocess.run(["verilator","--cc","--exe","--build","-j","8","--threads","4","-O2",
                    "-Wno-fatal","-Werror-UNOPTFLAT",*(["-Werror-MULTIDRIVEN"] if confidential else []),"+define+FFN_TEST_PROBES","--top-module",top,
                    f"-GDQ_BITS={width}","-GMAX_HOME_SECONDS=60",*keys,"--Mdir",str(output/"obj"),
                    "-f","sources.f",str(output/"test_group.cpp"),"-CFLAGS",cflags],
                   cwd=output/"rtl",check=True)
    binary = output/"obj"/("V"+top)
    receipt = dict(top=top,revision=revision,dq_bits=width,skip_prefix_head=serving and not full_prefix_head,fixture_sha256=captures,
                   binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest())
    if clocked:
        receipt["encrypted_weights"] = confidential
        receipt["sampled"] = sampled
        receipt["aes_lanes"] = aes_lanes if confidential else 0
        receipt["early_root"] = early_root
    (output/"signed-build.json").write_text(json.dumps(receipt,indent=2)+"\n")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("--ref",default="HEAD")
    parser.add_argument("--width",type=int,choices=(32,64),default=64)
    parser.add_argument("--serving",action="store_true")
    parser.add_argument("--clocked",action="store_true")
    parser.add_argument("--aes-lanes", type=int, choices=(1, 2, 4), default=4)
    parser.add_argument("--early-root", type=int, choices=(0, 1, 2), default=0)
    parser.add_argument("--sampled",action="store_true")
    parser.add_argument("--confidential",action="store_true",help="Elaborate encrypted weights at all 64 ports")
    parser.add_argument("--full-prefix-head",action="store_true",help="Compute private prefix winners as the matched control")
    args=parser.parse_args()
    build(args.output.resolve(),args.ref,args.width,args.serving,args.full_prefix_head,args.clocked,args.confidential,args.sampled,args.aes_lanes,args.early_root)
