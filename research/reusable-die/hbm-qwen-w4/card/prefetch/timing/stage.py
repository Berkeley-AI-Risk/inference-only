"""Generate and map a register-bounded slice of the active history RTL."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
FLOW = HERE.parents[2] / "integrated/timing"
SOURCE = HERE.parent / "q533_history.sv"
PIN = "d67447bec50b514a88c9512b3c37fdb8e5b808ddfcbdcf28ebb79db7a07e3744"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replace(s, old, new):
    if s.count(old) != 1:
        raise ValueError(f"changed source at {old}")
    return s.replace(old, new)


def extract():
    if sha(SOURCE) != PIN:
        raise ValueError("history RTL differs from measured source")
    raw = SOURCE.read_text()
    def part(start, stop):
        return raw[raw.index(start):raw.index(stop, raw.index(start))]
    state = part("    typedef enum logic", "    wire [15:0] length")
    parity = part("    function automatic [63:0] parity", "    wire [2047:0] opened")
    parity = replace(parity, "[63:0] parity", "[0:0] parity")
    parity = replace(parity, "[2047:0] data", "[31:0] data")
    parity = replace(parity, "i<64", "i<1")
    body = part("    logic current,send_values;", "    wire [63:0] qlo,qhi;")
    body = replace(body, "    logic [10:0] row;", "")
    body = replace(body, "    wire [1:0] kready,vready;", "")
    body = replace(body, "    wire qready,aready,aborting,ovalid,oerror;", "")
    body = replace(body, "    wire [16383:0] att;", "")
    body = replace(body, "[8191:0] pair", "[127:0] pair")
    body = replace(body, "[2111:0] returned", "[32:0] returned")
    mem = part("        logic [2111:0] mem", "            if(!live) returned")
    body = replace(body, mem, "        always_ff @(posedge clk) begin\n")
    body = replace(body, "returned[i]<=mem[addr]", "returned[i]<=samples[i*33+:33]")
    body = replace(body, "[2111:0] data", "[32:0] data")
    body = replace(body, "pair[2048*i+:2048]=use_half ? data[2047:0]",
                   "pair[32*i+:32]=use_half ? data[31:0]")
    body = replace(body, "assign damaged[i]=use_half && parity(data[2047:0])!=data[2111:2048];",
                   """wire [63:0] mismatch={peer_error[63*i+:63],parity(data[31:0])!=data[32]};
        assign damaged[i]=use_half && (|mismatch);""")
    steps = part("                LAUNCH: if(aready)", "                WAIT_AT: if(ovalid)")
    s = replace((HERE/"read_boundary.in").read_text(), "// CONTROLLER",
                state + parity + body)
    return replace(s, "// TRANSITIONS", steps)


def pins(out):
    d = json.loads((out/"registers.json").read_text())["modules"]["av_lane"]
    m = json.loads((out/"mapped.json").read_text())["modules"]["av_lane"]
    if any(c["type"].startswith("$") for c in m["cells"].values()):
        raise ValueError("unmapped cell")
    inv = {c["connections"]["Y"][0]: c["connections"]["A"][0]
           for c in d["cells"].values() if c["type"] == "$_NOT_"}
    regs = {c["connections"]["QN"][0]: n for n,c in d["cells"].items()
            if c["type"] == "DFFHQNx1_ASAP7_75t_R" and n in m["cells"]}
    groups = {name: [] for name in ("real_words", "parity_sinks", "accepted",
                                    "next_row", "sum", "flag_peers")}
    returned = {f"returned[{i}]" for i in range(8)}
    with (out/"bits.tsv").open("w") as bits:
        for wire, entry in d["netnames"].items():
            if entry["hide_name"]:
                continue
            for i,b in enumerate(entry["bits"]):
                r = regs.get(inv.get(b))
                if r is None:
                    continue
                print(r, wire, i, sep="\t", file=bits)
                if wire in returned:
                    groups["real_words" if i<32 else "parity_sinks"].append(r)
                if wire=="passed":
                    groups["accepted"].append(r)
                if wire=="row":
                    groups["next_row"].append(r)
                if wire in ("row", "current", "send_values"):
                    groups["sum"].append(r)
                if wire=="peer_error":
                    groups["flag_peers"].append(r)
    required = dict(real_words=256, parity_sinks=8, accepted=1, next_row=11, sum=13, flag_peers=252)
    with (out/"pins.tcl").open("w") as f:
        for name,expected in required.items():
            group = sorted(set(groups[name]))
            if len(group) != expected:
                raise ValueError((name, expected, len(group)))
            print("set", name, "{"+" ".join(group)+"}", file=f)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("platform", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    out = a.out.resolve()
    out.mkdir(parents=True)
    (out/"slice.sv").write_text(extract())
    flow = out/"flow"
    flow.mkdir()
    flow_inputs = [FLOW/name for name in ("layout.tcl","sta.tcl","readback.tcl",
                                          "lib.sha256","tech.sha256")]
    for src in flow_inputs:
        shutil.copyfile(src, flow/src.name)
    with (flow/"sta.tcl").open("a") as f:
        f.write("\n"+(HERE/"paths.tcl").read_text())
    hashes = {src.name:sha(src) for src in [SOURCE, HERE/"read_boundary.in",
              HERE/"paths.tcl", out/"slice.sv"] + flow_inputs}
    (out/"sources.json").write_text(json.dumps(hashes, indent=2, sort_keys=True)+"\n")
    libs = []
    for line in (FLOW/"lib.sha256").read_text().splitlines():
        expected, name = line.split()
        path = a.platform.resolve() / "lib" / name
        if sha(path) != expected:
            raise ValueError(f"changed library {name}")
        libs.append(f'-liberty "{path}"')
    lib = " ".join(libs)
    (out/"abc.constr").write_text("set_driving_cell BUFx2_ASAP7_75t_R\nset_load 1.0\n")
    (out/"synth.ys").write_text(f"""read_verilog -sv slice.sv
hierarchy -check -top av_lane
synth -top av_lane -flatten -noabc
dfflibmap {lib}
rename -enumerate -pattern reg% t:DFF*
write_json registers.json
abc -D 1000 -constr abc.constr {lib}
hilomap -singleton -hicell TIEHIx1_ASAP7_75t_R H -locell TIELOx1_ASAP7_75t_R L
clean -purge
rename -enumerate -pattern gate%
stat {lib}
write_verilog -noattr -noexpr -simple-lhs -norename mapped.v
write_json mapped.json
""")
    subprocess.run(["yosys","-Qq","-l","synth.log","synth.ys"],cwd=out,check=True)
    pins(out)


if __name__ == "__main__":
    main()
