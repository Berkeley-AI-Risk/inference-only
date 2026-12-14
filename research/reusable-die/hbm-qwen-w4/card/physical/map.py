"""Map the Qwen projection control and HBM boundary using the pinned TT flow."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
FLOW = HERE.parents[1] / "integrated/timing"


def change(s, before, after):
    if s.count(before) != 1:
        raise ValueError(f"unexpected source at {before}")
    return s.replace(before, after)


def generate(public, out, name):
    template = HERE / (("adapter" if name == "window" else name) + ".in")
    wrapper = template.read_text()
    if name == "project":
        source = HERE.parent / "rtl/q533_projection.sv"
        prefix = public / "research/reusable-die/hbm-qwen-w4/projection/activation_prefix.sv"
        raw = source.read_text()
        body = raw[raw.index("    logic [5:0] layer;"):raw.index("    for(genvar")]
        tail = raw[raw.index("    assign fault=invalid"):raw.index("endmodule")]
        for line in ("logic [1023:0] act [0:191];", "wire [127:0] avail,failed,valids;",
                     "if (erase_idx<192) act[erase_idx[7:0]]<=0;",
                     "if (accept) act[act_idx]<=act_data;"):
            body = change(body, line, "")
        text = prefix.read_text() + "\n" + change(wrapper, "// CONTROLLER", body + tail)
        used = [source, prefix, template]
    else:
        source = HERE.parent / "memory/q533_hbm.sv"
        body = source.read_text()
        if name == "window":
            from window import candidate
            body = candidate(body)
        # Replace only the storage array by a registered read boundary. The
        # two 9-bit FIFO cursors, occupancy tests and type/address match remain.
        body = change(body, "input wire clk, clear,", "input wire clk, clear, input wire [32:0] head,")
        body = change(body, "reg [32:0] ids [0:DEPTH-1];", "")
        body = change(body, "ids[rd[PTR-1:0]]", "head")
        body = change(body, "ids[wr[PTR-1:0]] <= request;", "")
        body = change(body, "input  wire clk, rst_n, live,", """input  wire clk, rst_n, live,
    input wire [126:0] other_bad, input wire [32:0] memory_head, record_head,""")
        body = change(body, "i < N_LANES;", "i < 1;")
        body = change(body, ".push(h_req_valid", ".head(memory_head), .push(h_req_valid")
        body = change(body, ".push(h_kv_valid", ".head(record_head), .push(h_kv_valid")
        body = change(body, "    assign kv_ready =", """    assign req_ready[127:1] = '0;
    assign rsp_tag[127:1] = '0;
    assign rsp_data[65535:512] = '0;
    assign h_req_valid[127:1] = '0;
    assign h_req_tag[127:1] = '0;
    assign h_req_local[127:1] = '0;
    assign h_req_addr[4095:32] = '0;
    assign bad[127:1] = other_bad;
    assign empty[127:1] = '1;
    assign rsp_valid[127:1] = {127{active}} & h_rsp_valid[127:1];
    assign kv_ready =""")
        text = body + "\n" + wrapper
        used = [source, template]
        if name == "window":
            used.append(HERE/"window.py")
    (out/"slice.sv").write_text(text)
    hashes = {f.name: hashlib.sha256(f.read_bytes()).hexdigest()
              for f in used + [out/"slice.sv"]}
    (out/"sources.json").write_text(json.dumps(hashes, indent=2, sort_keys=True)+"\n")


def pins(out, name):
    design = json.loads((out/"registers.json").read_text())["modules"]["av_lane"]
    mapped = json.loads((out/"mapped.json").read_text())["modules"]["av_lane"]
    cells = design["cells"]
    inv = {c["connections"]["Y"][0]: c["connections"]["A"][0]
           for c in cells.values() if c["type"] == "$_NOT_"}
    ff = {c["connections"]["QN"][0]: label for label,c in cells.items()
          if c["type"] == "DFFHQNx1_ASAP7_75t_R"}
    for c in mapped["cells"].values():
        if c["type"].startswith("$"):
            raise ValueError("unmapped cell " + c["type"])
    groups = (["chunk","row","seg","layer","ordinal","prefix.written"] if name == "project"
              else ["dut.channel[0].guard.rd","dut.channel[0].guard.wr",
                    "dut.record_guard.rd","dut.record_guard.wr"])
    feedback = []
    with (out/"bits.tsv").open("w") as bits:
        for wire,entry in design["netnames"].items():
            if entry["hide_name"]:
                continue
            for i,b in enumerate(entry["bits"]):
                reg = ff.get(inv.get(b))
                if reg and reg in mapped["cells"]:
                    print(reg, wire, i, sep="\t", file=bits)
                    if wire in groups:
                        feedback.append(reg)
    if not feedback:
        raise ValueError("no feedback registers")
    (out/"pins.tcl").write_text("set sum {"+" ".join(sorted(set(feedback)))+"}\n")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("public", "platform", "out"):
        p.add_argument(k, type=Path)
    p.add_argument("block", choices=["adapter", "project", "window"])
    a = p.parse_args()
    out = a.out.resolve()
    out.mkdir(parents=True)
    generate(a.public, out, a.block)
    libs = []
    for line in (FLOW/"lib.sha256").read_text().splitlines():
        expected, name = line.split()
        f = a.platform.resolve() / "lib" / name
        if hashlib.sha256(f.read_bytes()).hexdigest() != expected:
            raise ValueError(f"changed library {name}")
        libs.append(f'-liberty "{f}"')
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
    pins(out,a.block)


if __name__ == "__main__":
    main()
