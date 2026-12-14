"""Map register-bounded slices using the same pinned ASAP7 TT flow as AV128."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
flow = here.parents[2]/"integrated/timing"
sys.path.insert(0,str(here.parent))
from sources import source_dir, sources


def inputs(public, name, alternate=None):
    if name=="mean":
        # The wrapper copies arithmetic and the middle of the controller
        # verbatim. Only the capture and completion boundaries are local.
        norm = ((alternate or here.parent)/"q533_norm.sv").read_text()
        wrapper = ((alternate or here)/"mean.sv").read_text()
        for start,end in [("    wire [32:0] rec_total","    // A non-final visit"),
                          ("                MEAN: begin","                RECIP_WAIT: if(div_done)")]:
            if norm[norm.index(start):norm.index(end)].rstrip() not in wrapper:
                raise ValueError("RMS mean wrapper diverged")
    release = source_dir(public)
    files = [p for p in sources(public) if p.suffix==".v" or p.name in {
        "qwen_fp32_mul_stage.sv", "qwen_exact_activation_pipeline.sv",
        "qwen_projection_scale.sv", "q533_fp.sv"}]
    files += list(release.glob("HardFloat_*.vi")) + [here/(name+".sv")]
    if alternate:
        files=[alternate/f.name if (alternate/f.name).is_file() else f for f in files]
    return files


def stage(public, platform, out, name, alternate=None):
    out.mkdir(parents=True, exist_ok=False)
    files=inputs(public,name,alternate)
    for f in files:
        shutil.copyfile(f, out/f.name)
    hashes = {f.name:sha256(f.read_bytes()).hexdigest() for f in files}
    (out/"sources.json").write_text(json.dumps(hashes,sort_keys=True,indent=2)+"\n")
    # Match the AV comparison's exact mapping and routing commands. The top
    # name is retained for compatibility with its unmodified layout script.
    libs=[]
    for line in (flow/"lib.sha256").read_text().splitlines():
        pin, path = line.split()
        f=platform/"lib"/path
        if sha256(f.read_bytes()).hexdigest()!=pin:
            raise ValueError(f"lib mismatch {f}")
        libs.append(f'-liberty "{f}"')
    lib=" ".join(libs)
    (out/"abc.constr").write_text("set_driving_cell BUFx2_ASAP7_75t_R\nset_load 1.0\n")
    (out/"synth.ys").write_text(f"""read_verilog -sv -I. *.v *.sv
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
    # OpenROAD's Verilog reader rejects signed *ports* as well as nets.
    # This fully mapped structural representation has no signed expressions.
    netlist=out/"mapped.v"
    raw=netlist.read_text()
    netlist.write_text(raw.replace("  input signed [","  input [")
                       .replace("  output signed [","  output ["))
    design=json.loads((out/"registers.json").read_text())["modules"]["av_lane"]
    mapped=json.loads((out/"mapped.json").read_text())["modules"]["av_lane"]
    cells = design["cells"]
    inv = {cell["connections"]["Y"][0]:cell["connections"]["A"][0]
           for cell in cells.values() if cell["type"]=="$_NOT_"}
    dff = {cell["connections"]["QN"][0]:label for label,cell in cells.items()
           if cell["type"]=="DFFHQNx1_ASAP7_75t_R"}
    for label,cell in mapped["cells"].items():
        if cell["type"].startswith("$"):
            raise ValueError(f"unmapped cell {cell['type']}")
    with (out/"pins.tcl").open("w") as pins,(out/"bits.tsv").open("w") as bits:
        if name=="ordered":
            regs=[]
            for i,b in enumerate(design["netnames"]["total"]["bits"]):
                if alternate and i==31 and b=="0":
                    continue
                reg=dff[inv[b]]
                if mapped["cells"][reg]["type"]!="DFFHQNx1_ASAP7_75t_R":
                    raise ValueError(f"missing {reg}")
                print(reg,"total",i,sep="\t",file=bits)
                regs.append(reg)
            if len(set(regs))!=(31 if alternate and design["netnames"]["total"]["bits"][31]=="0" else 32):
                raise ValueError("missing total bits")
            print("set sum {"+" ".join(regs)+"}",file=pins)
        else:
            # The AV script's secondary report always uses the register list
            # named 'sum'. Here it selects all registers, without exclusions.
            regs=sorted(set(dff.values())&set(mapped["cells"]))
            if not regs:
                raise ValueError("no mapped registers")
            print("set sum {"+" ".join(regs)+"}",file=pins)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ("public","platform","out"):
        p.add_argument(arg,type=lambda x:Path(x).resolve())
    p.add_argument("slice",choices=("ordered","quant","scale","mean"))
    p.add_argument("--alternate",type=lambda x:Path(x).resolve())
    a=p.parse_args()
    stage(a.public,a.platform,a.out,a.slice,a.alternate)
