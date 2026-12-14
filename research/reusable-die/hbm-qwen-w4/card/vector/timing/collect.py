"""Retain timing reports and verify that the extracted database readback agrees."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def retain_text(source, dest):
    # Keep report content legible in Git, preserving original digests separately.
    lines = [line.rstrip() for line in source.read_text().splitlines()]
    dest.write_text("\n".join(lines).rstrip()+"\n")


def regmap(folder):
    design=json.loads((folder/"registers.json").read_text())["modules"]["av_lane"]
    cells=design["cells"]
    inverters={cell["connections"]["Y"][0]:cell["connections"]["A"][0] for
               cell in cells.values() if cell["type"]=="$_NOT_"}
    registers={cell["connections"]["QN"][0]:name for name,cell in cells.items()
               if cell["type"]=="DFFHQNx1_ASAP7_75t_R"}
    result={}
    for name, net in design["netnames"].items():
        if name.startswith("$"):
            continue
        for i,b in enumerate(net["bits"]):
            label=registers.get(inverters.get(b))
            if label is not None:
                result.setdefault(label,[]).append(f"{name}[{i}]")
    return result


def summary(path, regs):
    text=path.read_text()
    info=dict(slack_ps=float(re.search(r"(-?[0-9.]+)\s+slack \(",text)[1]))
    for item in ["Startpoint","Endpoint"]:
        label=re.search(item+r": (\S+)",text)[1]
        info[item.lower()]=dict(cell=label,nets=sorted(regs.get(label,[]),key=len)[:3])
    return info


def collect(mapping,route,dest,global_only):
    require(sha(mapping/"pins.tcl")==sha(route/"pins.tcl"),"wrong mapped pins")
    require(sha(mapping/"mapped.v")==sha(route/"mapped.v"),"wrong mapped circuit")
    regs=regmap(mapping)
    log=(route/"layout.log").read_text()
    detail=not global_only
    if detail:
        require("AV_LANE_EXTRACTED_STA_COMPLETE" in log,"incomplete route")
        require(re.findall(r"Number of violations = (\d+)",log)[-1]=="0","router violations")
        for name in ("route.drc","readback-constraints.rpt","extracted-constraints.rpt"):
            require((route/name).stat().st_size==0,name)
        rb=(route/"readback.log").read_text()
        require("AV_LANE_READBACK_COMPLETE" in rb,"incomplete readback")
        for key in ("all","feedback","hold"):
            require(sha(route/f"extracted-{key}.rpt")==sha(route/f"readback-{key}.rpt"),
                    f"readback mismatch {key}")
    dest.mkdir(parents=True,exist_ok=False)
    paths={}
    for stage in (["global","extracted"] if detail else ["global"]):
        for key in ["all","hold"]+(["feedback"] if (mapping/"bits.tsv").stat().st_size else []):
            name=stage+"-"+key+".rpt"
            paths[name]=summary(route/name,regs)
            retain_text(route/name,dest/name)
    synth=(mapping/"synth.log").read_text()
    abc=re.search(r"ABC: WireLoad.*Delay =\s+([0-9.]+) ps",synth)[1]
    area=re.search(r"Chip area for module.*: ([0-9.]+)",synth)[1]
    receipt=dict(target_ps=1000,abc_ps=float(abc),mapped_area_um2=float(area),
                 tool=log.splitlines()[0].strip(),paths=paths)
    files=[(mapping,n) for n in ["mapped.v","synth.log","sources.json"]]
    files+=[(route,n) for n in ["layout.log","pins.tcl","global.odb",*paths]]
    if detail:
        receipt.update(last_drc=0,readback_setup_and_hold_identical=True,
                       routed_area_um2=float(re.search(r"Design area ([0-9.]+) um",rb)[1]),
                       sinkless=int(re.search(r"UNANNOTATED_SINKLESS_OUTPUTS (\d+)",rb)[1]))
        files+=[(route,n) for n in ["readback.log","routed.odb","extracted.spef","route.drc",
                                   "readback-annotation.rpt","readback-constraints.rpt"]]
        for name in ["readback.log","readback-annotation.rpt"]:
            retain_text(route/name,dest/name)
    receipt["raw_sha256"]={name:sha(root/name) for root,name in files}
    shutil.copyfile(mapping/"sources.json",dest/"sources.json")
    receipt["published_sha256"]={n:sha(dest/n) for n in sorted(
        name for root,name in files if (dest/name).is_file())}
    (dest/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    for name,info in paths.items():
        print(name,info["slack_ps"])


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ("mapping","route","dest"):
        p.add_argument(arg,type=Path)
    p.add_argument("--global-only",action="store_true")
    a=p.parse_args()
    collect(a.mapping,a.route,a.dest,a.global_only)
