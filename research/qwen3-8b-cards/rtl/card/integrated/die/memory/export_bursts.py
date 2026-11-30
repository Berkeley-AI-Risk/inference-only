"""Export one revision of the ASIC compute group plus its 64 model-memory controllers."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from export import export


def export_group(destination,ref,authorized=False,serving=False):
    repo=HERE.parents[4]
    prefix=HERE.relative_to(repo)
    ref=subprocess.check_output(["git","-C",str(repo),"rev-parse","--verify",ref+"^{commit}"]).decode().strip()
    def blob(name):
        return subprocess.check_output(["git","-C",str(repo),"show",ref+":"+str(prefix/name)])
    pins=json.loads(blob("sources.json"))
    extra={}
    names=["qwen_burst_memory_port.sv","qwen_burst_compute_group.sv"]
    if "qwen_peer_link_guard.sv" in pins:
        names.insert(1,"qwen_peer_link_guard.sv")
    if authorized or serving:
        names.append("authorized_burst_qwen_group.sv")
    if serving:
        names.extend(("qwen_token_tape.sv","qwen_serving_group.sv"))
    for name in names:
        data=blob(name)
        if hashlib.sha256(data).hexdigest()!=pins[name]:
            raise ValueError("Memory RTL differs from manifest: "+name)
        extra[name]=data
    export(destination,ref,authorized=authorized or serving)
    for name,data in extra.items():
        (destination/name).write_bytes(data)
    with (destination/"sources.f").open("a") as units:
        for name in extra:
            units.write(name+"\n")
    (destination/"burst-sources.json").write_text(json.dumps({n:pins[n] for n in names},indent=2)+"\n")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("destination",type=Path)
    p.add_argument("--ref",default="HEAD")
    p.add_argument("--authorized",action="store_true",help="Include the signed field authority on the burst interface")
    p.add_argument("--serving",action="store_true",help="Include the public token tape and signed eight-die service")
    args=p.parse_args()
    export_group(args.destination.resolve(),args.ref,args.authorized,args.serving)
