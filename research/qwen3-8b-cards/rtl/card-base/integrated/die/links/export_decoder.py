"""Export the complete clocked decoder, including the signed service and bank ROMs."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

def export_decoder(destination, ref):
    here = Path(__file__).resolve().parent
    commit = subprocess.check_output(["git","-C",str(here),"rev-parse","--verify",ref+"^{commit}"],text=True).strip()
    subprocess.run(["python3","-B",str(here.parent/"memory/export_bursts.py"),str(destination),
                    "--ref",commit,"--serving"],check=True)
    names = ["board1_async_fifo_gray.sv","qwen_peer_cdc_ring.sv","qwen_cdc_stage_commit.sv",
             "qwen_clocked_decode_control.sv","qwen_clocked_burst_group.sv","qwen_clocked_serving_group.sv"]
    prefix = subprocess.check_output(["git","-C",str(here),"rev-parse","--show-prefix"],text=True).strip()
    entries = {}
    for name in names:
        obj = "802f2f9979390e3e931f41cc70b62fe73e7d9b67" if name==names[0] else commit+":"+prefix+name
        data = subprocess.check_output(["git","-C",str(here),"cat-file","blob",obj])
        (destination/name).write_bytes(data)
        entries[name] = sha256(data).hexdigest()
    group_source = (destination/"qwen_clocked_burst_group.sv").read_text()
    crypto = []
    if "qwen_profiled_burst_memory_port" in group_source:
        crypto_root = str(Path(prefix).parent/"confidential")
        packed_opener = subprocess.check_output(["git","-C",str(here),"cat-file","blob",
                                                commit+":"+crypto_root+"/qwen_weight_page_open.sv"])
        if b"import qwen_gcm_math::" in packed_opener:
            crypto.append("qwen_gcm_math.sv")
        crypto.extend(["qwen_aes256_math.sv", "qwen_weight_page_open.sv",
                       "qwen_encrypted_burst_port.sv", "qwen_profiled_burst_memory_port.sv"])
    if "qwen_rank_weight_key_gate" in group_source:
        crypto.append("qwen_rank_weight_key_gate.sv")
    for filename in crypto:
        obj = commit+":"+str(Path(prefix).parent/"confidential"/filename)
        data = subprocess.check_output(["git","-C",str(here),"cat-file","blob",obj])
        (destination/filename).write_bytes(data)
        entries[filename] = sha256(data).hexdigest()
    names = crypto + names
    with (destination/"sources.f").open("a") as units:
        units.write("\n".join(names)+"\n")
    (destination/"clocked-sources.json").write_text(json.dumps({"commit":commit,"sources":entries},indent=2)+"\n")

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("destination",type=Path)
    cli.add_argument("--ref",default="HEAD")
    args=cli.parse_args()
    export_decoder(args.destination.resolve(),args.ref)
