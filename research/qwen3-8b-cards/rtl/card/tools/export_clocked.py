"""Assemble the flat source directory of the clocked serving group (the encrypted-capable assembly)
from a work tree, in the order the repository's export chain writes it
(die/export.py --authorized, die/memory/export_bursts.py --serving, die/links/export_decoder.py).

TREE is work/base (packet + shared-full die RTL, assembly files as committed at PRIVATE-REVISION) or
work/src (the shape-generic versions). Files the tree does not hold in generic form are taken from
work/base, so the result always names where each file came from (clocked-sources.json).
usage: python3 export_clocked.py TREE BASE OUT_DIR
"""
import hashlib
import json
import shutil
import sys
from pathlib import Path

tree, base, out = (Path(p).resolve() for p in sys.argv[1:4])
out.mkdir(parents=True, exist_ok=False)
record = {}

def take(name, relative, root=None):
    for candidate in ([root] if root else [tree, base]):
        source = candidate / relative
        if source.exists():
            shutil.copyfile(source, out / name)
            record[name] = dict(source=str(source.relative_to(candidate.parent)),
                                sha256=hashlib.sha256(source.read_bytes()).hexdigest())
            return
    raise SystemExit(f"missing {relative}")

units = []
# 1. The compute-die export (the packet's rtl directory: sources, headers, ROMs, sources.f).
for path in sorted((tree / "rtl").iterdir()):
    if path.name not in ("sources.f", "sources.json"):
        take(path.name, Path("rtl") / path.name, tree)
units += (tree / "rtl" / "sources.f").read_text().split()
# 2. Treaty and signed Home enforcement (treaty/sources.json order).
treaty = json.loads((base / "integrated/treaty/sources.json").read_text())
local = {"authorized_qwen_group.sv": "integrated/treaty/authorized_qwen_group.sv",
         "qwen_field_authority.sv": "integrated/treaty/qwen_field_authority.sv",
         "renewable_group.sv": "integrated/renewable_group.sv",
         "signed_home_lease.sv": "integrated/treaty/signed_home_lease.sv",
         "treaty_gate.sv": "integrated/treaty/treaty_gate.sv"}
for name in treaty:
    take(name, local.get(name, "enc-extra/" + name))
    units.append(name)
# 3. Burst memory ports and the synchronous group tops (export_bursts.py --serving).
for name in ("qwen_burst_memory_port.sv", "qwen_peer_link_guard.sv", "qwen_burst_compute_group.sv",
             "authorized_burst_qwen_group.sv", "qwen_token_tape.sv", "qwen_serving_group.sv"):
    take(name, "integrated/die/memory/" + name)
    units.append(name)
# 4. Weight confidentiality and the independently clocked tops (export_decoder.py).
for name in ("qwen_gcm_math.sv", "qwen_aes256_math.sv", "qwen_weight_page_open.sv", "qwen_encrypted_burst_port.sv",
             "qwen_profiled_burst_memory_port.sv", "qwen_rank_weight_key_gate.sv"):
    take(name, "integrated/die/confidential/" + name)
    units.append(name)
take("board1_async_fifo_gray.sv", "enc-extra/board1_async_fifo_gray.sv")
units.append("board1_async_fifo_gray.sv")
for name in ("qwen_peer_cdc_ring.sv", "qwen_cdc_stage_commit.sv", "qwen_clocked_decode_control.sv",
             "qwen_clocked_burst_group.sv", "qwen_clocked_serving_group.sv"):
    take(name, "integrated/die/links/" + name)
    units.append(name)
(out / "sources.f").write_text("\n".join(units) + "\n")
(out / "clocked-sources.json").write_text(json.dumps(record, indent=2) + "\n")
print(f"{len(units)} units, {len(record)} files")
