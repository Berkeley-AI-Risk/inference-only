#!/bin/sh
# Rebuild each test in a fresh directory, retaining all native logs.
set -eu
cd "$(dirname "$0")"
w=${1:?usage: sh check.sh /absolute/new/scratch}
case "$w" in /*) ;; *) echo 'absolute path required' >&2; exit 1;; esac
mkdir "$w"
verilator --version
iverilog -V 2>/dev/null | head -n 1
sv2v --version
yosys -V
printf 'libcrypto %s\n' "$(pkg-config --modversion libcrypto)"
python3 - <<'PY'
import json,pathlib
img=json.loads(pathlib.Path('../evidence/image.json').read_text())
for name in ('model','layout'):
    for f in ('q533_admission.sv','demo_grant.hpp'):
        if img[name] not in pathlib.Path(f).read_text():
            raise SystemExit(f'{name} mismatch in {f}')
    print(name,img[name])
PY
for f in 1 2 7 14; do
    sh run.sh "$w/f$f" "$f" >"$w/f$f.log" 2>&1 || { tail -40 "$w/f$f.log" >&2; exit 1; }
    tail -3 "$w/f$f.log"
done
sh admission.sh "$w/authority" >"$w/authority.log" 2>&1 || { tail -40 "$w/authority.log" >&2; exit 1; }
head -2 "$w/authority.log"
tail -3 "$w/authority.log"
sh exchange.sh "$w/link" >"$w/link.log" 2>&1 || { tail -40 "$w/link.log" >&2; exit 1; }
grep -E '^(packets|verified writes)' "$w/link.log"
for n in 1 300; do
    iverilog -g2012 -s q533_fabric_tb -Pq533_fabric_tb.LATENCY="$n" -o "$w/fabric$n" \
        q533_fabric.sv q533_fabric_tb.sv
    vvp "$w/fabric$n" >"$w/fabric$n.log"
    grep ' PASS' "$w/fabric$n.log"
done
sv2v -D SYNTHESIS "$w/f1/qwen_aes256_math.sv" "$w/f1/qwen_gcm_math.sv" "$w/f1/kv_aes256_pipe.sv" \
    w4_record.sv q533_admission.sv q533_exchange.sv q533_fabric.sv > "$w/transport.v"
(
    cd "$w"
    yosys -Q -p 'read_verilog -sv -defer transport.v; hierarchy -check; proc; opt_clean; check -assert; stat' \
        > structure.log 2>&1 || { tail -40 structure.log >&2; exit 1; }
    grep -E 'Checking module (w4_record|q533)|Found and reported|^Warnings:' structure.log
)
python3 - "$w" <<'PY'
import hashlib,pathlib,sys
root=pathlib.Path(sys.argv[1])
files=list(pathlib.Path('.').glob('*.sv'))+list(pathlib.Path('.').glob('*.vlt'))
for ext in ('*.cpp','*.hpp','*.sh'):
    files+=list(pathlib.Path('.').glob(ext))
files+=list((root/'f1').glob('*.sv'))+list((root/'authority').glob('*.bin'))
for f in sorted(files,key=lambda x:x.name):
    print(hashlib.sha256(f.read_bytes()).hexdigest(),f.name)
PY
