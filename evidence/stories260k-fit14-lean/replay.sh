#!/usr/bin/env bash
# Run from a public checkout with a fresh work directory outside the repository.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
proof_dir=$PWD
evidence=$(cd ../stories260k-fit14 && pwd)
: "${ACL2:?Set ACL2 to the absolute path of the patched ACL2 8.7 executable}"
: "${ACL2_SYSTEM_BOOKS:?Set ACL2_SYSTEM_BOOKS to the certified patched books directory}"
: "${GOWIN_PRIM_SIM:?Set GOWIN_PRIM_SIM to the absolute path of GW5A prim_sim.v}"
: "${FIT14_WORK:?Set FIT14_WORK to an empty absolute directory visible to Docker}"
[[ $FIT14_WORK = /* ]] || { echo "FIT14_WORK must be an absolute path" >&2; exit 1; }
mkdir -p "$FIT14_WORK"
if [[ -e $FIT14_WORK/hdl ]]; then
    echo "Choose a fresh FIT14_WORK directory; hdl already exists" >&2
    exit 1
fi
python3 -I -B "$evidence/replay/prepare-hardware.py" --primitives "$GOWIN_PRIM_SIM" --output "$FIT14_WORK/hdl"
cp "$evidence/sources/native-machine-inputs.lisp" "$FIT14_WORK/hdl/"
(
    cd "$FIT14_WORK/hdl"
    cat "$proof_dir/tools/export_svex_machine.lsp" "$proof_dir/tools/export_svex_trace.lsp" |
        "$ACL2" > "$FIT14_WORK/export.log" 2>&1
    test -s s14-native-machine.dag
    test -s acl2_trace.txt
)

docker build -t "${LEAN_DOCKER_IMAGE:-lean4-stories260k:v4.36.0}" .
./docker-lean.sh lake build Stories260k.Proof.SvexStepFacts
./docker-lean.sh lake build Stories260k.Proof.SvexVerifySound
./docker-lean.sh lake build
./docker-lean.sh .lake/build/bin/verify-inputs
./docker-lean.sh lake env lean --run tools/CheckSvexTrace.lean /workspace/export/hdl/s14-native-machine.dag /workspace/export/hdl/acl2_trace.txt
python3 -I -B tools/check_rom_binding.py --rom-lisp "$evidence/sources/rom-inputs.lisp"
python3 -I -B tools/validate_icarus.py --netlist "$evidence/netlist/stories260k.vg" --primitives "$GOWIN_PRIM_SIM"
echo "Full fit14 Lean proof, artifact checks and differential replays passed."
