#!/usr/bin/env bash
set -euo pipefail
proof_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
args=(run --rm --init --network none --cpus="${LEAN_DOCKER_CPUS:-2}"
      --memory="${LEAN_DOCKER_MEMORY:-21g}" -e LEAN_NUM_THREADS=1
      -v "$proof_dir:/workspace/lean" -w /workspace/lean
      -v "$proof_dir/../stories260k-fit14:/workspace/evidence:ro")
if [[ -n ${GOWIN_PRIM_SIM:-} ]]; then
    [[ -f $GOWIN_PRIM_SIM ]] || { echo "Missing Gowin library: $GOWIN_PRIM_SIM" >&2; exit 1; }
    args+=(-v "$GOWIN_PRIM_SIM:/workspace/prim_sim.v:ro")
fi
if [[ -n ${FIT14_WORK:-} ]]; then
    [[ -d $FIT14_WORK ]] || { echo "Missing replay directory: $FIT14_WORK" >&2; exit 1; }
    args+=(-v "$FIT14_WORK:/workspace/export:ro")
fi
exec docker "${args[@]}" "${LEAN_DOCKER_IMAGE:-lean4-stories260k:v4.36.0}" "$@"
