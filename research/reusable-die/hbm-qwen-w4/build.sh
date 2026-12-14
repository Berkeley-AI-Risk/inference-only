#!/bin/sh
# Build in a new directory outside the source tree. No Git history or timing tools required.
set -eu
[ "$#" = 1 ] || { echo "Usage: sh build.sh /absolute/new-build-directory" >&2; exit 2; }
case "$1" in /*) ;; *) echo "Use an absolute directory" >&2; exit 2 ;; esac
case "$1" in *" "*) echo "Use a build path without spaces for Verilator" >&2; exit 2 ;; esac
mkdir "$1"
work=$(cd "$1" && pwd)
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
sh projection/build.sh "$work/pod"
python3 -B projection/prefix.py "$work/pod" "$work/guard"
sh sim/build_value_prefetch.sh "$work/window" -GWIDTH=4096 -GSLOTS=256
for rank in paired single dual; do
    python3 -B rank/build.py "$rank" "$work/$rank"
done
python3 -B sim/build.py "$work" stream control base paired original dual
