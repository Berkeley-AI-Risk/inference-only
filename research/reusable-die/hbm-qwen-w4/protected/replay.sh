#!/bin/sh
# Trained Qwen3-8B. All fixture values are disposable, including the test keys.
set -eu
umask 077
: "${SCRATCH:?new absolute output path}" "${IMAGE:?directory containing the approved W8 source image}"
export PYTHON=${PYTHON:-python3} THREADS=${THREADS:-4} JOBS=${JOBS:-4}
cd "$(dirname "$0")"
case "$SCRATCH" in /*) ;; *) echo 'Use an absolute path for SCRATCH' >&2; exit 1;; esac
case "$PWD$SCRATCH$IMAGE" in *' '*) echo 'Use paths without spaces' >&2; exit 1;; esac
"$PYTHON" -I -S -B check_release.py
mkdir "$SCRATCH"
b=$(cd "$SCRATCH" && pwd)
sh inputs/prepare.sh "$IMAGE" "$b"
sh sim/build.sh "$b"
"$PYTHON" -I -S -B sim/check_staged.py "$b"
sh tests/probes.sh "$b/probes"
"$PYTHON" -B tests/reject_weight.py "$b" >"$b/reject.txt"
"$PYTHON" -B tests/reject_history.py "$b" >"$b/history-reject.txt"
"$PYTHON" -I -S -B check_release.py --controls "$b"
for mode in short long; do
    set --
    if [ "$mode" = long ]; then set -- +long; fi
    (cd "$b/image" && "$b/sim/obj/Vq533_card" "$mode" "$b/$mode.bin" "$b/ref" "$@") \
        >"$b/$mode.log" 2>"$b/$mode.err"
done
"$PYTHON" -I -S -B check_release.py --collect "$b"
