#!/bin/sh
# Standalone component tests. Supply one new, absolute output path.
set -eu
umask 077
cd "$(dirname "$0")"
mkdir "$1"
out=$(cd "$1" && pwd)
rtl=$(cd ../rtl && pwd)
sh history_probe.sh "$rtl" "$out/history" >"$out/history.txt"
sh peer_probe.sh "$rtl" "$out/peer" >"$out/peer.txt"
c++ -O2 -std=c++17 -I../sim stream_probe.cpp -o "$out/stream"
"$out/stream" >"$out/stream.txt"
for name in history peer stream; do
    cmp "../evidence/$name.txt" "$out/$name.txt"
    cat "$out/$name.txt"
done
