#!/bin/sh
# history_probe.sh OVERLAP_RTL NEW_SCRATCH (absolute paths without spaces)
set -eu
here=$(cd "$(dirname "$0")" && pwd)
rtl=$(cd "$1" && pwd)
mkdir "$2"
out=$(cd "$2" && pwd)
cd "$rtl"
# Build the repeated record engine once, as in the card simulation.
verilator --cc --build --lib-create lib_rec --top-module w4_record --Mdir "$out/rec" \
    -j 1 -O1 -CFLAGS '-O2 -std=c++17 -fPIC' qwen_aes256_math.sv qwen_gcm_math.sv \
    kv_aes256_pipe.sv w4_record.sv >"$out/record.log" 2>&1
sed 's/w4_record engine/lib_rec engine/' q533_history.sv >"$out/q533_history.sv"
verilator --cc --exe --build -j 1 --Mdir "$out" -O1 -fno-inline -Wno-UNOPTFLAT \
    --top-module history_probe "$out/rec/lib_rec.sv" w4_digest.sv w4_history_hash.sv \
    w4_history_guard.sv "$out/q533_history.sv" "$here/history_probe.sv" \
    "$here/history_probe.cpp" -CFLAGS '-std=c++17 -O2' \
    -LDFLAGS "$out/rec/liblib_rec.a" >"$out/build.log" 2>&1
"$out/Vhistory_probe"
