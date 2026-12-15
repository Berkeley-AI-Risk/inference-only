#!/bin/sh
# peer_probe.sh OVERLAP_RTL NEW_SCRATCH (absolute paths without spaces)
set -eu
here=$(cd "$(dirname "$0")" && pwd)
peer="$here/../inputs"
rtl=$(cd "$1" && pwd)
mkdir "$2"
out=$(cd "$2" && pwd)
cp "$here/striped_tb.sv" "$out/striped_tb.sv"
sed 's/w4_record /lib_rec /g' "$rtl/q533_exchange_striped.sv" >"$out/q533_exchange_striped.sv"
cd "$rtl"
verilator --cc --build --lib-create lib_rec --top-module w4_record --Mdir "$out/rec" \
    -j 1 -O1 -CFLAGS '-O2 -std=c++17 -fPIC' qwen_aes256_math.sv qwen_gcm_math.sv \
    kv_aes256_pipe.sv w4_record.sv >"$out/record.log" 2>&1
verilator --cc --exe --build -j 1 --Mdir "$out" -O1 -fno-inline -Wno-UNOPTFLAT \
    --top-module striped_tb -GPIPELINES=4 "$out/rec/lib_rec.sv" \
    w4_route_keys.sv w4_digest.sv w4_keys.sv w4_peer_hash.sv w4_agree.sv \
    "$out/q533_exchange_striped.sv" q533_fabric.sv "$out/striped_tb.sv" \
    "$here/peer_probe.cpp" \
    -CFLAGS "-std=c++17 -I$peer -I$here/../../card/transport $(pkg-config --cflags libcrypto)" \
    -LDFLAGS "$out/rec/liblib_rec.a $(pkg-config --libs libcrypto)" >"$out/build.log" 2>&1
"$out/Vstriped_tb"
