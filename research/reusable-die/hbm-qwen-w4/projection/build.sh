#!/bin/sh
# Build a Verilator job worker. The wide build compiles the repeated lane once.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
lanes=128
mkdir -p "$1/src"
build=$(cd "$1" && pwd)
cp "$here"/hbm_*.sv "$here"/qwen_*.sv "$build/src/"
cp "$here/lane.cpp" "$build/src/lane.cpp"
cd "$build/src"
set -- qwen_aes256_math.sv qwen_gcm_math.sv hbm_page_open.sv hbm_lane_rx_gcm.sv hbm_stream_lane.sv
# A single library instance has exactly the fixed parameters passed by the pinned top.
verilator --cc --build -j "${BUILD_JOBS:-2}" --lib-create compiled_lane --top-module hbm_stream_lane \
        --Mdir ../cell -GREAL_GCM=1 -GBUF_BEATS=2048 -GPAGE_BEATS=64 -GVERIFY_LAT=40 -GACC_BITS=40 \
        -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC -Wno-MULTIDRIVEN -Wno-UNOPTFLAT \
        "$@" -CFLAGS '-O2 -std=c++17'
python3 "$here/specialize.py" hbm_die_stream.sv linked_top.sv
set -- ../cell/compiled_lane.sv linked_top.sv -LDFLAGS "$build/cell/libcompiled_lane.a"
verilator --cc --exe --build -j "${BUILD_JOBS:-2}" -O1 -fno-inline --top-module hbm_die_stream \
    -GN_LANES="$lanes" -GREAL_GCM=1 -GBUF_BEATS=2048 --Mdir ../obj \
    -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC -Wno-MULTIDRIVEN -Wno-UNOPTFLAT \
    "$@" "$build/src/lane.cpp" -CFLAGS "-O2 -std=c++17 -DQWEN_LANES=$lanes"
