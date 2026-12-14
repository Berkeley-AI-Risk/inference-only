#!/bin/sh
# Usage: sh run.sh PUBLIC_TREE NEW_SCRATCH
set -eu
p=$(cd "${1:?supply the public checkout}" && pwd)/research/reusable-die/hbm-qwen-w4/projection
mkdir "${2:?supply an unused build directory}"
b=$(cd "$2" && pwd)
cd "$(dirname "$0")"
verilator --version
yosys -V
yosys -Q -T -p 'read_verilog -sv q533_hbm.sv; hierarchy -top q533_hbm; proc; opt; memory_collect; check -assert; stat' > "$b/check.log"
grep 'Found and reported 0 problems' "$b/check.log"
verilator --cc --exe --build -j "${JOBS:-2}" --Mdir "$b/hbm" \
    --top-module q533_hbm -GWEIGHT_BEATS=19678976 q533_hbm.sv "$PWD/tb_hbm.cpp" \
    -CFLAGS "-std=c++17" > "$b/hbm.log" 2>&1
"$b/hbm/Vq533_hbm"
verilator --cc --exe --build -j "${JOBS:-2}" --Mdir "$b/embedding" \
    --top-module q533_embedding "$p/qwen_aes256_math.sv" "$p/qwen_gcm_math.sv" \
    "$p/hbm_page_open.sv" "$p/hbm_lane_rx_gcm.sv" q533_embedding.sv "$PWD/tb_embedding.cpp" \
    -CFLAGS "-std=c++17 $(pkg-config --cflags libcrypto)" \
    -LDFLAGS "$(pkg-config --libs libcrypto)" > "$b/embedding.log" 2>&1
"$b/embedding/Vq533_embedding"
