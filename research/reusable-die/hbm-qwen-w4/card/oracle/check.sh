#!/bin/sh
# Usage: sh check.sh PUBLIC_TREE GENERATED_HISTORY KEYS.HEX NEW_SCRATCH
set -eu
pub=$(cd "$1" && pwd)
hist=$(cd "$2" && pwd)
keys=$(cd "$(dirname "$3")" && pwd)/$(basename "$3")
mkdir "$4"
tmp=$(cd "$4" && pwd)
cd "$(dirname "$0")"
p=$pub/research/reusable-die
verilator --cc --exe --build -j "${JOBS:-2}" --Mdir "$tmp/obj" --top-module w4_record \
  "$p/hbm-qwen-w4/projection/qwen_aes256_math.sv" "$p/hbm-qwen-w4/projection/qwen_gcm_math.sv" \
  "$p/moe-die-ergo-r3/copied/hardened/kv_aes256_pipe.sv" ../transport/w4_record.sv \
  "$PWD/tb_history.cpp" -CFLAGS '-std=c++17' > "$tmp/build.log" 2>&1
"${PYTHON:-python3}" -B probes.py "$hist" "$keys" | "$tmp/obj/Vw4_record" "$hist"
