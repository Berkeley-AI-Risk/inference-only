#!/bin/sh
set -eu
cd "$(dirname "$0")"
w=${1:?usage: sh exchange.sh /absolute/new/scratch}
case "$w" in /*) ;; *) echo 'absolute path required' >&2; exit 1;; esac
mkdir "$w"
for f in qwen_aes256_math.sv qwen_gcm_math.sv kv_aes256_pipe.sv; do
    cp ../../../moe-die-ergo-r3/copied/hardened/"$f" "$w/$f"
done
verilator --cc --exe --build -j 3 --Mdir "$w/obj" -O1 -Wall --top-module q533_exchange_test \
  "$w/qwen_aes256_math.sv" "$w/qwen_gcm_math.sv" "$w/kv_aes256_pipe.sv" \
  w4_record.sv q533_exchange.sv q533_fabric.sv q533_exchange_test.sv "$PWD/exchange.cpp" \
  -CFLAGS "-std=c++17"
"$w/obj/Vq533_exchange_test"
