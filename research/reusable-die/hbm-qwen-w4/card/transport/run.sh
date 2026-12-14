#!/bin/sh
# The scratch directory must be new.
set -eu
cd "$(dirname "$0")"
w=${1:?usage: sh run.sh /absolute/new/scratch [fold]}
fold=${2:-1}
case "$w" in /*) ;; *) echo 'absolute path required' >&2; exit 1;; esac
case "$fold" in 1|2|7|14) ;; *) exit 1;; esac
mkdir "$w"
for f in qwen_aes256_math.sv qwen_gcm_math.sv kv_aes256_pipe.sv; do
    cp ../../../moe-die-ergo-r3/copied/hardened/"$f" "$w/$f"
done
set -- -Wall -GFOLD="$fold" "$w/qwen_aes256_math.sv" "$w/qwen_gcm_math.sv" "$w/kv_aes256_pipe.sv" w4_record.sv
verilator --lint-only --top-module w4_record "$@"
verilator --cc --exe --build -j 3 --Mdir "$w/obj" -O1 --top-module w4_record_test \
  "$@" w4_record_test.sv "$PWD/test.cpp" -CFLAGS "-std=c++17 $(pkg-config --cflags libcrypto)" \
  -LDFLAGS "$(pkg-config --libs libcrypto)"
"$w/obj/Vw4_record_test" "$fold"
