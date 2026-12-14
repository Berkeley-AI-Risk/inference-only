#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
s="$1/src"
verilator --cc --exe --build -j "${JOBS:-2}" --top-module q533_service --Mdir "$1/service" \
  "$s/qwen_aes256_math.sv" "$s/qwen_gcm_math.sv" "$s/kv_aes256_pipe.sv" \
  transport/w4_record.sv transport/q533_admission.sv rtl/q533_service.sv "$PWD/sim/service.cpp" \
  -CFLAGS "-std=c++17 -I$PWD/transport $(pkg-config --cflags libcrypto)" -LDFLAGS "$(pkg-config --libs libcrypto)"
"$1/service/Vq533_service"
