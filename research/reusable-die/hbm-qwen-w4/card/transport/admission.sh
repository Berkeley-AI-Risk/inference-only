#!/bin/sh
set -eu
cd "$(dirname "$0")"
w=${1:?usage: sh admission.sh /absolute/new/scratch}
case "$w" in /*) ;; *) echo 'absolute path required' >&2; exit 1;; esac
mkdir "$w"
for f in qwen_aes256_math.sv qwen_gcm_math.sv kv_aes256_pipe.sv; do
    cp ../../../moe-die-ergo-r3/copied/hardened/"$f" "$w/$f"
done
c++ -O2 -std=c++17 grant.cpp $(pkg-config --cflags --libs libcrypto) -o "$w/grant"
"$w/grant" "$w/one.bin" 1 1
"$w/grant" "$w/two.bin" 2 1
for args in '1 65536' '-2 1' '1 0' '1 1 0' '1 1 4294967296'; do
    if "$w/grant" "$w/invalid.bin" $args 2>/dev/null; then exit 1; fi
done
test ! -e "$w/invalid.bin"
if "$w/grant" "$w/one.bin" 1 2 2>/dev/null; then exit 1; fi
verilator --cc --exe --build -j 3 --Mdir "$w/obj" -O1 -Wall --top-module q533_admission \
  "$w/qwen_aes256_math.sv" "$w/qwen_gcm_math.sv" "$w/kv_aes256_pipe.sv" \
  admission_test.vlt w4_record.sv q533_admission.sv "$PWD/admission.cpp" \
  -CFLAGS "-std=c++17 $(pkg-config --cflags libcrypto)" -LDFLAGS "$(pkg-config --libs libcrypto)"
"$w/obj/Vq533_admission" "$w/one.bin" "$w/two.bin"
