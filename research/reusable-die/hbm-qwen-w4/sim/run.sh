#!/bin/sh
# Link one schedule against the relevant Verilated libraries.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
p=$(cd "$1" && pwd)
a=$(cd "$2" && pwd)
output=$3
inc=$(verilator -getenv VERILATOR_ROOT)/include
set --
adapter_lib=
if [ "$(cat "$a/attention-variant")" = 128-two-positions ]; then
    adapter=$(cd "${VALUE_PREFETCH_BUILD:?missing paired value buffer}" && pwd)
    grep -q 'VL_INW(&returned_data,4095,0,128)' "$adapter/Vvalue_read_window.h" ||
        { echo "Expected a 4096-bit value window for paired returns" >&2; exit 2; }
    set -- -DCURRENT_KEY_FIRST -DTWO_POSITIONS -DVALUE_PREFETCH_RTL -I"$adapter"
    adapter_lib="$adapter/Vvalue_read_window__ALL.a"
fi
c++ "$@" $(pkg-config --cflags libcrypto) -O2 -ffp-contract=off -std=c++17 -pthread -I"$p/obj" -I"$a/obj" -I"$inc" -I"$inc/vltstd" \
  "$here/bench.cpp" "$p/obj/Vhbm_die_stream__ALL.a" "$p/cell/libcompiled_lane.a" \
  "$a/obj/Vrank_attention__ALL.a" ${adapter_lib:+"$adapter_lib"} "$a/obj/libverilated.a" $(pkg-config --libs libcrypto) -o "$output"
