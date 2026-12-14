#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
output=$1
shift
verilator --cc --build --assert -j 1 --top-module value_read_window -CFLAGS "-std=c++17" --Mdir "$output" "$@" "$here/value_read_window.sv"
