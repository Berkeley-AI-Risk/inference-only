#!/bin/sh
# Build the real AES block once, then link a distinct instance per lane.
set -eu
cd "$(dirname "$0")"
d=${1:?usage: sh check.sh /absolute/new/scratch}
case "$d" in /*) ;; *) echo 'absolute path required' >&2; exit 1;; esac
mkdir "$d"
verilator --version
sv2v --version
yosys -V
printf 'libcrypto %s\n' "$(pkg-config --modversion libcrypto)"
for f in qwen_aes256_math.sv qwen_gcm_math.sv kv_aes256_pipe.sv; do
    cp ../../../../moe-die-ergo-r3/copied/hardened/"$f" "$d/$f"
done
set -- "$d/qwen_aes256_math.sv" "$d/qwen_gcm_math.sv" "$d/kv_aes256_pipe.sv" ../w4_record.sv
verilator --lint-only -Wall --top-module q533_exchange_striped -GPIPELINES=4 "$@" \
    q533_exchange_striped.sv > "$d/lint.log" 2>&1 || { tail -40 "$d/lint.log" >&2; exit 1; }
verilator --cc --build --lib-create lib_rec --top-module w4_record --Mdir "$d/rec" -j 3 -O1 \
    -CFLAGS '-O2 -std=c++17 -fPIC' "$@" > "$d/rec.log" 2>&1 || { tail -40 "$d/rec.log" >&2; exit 1; }
# Use exactly the same source substitution as the modular card simulation.
perl -pe 's/\bw4_record\b/lib_rec/g' q533_exchange_striped.sv > "$d/q533_exchange_striped.sv"
test "$(grep -c 'lib_rec ' "$d/q533_exchange_striped.sv")" = 2
for n in 1 4 8 27; do
    o="$d/o$n"
    # The generated library wrapper updates all its outputs in one DPI call.
    # This creates a conservative ready/valid cycle in Verilator's scheduler.
    verilator --cc --exe --build -j 3 --Mdir "$o" -O1 -fno-inline -Wno-UNOPTFLAT \
        --top-module striped_tb -GPIPELINES="$n" "$d/rec/lib_rec.sv" \
        "$d/q533_exchange_striped.sv" ../q533_fabric.sv striped_tb.sv \
        "$PWD/test.cpp" -CFLAGS "-std=c++17 -I$PWD/.. $(pkg-config --cflags libcrypto)" \
        -LDFLAGS "$d/rec/liblib_rec.a $(pkg-config --libs libcrypto)" \
        > "$d/build$n.log" 2>&1 || { tail -40 "$d/build$n.log" >&2; exit 1; }
    "$o/Vstriped_tb" "$n" > "$d/test$n.log"
    cat "$d/test$n.log"
done
sv2v -D SYNTHESIS "$@" q533_exchange_striped.sv > "$d/stripe.v"
(
    cd "$d"
    yosys -Q -p 'read_verilog -sv stripe.v; chparam -set PIPELINES 27 q533_exchange_striped; hierarchy -check -top q533_exchange_striped; proc; opt_clean; check -assert; stat' \
        > structure.log 2>&1 || { tail -40 structure.log >&2; exit 1; }
    grep -E 'Checking module (w4_record|q533)|Found and reported|^Warnings:|54 +w4_record' structure.log
)
shasum -a 256 ../q533_fabric.sv ../w4_record.sv ../gcm_reference.hpp q533_exchange_striped.sv striped_tb.sv test.cpp check.sh
