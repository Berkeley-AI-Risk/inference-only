#!/bin/bash
# build_o.sh: build the onecfg rank_host (F2 backend) and f2_smoke_onecfg ON THE f2.12xlarge.
# Same commands as the base kit's build-f2.sh (unchanged); only the inputs differ:
#   benches and pin map from z2sc/host-gen (host-gen-k3z2sc-labelled: probe-free RC2 k3 z2sc gcmkv2k3z2sc-cut-m167, LKA1 neighbour emulator, labelled seeds, fire tape 0b580c37 in host_trained_bench.sv),
#   smoke program z2sc/f2_smoke_onecfg.cpp (z2sc widths, INFO build tag 0x2a on both sides).
# Layout: this add-on unpacked as z2sc/ next to the base kit base/ (~/f2run/{base,z2sc}).
# Outputs go to z2sc/ (obj-f2-host, obj-f2-host_trained, f2_smoke); the kit is not modified.
set -euo pipefail
V=$(cd "$(dirname "$0")" && pwd); KIT=${KIT:-$(dirname "$V")/base}; H=$KIT/host; G=$V/host-gen; J=${JOBS:-16}
: "${SDK_DIR:?source the aws-fpga sdk_setup.sh first}"
SDK_INC=$SDK_DIR/userspace/include; SDK_LIB=$SDK_DIR/userspace/lib/so
for f in "$SDK_INC/fpga_pci.h" "$SDK_INC/fpga_mgmt.h" "$SDK_LIB/libfpga_mgmt.so" "$H/trained_memory.cpp" \
         "$H/main.cpp" "$H/rank_link.cpp" "$H/f2_backend.cpp" "$H/regs.h" \
         "$G/host_bench.sv" "$G/host_trained_bench.sv" "$G/pinmap.h" "$V/f2_smoke_onecfg.cpp"; do
  [[ -e $f ]] || { echo "missing $f" >&2; exit 1; }
done
( cd "$V" && sha256sum -c --quiet SHA256SUMS ) || { echo "z2sc SHA256SUMS check failed" >&2; exit 1; }
verilator --version | grep -q '^Verilator 5\.050' || { echo "need Verilator 5.050 (found: $(verilator --version))" >&2; exit 1; }
LINK="-L$SDK_LIB -Wl,-rpath,$SDK_LIB -lfpga_mgmt"
for kind in host host_trained; do
  extra=(); [[ $kind == host_trained ]] && extra=("$H/trained_memory.cpp")
  rm -rf "$V/obj-f2-$kind"
  # -I$G before -I$H so the onecfg pinmap.h is the one included
  verilator --cc --exe --build --timing -j "$J" --prefix Vbench --top-module cut_pin_tb -Mdir "$V/obj-f2-$kind" \
    --x-initial 0 --x-assign 0 -Wno-fatal --preproc-token-limit 400000 \
    -CFLAGS "-std=gnu++20 -I$G -I$H -I$SDK_INC" -LDFLAGS "$LINK" -o rank_host \
    "$G/${kind}_bench.sv" "$H/main.cpp" "$H/rank_link.cpp" "$H/f2_backend.cpp" "${extra[@]}" \
    > "$V/build-f2-$kind.log" 2>&1 || { tail -30 "$V/build-f2-$kind.log"; exit 1; }
done
g++ -std=c++17 -O2 -Wall -Wextra -I"$SDK_INC" -o "$V/f2_smoke" "$V/f2_smoke_onecfg.cpp" $LINK
for b in "$V/obj-f2-host/rank_host" "$V/obj-f2-host_trained/rank_host" "$V/f2_smoke"; do
  got=$(ldd "$b" | awk '/libfpga_mgmt.so.1 =>/ {print $3}')
  [ -n "$got" ] && cmp -s "$got" "$SDK_LIB/libfpga_mgmt.so.1.0.0" || { echo "$b does not resolve libfpga_mgmt to the SDK build in $SDK_LIB" >&2; ldd "$b"; exit 1; }
done
echo "built $V/obj-f2-host/rank_host $V/obj-f2-host_trained/rank_host $V/f2_smoke"
