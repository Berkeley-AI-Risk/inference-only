#!/bin/sh
# Build the tests of the die-link ML-KEM-1024 / LKA2-EPH logic:
#   sh sim/build_mlkem_tests.sh BUILD_DIR TARGET [extra verilator args, e.g. -DERGO_CAST_FAULT_NTT]
# TARGET  kat    ergo_mlkem1024_seq alone (tb_mlkem_kat.cpp): OpenSSL round trips and the NIST ACVP ML-KEM-1024 cases;
#                built with --public-flat-rw for the bench's dk read-out and its decapsulation backdoor
#         link   two ergo_link_pqc on a two-die ring (link_pqc_test_top.sv, tb_link_pqc.cpp): the CAST, the
#                handshake against OpenSSL, tamper / downgrade / replay cases; with -DERGO_CAST_FAULT_NTT or
#                -DERGO_CAST_FAULT_EXP the CAST negative controls (the bench is told by the define)
# Sources are copied into BUILD_DIR/src (make cannot take paths with spaces). JOBS default 4.
set -e
HERE=$(cd "$(dirname "$0")" && pwd); B=$1; T=$2; shift 2
HF="$HERE/../copied/hardened"; R="$HERE/../rtl"
OSSL=${OSSL:-$(brew --prefix openssl@3 2>/dev/null || echo /usr)}
mkdir -p "$B/src"
cp "$R"/ergo_mlkem*.sv "$R/ergo_lka2_eph.sv" "$R/ergo_link_pqc.sv" "$R/ergo_link_cast_kat.svh" "$HF/lka_sha256.sv" "$HF/lka_hmac.sv" \
   "$HF/lka_x25519.sv" "$HERE/tb_mlkem_kat.cpp" "$HERE/tb_link_pqc.cpp" "$HERE/link_pqc_test_top.sv" "$B/src/"
W="-Wno-fatal -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC -Wno-UNOPTFLAT -Wno-PINCONNECTEMPTY -Wno-UNUSEDSIGNAL -Wno-UNUSEDPARAM -Wno-DECLFILENAME -Wno-GENUNNAMED"
ENG="src/ergo_mlkem_keccak1600.sv src/ergo_mlkem_ntt.sv src/ergo_mlkem1024_seq.sv"
CDEF=""; for a in "$@"; do case "$a" in -D*) CDEF="$CDEF $a" ;; esac; done   # the bench sees the same defines
cd "$B"
date -u +%Y-%m-%dT%H:%M:%SZ > build-started-utc.txt
case "$T" in
  kat)
    verilator --cc --exe --build -j ${JOBS:-4} -O2 --x-assign fast --x-initial fast --public-flat-rw $W "$@" -Isrc \
      --top-module ergo_mlkem1024_seq -Mdir . $ENG src/tb_mlkem_kat.cpp \
      -CFLAGS "-O2 -std=c++17 -I$OSSL/include" -LDFLAGS "-L$OSSL/lib -lcrypto" > build.log 2>&1 || { grep -m30 -iE "error" build.log; exit 1; } ;;
  link)
    verilator --cc --exe --build -j ${JOBS:-4} -O2 --x-assign fast --x-initial fast -DLKA_TEST $W "$@" -Isrc \
      --top-module link_pqc_test_top -Mdir . src/lka_sha256.sv src/lka_hmac.sv src/lka_x25519.sv $ENG src/ergo_lka2_eph.sv \
      src/ergo_link_pqc.sv src/link_pqc_test_top.sv src/tb_link_pqc.cpp \
      -CFLAGS "-O2 -std=c++17 -I$OSSL/include $CDEF" \
      -LDFLAGS "-L$OSSL/lib -lcrypto" > build.log 2>&1 || { grep -m30 -iE "error" build.log; exit 1; } ;;
  *) echo "unknown target $T"; exit 2 ;;
esac
date -u +%Y-%m-%dT%H:%M:%SZ > build-finished-utc.txt
echo "built $B ($T $*)"
