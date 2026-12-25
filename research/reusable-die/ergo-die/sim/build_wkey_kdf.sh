#!/bin/sh
# Unit test of rtl/ergo_wkey_kdf.sv: build and run sim/wkey_kdf_unit_top.sv + sim/tb_wkey_kdf.cpp.
#   sh sim/build_wkey_kdf.sh BUILD_DIR [MUTANT]
# For each geometry (ROOT_PAGES/ROOTS_PER_BLOCK -> B digest-ROM entries: 4/4 -> 1, 8/4 -> 2 (the die-top benches'),
# 12/4 -> 3, 134705/1024 -> 132 (the die's default)) a random digest ROM is written, its admit_digest computed by
# sim/wkey_kdf.py, and the bench run with 16 KAT vectors (sim/wkey_kdf.py kat: hmac == cryptography == openssl CLI).
# Logs: BUILD_DIR/g<B>/run.log; summary on stdout. The exit code is the number of failing geometries (0 to 4).
# The last line also names the tests that failed. A build error, or a bench that ends without a result for all six
# tests, exits with 20: that is not a failing geometry.
# MUTANT (a control that must FAIL; applied to the build's copy only):
#   kdf_bypass   lane_key = the master key itself; all six tests must fail
#   no_wipe      the gate keeps its copy of the master key (G3 removed); A and D must fail
#   no_salt      the salt is left out of the KDF (word 4 = 0); all six tests must fail
#   live_salt    the KDF reads the salt pins, not the copy taken with the key; A must fail
#   one_erase    the gate ignores the second erase line; D must fail
#   fold_stall   the fold's ROM index is not held in F_REQ; B2 must fail where there are two blocks or more
#   no_build     the build word is left out of the KDF; A (its nonzero-build vectors) and E must fail
set -e
HERE=$(cd "$(dirname "$0")" && pwd); B=$1; M=${2:-}
HF="$HERE/../copied/hardened"; R="$HERE/../rtl"
OSSL=${OSSL:-$(brew --prefix openssl@3 2>/dev/null || echo /usr)}
TAG=2b6e1f1f9a0fd1a3b3f84b8a2e5f0c6d9c4e7a1b2c3d4e5f60718293a4b5c6d7
MODEL=611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df
LAYOUT=47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a
mkdir -p "$B"
python3 -B "$HERE/wkey_kdf.py" kat "$B/kat.txt" 16
FAILED=0; TESTS=
for G in 4/4 8/4 12/4 134705/1024; do
  P=${G%/*}; RPB=${G#*/}; NB=$(( (P + RPB - 1) / RPB )); D="$B/g$NB"
  mkdir -p "$D/src"
  cp "$HF/lka_sha256.sv" "$HF/lka_hmac.sv" "$HF/qwen_sha256_pipeline.sv" "$HF/awic_root_digest_rom.sv" "$R/ergo_wkey_kdf.sv" \
     "$HERE/wkey_kdf_unit_top.sv" "$HERE/tb_wkey_kdf.cpp" "$D/src/"
  case "$M" in
    "") ;;
    kdf_bypass) sed -i.bak 's/    assign lane_key = lane_key_valid ? derived_q : .0;/    assign lane_key = lane_key_valid ? wkey_master : '"'"'0;/' "$D/src/ergo_wkey_kdf.sv"
                grep -q "lane_key_valid ? wkey_master" "$D/src/ergo_wkey_kdf.sv" || { echo "mutant not applied"; exit 20; } ;;
    no_wipe)    sed -i.bak 's|                        master_q <= .0;                        // G3|                        // G3 removed|' "$D/src/ergo_wkey_kdf.sv"
                grep -q "// G3 removed" "$D/src/ergo_wkey_kdf.sv" || { echo "mutant not applied"; exit 20; } ;;
    no_salt)    sed -i.bak 's/            4.d4: hm_word = salt_q;/            4'"'"'d4: hm_word = '"'"'0;/' "$D/src/ergo_wkey_kdf.sv"
                grep -q "4'd4: hm_word = '0;" "$D/src/ergo_wkey_kdf.sv" || { echo "mutant not applied"; exit 20; } ;;
    live_salt)  sed -i.bak 's/            4.d4: hm_word = salt_q;/            4'"'"'d4: hm_word = wkey_salt;/' "$D/src/ergo_wkey_kdf.sv"
                grep -q "4'd4: hm_word = wkey_salt;" "$D/src/ergo_wkey_kdf.sv" || { echo "mutant not applied"; exit 20; } ;;
    one_erase)  sed -i.bak 's/    wire er_ok = erased && erased_q && erased_b && erased_b_q && admitted;/    wire er_ok = erased \&\& erased_q \&\& admitted;/' "$D/src/ergo_wkey_kdf.sv"
                grep -q "wire er_ok = erased && erased_q && admitted;" "$D/src/ergo_wkey_kdf.sv" || { echo "mutant not applied"; exit 20; } ;;
    fold_stall) sed -i.bak 's/    assign rom_index = st == F_REQ ? idx - 32.d1 : idx;/    assign rom_index = idx;/' "$D/src/ergo_wkey_kdf.sv"
                grep -q "    assign rom_index = idx;" "$D/src/ergo_wkey_kdf.sv" || { echo "mutant not applied"; exit 20; } ;;
    no_build)   sed -i.bak 's/            default: hm_word = {build_word, 192.d0, 32.d256};/            default: hm_word = {224'"'"'d0, 32'"'"'d256};/' "$D/src/ergo_wkey_kdf.sv"
                grep -q "default: hm_word = {224'd0, 32'd256};" "$D/src/ergo_wkey_kdf.sv" || { echo "mutant not applied"; exit 20; } ;;
    *) echo "unknown mutant $M"; exit 20 ;;
  esac
  python3 -B "$HERE/wkey_kdf.py" rom "$D/digests.hex" "$NB" "$NB"
  EXP=$(python3 -B "$HERE/wkey_kdf.py" derive a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebf $MODEL $LAYOUT \
        "$D/digests.hex" $TAG $P $RPB 5a175a175a175a175a175a175a175a175a175a175a175a175a175a175a175a17 | cut -d' ' -f1)
  ( cd "$D" && verilator --cc --exe --build -j ${JOBS:-4} -O3 --x-assign fast --x-initial fast --public-flat-rw -Wno-fatal \
      -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC -Wno-UNOPTFLAT -Wno-PINCONNECTEMPTY -Wno-UNUSEDSIGNAL -Wno-DECLFILENAME -Wno-SYNCASYNCNET \
      -Isrc --top-module wkey_kdf_unit_top -GROOT_PAGES=$P -GROOTS_PER_BLOCK=$RPB -GDIGEST_FILE='"digests.hex"' \
      -GMODEL_TAG="256'h$TAG" +define+LKA_TEST -Mdir obj src/lka_sha256.sv src/lka_hmac.sv src/qwen_sha256_pipeline.sv src/awic_root_digest_rom.sv \
      src/ergo_wkey_kdf.sv src/wkey_kdf_unit_top.sv src/tb_wkey_kdf.cpp \
      -CFLAGS "-O1 -std=c++17 -I$OSSL/include" -LDFLAGS "-L$OSSL/lib -lcrypto" > build.log 2>&1 ) || { grep -m20 -iE "error" "$D/build.log"; echo "the build failed"; exit 20; }
  set +e
  ( cd "$D" && ./obj/Vwkey_kdf_unit_top ../kat.txt "$EXP" > run.log 2>&1 ); RC=$?
  set -e
  echo "B=$NB ($P pages, $RPB per block): exit $RC; $(grep -c '^PASS' "$D/run.log") PASS, $(grep -c '^FAIL' "$D/run.log") FAIL; $(grep -E '^  (A|B):' "$D/run.log" | tr '\n' ' ')"
  X=$(sed -nE 's/^FAIL (A|B|B2|C|D|E) .*/\1/p' "$D/run.log" | sort | tr '\n' ' ')
  N=$(grep -cE '^(PASS|FAIL) (A|B|B2|C|D|E) ' "$D/run.log" || true)
  [ "$N" = 6 ] && [ "$RC" = "$(echo $X | wc -w | tr -d ' ')" ] || { tail -5 "$D/run.log"; echo "the bench did not finish"; exit 20; }
  [ $RC = 0 ] && continue
  FAILED=$((FAILED + 1)); X="$(echo $X)"
  case "$TESTS" in "") TESTS=$X ;; "$X") ;; *) TESTS="$TESTS, then $X" ;; esac
done
echo "geometries failing: $FAILED; tests failing in them: ${TESTS:-none}"
exit $FAILED
