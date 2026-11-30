#!/bin/zsh
# Build the RC2 per-position cost bench against the frozen release die tree k3-lka1-z2.
# Usage: build.sh OUTDIR [TREE]
#   TREE defaults to the k3-lka1-z2 tree on the build host. The script checks the manifest's own sha256
#   (af81a2ec...9ccb) and every file it compiles against the manifest before building.
# Parameters are the release instance (rank_authenticated_attention.sv:61): RESCAN_VALUES=1,
# FOLD=2, BUFFERED_ROWS=64 (residual_attention_rank default, not overridden by qwen_compute_die.sv:170),
# TWO_TAPES=0 (card_rank.sv:90 ties bind_tape/job_tape low and passes no TWO_TAPES). OUTSTANDING,
# RECORD_BUFFERS and KS_DEPTH are not overridden on the die, so the module defaults (4, 2, 34) apply.
set -e
H=${0:A:h}
OUT=${1:?usage: build.sh OUTDIR [TREE]}
G=${2:-PRIVATE_TREES}
M=$G/k3-lka1-z2-source.sha256
S=$G/k3-lka1-z2/source
want=af81a2ec434faeb07408767e62dc04a6b4859dbfa4f543a1afd207adfdcb9ccb
got=$(shasum -a 256 $M | cut -d' ' -f1)
[[ $got == $want ]] || { echo "manifest sha256 $got != $want"; exit 1; }
files=(qwen_card_shape.sv qwen_aes256_math.sv qwen_gcm_math.sv kv_aes256_pipe.sv rank_kv_history.sv)
for f in $files kv_record_key.sv; do
  line=$(grep "  $f\$" $M) || { echo "$f not in manifest"; exit 1; }
  (cd $S && echo "$line" | shasum -a 256 -c -) || exit 1
done
mkdir -p $OUT
verilator --version > $OUT/verilator.version
verilator --cc --exe --build -O2 --x-assign fast --x-initial fast --public-flat-rw -Wno-fatal -Wno-lint -Wno-style \
  --top-module rank_kv_history --prefix Vtop -GRESCAN_VALUES=1 -GBUFFERED_ROWS=64 -GFOLD=2 -GTWO_TAPES=0 -DPIPE \
  -CFLAGS "-O2 -std=c++17 -DPIPE" -j 1 --Mdir $OUT/obj ${S}/${^files} $H/tb_kv_cost.cpp -o tb_kv_cost > $OUT/build.log 2>&1 \
  || { tail -30 $OUT/build.log; exit 1; }
cp $OUT/obj/tb_kv_cost $OUT/tb_kv_cost
shasum -a 256 $OUT/tb_kv_cost
