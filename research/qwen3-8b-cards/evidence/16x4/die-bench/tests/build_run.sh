#!/bin/zsh
# build_run.sh TREE NAME (16x4): the diebench/build_run.sh build at -DQWEN_CARD_RANKS=16 -DQWEN_CARD_BANKS=4 with TREE/card_rank_shape.sv;
# die_bench.sv here is gen_bench.py on core-16x4.json (ports_from_tree.py of the 16x4 elaboration), with the Z41 key
# wait raised from 200 to 6,000 clocks) on TREE as build.sh tree does (+define+K3 +define+LKA_TEST), then run the 49-edge
# (+full) and CLEAR fixtures for a 16-die card (gen_fixture_n.py, LKA_N=16: neighbours at positions 1 and 15). One Verilator job, about 4 GB.
set -e
H=${0:A:h}; T=${1:A}; N=$2; W=$H/work-$N
[[ -d $W ]] && chmod -R u+w $W; rm -rf $W; mkdir -p $W; cp -R $T/source $W/source; cp $T/card_rank_shape.sv $W/; cp -R $T/card $W/card; cp $H/die_bench.sv $W/; chmod -R u+w $W   # the frozen tree is read-only
cd $W/source; srcs=(${(f)"$(cat sources.f)"})
/usr/bin/time -l verilator --binary --timing --preproc-token-limit 400000 -Wno-fatal --top-module cut_pin_tb \
  --x-initial 0 --x-assign 0 --Mdir ../obj -j 4 -I. +define+K3 +define+LKA_TEST -DQWEN_CARD_RANKS=16 -DQWEN_CARD_BANKS=4 $srcs ../card_rank_shape.sv ../die_bench.sv > ../build.log 2>&1
grep -E "maximum resident" ../build.log
go() { local name=$1; shift; local R=$H/run-$N-$name; rm -rf $R; mkdir -p $R
  for f in exp_neg_q30.memh root-block-digests.hex silu-bf16.hex softmax-exp2.hex; do ln -s $W/source/$f $R/$f; done
  (cd $R && /usr/bin/time -l $W/obj/Vcut_pin_tb "$@" > run.log 2> time.txt) || true
  grep -E "PASS|FAIL|Fatal|Error|WIPED|REFUSED" $R/run.log | head -12
  (cd $R; for f in sw-pins.txt full-pins.hex; do [[ -f $f ]] && echo "$(shasum -a 256 $f | cut -c1-64)  $f  $(wc -c < $f | tr -d ' ') bytes"; done) | tee $R/traces.sha256; }
go 49 +fx=$H/fixture-16x4-49.hex +full
go clear +fx=$H/fixture-16x4-clear.hex +clear
rm -rf $W/obj
