#!/bin/sh
# Run the ergo_entropy_share bench (sim/tb_entropy_share.cpp) over seeds 1..N, 1,000,000 clocks each, in three modes:
# default (clears 1/20000 both, 1/5000 B alone; users ask again at random), gap1
# (both users ask at once every time: the arbiter must alternate) and dense (clears 1/2000 and 1/500: done in a clear
# clock, drops). Stops at the first failing run and prints it; exits 0 only if every run passes,
# 1 if a check failed, 3 if the program ended in any other way.
#   sh sweep_entropy_share.sh BINARY [N]
V=$1; N=${2:-50}; sd=1; runs=0
while [ $sd -le $N ]; do
  for mode in default gap1 dense; do
    case $mode in default) a="";; gap1) a="20000 5000 1";; dense) a="2000 500";; esac
    if ! o=$("$V" $sd 1000000 $a); then
      echo "$o" | grep -m4 "CHECK FAIL" || { echo "NO RESULT at seed $sd, mode $mode"; exit 3; }
      echo "FAIL at seed $sd, mode $mode"; exit 1
    fi
    runs=$((runs + 1))
  done
  sd=$((sd + 1))
done
echo "PASS: $runs runs (seeds 1-$N, modes default, gap1, dense)"
