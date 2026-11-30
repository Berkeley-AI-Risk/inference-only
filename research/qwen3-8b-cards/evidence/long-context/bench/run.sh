#!/bin/zsh
# Run the RC2 per-position cost measurements (one process at a time, single thread).
# Usage: run.sh WORKDIR LOGDIR
#   WORKDIR holds build/tb_kv_cost (from build.sh) and receives the images and record dumps.
#   LOGDIR receives one log per run.
# Images are synthetic: random 512-byte K/V payloads sealed with pyca/cryptography under a key drawn
# from Python's random.Random(seed=1) (gen_image.py). No lab or demo key is involved.
set -e
H=${0:A:h}
W=${1:?usage: run.sh WORKDIR LOGDIR}; L=${2:?usage: run.sh WORKDIR LOGDIR}
T=$W/build/tb_kv_cost
mkdir -p $W/img $W/out $L
lengths=(64 65 128 256 512 1024 2048 4096 8192)
for n in $lengths; do
  [[ -f $W/img/img-$n.bin ]] || python3 $H/gen_image.py $W/img/img-$n.bin $n --seed 1
done
shasum -a 256 $W/img/img-*.bin > $L/images.sha256
# 1. Main series: one job at position P = N-1 of one layer, history preset to N-1 earlier records,
#    memory latency 12 clocks, up to 8 queued commands, full-rate bus, row_ready every clock.
for n in $lengths; do
  /usr/bin/time -p $T $W/img/img-$n.bin $W/out/preset-$n preset > $L/preset-$n.log 2>&1
done
# 2. Honest sweep from an empty history: positions 0..1023, every record written by the unit itself.
/usr/bin/time -p $T $W/img/img-1024.bin $W/out/sweep-1024 sweep:1024 > $L/sweep-1024.log 2>&1
# 3. Sensitivity of the job at P = 1023 and P = 4095 to the memory model and the consumer.
for n in 1024 4096; do
  for opt in "lat=40" "lat=100" "lat=110" "lat=118" "lat=120" "lat=130" "lat=150" "lat=200" "lat=400" "mq=2" "rate=harness" "row=2" "row=4"; do
    tag=${opt//=/}
    $T $W/img/img-$n.bin $W/out/sens-$n-$tag $opt preset > $L/sens-$n-$tag.log 2>&1
  done
done
# 4. Every record the unit wrote opens under the independent pyca model.
for n in $lengths; do python3 $H/check_writes.py $W/img/img-$n.bin $W/out/preset-$n.writes; done > $L/check-writes.log 2>&1
python3 $H/check_writes.py $W/img/img-1024.bin $W/out/sweep-1024.writes >> $L/check-writes.log 2>&1
grep -h "^SCENARIO\|^FAILURES" $L/*.log | sort | uniq -c > $L/summary.txt
echo done
