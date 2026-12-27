#!/usr/bin/env bash
# Run all four cases on one executable. A failed clean run stops the sequence.
set -euo pipefail
tb=$(cd "$(dirname "$0")" && pwd)
work=$(cd "${1:?expected work directory}" && pwd)
gold=$(cd "${2:?expected reference directory}" && pwd)
cd "$work"
test -s "$gold/die_stream.bin"
test -s "$gold/die_stream.idx"
mkdir results
sha256sum card > results/program.sha256
for scenario in clean wrong_page wrong_slot wrong_key; do
    sha256sum -c results/program.sha256
    tokens=1
    if [[ $scenario = clean ]]; then tokens=2; fi
    log="$work/results/$scenario.log"
    ./card --dir "$work/run" --ids ids.txt --scenario "$scenario" --tokens "$tokens" \
        --gold "$gold" --hash "$work/results/$scenario.hash" --after 200000 > "$log" 2>&1
    python3 -ISB "$tb/check_card.py" "$scenario" "$log"
done
