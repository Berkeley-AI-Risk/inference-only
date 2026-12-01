#!/bin/bash
# s16c copy of the z2sc check_traces_k3sc.sh: only the tree check below changed (s16c only);
# refs-k3sc.env beside it carries the 16x4 values and ../addon-k3/refs-labelled holds the 16x4 native traces
# (the published 16x4 native references, 88aa9180/3e415048/95267687).
# check_traces_k3sc.sh <z2|z2s|z2sc>: addon-k3/check_traces_k3.sh with the fallback cut z2sc (INFO 0x2a) added;
# the references are addon-k3/refs-$SEEDS (z2sc has the z2s source, so the same native traces). Original text:
# check_traces_k3.sh <z2|z2s> <49|clean|damaged> <run_dir>: pass/fail of one host (two-half) replay of the
# RC2 k3 die against the native (unsplit) reference traces in refs-$SEEDS/.
# SEEDS=owner|labelled picks the emulation-seed set the host bench was generated with (the native-replay harness with $SEEDS seeds; evidence/native-refs/bench/ has the labelled one).
# z2 and z2s have byte-identical native traces, so one refs folder per seed set serves both trees.
# Same criteria as the earlier two-FPGA kit's check_traces_o.sh, with the k3 numbers:
#   - the host trace is byte-identical (cmp) to the native trace and has its sha256;
#   - the bench line (PASS / TRAINED) equals the native run's;
#   - `HOST edges=E cycle_A=E cycle_B=E` with E the native target edges; probe=0; rc=0;
#     no HOST FAIL or %Fatal; max_settle_rounds <= 16;
#   - the HOST line names the tree's cut (pinmap-A.json cut_sha256). The INFO tag (z2 0x27, z2s 0x28) is an
#     identity row of the strict wrapper (strict_k3.sh): the tested-sources BUILD_TAG in simulation, or
#     `f2_smoke info` on the F2.
set -uo pipefail
V=$(cd "$(dirname "$0")" && pwd)
tree=${1:?z2|z2s}; which=${2:?49|clean|damaged}; D=${3:?run dir}
source "$V/refs-k3sc.env" || exit 2
SEEDS=${SEEDS:?set SEEDS=owner|labelled}; R=$V/../addon-k3/refs-$SEEDS
[[ $tree == s16c ]] || { echo "tree s16c"; exit 2; }
up=$(tr a-z A-Z <<<"$tree")
case $which in
  49)      t=host-pins.hex;                 n=native-pins.hex;                 l=native-run.log;                 key='^PASS' ;;
  clean)   t=host-trained-pins.hex;         n=native-trained-pins.hex;         l=native-trained-run.log;         key='^TRAINED' ;;
  damaged) t=host-trained-damaged-pins.hex; n=native-trained-damaged-pins.hex; l=native-trained-damaged-run.log; key='^TRAINED' ;;
  *) echo "usage: $0 z2|z2s 49|clean|damaged <run_dir>"; exit 2 ;;
esac
w=$(tr a-z A-Z <<<"$which"); sv=$(tr a-z A-Z <<<"$SEEDS"); shv=SHA_${sv}_${w}; edv=EDGES_${w}; tgv=TAG_${up}
sha=${!shv:?no reference sha for $tree $which}; e=${!edv:?no edge count}; tag=${!tgv:?no INFO tag}
echo "k3 $tree replay $which, seeds $SEEDS, reference refs-$SEEDS/$n, INFO $tag, edges $e"
ok=1; log=$D/$which.log
[[ -f $D/$t && -f $log ]] || { echo "missing $D/$t or $log"; echo "RESULT $which FAIL"; exit 1; }
cmp "$D/$t" <(gunzip -c "$R/$n.gz") && echo "cmp: identical to refs-$SEEDS/$n" || { echo "cmp: DIFFERENT"; ok=0; }
got=$(sha256sum "$D/$t" 2>/dev/null | cut -c1-64); [[ -n $got ]] || got=$(shasum -a 256 "$D/$t" | cut -c1-64)
[[ $got == "$sha" ]] && echo "sha256 $got OK" || { echo "sha256 $got != $sha"; ok=0; }
[[ "$(grep -E "$key" "$log")" == "$(grep -E "$key" "$R/$l")" ]] && echo "bench line equals native: $(grep -E "$key" "$log")" || { echo "bench line differs: got '$(grep -E "$key" "$log")' want '$(grep -E "$key" "$R/$l")'"; ok=0; }
grep -q "^HOST edges=$e cycle_A=$e cycle_B=$e " "$log" && echo "HOST edges/CYCLE = $e on both sides" || { echo "HOST edges/CYCLE line wrong"; ok=0; }
grep -q 'probe=0' "$log" && echo "HOST reports probe=0 (no PROBE register)" || { echo "HOST did not report probe=0"; ok=0; }
cv=CUT_${up}; cs=${!cv:?no cut sha}
grep -q "^HOST .* cut=$cs " "$log" && echo "HOST cut=$cs (the $tree cut's pin map)" || { echo "HOST cut= is not the $tree cut $cs"; ok=0; }
grep -q 'HOST FAIL\|%Fatal' "$log" && { echo "HOST FAIL or %Fatal in log"; ok=0; }
grep -qx 'rc=0' "$log" || { echo "rc != 0"; ok=0; }
r=$(grep -o 'max_settle_rounds=[0-9]*' "$log" | cut -d= -f2); echo "max_settle_rounds=${r:-?} (4 in simulation)"
[[ -n $r && $r -le 16 ]] || { echo "max_settle_rounds missing or > 16"; ok=0; }
((ok)) && echo "RESULT $which PASS" || echo "RESULT $which FAIL"
((ok))
