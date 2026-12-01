#!/bin/bash
# strict_k3sc.sh <z2|z2s|z2sc>: addon-k3/strict_k3.sh with z2sc (INFO 0x2a) added. Original text:
# strict_k3.sh <z2|z2s> <pair> <run_dir> <addon_dir> <fresh_out_dir>
# The earlier simulation checker check_final_onecfg.sh for the RC2 k3 die, with these changes only:
#   - the first argument picks the tree; the rows call check_traces_k3sc.sh <tree> <row> (k3 refs, cut hash);
#   - TAG_A/TAG_B default to the tree's INFO tag from refs-k3sc.env (z2 0x27, z2s 0x28), and EDGES to its
#     k3 target edges (control, clean, damaged), so no k1/k2f2 number can be used by default.
#   - (k3sc) the f2 tag count is compared as a number, so a padded BSD `wc -l` (macOS) does not fail it;
#   - When IDENT=f2, identity is read from f2_smoke info files (identity-*.txt in run_dir) instead of the
#     simulation tested-sources record: every SLOT line's `tag 0x…` (f2_smoke info) must equal the tree's tag.
# Original header:
# check_final_onecfg.sh <pair> <run_dir> <addon_dir> <fresh_out_dir>
# Strict acceptance of the onecfg SIMULATION replays (staged r3 CL tops, real host program), with the
# row criteria of check_final.sh of the earlier two-FPGA kit
# (kit-variants/sim/check_final.sh), applied to one onecfg pair. That script's required rows,
# edge counts (49/49836/19636) and stand-in describe/pair_check files belong to the earlier kit,
# so it cannot read this pair directly; the criteria below are its criteria, unchanged:
#   1. the log exists and is finished (an `rc=` line);
#   2. identity: in place of pair_check.sh (which reads fpga-describe output that a simulation has not
#      got), each side's tested-sources record must name the expected BUILD_TAG file content
#      (TAG_A, TAG_B), and check_traces_o.sh of the add-on must print `RESULT <replay> PASS` and exit 0
#      (trace byte-identical to the reference and with its sha256, bench line, HOST edges, probe=0, rc=0,
#      no HOST FAIL/%Fatal, settle rounds <= 16);
#   3. timing contract: both sides have the r3 wrapper (rank_contract_mon.sv must be in each side's
#      tested-sources record), so exactly one `CONTRACT side=<S>` line per side with violations=0,
#      verdict PASS, edges equal to the replay's target edges, samples > 0 and in_changes > 0; and no
#      `CONTRACT FAIL` line anywhere.
# Rows: 49, clean, damaged. Exit 0 only if all three pass. Nothing is changed except <fresh_out_dir>.
set -uo pipefail
[[ $# == 5 ]] || { echo "usage: $0 <z2|z2s|z2sc> <pair> <run_dir> <addon_dir> <fresh_out_dir>" >&2; exit 2; }
TREE=$1; P=$2; D=$(cd "$3" && pwd) || exit 2; AD=$(cd "$4" && pwd) || exit 2; O=$5
source "$AD/refs-k3sc.env" || exit 2; UP=$(tr a-z A-Z <<<"$TREE"); tv=TAG_$UP
TAG_A=${TAG_A:-${!tv}}; TAG_B=${TAG_B:-${!tv}}; LBL_A=${LBL_A:-f2}; LBL_B=${LBL_B:-f2}
EDGES=${EDGES:-"$EDGES_49 $EDGES_CLEAN $EDGES_DAMAGED"}; : "${SEEDS:?set SEEDS=owner|labelled}"
S=$(cd "$(dirname "$0")" && pwd)
: "${TAG_A:?set TAG_A (BUILD_TAG of side A)}"; : "${TAG_B:?set TAG_B (BUILD_TAG of side B)}"
: "${LBL_A:?set LBL_A (sim/obj-<label> of side A)}"; : "${LBL_B:?set LBL_B}"
if [[ -e $O ]]; then [[ -d $O && -z $(ls -A "$O") ]] || { echo "REFUSED: $O exists and is not empty" >&2; exit 2; }; fi
mkdir -p "$O" && O=$(cd "$O" && pwd) || exit 2
# EDGES="49 clean damaged" target edges (default: the k1/gcmkv die 60 49300 19377; k2f2: 8218 53398 23449).
read -r E49 ECL EDM <<<"$EDGES"
edges_of(){ case $1 in 49) echo $E49 ;; clean) echo $ECL ;; damaged) echo $EDM ;; esac; }
ident(){  # side label tag -> 0 if the tested-sources record has the monitor and a BUILD_TAG with that content
  if [[ ${IDENT:-sim} == f2 ]]; then  # F2: every INFO build tag in identity-*.txt must be the tree tag
    local tags; tags=$(grep -h "^SLOT" "$D"/identity-*.txt 2>/dev/null | grep -oE "tag 0x[0-9a-f]+" | awk '{print $2}' | sort -u)  # f2_smoke: SLOT .. (side 'A', tag 0x000027)
    [[ -n $tags && $(( $(wc -l <<<"$tags") )) == 1 && $((tags)) == $(($3)) ]] && { echo "$1:$3(f2 info)"; return 0; }
    echo "$1:f2 info tags [${tags//$'\n'/ }] are not $3"; return 1
  fi
  local f=$S/logs/tested-sources-$2.sha256 bt
  [[ -f $f ]] || { echo "$1:no tested-sources record $f"; return 1; }
  grep -q 'rank_contract_mon\.sv' "$f" || { echo "$1:no monitor in tested sources (not r3)"; return 1; }
  bt=$(awk '/guest\/BUILD_TAG$/ {print $2}' "$f")
  [[ -f $bt && $(cat "$bt") == "$3" ]] || { echo "$1:BUILD_TAG $bt is not $3"; return 1; }
  [[ $(shasum -a 256 "$bt" | cut -c1-64) == $(awk '/guest\/BUILD_TAG$/ {print $1}' "$f") ]] || { echo "$1:BUILD_TAG changed since build"; return 1; }
  echo "$1:$3(r3,monitor)"
}
contract_check(){  # log edges side -> prints "side:verdict"; returns 1 on failure (r3 side)
  local log=$1 e=$2 s=$3 lines n ed sa ic vi vd
  lines=$(grep -E "^CONTRACT side=$s " "$log"); n=$(grep -cE "^CONTRACT side=$s " "$log")
  ((n == 1)) || { echo "$s:missing($n lines)"; return 1; }
  ed=$(grep -o ' edges=[0-9]*' <<<"$lines" | cut -d= -f2); sa=$(grep -o ' samples=[0-9]*' <<<"$lines" | cut -d= -f2)
  ic=$(grep -o ' in_changes=[0-9]*' <<<"$lines" | cut -d= -f2); vi=$(grep -o ' violations=[0-9]*' <<<"$lines" | cut -d= -f2)
  vd=$(awk '{print $NF}' <<<"$lines")
  if [[ $vi == 0 && $vd == PASS && $ed == "$e" && ${sa:-0} -gt 0 && ${ic:-0} -gt 0 ]]; then
    echo "$s:PASS(edges=$ed,samples=$sa,in_changes=$ic,violations=0)"; return 0
  fi
  echo "$s:FAIL(edges=$ed/$e,samples=$sa,in_changes=$ic,violations=$vi,$vd)"; return 1
}
declare -i npass=0 nfail=0
{
date -u +CHECKED=%FT%TZ
echo "TREE $TREE SEEDS $SEEDS PAIR $P RUN=$D ADDON=$AD CHECKER $(shasum -a 256 "$AD/check_traces_k3sc.sh" | cut -c1-64) check_traces_k3sc.sh EDGES=$EDGES TAG=$TAG_A/$TAG_B"
ia=$(ident A "$LBL_A" "$TAG_A"); ra=$?; ib=$(ident B "$LBL_B" "$TAG_B"); rb=$?
echo "IDENTITY $ia $ib"
for w in 49 clean damaged; do
  log=$D/$w.log; e=$(edges_of $w)
  [[ -f $log ]] || { echo "ROW $P $w FAIL missing $log"; nfail+=1; continue; }
  grep -q '^rc=' "$log" || { echo "ROW $P $w FAIL unfinished (no rc= line)"; nfail+=1; continue; }
  ((ra == 0 && rb == 0)) || { echo "ROW $P $w FAIL identity: $ia $ib"; nfail+=1; continue; }
  r=$(bash "$AD/check_traces_k3sc.sh" "$TREE" "$w" "$D" 2>&1); trc=$?; res=$(grep '^RESULT' <<<"$r")
  ok=1; why=""
  [[ $trc == 0 && $res == "RESULT $w PASS" ]] || { ok=0; why+=" trace-check rc=$trc '${res:-no RESULT line}';"; }
  cs=""
  for s in A B; do c=$(contract_check "$log" "$e" "$s") || { ok=0; why+=" contract $c;"; }; cs+="$c "; done
  grep -q 'CONTRACT FAIL' "$log" && { ok=0; why+=" CONTRACT FAIL line;"; }
  sha=$(grep -o '^sha256 [0-9a-f]*' <<<"$r" | cut -d' ' -f2)
  if ((ok)); then echo "ROW $P $w PASS trace=[$sha] contract=[${cs% }]"; npass+=1
  else echo "ROW $P $w FAIL$why contract=[${cs% }]"; nfail+=1; fi
done
if ((nfail == 0)); then echo "STRICT_FINAL PASS rows=$npass/3"; else echo "STRICT_FINAL FAIL rows_pass=$npass failed=$nfail of 3"; fi
} | tee "$O/STRICT.txt"
grep -q '^STRICT_FINAL PASS' "$O/STRICT.txt"
