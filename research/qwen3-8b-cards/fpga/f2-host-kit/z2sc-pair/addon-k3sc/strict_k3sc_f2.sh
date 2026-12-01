#!/bin/bash
# strict_k3sc_f2.sh <z2|z2s|z2sc> <pair> <run_dir> <addon_dir> <fresh_out_dir>
# F2 variant of strict_k3sc.sh (that file is unchanged and is still the simulation checker).
# Why: strict_k3sc.sh requires one `CONTRACT side=A` and one `CONTRACT side=B` line per host log. Those come only
# from rank_contract_mon.sv in simulation; rank_host and f2_backend on the F2 never print them, so under IDENT=f2
# every row of strict_k3sc.sh fails.
# - IDENT not f2 (default sim): the code below the F2 block is strict_k3sc.sh's, byte for byte, so the verdict
#   and STRICT.txt are strict_k3sc.sh's.
# - IDENT=f2: the per-replay CONTRACT rows are SUBSTITUTED by hardware criteria, and every output line says so:
#     * f2_smoke `time`: <run_dir>/smoke-time.txt has `SMOKE PASS mode=time`, no FAIL, and a TIME line with n>0
#       for each of read_ID, read_OUT0, write_CTRL0, write_then_read on side A and on side B;
#     * f2_smoke `info` identity: every identity-*.txt and smoke-*.txt that has SLOT lines has exactly two,
#       SLOT 0 (side 'A', tag TAG_A) and SLOT 1 (side 'B', tag TAG_B) (z2sc: 0x2a on both slots); and each
#       replay row needs its own identity-<row>.txt (the info read after the reload before that replay);
#     * the host log says `HOST backend=F2` (a simulation log cannot pass as an F2 row);
#     * no `CONTRACT FAIL` line (as before).
#   Everything else is unchanged and comes from check_traces_k3sc.sh: trace cmp against addon-k3/refs-$SEEDS and
#   its sha256, bench line, `HOST edges=E cycle_A=E cycle_B=E`, probe=0, cut hash, rc=0, no HOST FAIL/%Fatal,
#   max_settle_rounds <= 16.
#   Run layout: <run_dir>/<row>.log, or as run_pair_o.sh writes it, <run_dir>/out-<row>/<row>.log (trace beside
#   the log); identity-*.txt and smoke-*.txt in <run_dir>.
# Use on the F2: SEEDS=labelled IDENT=f2 strict_k3sc_f2.sh z2sc <pair> <run_dir> <addon_dir> <fresh_out_dir>
# Exit 0 only if all three rows pass. Nothing is changed except <fresh_out_dir>.
if [[ ${IDENT:-sim} == f2 ]]; then
set -uo pipefail
[[ $# == 5 ]] || { echo "usage: $0 <z2|z2s|z2sc> <pair> <run_dir> <addon_dir> <fresh_out_dir>" >&2; exit 2; }
TREE=$1; P=$2; D=$(cd "$3" && pwd) || exit 2; AD=$(cd "$4" && pwd) || exit 2; O=$5
source "$AD/refs-k3sc.env" || exit 2; UP=$(tr a-z A-Z <<<"$TREE"); tv=TAG_$UP
TAG_A=${TAG_A:-${!tv}}; TAG_B=${TAG_B:-${!tv}}
EDGES=${EDGES:-"$EDGES_49 $EDGES_CLEAN $EDGES_DAMAGED"}; : "${SEEDS:?set SEEDS=owner|labelled}"
: "${TAG_A:?set TAG_A (BUILD_TAG of side A)}"; : "${TAG_B:?set TAG_B (BUILD_TAG of side B)}"
if [[ -e $O ]]; then [[ -d $O && -z $(ls -A "$O") ]] || { echo "REFUSED: $O exists and is not empty" >&2; exit 2; }; fi
mkdir -p "$O" && O=$(cd "$O" && pwd) || exit 2
SELF=$(shasum -a 256 "$0" | cut -c1-64)
slots_ok(){  # file -> "name:verdict"; exactly SLOT 0 side A tag TAG_A and SLOT 1 side B tag TAG_B
  local f=$1 n a b c; n=$(basename "$1")
  [[ -f $f ]] || { echo "$n:missing"; return 1; }
  c=$(grep -c '^SLOT' "$f")
  a=$(grep -E "^SLOT 0 .*\(side 'A', tag 0x[0-9a-fA-F]+\)" "$f" | grep -oE "tag 0x[0-9a-fA-F]+" | awk '{print $2}')
  b=$(grep -E "^SLOT 1 .*\(side 'B', tag 0x[0-9a-fA-F]+\)" "$f" | grep -oE "tag 0x[0-9a-fA-F]+" | awk '{print $2}')
  if [[ $c == 2 && $a =~ ^0x[0-9a-fA-F]+$ && $b =~ ^0x[0-9a-fA-F]+$ ]] && (( a == TAG_A && b == TAG_B )); then
    echo "$n:A=$a,B=$b"; return 0; fi
  echo "$n:SLOT lines=$c SLOT0(A)=[${a//$'\n'/ }] SLOT1(B)=[${b//$'\n'/ }] want $TAG_A/$TAG_B"; return 1
}
smoke_time(){  # -> verdict; f2_smoke time output in <run_dir>/smoke-time.txt
  local f=$D/smoke-time.txt s k miss="" sl
  [[ -f $f ]] || { echo "smoke-time:missing $f"; return 1; }
  grep -qx 'SMOKE PASS mode=time' "$f" || { echo "smoke-time:no 'SMOKE PASS mode=time'"; return 1; }
  grep -q 'FAIL' "$f" && { echo "smoke-time:FAIL line"; return 1; }
  for s in A B; do for k in read_ID read_OUT0 write_CTRL0 write_then_read; do
    grep -qE "^TIME side=$s kind=$k n=[1-9][0-9]* " "$f" || miss+=" $s/$k"; done; done
  [[ -z $miss ]] || { echo "smoke-time:TIME lines missing:$miss"; return 1; }
  echo "smoke-time:PASS(TIME A,B x read_ID,read_OUT0,write_CTRL0,write_then_read)"
}
declare -i npass=0 nfail=0
{
date -u +CHECKED=%FT%TZ
echo "MODE f2 (strict_k3sc_f2.sh $SELF): NOT the simulation checker. CONTRACT rows SUBSTITUTED by hardware criteria (f2_smoke time; f2_smoke info SLOT 0/1 tags; HOST backend=F2). All other criteria as strict_k3sc.sh."
echo "TREE $TREE SEEDS $SEEDS PAIR $P RUN=$D ADDON=$AD CHECKER $(shasum -a 256 "$AD/check_traces_k3sc.sh" | cut -c1-64) check_traces_k3sc.sh EDGES=$EDGES TAG=$TAG_A/$TAG_B"
ids=""; ri=0; nid=0
for f in "$D"/identity-*.txt "$D"/smoke-*.txt; do
  [[ -f $f ]] || continue; grep -q '^SLOT' "$f" || [[ $f == */identity-* ]] || continue
  nid=$((nid + 1)); v=$(slots_ok "$f") || ri=1; ids+="$v "
done
((nid > 0)) || { ri=1; ids="no identity-*.txt or smoke-*.txt with SLOT lines in $D "; }
st=$(smoke_time); rs=$?
echo "IDENTITY(f2, substituted) ${ids% }"
echo "SMOKE(f2, substituted) $st"
for w in 49 clean damaged; do
  log=$D/$w.log; [[ -f $log ]] || log=$D/out-$w/$w.log; rd=$(dirname "$log")
  [[ -f $log ]] || { echo "ROW $P $w FAIL missing $D/$w.log and $D/out-$w/$w.log"; nfail+=1; continue; }
  grep -q '^rc=' "$log" || { echo "ROW $P $w FAIL unfinished (no rc= line)"; nfail+=1; continue; }
  ((ri == 0)) || { echo "ROW $P $w FAIL identity: ${ids% }"; nfail+=1; continue; }
  r=$(bash "$AD/check_traces_k3sc.sh" "$TREE" "$w" "$rd" 2>&1); trc=$?; res=$(grep '^RESULT' <<<"$r")
  ok=1; why=""
  [[ $trc == 0 && $res == "RESULT $w PASS" ]] || { ok=0; why+=" trace-check rc=$trc '${res:-no RESULT line}';"; }
  iw=$(slots_ok "$D/identity-$w.txt") || { ok=0; why+=" row identity $iw;"; }
  ((rs == 0)) || { ok=0; why+=" $st;"; }
  grep -q '^HOST backend=F2 ' "$log" || { ok=0; why+=" log is not HOST backend=F2;"; }
  grep -q 'CONTRACT FAIL' "$log" && { ok=0; why+=" CONTRACT FAIL line;"; }
  bk=$(grep -o '^HOST backend=[A-Za-z0-9_]*' "$log" | head -1 | cut -d= -f2); cs="SUBSTITUTED(f2): $st; $iw; backend=${bk:-none}"
  sha=$(grep -o '^sha256 [0-9a-f]*' <<<"$r" | cut -d' ' -f2)
  if ((ok)); then echo "ROW $P $w PASS trace=[$sha] contract=[$cs]"; npass+=1
  else echo "ROW $P $w FAIL$why contract=[$cs]"; nfail+=1; fi
done
if ((nfail == 0)); then echo "STRICT_FINAL PASS rows=$npass/3 (F2 variant: CONTRACT rows substituted by hardware criteria)"
else echo "STRICT_FINAL FAIL rows_pass=$npass failed=$nfail of 3 (F2 variant: CONTRACT rows substituted by hardware criteria)"; fi
} | tee "$O/STRICT.txt"
grep -q '^STRICT_FINAL PASS' "$O/STRICT.txt"
exit
fi
# ---- IDENT not f2: strict_k3sc.sh unchanged from here (its header is in that file) ----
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
