#!/bin/bash
# s16c copy of z2sc/run_pair_o.sh: the tree name z2sc -> s16c in the
# check calls, output folder and notes, and the final strict check is strict_k3sc_f2.sh (CONTRACT rows substituted
# by F2 criteria) instead of strict_k3sc.sh. Usage, slots, reloads and replays are unchanged. Original header:
# run_pair_o.sh <agfi_A> <agfi_B> <fixture_dir> [steps]   (on the f2.12xlarge, from ~/f2run; bash)
# The RC2 8x8 release pair, z2sc cut (the z2sc side A image on slot 0, the z2sc side B image
# on slot 1). the earlier two-FPGA kit's run_pair_o.sh (k2f2) with these changes only:
#   - identity: f2_smoke info must show INFO build tag 0x2a on both slots and the z2sc widths;
#   - every replay runs in the one output directory, so 49.log/clean.log/damaged.log, the three host-*pins.hex
#     traces and identity-*.txt sit together, as addon-k3sc/strict_k3sc.sh reads them;
#   - each replay is checked by addon-k3sc/check_traces_k3sc.sh z2sc (SEEDS=labelled,
#     references addon-k3/refs-labelled), and strict_k3sc.sh z2sc runs at the end (IDENT=f2) into strict/.
#     strict_k3sc.sh's CONTRACT rows need the simulation-only rank_contract_mon lines, which a hardware run
#     does not print; its verdict is recorded as is.
# fixture_dir: demo fixtures only (demo-key.bin, weights.bin, roots-tags.bin); the plaintext model.bin is
# $PLAIN, default ~/fixtures-demo/model.bin. Keys are passed by path only.
# Output: ~/f2run/out-z2sc-<UTC>/ (new directory every call), summary in SUMMARY.txt.
# Needs: z2sc/build_o.sh run first (z2sc/obj-f2-host*, z2sc/f2_smoke).
set -uo pipefail
V=$(cd "$(dirname "$0")" && pwd); TOP=$(dirname "$V")
AGFI_A=${1:?agfi of the z2sc side A image}; AGFI_B=${2:?agfi of the z2sc side B image}; FIX=${3:?fixture directory}
STEPS=${4:-smoke 49 clean damaged}; PLAIN=${PLAIN:-$HOME/fixtures-demo/model.bin}
[[ $AGFI_A =~ ^agfi-[0-9a-f]+$ && $AGFI_B =~ ^agfi-[0-9a-f]+$ && $AGFI_A != "$AGFI_B" ]] || { echo "two different agfi-... ids needed"; exit 2; }
KEY=$FIX/demo-key.bin; [[ -f $KEY && ! -L $KEY ]] || { echo "demo-key.bin missing in $FIX (demo fixtures only)"; exit 2; }
for f in "$FIX/weights.bin" "$FIX/roots-tags.bin" "$PLAIN"; do [[ -f $f ]] || { echo "missing fixture $f"; exit 2; }; done
OUT=$TOP/out-s16c-$(date -u +%Y%m%dT%H%M%SZ); mkdir "$OUT" || exit 2
S="$OUT/SUMMARY.txt"; note(){ echo "$*" | tee -a "$S"; }
note "PAIR s16c $AGFI_A (slot 0, A) + $AGFI_B (slot 1, B), fixtures $FIX (demo key file $(basename "$KEY")), steps: $STEPS, start $(date -u +%FT%TZ)"
reload(){
  local t0=$(date +%s.%N | tr -dc '0-9.')
  sudo fpga-clear-local-image -S 0 -H && sudo fpga-clear-local-image -S 1 -H &&
  sudo fpga-load-local-image -S 0 -I "$AGFI_A" -H && sudo fpga-load-local-image -S 1 -I "$AGFI_B" -H &&
  sudo fpga-describe-local-image -S 0 -R -H && sudo fpga-describe-local-image -S 1 -R -H &&
  sudo fpga-get-virtual-led -S 0 && sudo fpga-get-virtual-led -S 1 || return 1
  for s in 0 1; do a=$([[ $s == 0 ]] && echo "$AGFI_A" || echo "$AGFI_B")
    sudo fpga-describe-local-image -S $s -H | awk -v s=$s '$1=="AFI" && $2==s' | grep -w loaded | grep -q "$a" || { echo "slot $s does not hold $a loaded"; return 1; }
  done
  echo "RELOAD_SECONDS $(awk -v a="$t0" -v b="$(date +%s.%N | tr -dc '0-9.')" 'BEGIN {printf "%.1f", b - a}')"
}
fresh(){
  local tag=$1
  reload > "$OUT/reload-$tag.txt" 2>&1 || { note "STOP: reload before $tag failed (see reload-$tag.txt)"; exit 1; }
  note "$(grep RELOAD_SECONDS "$OUT/reload-$tag.txt") before $tag"
  sudo "$V/f2_smoke" info > "$OUT/identity-$tag.txt" 2>&1 || { note "STOP: f2_smoke info before $tag failed (not the s16c pair?)"; exit 1; }
}
pass=0; fail=0
for step in $STEPS; do
  case $step in
  smoke)
    fresh smoke
    for m in info step "time 20000"; do
      sudo "$V/f2_smoke" $m > "$OUT/smoke-${m%% *}.txt" 2>&1; rc=$?
      note "smoke ${m%% *}: rc=$rc $(grep -E '^SMOKE' "$OUT/smoke-${m%% *}.txt")"
      [[ $rc == 0 ]] && pass=$((pass+1)) || { fail=$((fail+1)); note "STOP: smoke ${m%% *} failed"; exit 1; }
    done
    { grep -h '^SLOT' "$OUT/smoke-info.txt"; grep -h '^STEP' "$OUT/smoke-step.txt"; grep -h '^TIME' "$OUT/smoke-time.txt"; } >> "$S" ;;
  49|clean|damaged)
    fresh "$step"
    fx=(env RANK_PLAINTEXT="$PLAIN" RANK_CIPHERTEXT="$FIX/weights.bin" RANK_TAGGED_ROOTS="$FIX/roots-tags.bin" RANK_LAB_KEY="$KEY")
    case $step in
      49)      cmd=("$V/obj-f2-host/rank_host") ;;
      clean)   cmd=("${fx[@]}" "$V/obj-f2-host_trained/rank_host") ;;
      damaged) cmd=("${fx[@]}" "$V/obj-f2-host_trained/rank_host" +damaged) ;;
    esac
    ( cd "$OUT" && ( date -u +START=%FT%TZ; time sudo "${cmd[@]}"; r=$?; date -u +END=%FT%TZ; exit $r ) > "$step.log" 2>&1; echo "rc=$?" >> "$step.log" )
    SEEDS=labelled bash "$V/addon-k3sc/check_traces_k3sc.sh" s16c "$step" "$OUT" > "$OUT/check-$step.txt" 2>&1; rc=$?
    note "replay $step: $(tail -1 "$OUT/check-$step.txt") $(grep -h '^real' "$OUT/$step.log") $(grep -o 'max_settle_rounds=[0-9]*' "$OUT/$step.log")"
    [[ $rc == 0 ]] && pass=$((pass+1)) || fail=$((fail+1)) ;;
  *) note "unknown step $step"; exit 2 ;;
  esac
done
SEEDS=labelled IDENT=f2 bash "$V/addon-k3sc/strict_k3sc_f2.sh" s16c s16c-f2 "$OUT" "$V/addon-k3sc" "$OUT/strict" > "$OUT/strict.out" 2>&1
note "strict_k3sc_f2.sh (041087d6, unmodified, IDENT=f2): rc=$? $(grep -h '^STRICT_FINAL' "$OUT/strict/STRICT.txt" 2>/dev/null)"
note "DONE $(date -u +%FT%TZ): $pass passed, $fail failed -> $OUT"
[[ $fail == 0 ]]
