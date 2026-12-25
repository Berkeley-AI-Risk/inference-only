#!/bin/sh
# Build and run the page-check tests (sim/tb_page_check.cpp). About 25 minutes with JOBS=2.
#   sh run_page_check.sh BUILD_DIR OUT_DIR
# Every line of OUT_DIR/SUMMARY.txt: test | expected | got | PASS or FAIL. A CONTROL line is a mutant or a build
# without the check: its run must FAIL its own check, named by the text after `fail` (or, for --expect wrong, show wrong
# words with no fault). A missing program, a crash or a script error is a FAIL. The script ends with an error if a line is a FAIL.
HERE=$(cd "$(dirname "$0")" && pwd); B=$1; OUT=$2; PY=${PY:-python3}
TAG=ba16880c7270f2e98e093701931864d0eeda588ce2be0d7f698d4a2d77d82f3f
. "$HERE/control_result.sh"
mkdir -p "$B" "$OUT"; : > "$OUT/SUMMARY.txt"
bld() { [ -x "$B/$1/Vpage_check_top" ] || sh "$HERE/build_page_check.sh" "$B/$1" $2 $3 $4 $5 > "$OUT/build-$1.log" 2>&1 || { echo "BUILD FAILED $1"; cat "$OUT/build-$1.log"; exit 1; }; }
rec() {  # rec NAME EXPECT(pass|"fail TEXT") LOG CMD...
  r_n=$1; r_e=${2%% *}; r_t=${2#* }; r_l=$3; shift 3
  "$@" > "$OUT/$r_l" 2>&1; r_rc=$?
  if [ "$r_e" = pass ]; then [ $r_rc -eq 0 ] && r_v=PASS || r_v=FAIL; else control_right "$OUT/$r_l" $r_rc "$r_t" && r_v=PASS || r_v=FAIL; fi
  r_g=$(grep -E "^fault |^throughput" "$OUT/$r_l" | sed -E 's/ from the first response to the last consume//; s/; tampered page first.*//; s/lane_fault ([0-9a-f]+) open_fault ([0-9a-f]+) check_fault/lane \1 open \2 check/' | tr '\n' ' ')
  echo "$r_n | expected: bench exit $r_e | got: exit $r_rc; $(tail -1 "$OUT/$r_l"); $r_g | $r_v" >> "$OUT/SUMMARY.txt"
}
$PY -B "$HERE/page_roots.py" selftest > "$OUT/page_roots-selftest.log" 2>&1 && echo "page_roots.py selftest (compression against hashlib, tree sensitivity) | expected: PASS | got: $(head -1 "$OUT/page_roots-selftest.log") | PASS" >> "$OUT/SUMMARY.txt" || echo "page_roots.py selftest | expected: PASS | got: failed | FAIL" >> "$OUT/SUMMARY.txt"
bld n4 4 1 1; bld n4c 4 0 1; bld n1 1 1 1; bld n2 2 1 1; bld n8 8 1 1; bld n8c 8 0 1; bld n8s2 8 1 2; bld n8s4 8 1 4; bld n8s8 8 1 8
for m in nocmp norelgate nolock nocount noverdict; do bld m-$m 4 1 1 $m; done
# tables: from the honest image, and from the image of the other weights (lane 1, page 14 replaced)
tab() {  # tab NAME BUILD LANES LAYOUT [tamper args]
  t_n=$1; t_b=$2; t_nl=$3; t_lay=$4; shift 4
  "$B/$t_b/Vpage_check_top" --layout $t_lay --pages 200 "$@" --dump-image "$B/$t_n.img" > "$OUT/image-$t_n.log" 2>&1
  $PY -B "$HERE/page_roots.py" table "$B/$t_n.img" "$B/roots-$t_n" --rank 3 --tag $TAG --rpb 4 --lanes $t_nl --pages 256 >> "$OUT/image-$t_n.log" 2>&1 || { echo "table $t_n failed"; exit 1; }
}
tab m4 n4 4 mixed; tab s4 n4 4 stream; tab s1 n1 1 stream; tab s2 n2 2 stream; tab s8 n8 8 stream
tab s4x n4 4 stream --tamper reseal --lane 1 --page 14
# a layout with a hole (page indexes 0..19 and 300,000..300,029): page_roots.py splits the table into two runs
tab h4 n4 4 hole
ROOT_SPLIT=$(grep -o "ROOT_SPLIT=[0-9]*" "$B/roots-h4/roots.params" | cut -d= -f2); ROOT_HI_BASE=$(grep -o "ROOT_HI_BASE=[0-9]*" "$B/roots-h4/roots.params" | cut -d= -f2)
export ROOT_SPLIT ROOT_HI_BASE; bld n4h 4 1 1; unset ROOT_SPLIT ROOT_HI_BASE
R4M="$B/roots-m4/roots.hex"; R4="$B/roots-s4/roots.hex"; R8="$B/roots-s8/roots.hex"; T="$B/n4/Vpage_check_top"
rec "honest, 4 lanes, mixed layout (weight regions and K/V record regions)" pass honest-mixed.log $T --layout mixed --roots $R4M --quiet
rec "honest, 4 lanes, stream of 200 pages, memory rate 1.04" pass honest-stream.log $T --layout stream --pages 200 --roots $R4 --quiet
rec "honest, 4 lanes, stream of 200 pages, memory rate 0.586" pass honest-stream-r586.log $T --layout stream --pages 200 --rate 0.586 --roots $R4 --quiet
rec "honest, 4 lanes, stream, then wipe" pass honest-wipe.log $T --layout stream --pages 40 --roots $R4 --wipe --quiet
for n in 1 2; do rec "honest, $n lane(s), stream" pass honest-n$n.log "$B/n$n/Vpage_check_top" --layout stream --pages 60 --roots "$B/roots-s$n/roots.hex" --quiet
  rec "RESEAL lane 0 page 9, $n lane(s)" pass reseal-n$n.log "$B/n$n/Vpage_check_top" --layout stream --pages 60 --roots "$B/roots-s$n/roots.hex" --tamper reseal --lane 0 --page 9 --expect fault --quiet; done
# the acceptance pair: a correctly sealed page of other weights
rec "RESEAL: lane 1 page 14 holds other weights, sealed correctly (stream)" pass reseal-stream.log $T --layout stream --pages 200 --roots $R4 --tamper reseal --lane 1 --page 14 --expect fault --quiet
rec "RESEAL: lane 3 page 0, the first page (mixed)" pass reseal-first.log $T --layout mixed --roots $R4M --tamper reseal --lane 3 --page 0 --expect fault --quiet
rec "RESEAL: lane 0 page 36, the last page (mixed)" pass reseal-last.log $T --layout mixed --roots $R4M --tamper reseal --lane 0 --page 36 --expect fault --quiet
rec "RESEAL: lane 2 page 11, the first page after a K/V record region (mixed)" pass reseal-afterrec.log $T --layout mixed --roots $R4M --tamper reseal --lane 2 --page 11 --expect fault --quiet
rec "CONTROL the same resealed page with ROOT_CHECK=0 (tag only): not caught, the other weights reach the multipliers" pass ctl-rc0-reseal.log "$B/n4c/Vpage_check_top" --layout stream --pages 200 --tamper reseal --lane 1 --page 14 --expect wrong --quiet
rec "CONTROL mutant nocmp (grant whatever the compare says), resealed page" "fail CHECK FAIL: every word the consumer was given is the honest plaintext" ctl-nocmp.log "$B/m-nocmp/Vpage_check_top" --layout stream --pages 200 --roots $R4 --tamper reseal --lane 1 --page 14 --expect fault --quiet
rec "CONTROL mutant norelgate (the lane releases on the tag alone), resealed page" "fail CHECK FAIL: no beat of the tampered page index (any lane) or of a later page reached a MAC" ctl-norelgate.log "$B/m-norelgate/Vpage_check_top" --layout stream --pages 200 --roots $R4 --tamper reseal --lane 1 --page 14 --expect fault --quiet
rec "the resealed image WITH the table derived from it (what an approved image of those weights would be): runs" pass reseal-own-table.log $T --layout stream --pages 200 --roots "$B/roots-s4x/roots.hex" --tamper reseal --lane 1 --page 14 --expect wrong --quiet
rec "the honest image against the other image's table: page 14 faults" pass honest-other-table.log $T --layout stream --pages 200 --roots "$B/roots-s4x/roots.hex" --tamper count-from --page 14 --expect fault --quiet
rec "honest, layout with a hole, table in two runs (ROOT_SPLIT 20, ROOT_HI_BASE 300000)" pass hole-honest.log "$B/n4h/Vpage_check_top" --layout hole --roots "$B/roots-h4/roots.hex" --quiet
rec "RESEAL lane 2 page 300007, layout with a hole" pass hole-reseal.log "$B/n4h/Vpage_check_top" --layout hole --roots "$B/roots-h4/roots.hex" --tamper reseal --lane 2 --page 300007 --expect fault --quiet
rec "CONTROL the hole layout's table on a build with one run of 256 indexes: page 300000 is outside it (cause bit 1)" "fail CHECK FAIL: no fault" hole-onerun.log $T --layout hole --roots "$B/roots-h4/roots.hex" --quiet
# the tag-level tampers still fault with the check on
for t in tag payload model layout page; do rec "tamper $t, lane 1 page 14, ROOT_CHECK=1" pass tamper-$t.log $T --layout stream --pages 200 --roots $R4 --tamper $t --lane 1 --page 14 --expect fault --quiet; done
# the table
rec "table one beat short of the verified count (honest pages)" pass table-short.log $T --layout stream --pages 40 --roots $R4 --table short --expect fault --quiet
rec "CONTROL mutant nocount, table one beat short" "fail CHECK FAIL: a fault was raised" ctl-nocount.log "$B/m-nocount/Vpage_check_top" --layout stream --pages 40 --roots $R4 --table short --expect fault --quiet
rec "table complete but the verifier's verdict on the last block withheld (honest pages): the check faults (cause bit 3) and grants nothing" pass table-noverdict.log $T --layout stream --pages 40 --roots $R4 --table noverdict --expect fault --quiet
rec "CONTROL mutant noverdict (the table counts beats, not verdicts), the same" "fail CHECK FAIL: no slice granted, no beat consumed, the table not trusted" ctl-noverdict.log "$B/m-noverdict/Vpage_check_top" --layout stream --pages 40 --roots $R4 --table noverdict --expect fault --quiet
rec "table with root 0 changed (honest pages): page 0 faults" pass table-flip.log $T --layout stream --pages 40 --roots $R4 --table flip --expect fault --quiet
LATE=$($PY -c "import sys;d=open(sys.argv[1],'rb').read();print(d[32*14:32*15].hex())" "$B/roots-s4x/slice-roots.bin")
rec "after admission the board offers the table again with the resealed page's root in it: ignored, the page faults" pass table-late.log $T --layout stream --pages 200 --roots $R4 --tamper reseal --lane 1 --page 14 --table late --late-root $LATE --expect fault --quiet
rec "CONTROL mutant nolock (the table is written after admission too), the same" "fail CHECK FAIL: every word the consumer was given is the honest plaintext" ctl-nolock.log "$B/m-nolock/Vpage_check_top" --layout stream --pages 200 --roots $R4 --tamper reseal --lane 1 --page 14 --table late --late-root $LATE --expect fault --quiet
# rate: lanes per SHA-256 pipeline
rec "RATE 8 lanes, ROOT_CHECK=0, stream" pass rate-n8-rc0.log "$B/n8c/Vpage_check_top" --layout stream --pages 200 --quiet
for s in "" s2 s4 s8; do rec "RATE 8 lanes, ROOT_CHECK=1, ${s:-s1} (lanes per pipeline), stream" pass rate-n8${s:-s1}.log "$B/n8$s/Vpage_check_top" --layout stream --pages 200 --roots $R8 --quiet
  rec "RESEAL lane 5 page 77, 8 lanes, ${s:-s1}" pass reseal-n8${s:-s1}.log "$B/n8$s/Vpage_check_top" --layout stream --pages 200 --roots $R8 --tamper reseal --lane 5 --page 77 --expect fault --quiet; done
rec "RATE 4 lanes, ROOT_CHECK=0, stream" pass rate-n4-rc0.log "$B/n4c/Vpage_check_top" --layout stream --pages 200 --quiet
rec "RATE 4 lanes, ROOT_CHECK=0, mixed" pass rate-n4-rc0-mixed.log "$B/n4c/Vpage_check_top" --layout mixed --quiet
cat "$OUT/SUMMARY.txt" | cut -c1-200
echo "$(grep -c '| PASS$' "$OUT/SUMMARY.txt") PASS, $(grep -c '| FAIL$' "$OUT/SUMMARY.txt") FAIL"
! grep -q '| FAIL$' "$OUT/SUMMARY.txt"
