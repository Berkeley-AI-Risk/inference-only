(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ff-scale-clear-and-clip-windows-preserve-the-opposite-bank-and-both-input-vectors
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-mp-state-at n pins prior)) (opposite (not (ts-fc-gate-bank-p pc))))
 (implies (and (member-equal pc '(67 70 71 74)) (ts-fc-window-p n pc row pins prior)
               (unsigned-byte-p 9 probe) (unsigned-byte-p 6 column))
    (and (equal (ts-gw-word opposite probe after) (ts-gw-word opposite probe prior))
         (equal (ts-x-word column after) (ts-x-word column prior))
         (equal (ts-head-activation-column-word column after) (ts-head-activation-column-word column prior))))))
  (equal (getpropc 'ts-ff-scale-the-divide-clocks-preserve-every-gate-up-residual-and-normalized-cell
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-row-replay pins prior)))
 (implies (and (member-equal pc '(69 73)) (ts-pr-division-rows-hold-p pc pins prior)
               (booleanp gatep) (unsigned-byte-p 9 probe) (unsigned-byte-p 6 column))
   (and (equal (ts-gw-word gatep probe after) (ts-gw-word gatep probe prior))
        (equal (ts-x-word column after) (ts-x-word column prior))
        (equal (ts-head-activation-column-word column after) (ts-head-activation-column-word column prior))))))
  (equal (getpropc 'ts-ff-scale-the-scaling-row-writes-the-rounded-saturated-dot-and-preserves-the-other-cells
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((after (ts-pr-run-record rec prior)) (gate (equal pc 69)) (raw (ts-gw-word gate row prior)))
 (implies (and (ts-ff-scale-record-p pc row rec prior) (unsigned-byte-p 9 probe) (unsigned-byte-p 6 column))
   (and (implies (unsigned-byte-p 40 raw)
         (equal (ts-gw-word gate probe after)
            (if (equal probe row) (loghead 40 (ts-pr-reference-result raw)) (ts-gw-word gate probe prior))))
        (equal (ts-gw-word (not gate) probe after) (ts-gw-word (not gate) probe prior))
        (equal (ts-x-word column after) (ts-x-word column prior))
        (equal (ts-head-activation-column-word column after) (ts-head-activation-column-word column prior))))))
  (equal (getpropc 'ts-ff-scale-clearing-the-bank-preserves-the-opposite-bank-and-both-original-input-vectors
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-sscan-finish n chunks prior)) (opposite (not (ts-fc-gate-bank-p pc))))
 (implies (and (member-equal pc '(67 71)) (ts-fc-clear-rows-p n pc row chunks prior)
               (unsigned-byte-p 9 probe) (unsigned-byte-p 6 column))
    (and (equal (ts-gw-word opposite probe after) (ts-gw-word opposite probe prior))
         (equal (ts-x-word column after) (ts-x-word column prior))
         (equal (ts-head-activation-column-word column after) (ts-head-activation-column-word column prior))))))
  (equal (getpropc 'ts-ff-scale-the-complete-multiply-sweep-preserves-both-physical-input-vectors
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-fm-after n rows prior)))
 (implies (and (member-equal pc '(68 72)) (ts-fm-rows-p n row pc ell rows prior) (unsigned-byte-p 6 column))
   (and (equal (ts-x-word column after) (ts-x-word column prior))
        (equal (ts-head-activation-column-word column after) (ts-head-activation-column-word column prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-gate-up-scaling-writes-events-match)
