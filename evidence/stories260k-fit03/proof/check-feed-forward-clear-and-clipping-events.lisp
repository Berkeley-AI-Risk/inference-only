(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fc-each-feed-forward-clear-or-clip-transfers-its-operand
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-fc-ready-p pc age env) (or (ts-fc-clip-p pc) (not (member-equal age '(0 1))))
      (unsigned-byte-p 64 word) (equal (ts-fc-current pc age env) (ts-fc-expected pc age word)))
   (equal (svex-eval (ts-fc-output pc age t) env) (svex-eval (ts-fc-output pc age nil) env))))
  (equal (getpropc 'ts-fc-the-fitted-storage-pipeline-carries-each-scalar-to-its-write
                   'acl2::untranslated-theorem nil (w state))
         '(let ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-norm-age-p age) (ts-fc-ready-p pc age before) (unsigned-byte-p 64 word)
            (equal (ts-fc-current pc age before) (ts-fc-expected pc age word)))
    (if (equal age 7) (equal (svex-eval (ts-head-score-word-form "head_score" 40) before) (ts-fc-reference pc word))
        (equal (ts-fc-current pc (1+ age) after) (ts-fc-expected pc (1+ age) word))))))
  (equal (getpropc 'ts-fc-the-gate-and-up-stores-write-the-correct-clear-or-clipped-scalar-and-preserve-other-rows
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((at (ts-mp-env-at 0 pins prior))
        (word (if (ts-fc-clip-p pc) (svex-eval (ts-fc-scalar pc nil nil) at) 0)))
  (implies (and (ts-fc-window-p 8 pc row pins prior) (unsigned-byte-p 9 probe) (unsigned-byte-p 64 word))
     (equal (ts-gw-word (ts-fc-gate-bank-p pc) probe (ts-mp-state-at 8 pins prior))
            (if (equal row probe) (ts-fc-reference pc word) (ts-gw-word (ts-fc-gate-bank-p pc) probe prior))))))
  (equal (getpropc 'ts-fc-a-clear-prefix-zeroes-exactly-its-visited-projection-rows
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (natp row) (unsigned-byte-p 9 probe) (member-equal pc '(67 71))
           (ts-fc-clear-rows-p n pc row chunks prior))
   (equal (ts-gw-word (ts-fc-gate-bank-p pc) probe (ts-sscan-finish n chunks prior))
          (if (and (<= row probe) (< probe (+ row n))) 0 (ts-gw-word (ts-fc-gate-bank-p pc) probe prior)))))
  (equal (getpropc 'ts-fc-the-two-clear-passes-initialize-all-172-feed-forward-accumulators
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(67 71)) (ts-fc-clear-rows-p 172 pc 0 chunks prior) (unsigned-byte-p 9 probe) (< probe 172))
  (equal (ts-gw-word (ts-fc-gate-bank-p pc) probe (ts-sscan-finish 172 chunks prior)) 0)))))

(in-package "ACL2")
(value-triple :sampled-fitted-feed-forward-clear-and-clipping-events-match)
