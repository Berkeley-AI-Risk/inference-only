(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-qs-eight-scalar-pipeline-stages
                   'acl2::untranslated-theorem nil (w state))
         '(let ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-norm-age-p age) (ts-qs-ready-p pc age before) (unsigned-byte-p 64 word)
            (equal (ts-fc-current (ts-qs-kind pc) age before) (ts-fc-expected (ts-qs-kind pc) age word)))
    (if (equal age 7) (equal (svex-eval (ts-head-score-word-form "head_score" 40) before) (ts-fc-reference (ts-qs-kind pc) word))
        (equal (ts-fc-current (ts-qs-kind pc) (1+ age) after) (ts-fc-expected (ts-qs-kind pc) (1+ age) word))))))
  (equal (getpropc 'ts-qs-query-key-and-value-initializers-and-clippers-store-the-program-result
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qs-sites-p pc) (ts-qm-entry-p pc row col ell pos limit pins prior)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (unsigned-byte-p 64 (ts-qs-operand pc pins prior)))
  (equal (ts-fr-word bank probe (ts-mp-state-at 8 pins prior))
     (if (and (equal bank (ts-qm-bank pc)) (equal row probe)) (ts-qs-result pc pins prior) (ts-fr-word bank probe prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-query-key-value-clear-and-saturation-events-match)
