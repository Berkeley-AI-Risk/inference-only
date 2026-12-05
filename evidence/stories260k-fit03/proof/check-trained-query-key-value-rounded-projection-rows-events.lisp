(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-qv-the-three-scaling-divisions-preserve-all-three-projection-memories
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc *ts-qv-dividers*) (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe)
      (natp age) (<= (+ age (len pins)) 128) (ts-matrix-div-pin-history-p pc age row pins prior))
    (equal (ts-fr-word bank probe (ts-row-replay pins prior)) (ts-fr-word bank probe prior))))
  (equal (getpropc 'ts-qv-all-three-attention-projections-store-the-rounded-saturated-original-row-after-136-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((bank-in (ts-matrix-div-bank pc)) (raw (ts-fr-word bank-in row prior))
        (after (ts-pr-finish-row read hold issue digits terminal held store clips prior)))
 (implies (and (ts-qv-row-entry-p pc row ell pos limit read hold issue digits terminal held store clips prior)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (unsigned-byte-p 40 raw))
   (equal (ts-fr-word bank probe after)
     (if (and (equal bank bank-in) (equal row probe))
         (loghead 40 (ts-pd-model-clip (ts-qv-rounded pc raw))) (ts-fr-word bank probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-query-key-value-rounded-projection-rows-events-match)
