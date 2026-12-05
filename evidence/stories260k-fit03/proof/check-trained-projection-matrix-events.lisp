(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-wv-clearing-the-two-banks-establishes-the-initial-matrix-invariant
                   'acl2::untranslated-theorem nil (w state))
         '(let ((start (ts-sscan-finish 64 clears prior)))
 (implies (ts-ps-clear-rows-p 64 (ts-wv-clear-pc pc) 0 clears prior)
   (ts-wv-agrees-p 0 pc ell ram tape start))))
  (equal (getpropc 'ts-wv-each-trained-dot-advances-the-invariant-for-all-rows
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-wv-row-after pc ell row ram tape chunks prior)))
 (implies (and (ts-pr-program-input-p pc ell ram tape) (unsigned-byte-p 6 row)
               (ts-wv-agrees-p row pc ell ram tape prior) (ts-wv-row-p pc ell row ram tape chunks prior))
   (ts-wv-agrees-p (1+ row) pc ell ram tape after))))
  (equal (getpropc 'ts-wv-the-completed-matrix-prefix-contains-the-trained-dot-in-each-visited-row
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (natp row) (ts-pr-program-input-p pc ell ram tape)
             (ts-wv-rows-p n row pc ell ram tape rows prior) (ts-wv-agrees-p row pc ell ram tape prior))
   (ts-wv-agrees-p (+ row n) pc ell ram tape (ts-wv-after n row pc ell ram tape rows prior))))
  (equal (getpropc 'ts-wv-all-sixty-four-trained-dots-establish-the-scaling-sweep-input
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-pr-program-input-p pc ell ram tape) (ts-wv-agrees-p 64 pc ell ram tape prior))
   (ts-pr-agrees-p 0 pc ell pos ram tape prior)))
  (equal (getpropc 'ts-wv-both-fitted-projections-produce-the-trained-vector-from-their-issued-weight-and-activation-pairs
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((cleared (ts-sscan-finish 64 clears prior))
        (products (ts-wv-after 64 0 pc ell ram tape rows cleared))
        (after (ts-pr-after 64 scales products)))
  (implies (and (ts-pr-program-input-p pc ell ram tape)
                (ts-ps-clear-rows-p 64 (ts-wv-clear-pc pc) 0 clears prior)
                (ts-wv-rows-p 64 0 pc ell ram tape rows cleared)
                (ts-pr-complete-p 64 0 pc scales products))
    (ts-pv-output-agrees-p after (ts-pr-program-output pc ell pos ram tape) tape))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-projection-matrix-events-match)
