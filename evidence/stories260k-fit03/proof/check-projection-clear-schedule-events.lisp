(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-cl-a-complete-clear-retains-the-original-source-vector
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(55 86)) (ts-wd-window-p 8 (ts-wv-clear-pc pc) row pins prior)
          (ts-src-input-vector-agrees-p pc prior ram tape))
   (ts-src-input-vector-agrees-p pc (ts-mp-state-at 8 pins prior) ram tape)))
  (equal (getpropc 'ts-cl-an-entry-to-the-clear-sweep-determines-every-output-write
                   'acl2::untranslated-theorem nil (w state))
         '(let ((clear (ts-wv-clear-pc pc)) (after (ts-sscan-finish n chunks prior)))
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p clear 0 0 ell pos limit)
       (natp n) (natp row) (<= (+ n row) 64) (ts-ms-live n clear chunks prior) (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-cl-entry pc row ell pos limit (ts-qn-env (ts-ms-pin chunks next) prior)))
  (and (ts-ps-clear-rows-p n clear row chunks prior) (ts-src-input-vector-agrees-p pc after ram tape)
       (ts-cl-entry pc (+ n row) ell pos limit (ts-qn-env next after))))))
  (equal (getpropc 'ts-cl-one-clear-entry-initializes-all-rows-and-establishes-the-matrix-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let ((clear (ts-wv-clear-pc pc)) (after (ts-sscan-finish 64 chunks prior)))
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p clear 0 0 ell pos limit)
       (ts-ms-live 64 clear chunks prior) (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-mc-aligned-p clear 0 0 0 ell pos limit (ts-qn-env (ts-ms-pin chunks next) prior)))
  (and (ts-ps-clear-rows-p 64 clear 0 chunks prior) (ts-src-input-vector-agrees-p pc after ram tape)
       (ts-mc-site-p (ts-wd-mac pc) 0 0 ell pos limit)
       (ts-mc-aligned-p (ts-wd-mac pc) 0 0 0 ell pos limit (ts-qn-env next after))))))
  (equal (getpropc 'ts-cl-both-original-output-projections-from-one-entry-before-clearing
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((clear (ts-wv-clear-pc pc)) (cleared (ts-sscan-finish 64 clears prior))
        (products (ts-wv-after 64 0 pc ell ram tape rows cleared))
        (after (ts-pr-after 64 scales products)))
 (implies (and (ts-pr-program-input-p pc ell ram tape) (member-equal pc '(55 86)) (ts-mc-site-p clear 0 0 ell pos limit)
       (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-mc-aligned-p clear 0 0 0 ell pos limit (ts-qn-env (ts-ms-pin clears (ts-ms-row-pin rows next)) prior))
       (ts-ms-live 64 clear clears prior) (ts-ms-rows-live 64 pc rows cleared)
       (ts-pr-complete-p 64 0 pc scales products))
   (and (ts-pv-output-agrees-p after (ts-pr-program-output pc ell pos ram tape) tape)
        (equal (ts-body-state (ts-qn-env next products)) (list 1 0 pc 0 0 0 0 ell pos limit))
        (ts-iter-agrees-p nil (ts-qn-env next products)) (ts-iter-agrees-p t (ts-qn-env next products))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-projection-clear-schedule-events-match)
