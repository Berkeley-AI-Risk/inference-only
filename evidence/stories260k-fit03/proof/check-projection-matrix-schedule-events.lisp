(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ms-one-reached-column-determines-the-rest-of-the-row-schedule
                   'acl2::untranslated-theorem nil (w state))
         '(let ((mac (ts-wd-mac pc)))
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p mac row 0 ell pos limit)
       (natp n) (natp column) (<= (+ n column) (ts-pr-columns pc)) (ts-ms-live n mac chunks prior)
       (ts-ms-column-entry pc row column ell pos limit (ts-qn-env (ts-ms-pin chunks next) prior)))
    (and (ts-src-windows-p n pc ell row column chunks prior)
         (ts-ms-column-entry pc row (+ n column) ell pos limit (ts-qn-env next (ts-src-after n chunks prior)))))))
  (equal (getpropc 'ts-ms-one-row-entry-determines-all-sixty-four-or-one-hundred-seventy-two-multiply-adds
                   'acl2::untranslated-theorem nil (w state))
         '(let ((width (ts-pr-columns pc)) (mac (ts-wd-mac pc)))
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p mac row 0 ell pos limit)
       (ts-ms-live width mac chunks prior)
       (ts-mc-aligned-p mac 0 row 0 ell pos limit (ts-qn-env (ts-ms-pin chunks next) prior)))
    (and (ts-src-windows-p width pc ell row 0 chunks prior)
         (ts-mc-aligned-p mac 8 row (1- width) ell pos limit (ts-qn-env next (ts-src-after width chunks prior)))))))
  (equal (getpropc 'ts-ms-a-reached-matrix-entry-determines-every-remaining-row-schedule
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wd-mac pc) 0 0 ell pos limit)
     (natp n) (natp row) (<= (+ n row) 64) (ts-ms-rows-live n pc rows prior)
     (ts-ms-row-entry pc row ell pos limit (ts-qn-env (ts-ms-row-pin rows next) prior)))
   (and (ts-src-rows-p n row pc ell ram tape rows prior)
        (ts-ms-row-entry pc (+ n row) ell pos limit (ts-qn-env next (ts-wv-after n row pc ell ram tape rows prior))))))
  (equal (getpropc 'ts-ms-one-matrix-entry-determines-every-mac-and-the-first-division-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-wv-after 64 0 pc ell ram tape rows prior)))
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wd-mac pc) 0 0 ell pos limit)
    (ts-ms-rows-live 64 pc rows prior)
    (ts-mc-aligned-p (ts-wd-mac pc) 0 0 0 ell pos limit (ts-qn-env (ts-ms-row-pin rows next) prior)))
   (and (ts-src-rows-p 64 0 pc ell ram tape rows prior)
        (equal (ts-body-state (ts-qn-env next after)) (list 1 0 pc 0 0 0 0 ell pos limit))
        (ts-iter-agrees-p nil (ts-qn-env next after)) (ts-iter-agrees-p t (ts-qn-env next after))))))
  (equal (getpropc 'ts-ms-complete-trained-projections-from-one-matrix-entry-and-one-matching-source-vector
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((cleared (ts-sscan-finish 64 clears prior)) (products (ts-wv-after 64 0 pc ell ram tape rows cleared))
        (after (ts-pr-after 64 scales products)))
 (implies (and (ts-pr-program-input-p pc ell ram tape) (member-equal pc '(55 86)) (ts-mc-site-p (ts-wd-mac pc) 0 0 ell pos limit)
       (ts-ps-clear-rows-p 64 (ts-wv-clear-pc pc) 0 clears prior) (ts-src-input-vector-agrees-p pc cleared ram tape)
       (ts-ms-rows-live 64 pc rows cleared)
       (ts-mc-aligned-p (ts-wd-mac pc) 0 0 0 ell pos limit (ts-qn-env (ts-ms-row-pin rows next) cleared))
       (ts-pr-complete-p 64 0 pc scales products))
   (ts-pv-output-agrees-p after (ts-pr-program-output pc ell pos ram tape) tape))))))

(in-package "ACL2")
(value-triple :sampled-fitted-projection-matrix-schedule-events-match)
