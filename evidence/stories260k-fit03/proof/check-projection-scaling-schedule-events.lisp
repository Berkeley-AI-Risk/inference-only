(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-sc-any-short-projection-instruction-retains-both-safe-divider-flags
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-mc-site-p pc row column ell pos limit) (ts-nc-live-window-p 8 pins prior)
    (ts-mc-aligned-p pc 0 row column ell pos limit (ts-mp-env-at 0 pins prior)) (ts-div-safe-flags-p (ts-mp-env-at 0 pins prior)))
   (ts-div-safe-flags-p (ts-qn-env q (ts-mp-state-at 8 pins prior)))))
  (equal (getpropc 'ts-sc-one-reached-scaling-row-determines-the-division-clip-and-successor
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-pr-finish-row read hold issue digits terminal held store clips prior)))
 (implies (and (ts-ds-domain pc row ell pos limit)
       (ts-sc-live-row pc read hold issue digits terminal held store clips prior)
       (ts-ds-aligned-p pc 0 row ell pos limit (ts-qn-env read prior)))
   (and (ts-pr-scale-row-p pc row read hold issue digits terminal held store clips prior)
        (ts-sc-row-entry pc (1+ row) ell pos limit (ts-qn-env next after))))))
  (equal (getpropc 'ts-sc-a-single-reached-division-controls-all-remaining-scaling-rows
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-ds-domain pc 0 ell pos limit) (natp n) (natp row) (<= (+ n row) 64)
       (ts-sc-live-rows n pc records prior) (ts-sc-row-entry pc row ell pos limit (ts-qn-env (ts-sc-pin records next) prior)))
    (and (ts-pr-complete-p n row pc records prior)
         (ts-sc-row-entry pc (+ n row) ell pos limit (ts-qn-env next (ts-pr-after n records prior))))))
  (equal (getpropc 'ts-sc-every-trained-scaling-row-and-the-residual-entry-follow-from-one-division-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env next (ts-pr-after 64 records prior))))
  (implies (and (ts-ds-domain pc 0 ell pos limit) (ts-sc-live-rows 64 pc records prior)
       (ts-ds-aligned-p pc 0 0 ell pos limit (ts-qn-env (ts-sc-pin records next) prior)))
    (and (ts-pr-complete-p 64 0 pc records prior) (ts-pc-aligned-p (+ 2 pc) 0 0 ell pos limit env)
       (ts-iter-agrees-p nil env) (ts-div-safe-flags-p env)))))
  (equal (getpropc 'ts-sc-the-two-fitted-projections-match-the-complete-trained-model-block-and-reach-the-residual
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((clear (ts-wv-clear-pc pc)) (cleared (ts-sscan-finish 64 clears prior))
        (products (ts-wv-after 64 0 pc ell ram tape rows cleared))
        (division-entry (ts-qn-env (ts-sc-pin scales next) products))
        (after (ts-pr-after 64 scales products)))
 (implies (and (ts-pr-program-input-p pc ell ram tape) (member-equal pc '(55 86)) (ts-mc-site-p clear 0 0 ell pos limit)
       (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-mc-aligned-p clear 0 0 0 ell pos limit (ts-qn-env (ts-ms-pin clears (ts-ms-row-pin rows (ts-sc-pin scales next))) prior))
       (ts-ms-live 64 clear clears prior) (ts-ms-rows-live 64 pc rows cleared)
       (ts-div-safe-flags-p division-entry) (ts-sc-live-rows 64 pc scales products))
   (and (ts-pv-output-agrees-p after (ts-pr-program-output pc ell pos ram tape) tape)
        (ts-pc-aligned-p (+ 2 pc) 0 0 ell pos limit (ts-qn-env next after))
        (ts-iter-agrees-p nil (ts-qn-env next after)) (ts-div-safe-flags-p (ts-qn-env next after))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-projection-scaling-schedule-events-match)
