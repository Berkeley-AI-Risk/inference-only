(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fp-a-clear-or-multiply-add-clock-preserves-zero-divider-flags-from-the-cursor-alone
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(53 54 84 85)) (unsigned-byte-p 7 age) (ts-qn-bits-p p)
      (ts-factor-clock-p pc age (ts-qn-env p prior)) (ts-div-safe-flags-p (ts-qn-env p prior)))
   (ts-div-safe-flags-p (ts-factor-rising-env p q prior))))
  (equal (getpropc 'ts-fp-the-safe-flag-predicate-reads-only-prior-registers
                   'acl2::untranslated-theorem nil (w state))
         '(equal (ts-div-safe-flags-p (ts-qn-env p prior)) (ts-fp-safe-p prior)))
  (equal (getpropc 'ts-fp-an-entire-clear-or-multiply-add-preserves-both-flags
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(53 54 84 85)) (natp n) (<= n 8) (ts-wd-window-p n pc row pins prior) (ts-fp-safe-p prior))
   (ts-fp-safe-p (ts-mp-state-at n pins prior))))
  (equal (getpropc 'ts-fp-the-two-clear-sweeps-preserve-the-initial-fault-flags
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(53 84)) (ts-ps-clear-rows-p n pc row chunks prior) (ts-fp-safe-p prior))
   (ts-fp-safe-p (ts-sscan-finish n chunks prior))))
  (equal (getpropc 'ts-fp-all-sixty-four-trained-rows-preserve-the-zero-divider-flags
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(55 86)) (ts-src-rows-p n row pc ell ram tape rows prior) (ts-fp-safe-p prior))
      (ts-fp-safe-p (ts-wv-after n row pc ell ram tape rows prior))))
  (equal (getpropc 'ts-fp-initial-safe-flags-hold-at-the-first-scaling-division
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((clear (ts-wv-clear-pc pc)) (cleared (ts-sscan-finish 64 clears prior))
        (products (ts-wv-after 64 0 pc ell ram tape rows cleared)))
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p clear 0 0 ell pos limit)
       (ts-fp-safe-p prior) (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-mc-aligned-p clear 0 0 0 ell pos limit (ts-qn-env (ts-ms-pin clears (ts-ms-row-pin rows next)) prior))
       (ts-ms-live 64 clear clears prior) (ts-ms-rows-live 64 pc rows cleared))
    (ts-div-safe-flags-p (ts-qn-env next products)))))
  (equal (getpropc 'ts-fp-one-safe-projection-entry-executes-the-trained-output-block-and-reaches-the-residual
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((clear (ts-wv-clear-pc pc)) (cleared (ts-sscan-finish 64 clears prior))
        (products (ts-wv-after 64 0 pc ell ram tape rows cleared))
        (after (ts-pr-after 64 scales products)))
 (implies (and (ts-pr-program-input-p pc ell ram tape) (member-equal pc '(55 86)) (ts-mc-site-p clear 0 0 ell pos limit)
       (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-mc-aligned-p clear 0 0 0 ell pos limit (ts-qn-env (ts-ms-pin clears (ts-ms-row-pin rows (ts-sc-pin scales next))) prior))
       (ts-ms-live 64 clear clears prior) (ts-ms-rows-live 64 pc rows cleared)
       (ts-fp-safe-p prior) (ts-sc-live-rows 64 pc scales products))
   (and (ts-pv-output-agrees-p after (ts-pr-program-output pc ell pos ram tape) tape)
        (ts-pc-aligned-p (+ 2 pc) 0 0 ell pos limit (ts-qn-env next after))
        (ts-iter-agrees-p nil (ts-qn-env next after)) (ts-div-safe-flags-p (ts-qn-env next after))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-projection-entry-fault-flags-events-match)
