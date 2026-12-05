(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-px-clearing-the-output-preserves-the-original-residual-input
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc *ts-px-sites*) (ts-ps-clear-rows-p n pc row chunks prior) (unsigned-byte-p 6 probe))
    (equal (ts-x-word probe (ts-sscan-finish n chunks prior)) (ts-x-word probe prior))))
  (equal (getpropc 'ts-px-all-trained-multiply-adds-leave-the-residual-input-unchanged
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(55 86)) (ts-src-rows-p n row pc ell ram tape rows prior) (unsigned-byte-p 6 probe))
    (equal (ts-x-word probe (ts-wv-after n row pc ell ram tape rows prior)) (ts-x-word probe prior))))
  (equal (getpropc 'ts-px-scaling-all-rows-leaves-the-residual-input-unchanged
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-pr-complete-p n row pc records prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-pr-after n records prior)) (ts-x-word probe prior))))
  (equal (getpropc 'ts-px-each-residual-input-survives-the-entire-trained-projection
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((cleared (ts-sscan-finish 64 clears prior)) (products (ts-wv-after 64 0 pc ell ram tape rows cleared)))
  (implies (and (unsigned-byte-p 6 probe) (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wv-clear-pc pc) 0 0 ell pos limit)
       (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-mc-aligned-p (ts-wv-clear-pc pc) 0 0 0 ell pos limit (ts-qn-env (ts-ms-pin clears (ts-ms-row-pin rows (ts-sc-pin scales next))) prior))
       (ts-ms-live 64 (ts-wv-clear-pc pc) clears prior) (ts-ms-rows-live 64 pc rows cleared)
       (ts-fp-safe-p prior) (ts-sc-live-rows 64 pc scales products))) (equal (ts-x-word probe (ts-pr-after 64 scales products)) (ts-x-word probe prior)))))
  (equal (getpropc 'ts-px-the-executable-projection-retains-the-original-model-residual-input
                   'acl2::untranslated-theorem nil (w state))
         '(equal (acl2::tp-read (list :x probe) (ts-pr-program-output pc ell pos ram tape) (acl2::stories260k-fixed-rom) tape)
        (acl2::tp-read (list :x probe) ram (acl2::stories260k-fixed-rom) tape)))
  (equal (getpropc 'ts-px-both-residual-input-banks-match-at-the-end-of-the-trained-projection
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((cleared (ts-sscan-finish 64 clears prior)) (products (ts-wv-after 64 0 pc ell ram tape rows cleared)) (after (ts-pr-after 64 scales products)) (model (ts-pr-program-output pc ell pos ram tape)))
  (implies (and (ts-pr-program-input-p pc ell ram tape) (ts-ref-x-ram-agrees-p prior ram tape) (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wv-clear-pc pc) 0 0 ell pos limit)
       (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-mc-aligned-p (ts-wv-clear-pc pc) 0 0 0 ell pos limit (ts-qn-env (ts-ms-pin clears (ts-ms-row-pin rows (ts-sc-pin scales next))) prior))
       (ts-ms-live 64 (ts-wv-clear-pc pc) clears prior) (ts-ms-rows-live 64 pc rows cleared)
       (ts-fp-safe-p prior) (ts-sc-live-rows 64 pc scales products)))
   (and (ts-ref-x-ram-agrees-p after model tape) (ts-pv-output-agrees-p after model tape)
        (ts-pc-aligned-p (+ 2 pc) 0 0 ell pos limit (ts-qn-env next after))))))
  (equal (getpropc 'ts-px-a-complete-trained-output-projection-and-residual-match-the-executable-layer
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((cleared (ts-sscan-finish 64 clears prior)) (products (ts-wv-after 64 0 pc ell ram tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (block (acl2::s14-residual-block ell pos))
        (out (acl2::tp-run-block (acl2::tp-count block) block (ts-pr-program-output pc ell pos ram tape) (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-pr-program-input-p pc ell ram tape) (ts-ref-x-ram-agrees-p prior ram tape)
       (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wv-clear-pc pc) 0 0 ell pos limit)
       (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-mc-aligned-p (ts-wv-clear-pc pc) 0 0 0 ell pos limit (ts-qn-env (ts-ms-pin clears (ts-ms-row-pin rows (ts-sc-pin scales (ts-pc-next-pin records q)))) prior))
       (ts-ms-live 64 (ts-wv-clear-pc pc) clears prior) (ts-ms-rows-live 64 pc rows cleared)
       (ts-fp-safe-p prior) (ts-sc-live-rows 64 pc scales products))
       (ts-pc-live-rows 64 (+ 2 pc) records scaled))
   (and (ts-ref-x-ram-agrees-p after out tape) (ts-pv-output-agrees-p after out tape)
        (ts-pc-aligned-p (1+ (+ 2 pc)) 8 63 ell pos limit (ts-qn-env q after))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-projection-residual-composition-events-match)
