(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-src-clear-accumulate-and-scale-preserve-every-original-activation-cell
                   'acl2::untranslated-theorem nil (w state))
         '(let ((pc (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior))))
  (implies (and (ts-qn-bits-p p) (booleanp high) (unsigned-byte-p 9 probe)
          (unsigned-byte-p 8 pc) (member-equal pc *ts-src-projection-steps*))
    (equal (ts-ac-source-word high probe (ts-row-state-after prior p)) (ts-ac-source-word high probe prior)))))
  (equal (getpropc 'ts-src-a-complete-multiply-add-retains-the-original-source-vector
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(55 86)) (ts-wd-window-p 8 (ts-wd-mac pc) row pins prior)
          (ts-src-input-vector-agrees-p pc prior ram tape))
   (ts-src-input-vector-agrees-p pc (ts-mp-state-at 8 pins prior) ram tape)))
  (equal (getpropc 'ts-src-all-macs-in-a-trained-row-retain-and-read-the-original-vector
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-src-input-vector-agrees-p pc prior ram tape) (ts-src-windows-p n pc ell row column chunks prior))
   (and (ts-pair-input-windows-p n pc ell row column chunks prior ram tape)
        (ts-src-input-vector-agrees-p pc (ts-src-after n chunks prior) ram tape))))
  (equal (getpropc 'ts-src-all-trained-rows-get-their-operands-from-the-one-original-input-vector
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-src-input-vector-agrees-p pc prior ram tape) (ts-src-rows-p n row pc ell ram tape rows prior))
   (ts-pair-rows-p n row pc ell ram tape rows prior)))
  (equal (getpropc 'ts-src-both-complete-output-projections-follow-from-one-matching-source-vector
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((cleared (ts-sscan-finish 64 clears prior)) (products (ts-wv-after 64 0 pc ell ram tape rows cleared))
        (after (ts-pr-after 64 scales products)))
  (implies (and (ts-pr-program-input-p pc ell ram tape)
           (ts-ps-clear-rows-p 64 (ts-wv-clear-pc pc) 0 clears prior)
           (ts-src-input-vector-agrees-p pc cleared ram tape)
           (ts-src-rows-p 64 0 pc ell ram tape rows cleared) (ts-pr-complete-p 64 0 pc scales products))
    (ts-pv-output-agrees-p after (ts-pr-program-output pc ell pos ram tape) tape))))))

(in-package "ACL2")
(value-triple :sampled-fitted-projection-source-retention-events-match)
