(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ass-every-clock-outside-a-sum-fetch-retains-the-original-four-valued-register
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qn-bits-p p) (ts-ass-away-p (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior))))
  (equal (ts-ff-frame-sum (ts-row-state-after prior p)) (ts-ff-frame-sum prior))))
  (equal (getpropc 'ts-ass-the-registered-sum-is-unchanged-through-any-span-outside-its-six-fetch-instructions
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-ass-span-p n pins prior) (equal (ts-ff-frame-sum (ts-mp-state-at n pins prior)) (ts-ff-frame-sum prior))))
  (equal (getpropc 'ts-ass-the-attention-entry-still-holds-the-sum-of-the-original-activation-squares
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-sumlatch-run-p pc ell pos limit history prior) (ts-ref-x-ram-agrees-p prior ram tape)
       (or (equal pc 2) (unsigned-byte-p 48 (ts-ff-frame-sum prior))) (ts-ass-span-p n pins (ts-mp-state-at 656 history prior)))
   (and (unsigned-byte-p 48 (ts-ff-frame-sum (ts-ass-at-attention n pins history prior)))
     (equal (ts-ff-frame-sum (ts-ass-at-attention n pins history prior)) (ts-sscan-sum-of-squares (ts-sscan-vector 64 prior))))))
  (equal (getpropc 'ts-ass-the-residual-sum-bit-on-the-value-issue-clock-is-the-original-normalization-sum-bit
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((at (ts-ass-at-attention n pins history prior)) (env (ts-qn-env issue (ts-adp-before-issue r h at)))
        (bit (svex-eval (s14-public-limit-term 1 (ts-rms-ss t nil)) env)))
 (implies (and (ts-sumlatch-run-p pc ell pos limit history prior) (ts-ref-x-ram-agrees-p prior ram tape)
       (or (equal pc 2) (unsigned-byte-p 48 (ts-ff-frame-sum prior))) (ts-ass-span-p n pins (ts-mp-state-at 656 history prior))
       (ts-ard-read-p :value-sum 51 head col inner r h at))
   (and (unsigned-byte-p 1 bit) (equal bit (loghead 1 (ts-sscan-sum-of-squares (ts-sscan-vector 64 prior))))))))
  (equal (getpropc 'ts-ass-the-normalization-history-discharges-the-saved-bit-for-the-complete-value-dot-product
                   'acl2::untranslated-theorem nil (w state))
         '(let ((at (ts-ass-at-attention n pins history prior)))
 (implies (and (ts-sumlatch-run-p pc ell pos limit history prior) (ts-ref-x-ram-agrees-p prior ram tape)
       (or (equal pc 2) (unsigned-byte-p 48 (ts-ff-frame-sum prior))) (ts-ass-span-p n pins (ts-mp-state-at 656 history prior))
       (ts-ass-value-window head col inner ell trace at))
   (equal (svex-eval (ts-mp-mac nil) (ts-mp-env-at 7 trace at)) (ts-asum-value t head col inner ell at)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-sum-operand-history-events-match)
