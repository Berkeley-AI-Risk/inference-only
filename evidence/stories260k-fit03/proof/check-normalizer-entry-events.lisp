(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-nc-all-nine-instructions-follow-the-reference-control-program
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-nc-site-p pc row ell pos limit) (unsigned-byte-p 3 age)) (ts-nc-program-step pc age row ell pos limit)))
  (equal (getpropc 'ts-nc-one-uncancelled-clock-advances-the-row-and-retains-root-alignment
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
  (implies (and (ts-nc-site-p pc row ell pos limit) (unsigned-byte-p 3 age) (ts-qn-bits-p p)
     (ts-nc-aligned-p pc age row ell pos limit env) (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-factor-clock-p pc age env) (ts-nc-aligned-p pc (1+ age) row ell pos limit next)))))
  (equal (getpropc 'ts-nc-a-reached-scan-determines-the-order-of-all-remaining-physical-ram-rows
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 64) (member-equal pc '(3 60 91)) (ts-nc-site-p pc 0 ell pos limit)
       (ts-nc-live-rows n chunks prior) (ts-nc-scan-aligned n pc chunks next ell pos limit prior))
   (and (ts-sscan-aligned-p n pc chunks prior)
        (ts-nc-aligned-p (1+ pc) 0 0 ell pos limit (ts-qn-env next (ts-sscan-finish n chunks prior))))))
  (equal (getpropc 'ts-nc-one-entry-gives-the-full-ordered-scan-and-reaches-the-root
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-mp-state-at 8 clear prior)) (done (ts-clear-scan-end clear chunks prior))
        (root (ts-clear-root-entry clear chunks scale prior)))
 (implies (ts-nc-entry-p pc ell pos limit clear chunks scale prior)
    (and (ts-ssm-window-p 8 pc clear prior) (ts-sscan-aligned-p 64 (+ 1 pc) chunks start)
         (ts-ssm-window-p 8 (+ 2 pc) scale done) (ts-rc-site-p (+ 3 pc) ell pos limit)
         (ts-rc-aligned-p (+ 3 pc) 0 ell pos limit read root)))))
  (equal (getpropc 'ts-nc-a-single-normalizer-entry-computes-the-positive-denominator-of-the-original-activation-vector
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((root (ts-clear-root-entry clear chunks scale prior))
        (pins (ts-rad-window-pins read hold issue digits terminal held store))
        (xs (ts-clear-xs prior)) (rad (acl2::s14-m1-op :mac 10737 (acl2::s14-rms-scan xs 0) 256))
        (word (ts-rad-value next (ts-row-replay pins root))))
  (implies (and (ts-nc-entry-p pc ell pos limit clear chunks scale prior)
     (or (member-equal pc '(2 90)) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 clear prior))))
     (ts-sscan-defined-p (ts-sscan-vector 64 prior)) (equal (len digits) 22) (equal (len held) 101)
     (ts-clearing-clock-pins-p pins root))
   (and (equal word (acl2::s14-m1-op :isqrt rad 0 0)) (posp word) (unsigned-byte-p 23 word)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-normalizer-entry-events-match)
