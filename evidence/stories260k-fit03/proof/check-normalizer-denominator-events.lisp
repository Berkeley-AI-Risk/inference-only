(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-clear-the-fitted-eight-clock-instruction-writes-zero-to-the-sum
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(2 59 90)) (ts-ssm-window-p 8 pc pins prior)
               (or (member-equal pc '(2 90)) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 pins prior)))))
   (equal (ts-sscan-ss (ts-mp-state-at 8 pins prior)) 0)))
  (equal (getpropc 'ts-clear-the-physical-square-sum-equals-the-reference-scan
                   'acl2::untranslated-theorem nil (w state))
         '(implies (integerp sum)
 (equal (acl2::s14-rms-scan (ts-clear-signed-words words) sum) (+ sum (ts-sscan-sum-of-squares words)))))
  (equal (getpropc 'ts-clear-the-complete-scan-produces-the-reference-radicand-from-entry-ram
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-clear-windows-p pc clear chunks scale prior) (ts-sscan-defined-p (ts-sscan-vector 64 prior)))
   (equal (ts-rad-value read (ts-clear-root-entry clear chunks scale prior))
          (acl2::s14-m1-op :mac 10737 (acl2::s14-rms-scan (ts-clear-xs prior) 0) 256))))
  (equal (getpropc 'ts-clear-the-fitted-normalizer-computes-its-positive-denominator-from-the-original-64-activations
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-clear-root-entry clear chunks scale prior))
        (pins (ts-rad-window-pins read hold issue digits terminal held store))
        (xs (ts-clear-xs prior)) (rad (acl2::s14-m1-op :mac 10737 (acl2::s14-rms-scan xs 0) 256))
        (word (ts-rad-value next (ts-row-replay pins start))))
 (implies (and (ts-clear-windows-p pc clear chunks scale prior) (ts-sscan-defined-p (ts-sscan-vector 64 prior))
       (ts-rc-site-p (+ 3 pc) ell pos limit) (equal (len digits) 22) (equal (len held) 101)
       (ts-clearing-clock-pins-p pins start) (ts-rc-aligned-p (+ 3 pc) 0 ell pos limit read start))
   (and (equal word (acl2::s14-m1-op :isqrt rad 0 0)) (posp word) (unsigned-byte-p 23 word)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-normalizer-denominator-events-match)
