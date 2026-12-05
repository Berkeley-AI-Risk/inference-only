(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-midseq-the-scalar-at-row-entry-is-retained-through-both-normalization-multiplications
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 16) (ts-midseq-prefix-p 18 base pins prior) (unsigned-byte-p 48 (ts-mp-at 0 (ts-rms-ss t nil))))
    (equal (ts-mp-at n (ts-rms-ss t nil)) (ts-mp-at 0 (ts-rms-ss t nil)))))
  (equal (getpropc 'ts-midseq-the-physical-divide-issues-the-gain-weighted-activation-times-512
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-midseq-row-prefix-p base pins prior) (ts-factor-data-p 94 (ts-mp-env-at 2 pins prior)))
    (equal (ts-mp-at 18 (ts-div-source :a)) (loghead 64 (* (ts-mp-gained-value pins prior) 512)))))
  (equal (getpropc 'ts-midseq-the-physical-divide-issues-the-preceding-denominator-register
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-midseq-row-prefix-p base pins prior) (unsigned-byte-p 48 (ts-mp-at 16 (ts-mp-den t nil))))
    (equal (ts-mp-at 18 (ts-div-source :den)) (ts-mp-at 16 (ts-mp-den t nil)))))
  (equal (getpropc 'ts-midseq-the-physical-denominator-is-held-on-every-gain-and-scaling-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
  (implies (and (member-equal pc *ts-midseq-multiply-sites*) (ts-qn-bits-p p) (ts-factor-clock-p pc age env)
          (unsigned-byte-p 48 (svex-eval (ts-mp-den t nil) env)))
    (equal (svex-eval (ts-mp-den t nil) next) (svex-eval (ts-mp-den t nil) env)))))
  (equal (getpropc 'ts-midseq-the-denominator-at-row-entry-is-retained-through-both-normalization-multiplications
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 16) (ts-midseq-prefix-p 18 base pins prior) (unsigned-byte-p 48 (ts-mp-at 0 (ts-mp-den t nil))))
    (equal (ts-mp-at n (ts-mp-den t nil)) (ts-mp-at 0 (ts-mp-den t nil)))))
  (equal (getpropc 'ts-midseq-the-layer-divider-receives-the-scaled-trained-product-and-the-original-denominator
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((rom (acl2::stories260k-fixed-rom)) (x (acl2::tp-read (list :x row) ram rom tape))
        (gain (acl2::tp-read (ts-layer-gain-address base ell row) ram rom tape))
        (den (ts-mp-at 0 (ts-mp-den t nil))))
  (implies (and (ts-layer-gain-fetch-p base ell row (nth 0 pins) (nth 1 pins) prior) (ts-ref-x-ram-agrees-p prior ram tape)
            (ts-midseq-row-prefix-p base pins prior) (unsigned-byte-p 48 den))
     (and (equal (ts-mp-at 18 (ts-div-source :a)) (loghead 64 (* (* x gain) 512)))
          (equal (ts-mp-at 18 (ts-div-source :den)) den)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-normalization-divider-inputs-events-match)
