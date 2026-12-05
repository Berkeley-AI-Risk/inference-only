(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-head-maximum-state-and-phase-are-independent-of-next-pin-sample
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((prior (ts-row-replay clears frame))
                (state (ts-head-arithmetic-slot-state 262144 pins prior))
                (fixed (ts-head-arithmetic-slot-env 262144 pins prior))
                (next (ts-row-edge-env next-rst next-rx state)))
           (implies (ts-head-maximum-qualified-scan-p clears pins frame)
                    (and (equal (svex-eval (ts-control-phase-form) next)
                                (svex-eval (ts-control-phase-form) fixed))
                         (equal (svex-eval (ts-score-path-best-form) next)
                                (svex-eval (ts-score-path-best-form) fixed))))))
  (equal (getpropc 'ts-head-maximum-model-fold-matches-the-reference-prefix
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (posp rows) (<= rows 512)
                       (ts-head-logit-frame-realizes-reference-normalization-p
                        frame (ts-head-logit-reference-normalization pos ram tape) tape))
                  (equal (logext 40 (ts-head-maximum-model-rows rows frame 0))
                         (acl2::ts-maximum (take rows (ts-head-maximum-reference-score-vector pos ram tape))))))
  (equal (getpropc 'ts-head-maximum-fitted-sampler-starts-with-the-original-reference-maximum
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((prior (ts-row-replay clears frame))
                (first (ts-head-arithmetic-slot-env 0 pins prior))
                (state (ts-head-arithmetic-slot-state 262144 pins prior))
                (next (ts-row-edge-env next-rst next-rx state)))
           (implies (and (ts-head-maximum-qualified-scan-p clears pins frame)
                         (equal (svex-eval (ts-control-phase-form) first) 0)
                         (ts-head-logit-frame-realizes-reference-normalization-p
                          frame (ts-head-logit-reference-normalization pos ram tape) tape))
                    (and (equal (svex-eval (ts-control-phase-form) next) 1)
                         (unsigned-byte-p 40 (svex-eval (ts-score-path-best-form) next))
                         (equal (logext 40 (svex-eval (ts-score-path-best-form) next))
                                (acl2::ts-maximum (ts-head-maximum-reference-score-vector pos ram tape)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-head-reference-maximum-events-match)
