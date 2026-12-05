(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-cdf-reference-target-is-representable-and-below-the-sum
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((scores (ts-head-maximum-reference-score-vector pos ram tape)) (total (acl2::ts-total (acl2::ts-masses scores
    (acl2::ts-maximum scores) (exp-words))))
         (target (acl2::ts-target word total)))
    (and (unsigned-byte-p 40 target) (< target total))))
  (equal (getpropc 'ts-cdf-complete-scan-provides-each-reference-row
                   'acl2::untranslated-theorem nil (w state))
         '(let ((read (ts-head-arithmetic-slot-env (* 2 row) cdf-pins (ts-cdf-selection-entry clears head-pins frame mass-pins
    rst rx rotate-rst rotate-rx product-pins))) (cross (ts-head-arithmetic-slot-env (1+ (* 2 row)) cdf-pins
      (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins))) (scores
        (ts-head-maximum-reference-score-vector pos ram tape)))
    (implies (and (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins
      cdf-pins pos ram tape) (unsigned-byte-p 9 row))
             (and (equal (svex-eval (ts-control-phase-form) read) 8)
                  (equal (svex-eval (ts-control-core-busy-form) read) 0)
                  (equal (svex-eval (ts-control-phase-form) cross) 9)
                  (equal (svex-eval (ts-control-core-busy-form) cross) 0)
                  (equal (svex-eval (ts-sampler-current-row-form) cross) row)
                  (equal (svex-eval (ts-score-path-read-word-form) cross) (acl2::ts-mass (acl2::ts-maximum scores)
                    (nth row scores) (exp-words)))
                  (equal (svex-eval (ts-product-clock-target-word) cross) (ts-cdf-model-target scores
                    (ts-cdf-generator-words clears head-pins frame mass-pins rst rx)))))))
  (equal (getpropc 'ts-cdf-complete-scan-initializes-both-registers
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins
    pos ram tape)
           (ts-cdf-registers-match-p 0 0 (ts-head-arithmetic-slot-env 0 cdf-pins
             (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))))
  (equal (getpropc 'ts-cdf-every-completed-row-has-the-reference-prefix-and-choice
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((scores (ts-head-maximum-reference-score-vector pos ram tape)) (target (ts-cdf-model-target scores
    (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))))
    (implies (and (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins
      cdf-pins pos ram tape) (natp row) (<= row 512))
             (ts-cdf-registers-match-p (ts-mass-scan-reference-prefix-total row scores)
               (ts-cdf-prefix-choice row scores target) (ts-head-arithmetic-slot-env (* 2 row) cdf-pins
                 (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins))))))
  (equal (getpropc 'ts-cdf-full-prefix-choice-is-the-reference-sampled-token
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((scores (ts-head-maximum-reference-score-vector pos ram tape)) (target (ts-cdf-model-target scores words)))
    (equal (ts-cdf-prefix-choice 512 scores target)
           (car (acl2::ts-sample scores (exp-words) words)))))
  (equal (getpropc 'ts-cdf-last-cross-commits-the-executable-sampled-token-to-tape
                   'acl2::untranslated-theorem nil (w state))
         '(let ((cross (ts-head-arithmetic-slot-env 1023 cdf-pins (ts-cdf-selection-entry clears head-pins frame mass-pins rst
    rx rotate-rst rotate-rx product-pins)))
        (scores (ts-head-maximum-reference-score-vector pos ram tape)) (words
          (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))
    (implies (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins
      pos ram tape)
             (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
                  (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
                  (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-cdf-reference-token-events-match)
