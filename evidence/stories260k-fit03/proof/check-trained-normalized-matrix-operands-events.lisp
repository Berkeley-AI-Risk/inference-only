(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fu-six-trained-projections-read-the-addressed-normalized-input-then-hold-it
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-fu-clock-p pc age col env) (member-equal age '(0 1)))
    (and (equal (svex-eval (ts-head-activation-read-enable) env) (if (equal age 0) 1 0))
       (implies (equal age 0) (equal (svex-eval (ts-head-activation-read-base) env) (* 16 col))))))
  (equal (getpropc 'ts-fu-the-original-normalized-column-reaches-the-multiplier-in-six-trained-projections
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((hold (ts-row-state-after prior p)) (issue (ts-factor-rising-env q r hold)))
  (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q)
      (ts-fu-clock-p pc 0 col (ts-qn-env p prior)) (ts-fu-clock-p pc 1 col (ts-qn-env q hold)))
    (equal (svex-eval (ts-mw-activation pc) issue) (ts-head-activation-column-word col prior)))))
  (equal (getpropc 'ts-fu-the-five-layer-projections-fetch-their-trained-weight-normalized-input-and-old-accumulator
                   'acl2::untranslated-theorem nil (w state))
         '(let ((issue (ts-mp-env-at 2 pins prior)))
  (implies (ts-fu-coordinate-p pc ell row col pins prior)
    (and (unsigned-byte-p 10 (svex-eval (ts-head-arithmetic-field :weight) issue))
       (equal (logext 10 (svex-eval (ts-head-arithmetic-field :weight) issue))
         (acl2::tp-read (list :rom (ts-wr-role pc) ell row col) ram (acl2::stories260k-fixed-rom) tape))
       (equal (svex-eval (ts-mw-activation pc) issue) (ts-head-activation-column-word col prior))
       (equal (svex-eval (ts-mw-accumulator-input pc) issue) (ts-fr-word (ts-fr-weight-bank pc) row prior))))))
  (equal (getpropc 'ts-fu-the-five-matrix-instructions-send-the-trained-dot-product-step-to-the-write-bus
                   'acl2::untranslated-theorem nil (w state))
         '(let ((acc (ts-fr-word (ts-fr-weight-bank pc) row prior)) (x (ts-head-activation-column-word col prior))
       (w (acl2::tp-read (list :rom (ts-wr-role pc) ell row col) ram (acl2::stories260k-fixed-rom) tape)))
 (implies (and (ts-fu-coordinate-p pc ell row col pins prior) (ts-ssm-window-p 8 pc pins prior)
               (unsigned-byte-p 40 acc) (unsigned-byte-p 16 x))
    (equal (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at 7 pins prior))
           (loghead 40 (+ acc (* w (logext 16 x))))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-normalized-matrix-operands-events-match)
