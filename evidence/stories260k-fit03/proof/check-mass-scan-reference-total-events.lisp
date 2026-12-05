(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-mass-scan-head-handoff-clears-the-fitted-total
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((prior (ts-row-replay clears frame))
                (first (ts-head-arithmetic-slot-env 0 head-pins prior))
                (entry (ts-head-arithmetic-slot-state 262144 head-pins prior)))
           (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                         (equal (svex-eval (ts-control-phase-form) first) 0))
                    (equal (svex-eval (ts-mass-scan-total-form) (ts-row-edge-env next-rst next-rx entry)) 0))))
  (equal (getpropc 'ts-mass-scan-total-register-matches-all-completed-reference-masses
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((prior (ts-row-replay clears frame))
                (first (ts-head-arithmetic-slot-env 0 head-pins prior))
                (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
                (env (ts-head-arithmetic-slot-env n mass-pins entry))
                (scores (ts-head-maximum-reference-score-vector pos ram tape)))
           (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                         (equal (svex-eval (ts-control-phase-form) first) 0)
                         (ts-head-logit-frame-realizes-reference-normalization-p
                          frame (ts-head-logit-reference-normalization pos ram tape) tape)
                         (natp n) (<= n 2048) (<= n (len mass-pins))
                         (ts-head-clock-uncanceled-window-p mass-pins entry 0))
                    (equal (svex-eval (ts-mass-scan-total-form) env)
                           (ts-mass-scan-reference-prefix-total (logtail 2 n) scores)))))
  (equal (getpropc 'ts-mass-scan-draw-entry-has-the-complete-reference-total-for-any-next-sample
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((prior (ts-row-replay clears frame))
                (first (ts-head-arithmetic-slot-env 0 head-pins prior))
                (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
                (draw-state (ts-head-arithmetic-slot-state 2048 mass-pins entry))
                (env (ts-row-edge-env next-rst next-rx draw-state))
                (scores (ts-head-maximum-reference-score-vector pos ram tape))
                (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))
           (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                         (equal (svex-eval (ts-control-phase-form) first) 0)
                         (ts-head-logit-frame-realizes-reference-normalization-p
                          frame (ts-head-logit-reference-normalization pos ram tape) tape)
                         (<= 2048 (len mass-pins))
                         (ts-head-clock-uncanceled-window-p mass-pins entry 0))
                    (and (equal (svex-eval (ts-control-phase-form) env) 5)
                         (unsigned-byte-p 40 (svex-eval (ts-mass-scan-total-form) env))
                         (equal (svex-eval (ts-mass-scan-total-form) env)
                                (acl2::ts-total (acl2::ts-masses scores (acl2::ts-maximum scores) table)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-mass-scan-reference-total-events-match)
