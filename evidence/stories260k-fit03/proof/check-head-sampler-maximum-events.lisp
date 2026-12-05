(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-head-maximum-sampler-is-idle-until-the-last-head-edge
                   'acl2::untranslated-theorem nil (w state))
         '(let ((first (ts-head-arithmetic-slot-env 0 pins prior))
               (after (ts-head-arithmetic-slot-env n pins prior)))
           (implies (and (natp n) (<= n 262144) (<= n (len pins))
                         (ts-head-clock-live-mac-p first)
                         (equal (ts-head-clock-position first) 0)
                         (ts-head-clock-uncanceled-window-p pins prior 0)
                         (equal (svex-eval (ts-control-phase-form) first) 0))
                    (equal (svex-eval (ts-control-phase-form) after)
                           (if (equal n 262144) 1 0)))))
  (equal (getpropc 'ts-head-maximum-model-prefix-matches-the-fitted-register
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((prior (ts-row-replay clears frame))
                (first (ts-head-arithmetic-slot-env 0 pins prior))
                (after (ts-head-arithmetic-slot-env n pins prior)))
           (implies (and (ts-head-maximum-qualified-scan-p clears pins frame)
                         (natp n) (<= n 262144)
                         (equal (svex-eval (ts-control-phase-form) first) 0))
                    (equal (svex-eval (ts-score-path-best-form) after)
                           (ts-head-maximum-model-rows (logtail 9 n) frame
                             (svex-eval (ts-score-path-best-form) first))))))
  (equal (getpropc 'ts-head-maximum-first-sampler-read-has-the-completed-model-maximum
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((prior (ts-row-replay clears frame))
                (first (ts-head-arithmetic-slot-env 0 pins prior))
                (after (ts-head-arithmetic-slot-env 262144 pins prior)))
           (implies (and (ts-head-maximum-qualified-scan-p clears pins frame)
                         (equal (svex-eval (ts-control-phase-form) first) 0))
                    (and (equal (svex-eval (ts-control-phase-form) after) 1)
                         (equal (svex-eval (ts-score-path-best-form) after)
                                (ts-head-maximum-model-rows 512 frame 0))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-head-sampler-maximum-events-match)
