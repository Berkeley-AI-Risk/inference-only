(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-score-path-addressed-score-and-maximum-supply-lookup-index
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((after-read (ts-row-state-after prior read-pins))
                 (after-gap (ts-row-state-after after-read gap-pins))
                 (lookup-env (ts-row-edge-env (car lookup-pins) (cadr lookup-pins) after-gap)))
            (implies (ts-score-path-read-window-p read-pins gap-pins lookup-pins prior row best score)
                     (and (ts-control-live-phase-p 3 t lookup-env)
                          (equal (svex-eval (ts-sampler-current-row-form) lookup-env) row)
                          (equal (svex-eval (ts-probability-difference-var) lookup-env)
                                 (logtail 8 (loghead 40 (- best score))))))))
  (equal (getpropc 'ts-score-path-addressed-score-supplies-the-cumulative-scan
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((after-read (ts-row-state-after prior score-read))
                 (after-gap (ts-row-state-after after-read gap-pins))
                 (before-store (ts-row-state-after after-gap lookup-pins))
                 (store-env (ts-row-edge-env (car store-pins) (cadr store-pins) before-store))
                 (before-mass-read (ts-row-replay (cons store-pins middle) before-store))
                 (after-mass-read (ts-row-state-after before-mass-read mass-read)))
            (implies (and (ts-score-path-read-window-p score-read gap-pins lookup-pins prior row best score)
                          (bitp (car lookup-pins)) (bitp (cadr lookup-pins))
                          (equal (svex-eval (ts-control-cancel-form) store-env) 0)
                          (<= (logext 40 score) (logext 40 best))
                          (ts-score-path-later-mass-read-p row store-pins middle mass-read before-store))
                     (equal (svex-eval (ts-score-path-read-word-form) (ts-row-edge-env next-rst next-rx after-mass-read))
                            (acl2::ts-mass (logext 40 best) (logext 40 score) (exp-words))))))
  (not (global-val 'acl2::skip-proofs-seen (w state)))
  (not (global-val 'acl2::redef-seen (w state)))))

(in-package "ACL2")
(value-triple :sampled-fitted-score-to-lookup-events-match)
