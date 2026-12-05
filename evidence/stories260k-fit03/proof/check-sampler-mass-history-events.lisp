(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-sampler-selected-mass-store-uses-both-physical-ports
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal plane '(0 1)) (unsigned-byte-p 9 row)
                        (equal (svex-eval (ts-sampler-current-row-form) env) row)
                        (ts-sampler-mass-store-selected-p env))
                   (and (equal (svex-eval (ts-row-port-enable-form plane t) env) 1)
                        (equal (svex-eval (ts-row-port-base-form plane t) env) (* 32 row))
                        (equal (svex-eval (ts-sampler-write-data-form plane) env)
                               (if (eql plane 0) (svex-eval (ts-probability-observed-mass) env) 0)))))
  (equal (getpropc 'ts-fitted-cumulative-scan-consumes-the-mass-from-the-earlier-lookup
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((after-lookup (ts-row-state-after prior (list rst rx)))
                 (model-mass (acl2::ts-mass (logext 40 best) (logext 40 score) (exp-words)))
                 (before-read (ts-row-replay (cons store gap) after-lookup))
                 (after-read (ts-row-state-after before-read (list (car read) (cadr read))))
                 (out-env (ts-row-edge-env next-rst next-rx after-read)))
            (implies (and (ts-sampler-lookup-matches-scores-p best score rst rx prior)
                          (ts-sampler-mass-row-window-p 0 row store gap read after-lookup)
                          (ts-sampler-mass-row-window-p 1 row store gap read after-lookup))
                     (equal (svex-eval (ts-row-pack-bits (ts-sampler-cumulative-data-terms 40 0)) out-env)
                            model-mass))))
  (not (global-val 'acl2::skip-proofs-seen (w state)))
  (not (global-val 'acl2::redef-seen (w state)))))

(in-package "ACL2")
(value-triple :sampled-fitted-sampler-mass-history-events-match)
