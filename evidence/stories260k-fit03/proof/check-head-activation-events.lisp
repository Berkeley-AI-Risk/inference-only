(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-head-activation-live-edge-reads-or-holds-the-physical-word
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-row-edge-env rst rx prior))
                 (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                 (age (svex-eval (ts-head-clock-field :age) env))
                 (col (svex-eval (ts-head-clock-field :column) env)))
            (implies (and (bitp rst) (bitp rx) (ts-head-clock-live-mac-p env))
                     (equal (svex-eval (ts-head-arithmetic-field :norm) after)
                            (if (equal age 0) (ts-head-activation-column-word col prior)
                              (svex-eval (ts-head-arithmetic-field :norm) env))))))
  (equal (getpropc 'ts-head-activation-addressed-word-reaches-the-age-two-multiplier
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((post-read (ts-row-state-after prior (list rst0 rx0)))
                 (post-hold (ts-row-state-after post-read (list rst1 rx1)))
                 (read (ts-row-edge-env rst0 rx0 prior))
                 (hold (ts-row-edge-env rst1 rx1 post-read))
                 (issue (ts-row-edge-env rst2 rx2 post-hold))
                 (column (svex-eval (ts-head-clock-field :column) read)))
            (implies (and (bitp rst0) (bitp rx0) (bitp rst1) (bitp rx1)
                          (ts-head-clock-live-mac-p read)
                          (ts-head-clock-live-mac-p hold)
                          (equal (svex-eval (ts-head-clock-field :age) read) 0))
                     (and (equal (svex-eval (ts-head-clock-field :age) issue) 2)
                          (equal (svex-eval (ts-head-arithmetic-field :norm) issue)
                                 (ts-head-activation-column-word column prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-head-activation-events-match)
