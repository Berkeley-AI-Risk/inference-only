(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-head-clock-all-512-physical-score-strobes-occur-in-order
                   'acl2::untranslated-theorem nil (w state))
         '(let ((first (ts-row-edge-env (caar history) (cadar history) prior)))
            (implies (and (equal (len history) 262144)
                          (ts-head-clock-live-mac-p first)
                          (equal (ts-head-clock-position first) 0)
                          (ts-head-clock-uncanceled-window-p history prior 0))
                     (equal (ts-head-clock-observed-score-rows history prior)
                            (ts-head-clock-row-numbers 512 0)))))
  (equal (getpropc 'ts-head-clock-terminal-mac-starts-the-fitted-sampler
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-row-edge-env rst rx prior))
                 (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
            (implies (and (bitp rst) (bitp rx) (ts-head-clock-live-mac-p before)
                          (ts-control-live-phase-p 0 nil before))
                     (equal (svex-eval (ts-control-phase-form) after)
                            (if (and (equal (svex-eval (ts-head-clock-field :age) before) 7)
                                     (equal (svex-eval (ts-head-clock-field :column) before) 63)
                                     (equal (svex-eval (ts-head-clock-field :row) before) 511))
                                1 0)))))
  (not (global-val 'acl2::skip-proofs-seen (w state)))
  (not (global-val 'acl2::redef-seen (w state)))))

(in-package "ACL2")
(value-triple :sampled-fitted-head-clock-order-events-match)
