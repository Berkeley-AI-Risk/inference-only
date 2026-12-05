(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-wire-a-typed-live-crossing-with-a-defined-selected-token-supplies-serial-controls
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((row (svex-eval (ts-sampler-current-row-form) env))
        (commit (svex-eval (ts-cdf-commit-form) env)))
  (implies (and (ts-control-live-phase-p 9 t env) (unsigned-byte-p 9 row)
       (implies (equal commit 1) (unsigned-byte-p 9 (svex-eval (ts-cdf-tape-payload) env))))
    (ts-link-core-inputs-p env))))
  (equal (getpropc 'ts-wire-the-cdf-history-supplies-serial-controls-through-its-last-clock
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 1024) (<= n (len pins))
       (ts-head-clock-uncanceled-window-p pins prior 0)
       (ts-cdf-clock-contacts-at 0 target (ts-head-arithmetic-slot-env 0 pins prior))
       (unsigned-byte-p 9 (svex-eval (ts-cdf-tape-payload) (ts-head-arithmetic-slot-env 1023 pins prior))))
   (ts-link-core-history-p (take n pins) prior)))
  (equal (getpropc 'ts-wire-the-flat-sampler-from-draw-through-commit-supplies-the-serial-controls
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-nc-live-window-p 269378 pins prior) (ts-last-ready-p pins prior)
      (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
      (ts-head-logit-frame-realizes-reference-normalization-p prior (ts-head-logit-reference-normalization pos ram tape) tape))
   (ts-link-core-history-p (ts-fb-ticks 1090 268288 pins) (ts-mp-state-at 268288 pins prior))))
  (equal (getpropc 'ts-wire-the-whole-live-accepted-request-supplies-the-serial-controls-through-commit
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior)) (limit (ts-lpos-request-limit regs))
        (end (ts-lpos-request-commit-clock cached limit)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
        (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-lpos-request-precursor-p rst rx prior regs cached pins) (ts-nc-live-window-p end pins start))
    (ts-link-core-history-p (cons (list rst rx) (ts-fb-ticks end 0 pins)) prior))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-accepted-through-commit-wire-events-match)
