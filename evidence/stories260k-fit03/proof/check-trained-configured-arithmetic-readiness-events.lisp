(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-runidle-a-cancelled-or-typed-idle-clock-prepares-the-lookup-pipeline
                   'acl2::untranslated-theorem nil (w state))
         '(let ((before (ts-row-edge-env rst rx prior)) (out (ts-row-state-after prior (list rst rx))))
 (implies (and (bitp rst) (bitp rx)
           (or (and (ts-dual-lut-ready-p prior) (ts-runidle-defined-idle-cursor-p before))
               (and (ts-runidle-lut-word-types-p before) (equal (svex-eval (ts-control-cancel-form) before) 1))))
  (ts-dual-lut-ready-p out))))
  (equal (getpropc 'ts-runidle-the-first-configured-reset-clock-prepares-all-arithmetic-engines
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((cold (ts-machine-cold powerup)) (out (ts-row-state-after cold (list 0 rx))))
 (implies (bitp rx)
    (and (ts-fp-safe-p out) (ts-iter-initial-engines-p pins out) (ts-dual-lut-ready-p out)))))
  (equal (getpropc 'ts-runidle-configured-power-up-supplies-the-first-arithmetic-ready-state
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (mv-nth 0 (ts-configured-first-rise powerup fall-first row))))
 (implies (acl2::s14-pu-row-p row)
    (and (ts-fp-safe-p out) (ts-iter-initial-engines-p pins out) (ts-dual-lut-ready-p out)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-configured-arithmetic-readiness-events-match)
