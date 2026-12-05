(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fb-replaying-any-interval-reaches-the-same-physical-state
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (natp k))
   (equal (ts-row-replay (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)) (ts-mp-state-at (+ k n) pins prior))))
  (equal (getpropc 'ts-fb-the-activation-record-finishes-at-the-192nd-clock
                   'acl2::untranslated-theorem nil (w state))
         '(equal (ts-fz-row-out (ts-fb-row-record pins) prior) (ts-mp-state-at 192 pins prior)))
  (equal (getpropc 'ts-fb-the-actual-divider-loads-runs-holds-and-retires-at-its-specified-offsets
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-mp-env-at i pins prior)))
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior)
          (natp i) (<= 58 i) (< i 184))
   (and (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-launch-observe :pc) env) 82)
      (implies (equal i 58) (ts-fd-request-p 82 env)) (implies (and (< 58 i) (<= i 122)) (ts-qn-running-p env))
      (implies (equal i 122) (equal (svex-eval (ts-slow-field nil :iteration nil) env) 63))
      (implies (and (< 122 i) (< i 183)) (ts-qn-hold-p env))
      (implies (equal i 183) (ts-fd-retire-p 82 env))))))
  (equal (getpropc 'ts-fb-one-reached-row-establishes-every-control-condition-in-the-trained-arithmetic-proof
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior))
    (ts-fz-row-p row (ts-fb-row-record pins) prior)))
  (equal (getpropc 'ts-fb-the-physical-row-executes-trained-swiglu-from-its-entry-on-one-pin-history
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-mp-state-at 192 pins prior)) (v (ts-fy-model-cell row ell pos ram tape)))
  (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior)
          (booleanp gatep) (unsigned-byte-p 9 probe))
    (and (equal (ts-gw-word gatep probe out)
          (if (and gatep (equal probe row)) (loghead 40 v) (ts-gw-word gatep probe prior)))
         (ts-fk-aligned-p 192 row ell pos limit (ts-mp-env-at 192 pins prior))
         (equal (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 192 pins prior))
                (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 0 pins prior)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-swiglu-row-execution-events-match)
