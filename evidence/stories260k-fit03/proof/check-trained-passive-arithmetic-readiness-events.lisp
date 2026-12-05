(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-runidle-a-typed-idle-clock-keeps-an-engine-ready-for-the-next-launch
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
 (implies (and (bitp rst) (bitp rx) (booleanp root)
               (ts-runidle-defined-idle-cursor-p before) (ts-iter-engine-idle-p root before))
    (ts-iter-engine-idle-p root after))))
  (equal (getpropc 'ts-runidle-a-typed-idle-clock-preserves-both-safe-division-flags
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-row-edge-env rst rx prior)) (out (ts-row-state-after prior (list rst rx))))
 (implies (and (bitp rst) (bitp rx) (ts-runidle-defined-idle-cursor-p before) (ts-fp-safe-p prior))
    (ts-fp-safe-p out))))
  (equal (getpropc 'ts-runidle-a-typed-idle-clock-carries-all-readiness-into-the-next-edge
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-row-edge-env rst rx prior)) (out (ts-row-state-after prior (list rst rx))))
 (implies (and (bitp rst) (bitp rx) (ts-runidle-defined-idle-cursor-p before)
          (ts-fp-safe-p prior) (ts-dual-lut-ready-p prior)
          (ts-iter-initial-engines-p (list (list rst rx)) prior))
    (and (ts-fp-safe-p out) (ts-dual-lut-ready-p out) (ts-iter-initial-engines-p pins out)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-passive-arithmetic-readiness-events-match)
