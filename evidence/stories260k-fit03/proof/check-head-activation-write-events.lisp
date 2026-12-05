(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-head-activation-issued-lane-is-its-last-physical-write
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-row-replay prefix prior))
                 (post-read (ts-row-state-after before (list rst0 rx0)))
                 (post-hold (ts-row-state-after post-read (list rst1 rx1)))
                 (read (ts-row-edge-env rst0 rx0 before))
                 (hold (ts-row-edge-env rst1 rx1 post-read))
                 (issue (ts-row-edge-env rst2 rx2 post-hold))
                 (column (svex-eval (ts-head-clock-field :column) read)))
            (implies (and (bitp rst0) (bitp rx0) (bitp rst1) (bitp rx1)
                          (ts-head-clock-live-mac-p read) (ts-head-clock-live-mac-p hold)
                          (equal (svex-eval (ts-head-clock-field :age) read) 0)
                          (unsigned-byte-p 4 off)
                          (ts-head-activation-ready-write-edges-p prefix prior))
                     (equal (4vec-part-select off 1 (svex-eval (ts-head-arithmetic-field :norm) issue))
                            (ts-head-activation-last-written-lane column off prefix prior
                              (ts-head-activation-memory-lane column off prior))))))
  (equal (getpropc 'ts-head-activation-normalizer-enables-only-the-store
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-head-activation-phase-p 97 env)
                   (equal (svex-eval (ts-head-activation-write-enable) env)
                          (svex-eval (ts-head-activation-normalizer-write-strobe) env))))
  (equal (getpropc 'ts-head-activation-normalizer-addresses-the-output-column
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-head-activation-phase-p 97 env)
                   (equal (svex-eval (ts-head-activation-store-address) env)
                          (svex-eval (ts-head-activation-reference-store-address) env))))
  (equal (getpropc 'ts-head-activation-clear-pass-does-not-write-the-frame
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-head-activation-phase-p 98 env)
                   (equal (svex-eval (ts-head-activation-write-enable) env)
                          (svex-eval (ts-head-activation-no-write) env))))
  (equal (getpropc 'ts-head-activation-live-head-does-not-write-the-frame
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-head-clock-live-mac-p env)
                   (equal (svex-eval (ts-head-activation-write-enable) env)
                          (svex-eval (ts-head-activation-no-write) env))))))

(in-package "ACL2")
(value-triple :sampled-fitted-head-activation-write-events-match)
