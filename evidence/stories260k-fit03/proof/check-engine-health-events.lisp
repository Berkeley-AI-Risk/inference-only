(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-engine-op-is-the-program-opcode
                   'acl2::untranslated-theorem nil (w state))
         '(equal (ts-engine-op env) (car (s14-progress-decode (nth 2 (ts-body-state env)) (nth 8 (ts-body-state env))))))
  (equal (getpropc 'ts-engine-ready-contacts-imply-hardware-health
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-engine-ready-p env) (equal (svex-eval (ts-engine-healthy-form) env) 1)))
  (equal (getpropc 'ts-engine-healthy-work-cannot-raise-the-core-fault
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-engine-active-p env) (ts-engine-ready-p env))
          (equal (svex-eval (ts-launch-output :fault) env) 0)))
  (equal (getpropc 'ts-engine-arithmetic-handshakes-suffice-for-the-program-history
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-engine-covered-history-p pins prior)
    (equal (ts-body-physical-coordinates pins prior) (ts-body-program-coordinates (ts-body-current pins prior) pins))))
  (equal (getpropc 'ts-engine-ordinary-fitted-clocks-advance-without-arithmetic-assumptions
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-row-edge-env rst rx prior)) (s (ts-body-state before))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-engine-active-p before) (ts-body-canonical-active-p s)
                (not (ts-engine-status-clock-p (ts-engine-op before) (svex-eval (ts-launch-observe :age) before))))
    (and (equal (svex-eval (ts-launch-observe :fault) after) 0)
         (equal (ts-body-state after) (ts-body-next-coordinate s))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-engine-health-events-match)
