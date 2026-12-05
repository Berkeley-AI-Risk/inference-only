(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-body-reference-evaluation
                   'acl2::untranslated-theorem nil (w state))
         '(implies (< (nfix slot) 10)
     (equal (svex-eval (ts-body-reference slot) env)
            (nth slot (cadr (s14-progress-row (ts-body-state env) *m5d-vg-healthy-status*))))))
  (equal (getpropc 'ts-body-a-fitted-running-clock-follows-the-greedy-instruction-scheduler
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-body-running-defined-p before))
     (equal (ts-body-state after)
            (cadr (s14-progress-row (ts-body-state before) *m5d-vg-healthy-status*))))))
  (equal (getpropc 'ts-body-fitted-clock-advances-the-program-and-decrements-the-budget
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
        (s (ts-body-state before)) (new (ts-body-state after)))
  (implies (and (bitp rst) (bitp rx) (ts-body-running-defined-p before) (ts-body-canonical-active-p s))
   (and (equal new (ts-body-next-coordinate s))
        (equal (acl2::m5d-logical-cursor new) (acl2::m5d-next-program-cursor (acl2::m5d-logical-cursor s)))
        (equal (acl2::m5d-clock-budget (acl2::m5d-logical-cursor new))
               (1- (acl2::m5d-clock-budget (acl2::m5d-logical-cursor s))))))))
  (equal (getpropc 'ts-body-every-covered-prefix-follows-the-independent-program
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-body-covered-prefix-p pins prior)
    (equal (ts-body-physical-coordinates pins prior) (ts-body-program-coordinates (ts-body-current pins prior) pins))))))

(in-package "ACL2")
(value-triple :sampled-fitted-body-cursor-events-match)
