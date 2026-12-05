(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-tape-live-busy-clock-before-commit-suppresses-tape-stores
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-tape-defined-active-before-commit-p env)
     (equal (svex-eval (ts-lpos-tape-write-contact) env) 0)))
  (equal (getpropc 'ts-tape-live-busy-clock-before-commit-retains-the-fitted-tape-length
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-row-edge-env rst rx prior)) (length (svex-eval (ts-launch-word 8 "length" nil) env))
        (out (ts-row-state-after prior (list rst rx))))
  (implies (and (bitp rst) (bitp rx) (ts-tape-defined-active-before-commit-p env) (unsigned-byte-p 8 length))
       (equal (svex-eval (ts-launch-word 8 "length" nil) (ts-row-edge-env next-rst next-rx out)) length))))
  (equal (getpropc 'ts-tape-fitted-commit-is-low-on-defined-noncrossing-phases
                   'acl2::untranslated-theorem nil (w state))
         '(let ((phase (svex-eval (ts-control-phase-form) env)))
  (implies (and (unsigned-byte-p 4 phase) (not (equal phase 9)))
   (equal (svex-eval (ts-cdf-commit-form) env) 0))))
  (equal (getpropc 'ts-tape-active-clocks-retain-both-the-original-tape-and-its-length
                   'acl2::untranslated-theorem nil (w state))
         '(let ((field (ts-launch-word 8 "length" nil)))
  (implies (and (natp n) (ts-tape-active-window-p n pins prior)
      (unsigned-byte-p 8 (len tape))
      (equal (svex-eval field (ts-mp-env-at 0 pins prior)) (len tape))
      (ts-lpos-tape-snapshot-p 0 (1- (len tape)) prior tape))
   (and (equal (svex-eval field (ts-mp-env-at n pins prior)) (len tape))
        (ts-lpos-tape-snapshot-p 0 (1- (len tape)) (ts-mp-state-at n pins prior) tape)))))
  (equal (getpropc 'ts-tape-defined-live-busy-or-reporting-noncrossing-suppresses-writes
                   'acl2::untranslated-theorem nil (w state))
         '(let ((phase (svex-eval (ts-control-phase-form) env)))
   (implies (and (unsigned-byte-p 4 phase) (not (equal phase 9))
      (or (equal (svex-eval (ts-control-core-busy-form) env) 1) (< 0 phase))
      (equal (svex-eval (ts-control-cancel-form) env) 0))
      (ts-tape-defined-active-before-commit-p env))))
  (equal (getpropc 'ts-tape-the-cdf-keeps-the-tape-until-the-final-crossing
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 1023) (<= n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
       (ts-cdf-clock-contacts-at 0 target (ts-head-arithmetic-slot-env 0 pins prior)))
   (ts-tape-active-window-p n pins prior)))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-active-tape-invariants-events-match)
